-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P96.shared_supports_commute
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:42:07.67838+00:00
-- url     : https://prove2.me/submissions/377ab5bf-1947-4e2c-af47-b3a64cfaec14

import Definitions.hex_39.hex_08.Def_QAlgorithms_Papers_Independent_Intakethird100_P96

noncomputable section

open scoped TensorProduct Kronecker BigOperators

open QAlgorithms.Papers.Independent.Intakethird100.P96
open QAlgorithms.Papers.Independent.Intakethird100

open QAlgorithms.Papers.Independent.Information100.P26 (Mat)

namespace P96SharedAux

variable {B1 B2 B3 : Type*} [CStarAlgebra B1] [CStarAlgebra B2] [CStarAlgebra B3]

theorem slice_left (f : B1 →ₗ[ℂ] ℂ) (g : B3 →ₗ[ℂ] ℂ) (a : B1 ⊗[ℂ] B2) (b : B2 ⊗[ℂ] B3) :
    P96.contractLeft g (P96.contractRight f
      ((TensorProduct.assoc ℂ B1 B2 B3) (a ⊗ₜ[ℂ] (1 : B3)) * ((1 : B1) ⊗ₜ[ℂ] b))) =
      P96.contractRight f a * P96.contractLeft g b := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a a' ha ha' => simp [TensorProduct.add_tmul, add_mul, ha, ha']
  | tmul x y =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [TensorProduct.tmul_add, mul_add, map_add, hb, hb']
    | tmul z w =>
      simp [P96.contractLeft, P96.contractRight, Algebra.TensorProduct.tmul_mul_tmul,
        smul_mul_smul_comm, smul_smul, mul_comm]

theorem slice_right (f : B1 →ₗ[ℂ] ℂ) (g : B3 →ₗ[ℂ] ℂ) (a : B1 ⊗[ℂ] B2) (b : B2 ⊗[ℂ] B3) :
    P96.contractLeft g (P96.contractRight f
      (((1 : B1) ⊗ₜ[ℂ] b) * (TensorProduct.assoc ℂ B1 B2 B3) (a ⊗ₜ[ℂ] (1 : B3)))) =
      P96.contractLeft g b * P96.contractRight f a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a a' ha ha' => simp [TensorProduct.add_tmul, mul_add, ha, ha']
  | tmul x y =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [TensorProduct.tmul_add, add_mul, map_add, hb, hb']
    | tmul z w =>
      simp [P96.contractLeft, P96.contractRight, Algebra.TensorProduct.tmul_mul_tmul,
        smul_mul_smul_comm, smul_smul, mul_comm]

/-- conjugate functional -/
def conjF {B : Type*} [CStarAlgebra B] (g : B →ₗ[ℂ] ℂ) : B →ₗ[ℂ] ℂ where
  toFun x := star (g (star x))
  map_add' x y := by simp
  map_smul' c x := by simp [star_smul, mul_comm]

theorem star_contractLeft (g : B3 →ₗ[ℂ] ℂ) (t : B2 ⊗[ℂ] B3) :
    star (P96.contractLeft g t) = P96.contractLeft (conjF g) (star t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul z w => simp [P96.contractLeft, conjF, TensorProduct.star_tmul, star_smul]

end P96SharedAux

theorem solution {B1 B2 B3 : Type*} [CStarAlgebra B1] [CStarAlgebra B2] [CStarAlgebra B3]
    [FiniteDimensional ℂ B1] [FiniteDimensional ℂ B2] [FiniteDimensional ℂ B3]
    (A1 : NonUnitalStarSubalgebra ℂ (B1 ⊗[ℂ] B2))
    (A2 : NonUnitalStarSubalgebra ℂ (B2 ⊗[ℂ] B3))
    (hcomm : ∀ a ∈ A1, ∀ b ∈ A2,
      Commute ((TensorProduct.assoc ℂ B1 B2 B3) (a ⊗ₜ[ℂ] (1 : B3)))
        ((1 : B1) ⊗ₜ[ℂ] b)) :
    ∀ x ∈ supportRight (A1 : Set (B1 ⊗[ℂ] B2)), ∀ y ∈ supportLeft (A2 : Set (B2 ⊗[ℂ] B3)),
      Commute x y := by
  -- generators commute
  have gen : ∀ a ∈ A1, ∀ b ∈ A2, ∀ f : B1 →ₗ[ℂ] ℂ, ∀ g : B3 →ₗ[ℂ] ℂ,
      Commute (P96.contractRight f a) (P96.contractLeft g b) := by
    intro a ha b hb f g
    have h := (hcomm a ha b hb).eq
    have := congrArg (fun t => P96.contractLeft g (P96.contractRight f t)) h
    simp only [P96SharedAux.slice_left, P96SharedAux.slice_right] at this
    exact this
  have key : ∀ u ∈ coefficientRight (A1 : Set (B1 ⊗[ℂ] B2)),
      ∀ v ∈ coefficientLeft (A2 : Set (B2 ⊗[ℂ] B3)), Commute u v := by
    intro u hu v hv
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a, ha, f, rfl⟩ := hu
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨b, hb, g, rfl⟩ := hv
        exact gen a ha b hb f g
      | zero => exact Commute.zero_right _
      | add v w _ _ h1 h2 => exact h1.add_right h2
      | smul c v _ h => exact h.smul_right c
    | zero => exact Commute.zero_left _
    | add u w _ _ h1 h2 => exact h1.add_left h2
    | smul c u _ h => exact h.smul_left c
  have starL : ∀ v ∈ coefficientLeft (A2 : Set (B2 ⊗[ℂ] B3)),
      star v ∈ coefficientLeft (A2 : Set (B2 ⊗[ℂ] B3)) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b, hb, g, rfl⟩ := hv
      rw [P96SharedAux.star_contractLeft]
      exact Submodule.subset_span ⟨star b, star_mem hb, _, rfl⟩
    | zero => simp
    | add v w _ _ h1 h2 => rw [star_add]; exact Submodule.add_mem _ h1 h2
    | smul c v _ h => rw [star_smul]; exact Submodule.smul_mem _ _ h
  have step1 : supportRight (A1 : Set (B1 ⊗[ℂ] B2)) ≤
      NonUnitalStarSubalgebra.centralizer ℂ
        (coefficientLeft (A2 : Set (B2 ⊗[ℂ] B3)) : Set B2) := by
    apply NonUnitalStarAlgebra.adjoin_le
    intro u hu
    rw [SetLike.mem_coe, NonUnitalStarSubalgebra.mem_centralizer_iff]
    intro v hv
    exact ⟨(key u hu v hv).eq.symm, (key u hu _ (starL v hv)).eq.symm⟩
  have step2 : supportLeft (A2 : Set (B2 ⊗[ℂ] B3)) ≤
      NonUnitalStarSubalgebra.centralizer ℂ
        (supportRight (A1 : Set (B1 ⊗[ℂ] B2)) : Set B2) := by
    apply NonUnitalStarAlgebra.adjoin_le
    intro v hv
    rw [SetLike.mem_coe, NonUnitalStarSubalgebra.mem_centralizer_iff]
    intro x hx
    have h1 := (NonUnitalStarSubalgebra.mem_centralizer_iff ℂ).mp (step1 hx) v hv
    have h2 := (NonUnitalStarSubalgebra.mem_centralizer_iff ℂ).mp
      (step1 (star_mem hx)) v hv
    exact ⟨h1.1.symm, h2.1.symm⟩
  intro x hx y hy
  have := (NonUnitalStarSubalgebra.mem_centralizer_iff ℂ).mp (step2 hy) x hx
  exact this.1

end
