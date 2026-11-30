-- Prove2me | solution 1 for GlobalTheory.UniformLieDecomp.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:12:18.778406+00:00
-- url     : https://prove2.me/submissions/3f63e573-d4f9-4823-9904-3198bef4418b

import Mathlib
import Definitions.hex_55.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraVectorDecomposition
import Definitions.hex_ab.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformBoundedRightInverse
import Definitions.hex_12.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactIsometryLieAlgebraBound
import Theorems.hex_0b.hex_ca.Thm_GlobalTheory_UniformLieDecomp_abstract
import Theorems.hex_b1.hex_f8.Thm_GlobalTheory_UniformLieDecomp_conj_mem
import Theorems.hex_d1.hex_91.Thm_GlobalTheory_UniformLieDecomp_inv_form
import Theorems.hex_c2.hex_d6.Thm_GlobalTheory_UniformLieDecomp_iso_vec
import Theorems.hex_87.hex_06.Thm_GlobalTheory_LieIwasawa_decomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.UniformLieDecomp
variable {n : ℕ}
namespace GlobalTheory.UniformLieDecomp
theorem _root_.solution : ∀ (n : ℕ) (A R : Matrix (Fin n) (Fin n) ℂ) (ε : Fin n → Bool), Aᴴ = A →
    Rᴴ * A * R = Matrix.diagonal (fun i => if ε i then (1 : ℂ) else -1) →
    ∀ v : Fin n → ℂ, star v ⬝ᵥ A *ᵥ v = 0 →
    ∀ (T : Type) [TopologicalSpace T] (S : Set T), IsCompact S →
    ∀ m : T → Matrix (Fin n) (Fin n) ℂ, ContinuousOn m S → (∀ t ∈ S, (m t)ᴴ * A * m t = A) →
    ∀ X : Matrix (Fin n) (Fin n) ℂ, Xᴴ * A + A * X = 0 →
      ∃ (e e' : ℕ) (Yb : Fin e → Matrix (Fin n) (Fin n) ℂ) (l : Fin e → ℂ) (Zb : Fin e' → Matrix (Fin n) (Fin n) ℂ) (C : ℝ),
        (∀ j, (Yb j)ᴴ * A + A * Yb j = 0 ∧ Yb j *ᵥ v = l j • v) ∧
        (∀ j, (Zb j)ᴴ * A + A * Zb j = 0 ∧ (R⁻¹ * Zb j * R)ᴴ = -(R⁻¹ * Zb j * R)) ∧
        ∀ t ∈ S, ∃ (c : Fin e → ℝ) (c' : Fin e' → ℝ), (∀ j, |c j| ≤ C) ∧ (∀ j, |c' j| ≤ C) ∧
          X = ∑ j, c j • ((m t)⁻¹ * Yb j * m t) + ∑ j, c' j • Zb j := by
  intro n A R ε _ hR v hv T _ S hS m hm hmA X hX
  have hD : (Rᴴ * A * R).det ≠ 0 := by
    rw [hR, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by by_cases h : ε i <;> simp [h]
  rw [Matrix.det_mul, Matrix.det_mul] at hD
  have hRu : IsUnit R.det := isUnit_iff_ne_zero.2 (right_ne_zero_of_mul hD)
  have hA0 : A.det ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hD)
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA0
  have hmu : ∀ t ∈ S, IsUnit (m t).det := fun t ht => by
    have h := congrArg Matrix.det (hmA t ht)
    rw [Matrix.det_mul] at h
    exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul (h ▸ hA0))
  have hminv : ∀ t ∈ S, (m t)⁻¹ = A⁻¹ * (m t)ᴴ * A := fun t ht => by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ A, hmA t ht,
      Matrix.nonsing_inv_mul A hAu]
  let g : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
    { carrier := {Z | Zᴴ * A + A * Z = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add] at *
        rw [add_add_add_comm, ha, hb, add_zero]
      smul_mem' := fun c a ha => by
        simp only [Set.mem_setOf_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
          star_trivial] at *
        rw [← smul_add, ha, smul_zero] }
  let p : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) := g ⊓
    { carrier := {Y | ∃ c : ℂ, Y *ᵥ v = c • v}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {a b} ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, by rw [Matrix.add_mulVec, hc, hd, add_smul]⟩
      smul_mem' := fun r a ⟨c, hc⟩ => ⟨r • c, by rw [Matrix.smul_mulVec, hc, smul_assoc]⟩ }
  let k : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) := g ⊓
    { carrier := {Z | (R⁻¹ * Z * R)ᴴ = -(R⁻¹ * Z * R)}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at *
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_add, ha, hb, neg_add]
      smul_mem' := fun c a ha => by
        simp only [Set.mem_setOf_eq] at *
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_smul, ha, star_trivial,
          smul_neg] }
  let φ : T → Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ := fun t =>
    { toFun := fun Y => (m t)⁻¹ * Y * m t
      map_add' := fun a b => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c a => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hφ : ∀ y, ContinuousOn (fun t => φ t y) S := fun y => by
    have : ContinuousOn (fun t => A⁻¹ * (m t)ᴴ * A * y * m t) S :=
      (((continuousOn_const.mul (continuous_id.matrix_conjTranspose.comp_continuousOn hm)).mul
        continuousOn_const).mul continuousOn_const).mul hm
    refine this.congr fun t ht => ?_
    show (m t)⁻¹ * y * m t = _
    rw [hminv t ht]
  have hp : ∀ t ∈ S, ∀ y ∈ p, φ t y ∈ g := fun t ht y hy =>
    conj_mem A A (m t) y (hmu t ht) (hmA t ht) hy.1
  have hs : ∀ t ∈ S, ∀ x ∈ g, ∃ y ∈ p, ∃ z ∈ k, x = φ t y + z := by
    intro t ht x hx
    obtain ⟨Z, c, h1, h2, h3⟩ := GlobalTheory.LieIwasawa.decomp n ε _ rfl _
      (iso_vec A _ R hRu hR _ (iso_vec A A (m t) (hmu t ht) (hmA t ht) v hv)) _
      (conj_mem A _ R x hRu hR hx)
    have r1 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hRu
    have r2 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hRu
    have m1 : m t * (m t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (hmu t ht)
    have m2 : (m t)⁻¹ * m t = 1 := Matrix.nonsing_inv_mul _ (hmu t ht)
    have hZ : R * Z * R⁻¹ ∈ g := by
      have := conj_mem _ A R⁻¹ Z (Matrix.isUnit_nonsing_inv_det R hRu) (inv_form A _ R hRu hR) h2
      rwa [Matrix.nonsing_inv_nonsing_inv R hRu] at this
    have hZZ : R⁻¹ * (R * Z * R⁻¹) * R = Z := by
      calc _ = (R⁻¹ * R) * Z * (R⁻¹ * R) := by simp only [Matrix.mul_assoc]
        _ = Z := by rw [r2]; simp
    refine ⟨m t * (x - R * Z * R⁻¹) * (m t)⁻¹, ⟨?_, c, ?_⟩, R * Z * R⁻¹, ⟨hZ, ?_⟩, ?_⟩
    · have := conj_mem A A (m t)⁻¹ _ (Matrix.isUnit_nonsing_inv_det _ (hmu t ht))
        (inv_form A A (m t) (hmu t ht) (hmA t ht)) (g.sub_mem hx hZ)
      rwa [Matrix.nonsing_inv_nonsing_inv _ (hmu t ht)] at this
    · have h4 := congrArg (fun w => (m t * R) *ᵥ w) h3
      simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec] at h4
      have e1 : m t * R * (R⁻¹ * (m t)⁻¹) = 1 := by
        calc _ = m t * (R * R⁻¹) * (m t)⁻¹ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [r1, Matrix.mul_one, m1]
      have e2 : m t * R * ((R⁻¹ * x * R - Z) * (R⁻¹ * (m t)⁻¹)) =
          m t * (x - R * Z * R⁻¹) * (m t)⁻¹ := by
        calc _ = m t * ((R * R⁻¹) * x * (R * R⁻¹) - R * Z * R⁻¹) * (m t)⁻¹ := by
              simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
          _ = _ := by rw [r1]; simp
      rw [e1, e2, Matrix.one_mulVec] at h4
      exact h4
    · show (R⁻¹ * (R * Z * R⁻¹) * R)ᴴ = -(R⁻¹ * (R * Z * R⁻¹) * R)
      rw [hZZ, h1]
    · show x = (m t)⁻¹ * (m t * (x - R * Z * R⁻¹) * (m t)⁻¹) * m t + R * Z * R⁻¹
      calc x = ((m t)⁻¹ * m t) * (x - R * Z * R⁻¹) * ((m t)⁻¹ * m t) + R * Z * R⁻¹ := by
            rw [m2]; simp
        _ = _ := by simp only [Matrix.mul_assoc]
  letI : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℂ) := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℂ) := Matrix.normedSpace
  obtain ⟨e, e', Yb, Zb, C, hY, hZ, h⟩ :=
    abstract S hS g p k φ hφ hp inf_le_left hs X hX
  choose l hl using fun j => (hY j).2
  exact ⟨e, e', Yb, l, Zb, C, fun j => ⟨(hY j).1, hl j⟩, fun j => ⟨(hZ j).1, (hZ j).2⟩, h⟩
end GlobalTheory.UniformLieDecomp
