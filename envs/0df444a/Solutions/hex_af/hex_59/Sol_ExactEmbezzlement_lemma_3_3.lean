-- Prove2me | solution 1 for ExactEmbezzlement.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:59:36.323121+00:00
-- url     : https://prove2.me/submissions/bfa899f8-9fdb-460f-a58d-005fe29c307d

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support

open scoped InnerProductSpace

open ExactEmbezzlement

namespace P2M_af599e06

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma key_eq {d : ℕ} (α : Fin d → ℝ) (hα : ∑ i, α i ^ 2 = 1) (a b : Fin d → H)
    (ha : ∑ j, ‖a j‖ ^ 2 ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) (hab : ∀ j, ⟪b j, a j⟫_ℂ = (α j : ℂ)) :
    ∀ j, a j = (α j : ℂ) • b j := by
  have h1 : ∀ j, ‖a j - (α j : ℂ) • b j‖ ^ 2 ≤ ‖a j‖ ^ 2 - α j ^ 2 := by
    intro j
    rw [@norm_sub_sq ℂ, inner_smul_right, ← inner_conj_symm, hab j, norm_smul]
    have hb2 : ‖b j‖ ^ 2 ≤ 1 := by
      have := hb j
      have h0 := norm_nonneg (b j)
      nlinarith
    have hre : RCLike.re ((α j : ℂ) * (starRingEnd ℂ) (α j : ℂ)) = α j ^ 2 := by
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
      simp [sq]
    rw [hre, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg (α j)]
  have h2 : ∑ j, ‖a j - (α j : ℂ) • b j‖ ^ 2 ≤ 0 := by
    calc ∑ j, ‖a j - (α j : ℂ) • b j‖ ^ 2 ≤ ∑ j, (‖a j‖ ^ 2 - α j ^ 2) :=
          Finset.sum_le_sum (fun j _ => h1 j)
      _ = ∑ j, ‖a j‖ ^ 2 - ∑ j, α j ^ 2 := Finset.sum_sub_distrib _ _
      _ ≤ 0 := by linarith
  intro j
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1
    (le_antisymm h2 (Finset.sum_nonneg (fun i _ => by positivity))) j (Finset.mem_univ j)
  have h4 : ‖a j - (α j : ℂ) • b j‖ = 0 := by
    simpa using h3
  exact sub_eq_zero.1 (norm_eq_zero.1 h4)

lemma col_sum_le {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (k : Fin d) (x : H) :
    ∑ j, ‖R j k x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := (blockOp R).le_of_opNorm_le hR (PiLp.single 2 k x)
  have hv1 : ‖(PiLp.single 2 k x : PiLp 2 (fun _ : Fin d => H))‖ = ‖x‖ :=
    PiLp.norm_single _ _ _ _
  have hv2 : ∀ j, blockOp R (PiLp.single 2 k x) j = R j k x := by
    intro j
    simp only [blockOp, ContinuousLinearMap.coe_comp', Function.comp_apply]
    simp
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have h3 : ‖blockOp R (PiLp.single 2 k x)‖ ^ 2 = ∑ j, ‖R j k x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [hv2]
  rw [hv1, one_mul] at h
  rw [← h3]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma block_norm_le {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (i k : Fin d) :
    ‖R i k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  have h1 := col_sum_le R hR k x
  have h2 : ‖R i k x‖ ^ 2 ≤ ∑ j, ‖R j k x‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖R j k x‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i)
  rw [one_mul]
  nlinarith [norm_nonneg (R i k x), norm_nonneg x]

lemma star_block_apply_le {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (i k : Fin d)
    (x : H) : ‖star (R i k) x‖ ≤ ‖x‖ := by
  calc ‖star (R i k) x‖ ≤ ‖star (R i k)‖ * ‖x‖ := (star (R i k)).le_opNorm x
    _ = ‖R i k‖ * ‖x‖ := by rw [norm_star]
    _ ≤ 1 * ‖x‖ := by gcongr; exact block_norm_le R hR i k
    _ = ‖x‖ := one_mul _

lemma emb_eq {d : ℕ} (φ : SchmidtState d) (R T : BlockMat d H) (ψ : H)
    (h : ampLeft R (ampRight T (e0ψe0 φ ψ)) = ExactEmbezzlement.flip (phiTensor φ ψ))
    (a c : Fin d) :
    R a φ.zero (T c φ.zero ψ) = if a = c then ((φ.α a : ℝ) : ℂ) • ψ else 0 := by
  have := congrFun (congrFun h a) c
  have lhs : ampLeft R (ampRight T (e0ψe0 φ ψ)) a c = R a φ.zero (T c φ.zero ψ) := by
    simp only [ampLeft, ampRight, e0ψe0, tensorCHC, map_smul, map_sum]
    simp [Pi.single_apply, ite_smul]
  rw [lhs] at this
  rw [this]
  rfl

lemma supp_fix (S : Set (H →L[ℂ] H)) (ψ : H) (Y : H →L[ℂ] H)
    (hY : ∀ X ∈ S, X * Y = Y * X) : supportProj S ψ (Y ψ) = Y ψ := by
  unfold supportProj
  rw [Submodule.starProjection_eq_self_iff]
  unfold supportSubspace
  have hle : nullSubspace S ψ ≤ (ℂ ∙ (Y ψ))ᗮ := by
    unfold nullSubspace
    refine iSup₂_le (fun X hX => ?_)
    rintro u ⟨z, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    obtain ⟨hXS, hXp, hXm⟩ := hX
    have hXψ : X ψ = 0 := by
      have hsa : star X = X := hXp.isSelfAdjoint.star_eq
      have hid : X * X = X := hXp.isIdempotentElem.eq
      have h0 : ⟪X ψ, X ψ⟫_ℂ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hsa,
          ← ContinuousLinearMap.mul_apply, hid]
        exact hXm
      exact inner_self_eq_zero.1 h0
    simp only [ContinuousLinearMap.coe_coe]
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hXp.isSelfAdjoint.star_eq, ← ContinuousLinearMap.mul_apply, hY X hXS,
      ContinuousLinearMap.mul_apply, hXψ, map_zero, inner_zero_left]
  rw [Submodule.mem_orthogonal']
  intro u hu
  have := hle hu
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
  exact this

lemma supportProj_star (S : Set (H →L[ℂ] H)) (ψ : H) :
    star (supportProj S ψ) = supportProj S ψ :=
  (isSelfAdjoint_starProjection _).star_eq

section generic

variable {d : ℕ}

lemma wordProd_mem' (A : StarSubalgebra ℂ (H →L[ℂ] H)) (r : Fin d → H →L[ℂ] H)
    (hr : ∀ i, r i ∈ A) (w : List (Fin d)) : wordProd r w ∈ A := by
  unfold wordProd
  apply list_prod_mem
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  exact hr i

lemma wordProd_nil' (r : Fin d → H →L[ℂ] H) : wordProd r [] = 1 := by simp [wordProd]

lemma wordProd_cons' (r : Fin d → H →L[ℂ] H) (a : Fin d) (w : List (Fin d)) :
    wordProd r (a :: w) = r a * wordProd r w := by simp [wordProd]

lemma wordProd_append' (r : Fin d → H →L[ℂ] H) (u w : List (Fin d)) :
    wordProd r (u ++ w) = wordProd r u * wordProd r w := by simp [wordProd]

variable (A B : StarSubalgebra ℂ (H →L[ℂ] H)) (r t : Fin d → H →L[ℂ] H) (α : Fin d → ℝ) (ψ : H)

lemma W1 (hAB : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x)
    (hr : ∀ i, r i ∈ A) (ht : ∀ i, t i ∈ B)
    (hF1 : ∀ j, r j ψ = (α j : ℂ) • star (t j) ψ) :
    ∀ w : List (Fin d), wordProd r w ψ = (((w.map α).prod : ℝ) : ℂ) • star (wordProd t w) ψ := by
  intro w
  induction w with
  | nil => simp [wordProd]
  | cons a w ih =>
    have hc : r a * star (wordProd t w) = star (wordProd t w) * r a :=
      hAB _ (hr a) _ (star_mem (wordProd_mem' B t ht w))
    rw [wordProd_cons', wordProd_cons', ContinuousLinearMap.mul_apply, ih, map_smul,
      ← ContinuousLinearMap.mul_apply, hc, ContinuousLinearMap.mul_apply, hF1 a, map_smul,
      star_mul, ContinuousLinearMap.mul_apply, smul_smul]
    congr 1
    simp only [List.map_cons, List.prod_cons]
    push_cast; ring

lemma part1 (hAB : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x)
    (hr : ∀ i, r i ∈ A) (ht : ∀ i, t i ∈ B) (hα : ∀ i, 0 < α i)
    (hF1 : ∀ j, r j ψ = (α j : ℂ) • star (t j) ψ) (hF2 : ∀ j, t j ψ = (α j : ℂ) • star (r j) ψ)
    (μ ν : List (Fin d)) :
    (star (wordProd r μ) * wordProd r ν) ψ =
      ((((ν.map α).prod / (μ.map α).prod : ℝ)) : ℂ) • (star (wordProd t ν) * wordProd t μ) ψ := by
  have hBA : ∀ x ∈ B, ∀ y ∈ A, x * y = y * x := fun x hx y hy => (hAB y hy x hx).symm
  have h1 := W1 A B r t α ψ hAB hr ht hF1 ν
  have h2 := W1 B A t r α ψ hBA ht hr hF2 μ
  have hpos : 0 < (μ.map α).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact hα i
  have hc : star (wordProd r μ) * star (wordProd t ν) =
      star (wordProd t ν) * star (wordProd r μ) :=
    hAB _ (star_mem (wordProd_mem' A r hr μ)) _ (star_mem (wordProd_mem' B t ht ν))
  have h3 : star (wordProd r μ) ψ = ((((μ.map α).prod)⁻¹ : ℝ) : ℂ) • wordProd t μ ψ := by
    rw [h2, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one,
      one_smul]
  rw [ContinuousLinearMap.mul_apply, h1, map_smul, ← ContinuousLinearMap.mul_apply, hc,
    ContinuousLinearMap.mul_apply, h3, map_smul, smul_smul, ContinuousLinearMap.mul_apply]
  congr 1
  push_cast
  ring

lemma good (hAB : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x)
    (hr : ∀ i, r i ∈ A) (ht : ∀ i, t i ∈ B) (hα : ∀ i, 0 < α i)
    (hF1 : ∀ j, r j ψ = (α j : ℂ) • star (t j) ψ) (hF2 : ∀ j, t j ψ = (α j : ℂ) • star (r j) ψ)
    (Q : H →L[ℂ] H)
    (hQ : ∀ ξ : H, (∃ X ∈ A, ξ = X ψ) → (∃ Y ∈ B, ξ = Y ψ) → Q ξ = ξ ∧ star Q ξ = ξ)
    (u v : List (Fin d)) :
    Q (star (wordProd r u) (wordProd r v ψ)) = star (wordProd r u) (wordProd r v ψ) ∧
    star Q (star (wordProd r u) (wordProd r v ψ)) = star (wordProd r u) (wordProd r v ψ) := by
  apply hQ
  · exact ⟨star (wordProd r u) * wordProd r v,
      mul_mem (star_mem (wordProd_mem' A r hr u)) (wordProd_mem' A r hr v), rfl⟩
  · refine ⟨((((v.map α).prod / (u.map α).prod : ℝ)) : ℂ) • (star (wordProd t v) * wordProd t u),
      ?_, ?_⟩
    · exact B.smul_mem (mul_mem (star_mem (wordProd_mem' B t ht v)) (wordProd_mem' B t ht u)) _
    · rw [ContinuousLinearMap.smul_apply, ← part1 A B r t α ψ hAB hr ht hα hF1 hF2 u v]
      rfl

lemma LA (hAB : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x)
    (hr : ∀ i, r i ∈ A) (ht : ∀ i, t i ∈ B) (hα : ∀ i, 0 < α i)
    (hF1 : ∀ j, r j ψ = (α j : ℂ) • star (t j) ψ) (hF2 : ∀ j, t j ψ = (α j : ℂ) • star (r j) ψ)
    (Q : H →L[ℂ] H)
    (hQ : ∀ ξ : H, (∃ X ∈ A, ξ = X ψ) → (∃ Y ∈ B, ξ = Y ψ) → Q ξ = ξ ∧ star Q ξ = ξ) :
    ∀ (ν w : List (Fin d)), star (wordProd (fun i => Q * star (r i) * Q) ν) (wordProd r w ψ) =
      wordProd r (ν.reverse ++ w) ψ := by
  intro ν
  induction ν with
  | nil => intro w; simp [wordProd]
  | cons b ν ih =>
    intro w
    have g0 := (good A B r t α ψ hAB hr ht hα hF1 hF2 Q hQ [] w).2
    have g1 := (good A B r t α ψ hAB hr ht hα hF1 hF2 Q hQ [] (b :: w)).2
    simp only [wordProd_nil', star_one, ContinuousLinearMap.one_apply] at g0 g1
    have hs : star (Q * star (r b) * Q) = star Q * r b * star Q := by
      rw [star_mul, star_mul, star_star, mul_assoc]
    rw [wordProd_cons', star_mul, ContinuousLinearMap.mul_apply, hs, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply, g0, ← ContinuousLinearMap.mul_apply (r b), ← wordProd_cons',
      g1, ih]
    simp [List.reverse_cons, List.append_assoc]

lemma LB (hAB : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x)
    (hr : ∀ i, r i ∈ A) (ht : ∀ i, t i ∈ B) (hα : ∀ i, 0 < α i)
    (hF1 : ∀ j, r j ψ = (α j : ℂ) • star (t j) ψ) (hF2 : ∀ j, t j ψ = (α j : ℂ) • star (r j) ψ)
    (Q : H →L[ℂ] H)
    (hQ : ∀ ξ : H, (∃ X ∈ A, ξ = X ψ) → (∃ Y ∈ B, ξ = Y ψ) → Q ξ = ξ ∧ star Q ξ = ξ) :
    ∀ (μ u v : List (Fin d)),
      wordProd (fun i => Q * star (r i) * Q) μ (star (wordProd r u) (wordProd r v ψ)) =
        star (wordProd r (u ++ μ.reverse)) (wordProd r v ψ) := by
  intro μ
  induction μ with
  | nil => intro u v; simp [wordProd]
  | cons a μ ih =>
    intro u v
    rw [wordProd_cons', ContinuousLinearMap.mul_apply, ih]
    have g0 := (good A B r t α ψ hAB hr ht hα hF1 hF2 Q hQ (u ++ μ.reverse) v).1
    have g1 := (good A B r t α ψ hAB hr ht hα hF1 hF2 Q hQ (u ++ μ.reverse ++ [a]) v).1
    simp only [ContinuousLinearMap.mul_apply]
    rw [g0]
    have e : star (r a) (star (wordProd r (u ++ μ.reverse)) (wordProd r v ψ)) =
        star (wordProd r (u ++ μ.reverse ++ [a])) (wordProd r v ψ) := by
      rw [wordProd_append' r (u ++ μ.reverse) [a], star_mul, ContinuousLinearMap.mul_apply]
      simp [wordProd]
    rw [e, g1]
    simp [List.reverse_cons, List.append_assoc]

lemma part3 (hAB : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x)
    (hr : ∀ i, r i ∈ A) (ht : ∀ i, t i ∈ B) (hα : ∀ i, 0 < α i)
    (hF1 : ∀ j, r j ψ = (α j : ℂ) • star (t j) ψ) (hF2 : ∀ j, t j ψ = (α j : ℂ) • star (r j) ψ)
    (Q : H →L[ℂ] H)
    (hQ : ∀ ξ : H, (∃ X ∈ A, ξ = X ψ) → (∃ Y ∈ B, ξ = Y ψ) → Q ξ = ξ ∧ star Q ξ = ξ)
    (μ ν : List (Fin d)) :
    (wordProd (fun i => Q * star (r i) * Q) μ * star (wordProd (fun i => Q * star (r i) * Q) ν)) ψ =
      ((((ν.map α).prod / (μ.map α).prod : ℝ)) : ℂ) •
        (wordProd (fun j => Q * star (t j) * Q) ν *
          star (wordProd (fun j => Q * star (t j) * Q) μ)) ψ := by
  have hBA : ∀ x ∈ B, ∀ y ∈ A, x * y = y * x := fun x hx y hy => (hAB y hy x hx).symm
  have hQ' : ∀ ξ : H, (∃ X ∈ B, ξ = X ψ) → (∃ Y ∈ A, ξ = Y ψ) → Q ξ = ξ ∧ star Q ξ = ξ :=
    fun ξ h1 h2 => hQ ξ h2 h1
  have e1 : (wordProd (fun i => Q * star (r i) * Q) μ *
      star (wordProd (fun i => Q * star (r i) * Q) ν)) ψ =
      star (wordProd r μ.reverse) (wordProd r ν.reverse ψ) := by
    rw [ContinuousLinearMap.mul_apply]
    have h1 := LA A B r t α ψ hAB hr ht hα hF1 hF2 Q hQ ν []
    simp only [wordProd_nil', ContinuousLinearMap.one_apply, List.append_nil] at h1
    rw [h1]
    have h2 := LB A B r t α ψ hAB hr ht hα hF1 hF2 Q hQ μ [] ν.reverse
    simp only [wordProd_nil', star_one, ContinuousLinearMap.one_apply, List.nil_append] at h2
    exact h2
  have e2 : (wordProd (fun j => Q * star (t j) * Q) ν *
      star (wordProd (fun j => Q * star (t j) * Q) μ)) ψ =
      star (wordProd t ν.reverse) (wordProd t μ.reverse ψ) := by
    rw [ContinuousLinearMap.mul_apply]
    have h1 := LA B A t r α ψ hBA ht hr hα hF2 hF1 Q hQ' μ []
    simp only [wordProd_nil', ContinuousLinearMap.one_apply, List.append_nil] at h1
    rw [h1]
    have h2 := LB B A t r α ψ hBA ht hr hα hF2 hF1 Q hQ' ν [] μ.reverse
    simp only [wordProd_nil', star_one, ContinuousLinearMap.one_apply, List.nil_append] at h2
    exact h2
  rw [e1, e2]
  have h3 := part1 A B r t α ψ hAB hr ht hα hF1 hF2 μ.reverse ν.reverse
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply] at h3
  rw [h3]
  simp [List.map_reverse, List.prod_reverse]

end generic

end P2M_af599e06

open P2M_af599e06 in
theorem solution {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R T : BlockMat d H) (ψ : H) (h : IsBipartite M φ R T ψ) :
    let Rw : List (Fin d) → H →L[ℂ] H := wordProd (fun i => R i φ.zero)
    let Tw : List (Fin d) → H →L[ℂ] H := wordProd (fun i => T i φ.zero)
    let Q := qProj M ψ
    let Vw : List (Fin d) → H →L[ℂ] H := wordProd (fun i => Q * star (R i φ.zero) * Q)
    let Ww : List (Fin d) → H →L[ℂ] H := wordProd (fun j => Q * star (T j φ.zero) * Q)
    ∀ μ ν : List (Fin d),
      (star (Rw μ) * Rw ν) ψ =
          (((wordCoeff φ ν / wordCoeff φ μ : ℝ)) : ℂ) • (star (Tw ν) * Tw μ) ψ ∧
      (star (Tw μ) * Tw ν) ψ =
          (((wordCoeff φ ν / wordCoeff φ μ : ℝ)) : ℂ) • (star (Rw ν) * Rw μ) ψ ∧
      (Vw μ * star (Vw ν)) ψ =
          (((wordCoeff φ ν / wordCoeff φ μ : ℝ)) : ℂ) • (Ww ν * star (Ww μ)) ψ ∧
      (Ww μ * star (Ww ν)) ψ =
          (((wordCoeff φ ν / wordCoeff φ μ : ℝ)) : ℂ) • (Vw ν * star (Vw μ)) ψ := by
  intro Rw Tw Q Vw Ww μ ν
  obtain ⟨hR, hT, hRc, hTc, hψ, heq⟩ := h
  let A : StarSubalgebra ℂ (H →L[ℂ] H) := M.toStarSubalgebra
  let B : StarSubalgebra ℂ (H →L[ℂ] H) := M.commutant.toStarSubalgebra
  have hAB : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x :=
    fun x hx y hy => (VonNeumannAlgebra.mem_commutant_iff.1 hy) x hx
  have hBA : ∀ x ∈ B, ∀ y ∈ A, x * y = y * x := fun x hx y hy => (hAB y hy x hx).symm
  have hr : ∀ i, R i φ.zero ∈ A := fun i => hR i φ.zero
  have ht : ∀ i, T i φ.zero ∈ B := fun i => hT i φ.zero
  have hα := φ.pos
  have hdiag : ∀ j, R j φ.zero (T j φ.zero ψ) = ((φ.α j : ℝ) : ℂ) • ψ := by
    intro j; rw [emb_eq φ R T ψ heq j j]; simp
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  have hF1 : ∀ j, R j φ.zero ψ = ((φ.α j : ℝ) : ℂ) • star (T j φ.zero) ψ := by
    apply key_eq φ.α φ.sum_sq
    · have := col_sum_le R hRc φ.zero ψ
      rw [hψ] at this; simpa using this
    · intro j
      have := star_block_apply_le T hTc j φ.zero ψ
      rwa [hψ] at this
    · intro j
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      have hc : R j φ.zero * T j φ.zero = T j φ.zero * R j φ.zero := hAB _ (hr j) _ (ht j)
      rw [← ContinuousLinearMap.mul_apply, ← hc, ContinuousLinearMap.mul_apply, hdiag j,
        inner_smul_right, hψψ, mul_one]
  have hF2 : ∀ j, T j φ.zero ψ = ((φ.α j : ℝ) : ℂ) • star (R j φ.zero) ψ := by
    apply key_eq φ.α φ.sum_sq
    · have := col_sum_le T hTc φ.zero ψ
      rw [hψ] at this; simpa using this
    · intro j
      have := star_block_apply_le R hRc j φ.zero ψ
      rwa [hψ] at this
    · intro j
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, hdiag j,
        inner_smul_right, hψψ, mul_one]
  have hP : ∀ Y ∈ M.commutant, supportProj (M : Set (H →L[ℂ] H)) ψ (Y ψ) = Y ψ := by
    intro Y hY
    apply supp_fix
    intro X hX
    exact VonNeumannAlgebra.mem_commutant_iff.1 hY X hX
  have hP' : ∀ Z ∈ M, supportProj (M.commutant : Set (H →L[ℂ] H)) ψ (Z ψ) = Z ψ := by
    intro Z hZ
    apply supp_fix
    intro X hX
    exact (VonNeumannAlgebra.mem_commutant_iff.1 hX Z hZ).symm
  have hQ : ∀ ξ : H, (∃ X ∈ A, ξ = X ψ) → (∃ Y ∈ B, ξ = Y ψ) → Q ξ = ξ ∧ star Q ξ = ξ := by
    rintro ξ ⟨Z, hZ, rfl⟩ ⟨Y, hY, hYe⟩
    have e1 : supportProj (M.commutant : Set (H →L[ℂ] H)) ψ (Z ψ) = Z ψ := hP' Z hZ
    have e2 : supportProj (M : Set (H →L[ℂ] H)) ψ (Z ψ) = Z ψ := by
      rw [hYe]; exact hP Y hY
    constructor
    · show (supportProj (M : Set (H →L[ℂ] H)) ψ *
        supportProj (M.commutant : Set (H →L[ℂ] H)) ψ) (Z ψ) = Z ψ
      rw [ContinuousLinearMap.mul_apply, e1, e2]
    · show star (supportProj (M : Set (H →L[ℂ] H)) ψ *
        supportProj (M.commutant : Set (H →L[ℂ] H)) ψ) (Z ψ) = Z ψ
      rw [star_mul, supportProj_star, supportProj_star, ContinuousLinearMap.mul_apply, e2, e1]
  have hQ' : ∀ ξ : H, (∃ X ∈ B, ξ = X ψ) → (∃ Y ∈ A, ξ = Y ψ) → Q ξ = ξ ∧ star Q ξ = ξ :=
    fun ξ h1 h2 => hQ ξ h2 h1
  exact ⟨part1 A B _ _ φ.α ψ hAB hr ht hα hF1 hF2 μ ν,
    part1 B A _ _ φ.α ψ hBA ht hr hα hF2 hF1 μ ν,
    part3 A B _ _ φ.α ψ hAB hr ht hα hF1 hF2 Q hQ μ ν,
    part3 B A _ _ φ.α ψ hBA ht hr hα hF2 hF1 Q hQ' μ ν⟩

