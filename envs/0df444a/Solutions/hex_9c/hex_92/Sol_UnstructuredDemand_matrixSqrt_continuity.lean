-- Prove2me | solution 1 for UnstructuredDemand.matrixSqrt_continuity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:56:50.345771+00:00
-- url     : https://prove2.me/submissions/0bc4d035-69a3-4121-bd45-c9212b843442

import Definitions.hex_6f.hex_22.Def_UnstructuredDemand_Asymptotics

set_option autoImplicit false

open Filter Topology
open scoped MatrixOrder

namespace UnstructuredDemand.P7

section
open scoped Matrix.Norms.L2Operator
lemma continuousOn_cfc_sqrt (d : ℕ) :
    ContinuousOn (CFC.sqrt : Matrix (Fin d) (Fin d) ℝ → _) {a | 0 ≤ a} :=
  CFC.continuousOn_sqrt
end

variable {d : ℕ}

lemma posDef_iff (A : Mat d d) : IsPositiveDefinite A ↔ A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  simp [IsPositiveDefinite, quadForm]

lemma isMatrixSqrt_cfc {A : Mat d d} (h : A.PosDef) : IsMatrixSqrt A (CFC.sqrt A) :=
  ⟨(posDef_iff _).2 (Matrix.isStrictlyPositive_iff_posDef.1 (IsStrictlyPositive.sqrt A h.isStrictlyPositive)),
    CFC.sqrt_mul_sqrt_self A h.posSemidef.nonneg⟩

lemma eq_cfc_of_isMatrixSqrt {A S : Mat d d} (h : IsMatrixSqrt A S) : S = CFC.sqrt A :=
  (CFC.sqrt_unique h.2 ((posDef_iff _).1 h.1).posSemidef.nonneg).symm

lemma matrixSqrt_eq {A : Mat d d} (h : A.PosDef) : matrixSqrt A = CFC.sqrt A := by
  have hex : ∃ S : Mat d d, IsMatrixSqrt A S := ⟨_, isMatrixSqrt_cfc h⟩
  unfold matrixSqrt
  simp only [dif_pos hex]
  exact eq_cfc_of_isMatrixSqrt (Classical.choose_spec hex)

lemma isUnit_cfc_sqrt {A : Mat d d} (h : A.PosDef) : IsUnit (CFC.sqrt A) :=
  (Matrix.isStrictlyPositive_iff_posDef.1 (IsStrictlyPositive.sqrt A h.isStrictlyPositive)).isUnit

lemma matrixInvSqrt_eq {A : Mat d d} (h : A.PosDef) : matrixInvSqrt A = (CFC.sqrt A)⁻¹ := by
  have hu := isUnit_cfc_sqrt h
  have hud : IsUnit (CFC.sqrt A).det := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have hex : ∃ R : Mat d d, IsMatrixInvSqrt A R :=
    ⟨(CFC.sqrt A)⁻¹, CFC.sqrt A, isMatrixSqrt_cfc h, Matrix.nonsing_inv_mul _ hud,
      Matrix.mul_nonsing_inv _ hud⟩
  unfold matrixInvSqrt
  simp only [dif_pos hex]
  obtain ⟨S, hS, hRS, _⟩ := Classical.choose_spec hex
  rw [eq_cfc_of_isMatrixSqrt hS] at hRS
  exact (Matrix.inv_eq_left_inv hRS).symm

lemma inv_mul_sqrt {A : Mat d d} (h : A.PosDef) : matrixInvSqrt A * matrixSqrt A = 1 := by
  rw [matrixInvSqrt_eq h, matrixSqrt_eq h]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_cfc_sqrt h))

lemma sqrt_mul_inv {A : Mat d d} (h : A.PosDef) : matrixSqrt A * matrixInvSqrt A = 1 := by
  rw [matrixInvSqrt_eq h, matrixSqrt_eq h]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_cfc_sqrt h))

lemma continuous_quadForm : Continuous (fun p : Mat d d × Vec d => quadForm p.1 p.2) := by
  unfold quadForm
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

lemma quadForm_smul (A : Mat d d) (c : ℝ) (x : Vec d) :
    quadForm A (c • x) = c ^ 2 * quadForm A x := by
  simp only [quadForm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Symmetric matrices close to a positive-definite matrix are positive definite. -/
lemma eventually_posDef {H : Mat d d} (hH : IsPositiveDefinite H) :
    ∀ᶠ A in 𝓝[{A : Mat d d | A.IsSymm}] H, IsPositiveDefinite A := by
  have hK : IsCompact (Metric.sphere (0 : Vec d) 1) := isCompact_sphere 0 1
  have hev : ∀ᶠ A in 𝓝 H, ∀ x ∈ Metric.sphere (0 : Vec d) 1, 0 < quadForm A x := by
    refine hK.eventually_forall_of_forall_eventually (fun x hx => ?_)
    have hx0 : x ≠ 0 := by
      intro h; subst h; simp at hx
    exact continuous_quadForm.continuousAt.eventually (lt_mem_nhds (hH.2 x hx0))
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with A hA hsym
  refine ⟨hsym, fun x hx => ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Vec d) 1 := by
    rw [mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h1 := hA _ hmem
  rw [quadForm_smul] at h1
  have : 0 < (‖x‖⁻¹) ^ 2 := by positivity
  exact pos_of_mul_pos_right h1 this.le

/-- **Continuity of the positive-definite square root and inverse square root.**
At a positive-definite matrix `H`, the maps `matrixSqrt` and `matrixInvSqrt` are
continuous within the symmetric matrices; nearby symmetric matrices are positive
definite and have genuine square roots and inverse square roots. -/
theorem matrixSqrt_continuity (H : Mat d d) (hH : IsPositiveDefinite H) :
    ContinuousWithinAt matrixSqrt {A : Mat d d | A.IsSymm} H ∧
    ContinuousWithinAt matrixInvSqrt {A : Mat d d | A.IsSymm} H ∧
    (∀ᶠ A in 𝓝[{A : Mat d d | A.IsSymm}] H, IsPositiveDefinite A ∧
      IsMatrixSqrt A (matrixSqrt A) ∧
      matrixInvSqrt A * matrixSqrt A = 1 ∧ matrixSqrt A * matrixInvSqrt A = 1) := by
  have hev := eventually_posDef hH
  have hHp : H.PosDef := (posDef_iff _).1 hH
  have hsqrt : ContinuousWithinAt (CFC.sqrt : Mat d d → Mat d d) {A : Mat d d | A.IsSymm} H := by
    have h0 : ContinuousWithinAt (CFC.sqrt : Mat d d → Mat d d) {a : Mat d d | 0 ≤ a} H :=
      continuousOn_cfc_sqrt d H hHp.posSemidef.nonneg
    refine h0.mono_of_mem_nhdsWithin ?_
    filter_upwards [hev] with A hA
    exact ((posDef_iff _).1 hA).posSemidef.nonneg
  refine ⟨?_, ?_, ?_⟩
  · refine hsqrt.congr_of_eventuallyEq ?_ (matrixSqrt_eq hHp)
    filter_upwards [hev] with A hA
    exact matrixSqrt_eq ((posDef_iff _).1 hA)
  · have hinv : ContinuousAt (Inv.inv : Mat d d → Mat d d) (CFC.sqrt H) := by
      apply continuousAt_matrix_inv
      have hdet : (CFC.sqrt H).det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_cfc_sqrt hHp)).ne_zero
      have : (Ring.inverse : ℝ → ℝ) = Inv.inv := by funext x; exact Ring.inverse_eq_inv x
      rw [this]
      exact continuousAt_inv₀ hdet
    refine (hinv.comp_continuousWithinAt hsqrt).congr_of_eventuallyEq ?_ (matrixInvSqrt_eq hHp)
    filter_upwards [hev] with A hA
    exact matrixInvSqrt_eq ((posDef_iff _).1 hA)
  · filter_upwards [hev] with A hA
    have hAp := (posDef_iff _).1 hA
    refine ⟨hA, ?_, inv_mul_sqrt hAp, sqrt_mul_inv hAp⟩
    rw [matrixSqrt_eq hAp]; exact isMatrixSqrt_cfc hAp

end UnstructuredDemand.P7

open UnstructuredDemand in
theorem solution {d : ℕ} (H : Mat d d) (hH : IsPositiveDefinite H) :
    ContinuousWithinAt matrixSqrt {A : Mat d d | A.IsSymm} H ∧
    ContinuousWithinAt matrixInvSqrt {A : Mat d d | A.IsSymm} H ∧
    (∀ᶠ A in 𝓝[{A : Mat d d | A.IsSymm}] H, IsPositiveDefinite A ∧
      IsMatrixSqrt A (matrixSqrt A) ∧
      matrixInvSqrt A * matrixSqrt A = 1 ∧ matrixSqrt A * matrixInvSqrt A = 1) :=
  UnstructuredDemand.P7.matrixSqrt_continuity H hH
