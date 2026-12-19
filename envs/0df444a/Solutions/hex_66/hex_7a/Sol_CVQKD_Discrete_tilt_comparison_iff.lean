-- Prove2me | solution 1 for CVQKD.Discrete.tilt_comparison_iff
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:38:45.78397+00:00
-- url     : https://prove2.me/submissions/d942e278-0ab0-47db-92b3-aaebe17711ec

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_8c.hex_98.Def_CVQKD_Discrete_InverseRow
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_fa.hex_85.Def_CVQKD_TraceClass_PositiveBasis
import Theorems.hex_59.hex_d6.Thm_CVQKD_Discrete_inverseLift_compression
import Theorems.hex_e3.hex_bd.Thm_CVQKD_Discrete_tiltEffect_injective
import Theorems.hex_0f.hex_f4.Thm_CVQKD_Discrete_tiltEffect_inverseLift
import Theorems.hex_62.hex_86.Thm_CVQKD_Discrete_tiltEffect_positive

noncomputable section

section
/-! Division of the number row by the positive square root on its dense
range. The extension is an explicit continuous linear map. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

open ContinuousLinearMap CVQKD.TraceClass

private theorem tiltRoot_adjoint {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) :
    adjoint (tiltRoot d w g) = tiltRoot d w g :=
  positive_sqrt_adjoint (tiltEffect_positive hd g)

private theorem tiltRoot_sq {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) :
    (tiltRoot d w g).comp (tiltRoot d w g) = tiltEffect d w g :=
  CFC.sqrt_mul_sqrt_self _ ((nonneg_iff_isPositive _).mpr (tiltEffect_positive hd g))

private theorem tiltRoot_injective {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) :
    Function.Injective (tiltRoot d w g) := by
  intro u v huv
  apply tiltEffect_injective hd g
  rw [← tiltRoot_sq hd, comp_apply, comp_apply, huv]

private theorem tiltRoot_dense {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) :
    DenseRange (tiltRoot d w g) := by
  have hk : LinearMap.ker (tiltRoot d w g).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (tiltRoot_injective hd g)
  change Dense (LinearMap.range (tiltRoot d w g).toLinearMap : Set Mode)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure, orthogonal_range, tiltRoot_adjoint hd, hk]
  simp

private theorem inverseRow_root (m : ℕ) {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) :
    (inverseRow m d w g).comp (tiltRoot d w g) = numberExtract m := by
  have he := congrArg (fun A : Levels m →L[ℂ] Mode => adjoint A)
    (tiltEffect_inverseLift m hd g)
  rw [← tiltRoot_sq hd, comp_assoc, adjoint_comp, tiltRoot_adjoint hd] at he
  exact he

private theorem inverseRow_gram (m : ℕ) {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) :
    (inverseRow m d w g).comp (adjoint (inverseRow m d w g)) =
      (Real.exp g : ℂ) • (inverseFactor m d w).comp (adjoint (inverseFactor m d w)) := by
  have he : adjoint (inverseRow m d w g) = (tiltRoot d w g).comp (inverseLift m d w g) :=
    adjoint_adjoint _
  rw [he, ← comp_assoc, inverseRow_root m hd, inverseLift_compression m hd]

section Output

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {m : ℕ}

omit [CompleteSpace E] in
private theorem dividedRow_root {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (B : Levels m →L[ℂ] E)
    (v : Mode) : dividedRow d w g B (tiltRoot d w g v) =
      (Real.exp (-g / 2) : ℂ) • B (numberExtract m v) := by
  rw [← inverseRow_root m hd g]
  rfl

private theorem dividedRow_gram {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (B : Levels m →L[ℂ] E) :
    (dividedRow d w g B).comp (adjoint (dividedRow d w g B)) =
      (B.comp (inverseFactor m d w)).comp (adjoint (B.comp (inverseFactor m d w))) := by
  have hscale : (Real.exp (-g / 2) : ℂ) * (Real.exp (-g / 2) : ℂ) * (Real.exp g : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add,
      show -g / 2 + -g / 2 + g = 0 by ring, Real.exp_zero, Complex.ofReal_one]
  rw [dividedRow, map_smulₛₗ, Complex.conj_ofReal, adjoint_comp, smul_comp, comp_smul,
    comp_assoc, ← comp_assoc (inverseRow m d w g), inverseRow_gram m hd, smul_comp, comp_smul,
    smul_smul, smul_smul, hscale, one_smul, adjoint_comp, comp_assoc, comp_assoc]

private theorem dividedRow_norm_sq {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (B : Levels m →L[ℂ] E) :
    ‖dividedRow d w g B‖ ^ 2 = ‖B.comp (inverseFactor m d w)‖ ^ 2 := by
  have he := congrArg norm (dividedRow_gram hd g B)
  have gram {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : H →L[ℂ] E) : ‖A.comp (adjoint A)‖ = ‖A‖ ^ 2 := by
    have hh := norm_adjoint_comp_self (adjoint A)
    rw [adjoint_adjoint, adjoint.norm_map] at hh
    exact hh.trans (sq _).symm
  rw [gram, gram] at he
  exact he
end Output
end CVQKD.Discrete
end

/-! Division of the number row by the positive square root on its dense
range. The extension is an explicit continuous linear map. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete
open ContinuousLinearMap CVQKD.TraceClass
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {m : ℕ}

theorem solution {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (B : Levels m →L[ℂ] E)
    {c : ℝ} (hc : 0 ≤ c) :
    (∀ v : Mode, ‖(Real.exp (-g / 2) : ℂ) • B (numberExtract m v)‖ ^ 2 ≤
        c * (inner ℂ v (tiltEffect d w g v)).re) ↔
      ‖B.comp (inverseFactor m d w)‖ ^ 2 ≤ c := by
  rw [← dividedRow_norm_sq hd g B]
  simp_rw [← dividedRow_root hd g B, positive_sqrt_diagonal (tiltEffect_positive hd g)]
  change (∀ v, ‖dividedRow d w g B (tiltRoot d w g v)‖ ^ 2 ≤ c * ‖tiltRoot d w g v‖ ^ 2) ↔ _
  constructor
  · intro h
    have hbound : ‖dividedRow d w g B‖ ≤ Real.sqrt c := by
      apply (dividedRow d w g B).opNorm_le_bound (Real.sqrt_nonneg c)
      intro y
      apply (tiltRoot_dense hd g).induction_on
        (p := fun v => ‖dividedRow d w g B v‖ ≤ Real.sqrt c * ‖v‖) y
      · exact isClosed_le (dividedRow d w g B).continuous.norm (continuous_const.mul continuous_norm)
      intro x
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt hc]
      exact h x
    exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans (Real.sq_sqrt hc).le
  · intro h x
    exact (pow_le_pow_left₀ (norm_nonneg _) ((dividedRow d w g B).le_opNorm
      (tiltRoot d w g x)) 2).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right h (sq_nonneg _))
