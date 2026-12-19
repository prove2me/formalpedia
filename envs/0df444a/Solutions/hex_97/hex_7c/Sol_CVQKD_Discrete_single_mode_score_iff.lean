-- Prove2me | solution 1 for CVQKD.Discrete.single_mode_score_iff
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:39:43.707263+00:00
-- url     : https://prove2.me/submissions/b9763a0c-8650-4e2e-b50a-e98351754358

import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_91.hex_72.Def_CVQKD_Discrete_CreationFactor
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_8c.hex_98.Def_CVQKD_Discrete_InverseRow
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Theorems.hex_df.hex_15.Thm_CVQKD_Discrete_scoreEffect_diagonal
import Theorems.hex_66.hex_7a.Thm_CVQKD_Discrete_tilt_comparison_iff

noncomputable section

section
/-! The displaced single-mode inverse and the optimal comparison for a fixed
complex record. All label maps act on the extracted coefficients only. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

open ContinuousLinearMap

private theorem scoreW_weight (s h a : ℝ) (x y : ℂ) :
    ‖(Real.exp (-(s * ‖y‖ ^ 2) / 2) : ℂ) * scoreW s h a x y‖ ^ 2 =
      Real.exp (-s * opticalScore h a x y) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), scoreW,
    Complex.norm_exp, ← Real.exp_add, sq, ← Real.exp_add]
  congr 1
  unfold opticalScore
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat (n := 2),
    ← Complex.ofReal_div]
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

variable {m : ℕ}

private theorem phasedMap_norm_sq (s h a : ℝ) (y : ℂ) (labels : Fin m → ℂ)
    (L : Levels m →L[ℂ] Levels m) (x : Levels m) :
    ‖(Real.exp (-(s * ‖y‖ ^ 2) / 2) : ℂ) • phasedMap s h a y labels L x‖ ^ 2 =
      ∑ i, Real.exp (-s * opticalScore h a (labels i) y) * ‖L x i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  rw [PiLp.smul_apply, phasedMap_apply, smul_eq_mul, ← mul_assoc, norm_mul, mul_pow, scoreW_weight]
end CVQKD.Discrete
end

/-! The displaced single-mode inverse and the optimal comparison for a fixed
complex record. All label maps act on the extracted coefficients only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete
open ContinuousLinearMap
variable {m : ℕ}

theorem solution {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (labels : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) {c : ℝ} (hc : 0 ≤ c) :
    (∀ v : Mode, (∑ i, Real.exp (-s * opticalScore h a (labels i) y) *
      ‖L (numberExtract m v) i‖ ^ 2) ≤ c * ∫ x : ℂ,
        Real.exp (-s * opticalScore h a x y) / Real.pi * ‖inner ℂ (oneModeCoherent x) v‖ ^ 2) ↔
      ‖(phasedMap s h a y labels L).comp (scoreFactor m s h a y)‖ ^ 2 ≤ c := by
  have he := tilt_comparison_iff (score_valid hs hh a y) (s * ‖y‖ ^ 2)
    (phasedMap s h a y labels L) hc
  simp_rw [phasedMap_norm_sq] at he
  simp_rw [← scoreEffect_diagonal hs hh]
  exact he
