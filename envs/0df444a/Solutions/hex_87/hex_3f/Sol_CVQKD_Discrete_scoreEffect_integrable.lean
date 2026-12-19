-- Prove2me | solution 1 for CVQKD.Discrete.scoreEffect_integrable
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:49.449374+00:00
-- url     : https://prove2.me/submissions/98f4dd85-7054-45bc-b145-b520bf0a1ee0

import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_91.hex_72.Def_CVQKD_Discrete_CreationFactor
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_8c.hex_98.Def_CVQKD_Discrete_InverseRow
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Theorems.hex_12.hex_38.Thm_CVQKD_Discrete_integrable_tiltRank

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

private theorem integrable_tilt_inner {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (u v : Mode) :
    Integrable (fun x : ℂ => (tiltDensity d w g x : ℂ) * inner ℂ u (oneModeCoherent x) *
      inner ℂ (oneModeCoherent x) v) := by
  rcases hd with h | ⟨rfl, rfl⟩
  · apply (Operator.integrable_rankOne_matrixElement (integrable_tiltRank h w g) u v).congr
    filter_upwards with x
    rw [tiltKet, inner_smul_right, inner_smul_left, Complex.conj_ofReal, mul_mul_mul_comm,
      ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (tiltDensity_pos _ _ _ _).le, mul_assoc]
  · have hi : Integrable (fun x : ℂ =>
        inner ℂ u (oneModeCoherent x) * inner ℂ (oneModeCoherent x) v) := by
      apply (oneCopyAliceCoordinates_measurePreserving.integrable_comp_emb
        oneCopyAliceCoordinates.measurableEmbedding).mp
      simpa only [Function.comp_def, oneModeCoherent, oneCopyAliceCoordinates_apply,
        oneModeAmplitude_eq, opticalAmplitude, inner_conj_symm] using
          integrable_opticalAmplitude_inner_volume u v
    apply (hi.const_mul ((Real.exp (-g) / Real.pi : ℝ) : ℂ)).congr
    filter_upwards with x
    simp [tiltDensity, logTilt, mul_assoc]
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

theorem solution {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (u v : Mode) : Integrable (fun x : ℂ =>
      ((Real.exp (-s * opticalScore h a x y) / Real.pi : ℝ) : ℂ) *
        inner ℂ u (oneModeCoherent x) * inner ℂ (oneModeCoherent x) v) := by
  apply (integrable_tilt_inner (score_valid hs hh a y) (s * ‖y‖ ^ 2) u v).congr
  filter_upwards with x
  rw [score_density s h a y x]
