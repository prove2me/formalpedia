-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_FubiniStudyChartDensity_proof_879e708d5273
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:27:16.099583+00:00
-- url     : https://prove2.me/submissions/216f736c-e912-44b8-b0a5-eea1f375bd14

import Mathlib
import Definitions.hex_df.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsFSDensity
import Definitions.hex_5e.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjective
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyChartDensity
import Theorems.hex_f7.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_FourB_hessC_halfLogPot_eq_349dfe29f82d
import Theorems.hex_13.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_CP_det_chernCoeff_f44ae5180feb
import Theorems.hex_c8.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_levi_logPot_nonneg_d44540ed0ab6
import Theorems.hex_82.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_one_add_normSqSum_pos_b0879a88371d
import Theorems.hex_45.hex_7b.Thm_P2M_ReciprocityTheory_AnForm_M_hessC_const_mul__03a5d330ff52
import Theorems.hex_1e.hex_31.Thm_ReciprocityTheory_AnForm_A_mdisc_const
import Theorems.hex_da.hex_60.Thm_ReciprocityTheory_AnForm_M_re_star_dot_hessC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open ReciprocityTheory.AnForm GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.CP
open scoped Matrix
namespace GroundTheory.Heights₂.Heights.FourB
namespace FubiniStudyChartDensity
theorem _root_.solution : FubiniStudyChartDensity.Statement := by
  intro N z w
  constructor
  · have h := ReciprocityTheory.AnForm.M.re_star_dot_hessC
      (fun y : Fin N → ℂ => (1 / 2) * Real.log (1 + ∑ i, ‖y i‖ ^ 2)) z (star w)
    have h' := ReciprocityTheory.AnForm.M.re_star_dot_hessC (HilbertSamuel.ProjFS.logPot (N := N)) z (star w)
    rw [star_star] at h h'
    have hl := HilbertSamuel.ProjFS.levi_logPot_nonneg z w
    have hH : hessC (fun y : Fin N → ℂ => (1 / 2) * Real.log (1 + ∑ i, ‖y i‖ ^ 2)) z =
        ((1 / 2 : ℝ) : ℂ) • hessC (HilbertSamuel.ProjFS.logPot (N := N)) z :=
      ReciprocityTheory.AnForm.M.hessC_const_mul' (1 / 2) HilbertSamuel.ProjFS.logPot z
    rw [← h, hH, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, h']
    positivity
  · unfold maDens
    rw [ReciprocityTheory.AnForm.A.mdisc_const, hessC_halfLogPot_eq, Matrix.det_smul, Fintype.card_fin,
      det_chernCoeff, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hS := one_add_normSqSum_pos z
    have hpi := Real.pi_pos
    change (N.factorial : ℝ) * (2 / Real.pi) ^ N *
        (Real.pi ^ N * ((1 / (2 * Real.pi)) ^ N / (1 + normSqSum z) ^ (N + 1))) = _
    rw [div_pow, div_pow, one_pow, mul_pow]
    field_simp
    rfl
end FubiniStudyChartDensity
end GroundTheory.Heights₂.Heights.FourB
