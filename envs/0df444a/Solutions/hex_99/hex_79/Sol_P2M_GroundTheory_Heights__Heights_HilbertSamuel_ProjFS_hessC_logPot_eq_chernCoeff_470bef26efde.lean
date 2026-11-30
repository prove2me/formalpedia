-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_hessC_logPot_eq_chernCoeff_470bef26efde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:07:04.136289+00:00
-- url     : https://prove2.me/submissions/8fb8b21f-976b-4687-98da-ea7bb2b9fb28

import Mathlib
import Definitions.hex_17.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanObjects
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_5e.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjective
import Theorems.hex_89.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_hessC_logPot_7088fcbdfd01
import Theorems.hex_7d.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_CP_chernCoeff_eq_matrix_88ec8b4fffb7
import Theorems.hex_82.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_one_add_normSqSum_pos_b0879a88371d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights
  GroundTheory.Heights₂.Heights.CP
open scoped ComplexConjugate ENNReal ContDiff Matrix
noncomputable section
variable {N : ℕ}
open ProjFS
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFS
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFS
theorem _root_.solution (i : Fin (N + 1)) (z : Fin N → ℂ) :
    hessC logPot z = ((2 * Real.pi : ℝ) : ℂ) • chernCoeff i z := by
  rw [hessC_logPot, chernCoeff_eq_matrix, smul_smul]
  congr 1
  have hq := one_add_normSqSum_pos z
  have hpi := Real.pi_pos
  push_cast
  field_simp
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFS
