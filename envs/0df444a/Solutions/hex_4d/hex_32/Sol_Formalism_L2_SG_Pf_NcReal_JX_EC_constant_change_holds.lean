-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.EC.constant_change_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T14:34:44.774065+00:00
-- url     : https://prove2.me/submissions/aa407075-2e5d-456c-82a7-e607b5d34865

import Definitions.hex_54.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXECPfB
import Definitions.hex_5a.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXECPfC
import Theorems.hex_ad.hex_2c.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_inv_det_dL
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.EC
open Formalism.QuantumDeterminants WlocSk.NB
open Formalism.MainNotions.BridgeCSB (Fil lieN adjH adjH_apply dg)
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.NcReal.JX.EC
theorem _root_.solution : ConstStep := by
  intro k r
  have hTc : Continuous (TL (k := k) (r := r)) := LinearMap.continuous_of_finiteDimensional _
  have hdc : Continuous (dL (k := k) (r := r)) := LinearMap.continuous_of_finiteDimensional _
  refine ⟨TL, hTc.measurable, fun y => rfl, ?_⟩
  have h1 := (Psi (k := k) (r := r)).measurePreserving.comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (J k r)).symm
  have e1 : (⇑(Psi (k := k) (r := r)) ∘ ⇑(MeasurableEquiv.toLp 2 (J k r → ℝ)).symm.symm) = ⇑TL ∘ ⇑dL := by
    funext y; rfl
  have hdet : LinearMap.det (dL (k := k) (r := r)) ≠ 0 := by
    intro h
    have := inv_det_dL (k := k) (r := r)
    rw [h, _root_.inv_zero] at this
    exact pow_ne_zero _ two_ne_zero this.symm
  rw [← h1.map_eq, e1, ← Measure.map_map hTc.measurable hdc.measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet, Measure.map_smul, inv_det_dL,
    abs_of_pos (by positivity)]
end Formalism.L2.SG.Pf.NcReal.JX.EC
