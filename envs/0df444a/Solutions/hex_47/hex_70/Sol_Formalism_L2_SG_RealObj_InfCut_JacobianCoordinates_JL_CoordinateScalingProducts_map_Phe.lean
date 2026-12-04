-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts.map_Phe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:52:29.107018+00:00
-- url     : https://prove2.me/submissions/4759e4ca-2528-47ec-a1f2-bb7e16b9d988

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_b2.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProdIccRange
import Theorems.hex_1c.hex_83.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_CoordinateScalingProducts_map_Lsc
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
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
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts
open Formalism.L2.SG.RealObj
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts
theorem _root_.solution {r : ℕ} {sc : ℝ} (hsc : 0 < sc) :
    (volume : Measure ((Fin r → ℂ) × ℂ)).map (Phe r sc hsc) = ENNReal.ofReal (nrm r sc)⁻¹ • volume := by
  have e1 : (volume : Measure ((Fin r → ℂ) × ℂ)).map
      (MeasurableEquiv.prodCongr (Lsc r sc hsc) (MeasurableEquiv.refl ℂ)) =
        ENNReal.ofReal (nrm r sc)⁻¹ • volume := by
    have hc : ⇑(MeasurableEquiv.prodCongr (Lsc r sc hsc) (MeasurableEquiv.refl ℂ)) =
        Prod.map (Lsc r sc hsc) id := rfl
    rw [Measure.volume_eq_prod, hc, ← Measure.map_prod_map _ _ (Lsc r sc hsc).measurable measurable_id,
      map_Lsc hsc, Measure.map_id, Measure.prod_smul_left]
  have e2 := Measure.measurePreserving_swap (μ := (volume : Measure (Fin r → ℂ))) (ν := (volume : Measure ℂ))
  have e3 := (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => (volume : Measure ℂ)) (Fin.last r)).symm
  have hs : ⇑(MeasurableEquiv.prodComm : ((Fin r → ℂ) × ℂ) ≃ᵐ (ℂ × (Fin r → ℂ))) = Prod.swap := rfl
  unfold Phe
  rw [MeasurableEquiv.coe_trans, MeasurableEquiv.coe_trans, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), e1, Measure.map_smul, Measure.map_smul, hs,
    Measure.volume_eq_prod, e2.map_eq]
  congr 1
  exact e3.map_eq
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts
