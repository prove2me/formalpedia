-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.residue_derivative_transition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:46:42.661012+00:00
-- url     : https://prove2.me/submissions/d874b485-7179-4210-9696-f92bf67b19f6

import Definitions.hex_f0.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapR
import Definitions.hex_b1.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRDrTr
import Theorems.hex_f6.hex_3a.Thm_Formalism_FourierDecayAlt_P_CutMP_drtr_listb
import Theorems.hex_65.hex_20.Thm_Formalism_FourierDecayAlt_P_CutMP_drtr_listc
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_42.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx2_ec
import Theorems.hex_38.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx4_ec
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Gauge Gauge.VLem
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution : JDRDrTr := by
  intro Wp Wq _ _ _ _ _ _ P Bs hpl hk e he L hL Dc Φ hΦ
  obtain ⟨-, -, hc, -, hcb, -⟩ := hL
  have eb : drbF P.r = fun c => ((List.finRange P.r).map fun a => star (c a)).prod := by
    funext c
    rw [drbF, map_prod, ← List.prod_ofFn, List.ofFn_eq_map]
    rfl
  have ec : drF P.r = fun c => ((List.finRange P.r).map fun a => c a).prod := by
    funext c
    rw [drF, ← List.prod_ofFn, List.ofFn_eq_map]
  have hDrb : L.Drb = ((List.finRange P.r).map fun a => MA.cbA P (MA.DQ P) a).prod := by
    rw [R.LevelData.Drb, hcb, List.ofFn_eq_map]
  have hDr : L.Dr = ((List.finRange P.r).map fun a => MA.cA P (MA.DQ P) a).prod := by
    rw [R.LevelData.Dr, hc, List.ofFn_eq_map]
  refine ⟨fun ρ => ?_, fun ρ => ?_⟩
  · have h := (drtr_listb hpl hk he (List.finRange P.r) Φ hΦ).2
    rw [← eb, ← hDrb] at h
    exact congrFun h ρ
  · have h := (drtr_listc hpl hk he (List.finRange P.r) Φ hΦ).2
    rw [← ec, ← hDr] at h
    exact congrFun h ρ
end Formalism.FourierDecayAlt.P.CutMP
