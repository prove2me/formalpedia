-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.toda_coordinate_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:07:38.561011+00:00
-- url     : https://prove2.me/submissions/45dd81d7-a5d7-42f1-b3b8-d1022d7001be

import Definitions.hex_30.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrdAlg
import Definitions.hex_ca.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrdLoc
import Definitions.hex_c7.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrdGerm
import Definitions.hex_b7.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrd
import Theorems.hex_df.hex_75.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdE_hDe
import Theorems.hex_89.hex_4a.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdE_hee
import Theorems.hex_7f.hex_b7.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdE_hGe
import Theorems.hex_87.hex_e9.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdE_hG
import Theorems.hex_5e.hex_60.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdE_iteratedOperator_coe
import Theorems.hex_22.hex_42.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdE_vABm_coe
import Theorems.hex_c2.hex_25.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdAlg_botA_eq
import Theorems.hex_cd.hex_41.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdAlg_topK_conj
import Theorems.hex_e4.hex_5c.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdAlg_topK_eq
import Theorems.hex_08.hex_80.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdGerm_iteratedOperator_germ
import Theorems.hex_30.hex_14.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdGerm_vABm_germ
import Theorems.hex_32.hex_75.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdLoc_loc
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_42.hex_3b.Thm_UpperTheory_Reformulated_B_Qe25_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open TVCrdAlg TVCrdLoc TVCrdGerm TVCrdE
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution : TVCrd := by
  intro k r X _ _ y Φ U c hU hUO hc hΨ
  obtain ⟨φ, hφ, hΦ, hΨφ⟩ := TVCrdLoc.loc (k := k) Φ U c hU hUO hc hΨ
  have eL : kvC r (kvTop k r y) r Φ c = kvC r (kvTop k r y) r φ c :=
    (iteratedOperator_germ (kvTop k r y) r Φ φ c hΦ).1.eq_of_nhds
  have eR : (vABm r y r).1 (fun c' => gaugeF k r c' • Φ c') c =
      (vABm r y r).1 (fun c' => gaugeF k r c' • φ c') c :=
    (vABm_germ y r _ _ c hΨφ).1.eq_of_nhds
  rw [eL, eR]
  let f : WSm r X := ⟨φ, hφ⟩
  have hK : kvC r (kvTop k r y) r φ = ((topK (Dw r X (kvTop k r y)) (Ee r X) r r).1 f : WSm r X) :=
    (iteratedOperator_coe (kvTop k r y) r f).1
  have hA : (vABm r y r).1 (fun c' => gaugeF k r c' • φ c') =
      ((botA (Dd r X y) (CbN r X) (CbiN r X) r r).1 (Gop k r X f) : WSm r X) :=
    (vABm_coe y r (Gop k r X f)).1
  have hB := (botA_eq (Dd r X y) (CbN r X) (CbiN r X) r r le_rfl).1
  have hT := (topK_eq (Dd r X y) (Ee r X) (hDe y) hee r (fun m => Dd r X y (r - m - 1)) (fun _ _ => rfl) r le_rfl).1
  have hC := (topK_conj (Gop k r X) (Dw r X (kvTop k r y)) (fun m => Dd r X y (r - m - 1)) (Ee r X) r
    (hG k y) (hGe k) r le_rfl).1
  rw [Nat.sub_self] at hT
  have hAT : (botA (Dd r X y) (CbN r X) (CbiN r X) r r).1 =
      (topK (fun m => Dd r X y (r - m - 1)) (Ee r X) r r).1 := by
    rw [hB, hT]; rfl
  rw [hK, hA, hAT]
  have h2 : (topK (fun m => Dd r X y (r - m - 1)) (Ee r X) r r).1 (Gop k r X f) =
      Gop k r X ((topK (Dw r X (kvTop k r y)) (Ee r X) r r).1 f) := by
    rw [← Module.End.mul_apply, ← hC, Module.End.mul_apply]
  rw [h2]
  rfl
end Formalism.FourierDecayAlt.P.CutMP
