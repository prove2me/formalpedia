-- Prove2me | solution 1 for GlobalTheory.MiS.cxTies_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:54:04.394389+00:00
-- url     : https://prove2.me/submissions/e22a5f6d-5aff-45dd-95e3-36ee99968ab2

import Mathlib
import Definitions.hex_5e.hex_96.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiStarOfMid
import Definitions.hex_c5.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_JoinSI
import Definitions.hex_91.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_RecTie
import Definitions.hex_a4.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_FramesOKg2
import Definitions.hex_0a.hex_92.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_SignsG
import Definitions.hex_47.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_SEEPin
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CxTiesOf
import Theorems.hex_42.hex_a9.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_zs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_80.hex_4b.Thm_Formalism_IndefR_CxPass_descent_of_types
import Theorems.hex_f0.hex_ef.Thm_Formalism_IndefR_CxPass_rationality_at_level_of_equivariance
import Theorems.hex_b4.hex_59.Thm_Formalism_IndefR_CxPass_upper_level_of_types
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_e4.hex_88.Thm_Formalism_IndefR_Links_EvTie_evTie_real
import Theorems.hex_30.hex_a6.Thm_Formalism_IndefR_Links_RealDat3_jIsoR_of
import Theorems.hex_e2.hex_b9.Thm_Formalism_IndefR_Links_RealDat3_kFormR_of
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Cx
  Formalism.IndefR.Links Formalism.L2.SG.PackageTie2 Formalism.L2.SG.KerJoinS Formalism.IndefR.CxPass
open GlobalTheory GlobalTheory.MiS
open Formalism Formalism.IndefR Formalism.IndefR.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts}
  {Yd : DivX D} {cX : ExtraC}
attribute [instance] RealPack.fKs RealPack.nKs RealPack.aKs
variable {ex : Extra D L hT Gi Gl Kc Yd cX}
namespace GlobalTheory.MiS
theorem _root_.solution {W : RealPack ex} (hH : HypAt W) (hLv : LevHyp W) (hR : TiesRest W) :
    CxTies (cxW W) W.Q.F.cr W.Q.F.cv (W.Q.F.eV (cxW W).zs) := by
  obtain ⟨-, -, -, hC, -⟩ := hH
  obtain ⟨hok, hRZ, gE, hU, hG, h2, hl0, hl1⟩ := hLv
  obtain ⟨s, hs⟩ := hok
  obtain ⟨hW, h2', hr, hcv⟩ := hR
  have hK := RealDat3.kFormR_of (R := W.Q.Rl) (F := W.Q.F) hC.models
  have hJ := RealDat3.jIsoR_of (R := W.Q.Rl) (F := W.Q.F) hC.models
  exact ⟨hW, h2', hr, hJ, rationality_at_level_of_equivariance hs hK hJ hRZ hU hG true, descent_of_types hs hK hJ hRZ hU hG h2 hl0 hl1 true,
    upper_level_of_types hs hK hJ hU hG hl0 hl1 true, hcv, Formalism.IndefR.Links.EvTie.evTie_real ⟨s, hs⟩ W.Q.Rl W.Q.F⟩
end GlobalTheory.MiS
