-- Prove2me | solution 1 for GlobalTheory.RowsAtRealTBClose.rowsB_of_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:55:16.960117+00:00
-- url     : https://prove2.me/submissions/e80b828f-78e8-4c26-afe2-42e841acbff6

import Mathlib
import Definitions.hex_66.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTB
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_02.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowsBOfClauses
import Definitions.hex_fd.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIoExtensionOfWeakCharacterisationFramesStatement
import Definitions.hex_bb.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaBoundLeftStatement
import Definitions.hex_6c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaBoundRight
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_3d.hex_01.Thm_GlobalTheory_RowsAtRealTB_rowsB_of_clauses
import Theorems.hex_e8.hex_24.Thm_GlobalTheory_T_indefinite_scale_theta_bound_left
import Theorems.hex_60.hex_99.Thm_GlobalTheory_T_ioExt_of_weakCharacterisation_of_orthonormal_frames


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowsAtRealTBClose
namespace GlobalTheory.RowsAtRealTBClose
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : Formalism.MainNotions.G.Inst D L) (Gl : Formalism.MainNotions.G.LatInst D) (K : Formalism.MainNotions.G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (Rc : Formalism.L2.RecT ex) (P : RowSideFamily ex) (Dcf : ∀ Zs : DefSub P.A3.fam3.amb3, DefCols (P.A3.side3 P.Ps P.ψs Zs)) (Spf : ∀ Zs : DefSub P.A3.fam3.amb3, SPer (Dcf Zs)) (Zscf : DefSub P.A3.fam3.amb3 → IndefScale P.A3.fam3.base3) (S : Formalism.L2.SG.SpectralTiesReal.STiesR Rc) (B : RealTB Rc P Dcf Spf Zscf S), 8 * D.R.f * D.R.r + 4 ≤ D.R.nV → B.Q.Rl.toRealDat.ExAt → RowsB B := by
  intro hDec D L hT Gi Gl K Y cX ex Rc P Dcf Spf Zscf S B hn hEx
  have hUnif := GlobalTheory.T.indefinite_scale_theta_bound_left hDec D L hT Gi Gl K Y cX ex Rc P Dcf Spf Zscf S B hn
  have hIo := GlobalTheory.T.ioExt_of_weakCharacterisation_of_orthonormal_frames D _ _ _ _ P.A3 _ B.Q.Rl (faceT P Dcf Spf Zscf) B.Q.charW hEx B.Q.stdV
  exact GlobalTheory.RowsAtRealTB.rowsB_of_clauses D L hT Gi Gl K Y cX ex Rc P Dcf Spf Zscf S B hn hEx hUnif hIo
end GlobalTheory.RowsAtRealTBClose
