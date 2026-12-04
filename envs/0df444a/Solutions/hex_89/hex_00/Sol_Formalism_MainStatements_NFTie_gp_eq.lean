-- Prove2me | solution 1 for Formalism.MainStatements.NFTie.gp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T17:29:52.204636+00:00
-- url     : https://prove2.me/submissions/b033957a-a411-4239-88e4-e11f0e8a3e04

import Definitions.hex_c7.hex_94.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_HsVecProjLe
import Definitions.hex_f4.hex_5c.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_ModelPt
import Definitions.hex_42.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreN
import Definitions.hex_59.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHatProdKBStmt
import Definitions.hex_71.hex_80.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_StepCpt
import Theorems.hex_5a.hex_c8.Thm_Formalism_MainStatements_NFTie_tt_eq
import Theorems.hex_fb.hex_cc.Thm_Formalism_MainStatements_NFTie_det_bigPt
import Theorems.hex_33.hex_69.Thm_Formalism_FourierDecayAlt_P_PBM_ptMatN_bigPt_head


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutMP.Gauge
open Formalism Formalism.MainStatements Formalism.MainStatements.NFTie
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.MainStatements.NFTie
theorem _root_.solution (p : KB.Pl P Wp Wq) (c : Fin (P.r + 1) → ℂ) (q : MA.Qp P.r P.TT)
    (hq : q.1 = ((fun l => c l.castSucc), c (Fin.last P.r))) : TBB.Gp p (TBB.bigPt P.r c) = MA.Gq P q := by
  show D.ptG (TBB.TTp p) P.r (TBB.bigPt P.r c) = _
  unfold D.ptG MA.Gq
  rw [det_bigPt]
  have h : D.ptMatN (TBB.bigPt P.r c) P.r = _ := PBM.ptMatN_bigPt_head c
  rw [h, Matrix.det_diagonal, hq, Complex.normSq_mul, map_prod, ← tt_eq p]
  ring
end Formalism.MainStatements.NFTie
