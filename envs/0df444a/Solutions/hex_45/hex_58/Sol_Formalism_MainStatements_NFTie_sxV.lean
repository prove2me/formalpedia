-- Prove2me | solution 1 for Formalism.MainStatements.NFTie.sxV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T17:29:54.914916+00:00
-- url     : https://prove2.me/submissions/68bb2097-3d8d-48a8-8e0f-b001f7169194

import Definitions.hex_c7.hex_94.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_HsVecProjLe
import Definitions.hex_f4.hex_5c.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_ModelPt
import Definitions.hex_42.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreN
import Definitions.hex_59.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHatProdKBStmt
import Definitions.hex_71.hex_80.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_StepCpt
import Theorems.hex_5a.hex_c8.Thm_Formalism_MainStatements_NFTie_tt_eq
import Theorems.hex_48.hex_7e.Thm_Formalism_FourierDecayAlt_P_CutBP_bcWeight_nonneg0
import Theorems.hex_59.hex_85.Thm_Formalism_FourierDecayAlt_P_CutBP_hsVec_norm_V_bigPt
import Theorems.hex_13.hex_5b.Thm_Formalism_FourierDecayAlt_P_CutBP_nPt_bigPt
import Theorems.hex_d9.hex_8d.Thm_Formalism_FourierDecayAlt_P_CutBP_nf_wq_eq
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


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
theorem _root_.solution (p : KB.Pl P Wp Wq) (H : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (c : Fin (P.r + 1) → ℂ) (hd : ∀ a, c a ≠ 0)
    (hG : 0 < TBB.Gp p (TBB.bigPt P.r c)) (q : MA.Qp P.r P.TT)
    (hq : q.1 = ((fun l => c l.castSucc), c (Fin.last P.r))) :
    (∏ l : Fin P.r, Complex.normSq (c l.castSucc)) *
        (Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (TBB.bigPt P.r c)) *
          Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (TBB.bigPt P.r c)) * ‖B.hsVec (p.V H (TBB.bigPt P.r c))‖ ^ 2) =
      MA.wq P.k q.1 P.TT * ‖B.hsVec (B.JF p.T.base H (B.gq p.T.base q.1))‖ ^ 2 := by
  have hTT := tt_eq p
  have hζ : P.TT < Complex.normSq q.1.2 := q.2.2
  have hζ' : Tz P.k P.r p.T.base.z * Tz P.k P.r p.T.base.z' ≤ Complex.normSq (c (Fin.last P.r)) := by
    have : q.1.2 = c (Fin.last P.r) := by rw [hq]
    rw [← this]
    exact le_trans (le_of_eq hTT.symm) hζ.le
  have hn' : TBB.nPt P.k P.r (TBB.TTp p) (TBB.bigPt P.r c) =
      bcWeight P.k P.r (Tz P.k P.r p.T.base.z) (Tz P.k P.r p.T.base.z') ((fun j => c j.castSucc), c (Fin.last P.r)) :=
    nPt_bigPt P.k P.r (Tz P.k P.r p.T.base.z) (Tz P.k P.r p.T.base.z') c hζ'
  rw [hsVec_norm_V_bigPt p H c hd hG, hn', Real.mul_self_sqrt (bcWeight_nonneg0 _ _ _ _ _)]
  have hwq : MA.wq P.k q.1 P.TT = (∏ l : Fin P.r, Complex.normSq (c l.castSucc)) *
      bcWeight P.k P.r (Tz P.k P.r p.T.base.z) (Tz P.k P.r p.T.base.z') ((fun j => c j.castSucc), c (Fin.last P.r)) := by
    rw [hq, hTT]
    exact nf_wq_eq P.k P.r _ _ _ hζ'
  have hgq : B.gq p.T.base q.1 = bigCell P.k P.r (fun i => c i.castSucc) (p.T.base.μsec (c (Fin.last P.r))) := by
    unfold B.gq; rw [hq]
  rw [hwq, hgq]
  ring
end Formalism.MainStatements.NFTie
