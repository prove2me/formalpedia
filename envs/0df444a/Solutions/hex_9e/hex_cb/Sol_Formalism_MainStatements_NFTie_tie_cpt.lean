-- Prove2me | solution 1 for Formalism.MainStatements.NFTie.tie_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:06:33.257605+00:00
-- url     : https://prove2.me/submissions/9f06cf53-f575-429b-8ef4-733d6ad4e4bc

import Definitions.hex_fb.hex_f4.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_TransferGaugeGeneratorZbarInv
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadJFExists
import Definitions.hex_53.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellValues
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_70.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDJDJComm
import Definitions.hex_c7.hex_94.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_HsVecProjLe
import Theorems.hex_7c.hex_c4.Thm_Formalism_MainStatements_NFTie_baseTie
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_d7.hex_23.Thm_Formalism_FourierDecayAlt_P_JCTx5_wordOK_of
import Theorems.hex_ce.hex_37.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_word_tied
import Theorems.hex_4a.hex_7b.Thm_Formalism_FourierDecayAlt_P_PBN_radExists
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_33.hex_da.Thm_Formalism_FourierDecayAlt_P_model_frame_analytic
import Theorems.hex_cd.hex_7a.Thm_Formalism_MainStatements_NFTie_modelLevel_unique
import Theorems.hex_13.hex_47.Thm_Formalism_MainStatements_NFTie_trJB_of_rad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
open Formalism Formalism.MainStatements Formalism.MainStatements.NFTie
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq} {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)}
namespace Formalism.MainStatements.NFTie
theorem _root_.solution (p : KB.Pl P Wp Wq) {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)} (he : IsFrameB P p.T.base e)
    (hG : GaugeQQ P p.T.base e) {Lm : R.LevelData (MA.A P (MA.DQ P)) P.r} (hM : MA.IsModelLevel P (MA.DQ P) Lm)
    {w : List C.Letter} (hw : KB.CutWord P p.l0 w) (a : Wd.Ix (Fin w.length))
    {F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} (hF : KB.CptCoef p.T.base F) :
    (∃ Φ, Top.IsRadOf P p.T.base Φ (p.Θ.Θ w a F)) ∧
      trJB P p.T.base e (B.JF p.T.base (p.Θ.Θ w a F)) =
        MA.actA P (Formalism.FourierDecayAlt.P.NormalFormRelations.gM P p.l0 Lm (D.positionted w) a) (trJB P p.T.base e (B.JF p.T.base F)) := by
  obtain ⟨X, μ, L, st, hD, hTL⟩ := p.hΘ
  obtain ⟨hl1, hlk, hk⟩ := p.hl
  obtain ⟨L', hM', hsl, hS, -⟩ := Formalism.FourierDecayAlt.P.model_frame_analytic P hD.1.1 p.l0 hl1 hlk
  obtain rfl := modelLevel_unique hM hM'
  have hadm : Fr.admitted st (D.positionted w) := (Formalism.FourierDecayAlt.P.JCTx5.wordOK_of P _ _ _ _ st p.l0 hD.1.1 hl1 hlk
    hD.2.2.2.2.1 hD.2.2.2.2.2.1 w hw.1 hw.2).1
  obtain ⟨Φ, hΦ⟩ := Formalism.FourierDecayAlt.P.PBN.radExists p hF
  have h1 := hTL w hw F hF Φ hΦ a
  refine ⟨⟨_, h1⟩, ?_⟩
  rw [trJB_of_rad hD.1 h1, trJB_of_rad hD.1 hΦ]
  exact Formalism.FourierDecayAlt.P.NormalFormRelations.word_tied hD (baseTie hD.1 hk he hG X) hM hsl hS (D.positionted w) hadm Φ a
end Formalism.MainStatements.NFTie
