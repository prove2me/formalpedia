-- Prove2me | solution 1 for GlobalTheory.UnitConst.exists_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:24:59.829893+00:00
-- url     : https://prove2.me/submissions/0138a03b-969d-4948-bc76-4f4532d45e43

import Mathlib
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LevelGroupLifts
import Definitions.hex_8e.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GeneralDiagonalMatrix
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_63.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformFamilyUnfoldingCompat
import Definitions.hex_29.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchingDeterminantRootOfUnity
import Definitions.hex_ef.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTraceFormLattice
import Definitions.hex_b4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulReadingOfMovedSectionAtFrame
import Definitions.hex_01.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCharacterOnLifts
import Definitions.hex_98.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformFamilyComponentIndex
import Definitions.hex_35.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedSectionReadingEqMovedFrameReadingStatement
import Definitions.hex_61.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpace
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeStabilizerIffBasisIntegral
import Definitions.hex_6d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsGeneratorRatioEqOneOfUnitFrameMove
import Definitions.hex_3c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ActLevFullLevelGroupFramedPoints
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculus
import Definitions.hex_e1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvariance
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_01.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecMemIdealLatHat
import Theorems.hex_6f.hex_03.Thm_GlobalTheory_UnitConst_agrees_of_isLift
import Theorems.hex_f6.hex_f9.Thm_GlobalTheory_UnitConst_one_le_rank
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_fb.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_total
import Theorems.hex_0c.hex_24.Thm_Formalism_L2_Pj_BaseRows_evalWD
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_67.hex_3a.Thm_Formalism_L2_Pj_evalAt_actL
import Theorems.hex_66.hex_3f.Thm_Formalism_L2_Pj_evalAt_congr_id
import Theorems.hex_73.hex_53.Thm_Formalism_L2_Pj_frMap_trans_id
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_7c.hex_14.Thm_GlobalTheory_FullLevelAction_actLev_levFull
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_4e.hex_2c.Thm_GlobalTheory_GeoLevel_dict_mul_markRel
import Theorems.hex_7b.hex_76.Thm_GlobalTheory_GeoLevel_moveMatch_of_markRel
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitConst
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.LevelGroupLifts GlobalTheory.GeoLevel GlobalTheory.LevelCusp
open GlobalTheory.Dict (castFr)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : CoreJ D} {j : ℕ} {σ : T.Q.c.F →+* ℂ}
set_option maxHeartbeats 1000000
namespace GlobalTheory.UnitConst
theorem _root_.solution (h : LawsJ T) (hj : InR D j) (hσ : GoodEmb T.Q.c σ) (hr : (T.V j σ).rank = D.R.r) {g : LevGrp T j}
    {k : GA D (T.V j σ)} (hk : IsLift (T.V j σ) (T.Q.Dw j) T.Q.l (iotaAt T j σ hr) g k) :
    ∃ (ρ : (T.Q.Xo j).X ⟶ (T.Q.Xo j).X) (ν : SABMap (T.Q.Xo j).univ.t (T.Q.Xo j).univ.t ρ),
      ρ ≫ (T.Q.Xo j).s = (T.Q.Xo j).s ∧
      (∀ a n, ∀ f ∈ sec (T.Q.Xo j) T.Q.c a n, ∀ y y' : FrPt (T.Q.Xo j) T.Q.c (CAt σ), FrMove ρ ν y y' →
        evR (T.Q.Xo j) T.Q.c (actLev (Xo := T.Q.Xo j) T.Q.c (GlobalTheory.FormTies.levFull (T.Q.Dw j) T.Q.l) g f) y =
          evR (T.Q.Xo j) T.Q.c f y') ∧
      ∀ x : GA D (T.V j σ), ∃ (δ : GL (Fin D.R.r) D.host.E)
        (hm : IsMatch ((T.U j σ).X (T.dict j σ x).1) ((T.U j σ).X (T.dict j σ (x * k)).1) δ),
        (T.dict j σ (x * k)).2 = lact δ (castFr hm.psi (T.dict j σ x).2) ∧
          MoveMatch (Formalism.L2.PjFree.Unf.ofPj (T.U j σ)) (Formalism.L2.PjFree.Unf.ofPj (T.U j σ)) (T.dict j σ x).1
            (T.dict j σ (x * k)).1 hm ρ ν := by
  have hA : T.Q.l.A = 1 := h.pins.2.1.2
  have hL := GlobalTheory.FullLevelAction.actLev_levFull D T.Q j (one_le_rank h hj) hA
  obtain ⟨_, ρ, ν, hiso, hmv, -⟩ := hL.total g (CAt σ) (GlobalTheory.IndefiniteRowSideFullHecke.GeneralDiagonalMatrix.ptOf T h j hj σ hσ 1)
  refine ⟨ρ, ν, hmv.1, fun a n f hf y y' hy => ?_, fun x => ?_⟩
  · have h1 := mvPt_spec hL.total g y
    have h2 : levActR (GlobalTheory.FormTies.levFull (T.Q.Dw j) T.Q.l) g y y' := ⟨ρ, ν, hiso, hmv, hy⟩
    exact (evalAt_actL hL (h.evalWD j hj) frMap_trans_id g hf.1 y).trans
      (evalAt_congr_id (h.evalWD j hj) frMap_trans_id hf.1 (hL.func g _ y _ _ h1 h2) (hL.func g _ y _ _ h2 h1))
  · obtain ⟨hr', m, e, F, ik, φ, th, -, -, hth, hd⟩ := h.adPin j hj σ hσ
    obtain ⟨_, hW⟩ := h.modelW j hj σ hσ
    obtain ⟨δ, hm, h1, h2⟩ := dict_mul_markRel D _ _ _ _ _ σ (T.V j σ) _ hr (T.U j σ) (T.dict j σ) (iotaAt T j σ hr) m e F
      ik φ th (T.x₀ j σ) (h.unf j hj σ hσ) hW hth hd k (liftLa g) hk.1 (finCong_of_gLat hk.2.1) (agrees_of_isLift hk) x
    exact ⟨δ, hm, h1, moveMatch_of_markRel _ _ _ _ _ _ σ _ (Formalism.L2.PjFree.Unf.ofPj (T.U j σ)) m e F ik φ hσ (one_le_rank h hj) hA
      hd.1 _ _ δ hm (liftLa g) ρ ν h2 hmv⟩
end GlobalTheory.UnitConst
