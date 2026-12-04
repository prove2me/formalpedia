-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.pullback_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:10:35.798589+00:00
-- url     : https://prove2.me/submissions/97fa7571-eaa7-468d-b1f3-642e80651b75

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_1a.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbEquiv2
import Theorems.hex_19.hex_42.Thm_Formalism_FourierDecayAlt_P_CutEXPbEquiv_pbF_right_uw
import Theorems.hex_0b.hex_cc.Thm_Formalism_FourierDecayAlt_P_CutEXPbEquiv_pbF_left_uw
import Theorems.hex_d2.hex_a3.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_castM_mul
import Theorems.hex_54.hex_f3.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_complete
import Theorems.hex_f0.hex_56.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_complete
import Theorems.hex_63.hex_15.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_embedding_map_embedded_group
import Theorems.hex_98.hex_b4.Thm_Formalism_FourierDecayAlt_P_PBQ_castM_mul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_ca.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_complete
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open CutEXPbEquiv
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : CutEX.PbEquiv := by
  intro Wp Wq _ _ _ _ _ _ P p G _ Z _ μ _ h hh h' hh'
  haveI : CompleteSpace Wp := FiniteDimensional.complete ℂ Wp
  have hw : D.castM (by omega : P.r + (P.r - P.r) = P.r) (U.embG P.k P.r (P.r - P.r) h') ∈
      UWset P.k P.r p.T.base.z' := by
    have h1 := Formalism.FourierDecayAlt.P.Dx2.Tower.lev_UW (k := P.k) P.r (P.r - P.r) _ h' hh'
    rw [Formalism.FourierDecayAlt.P.Dx2.Tower.lev_eq_embG] at h1
    have h2 := Formalism.FourierDecayAlt.P.Dx2.Tower.castM_UW (by omega : P.r + (P.r - P.r) = P.r) _ _ h1
    rw [p.T.z'_lev P.r le_rfl] at h2
    exact h2
  have hpi : p.T.base.π' (D.castM (by omega : P.r + (P.r - P.r) = P.r) (U.embG P.k P.r (P.r - P.r) h')) =
      (p.T.bs P.r).π' h' := by
    rw [p.T.π'_lev P.r le_rfl, Formalism.FourierDecayAlt.P.Dx2.Tower.lev_eq_embG]
    rfl
  unfold CutEX.pbTop PBQ.pbT CutEX.xT
  rw [LeftFubiniLemmas.embedding_map_embedded_group, PBQ.castM_mul, PBQ.castM_mul, pbF_right_uw _ _ _ _ _ _ hw, pbF_left_uw _ _ _ _ _ hh, hpi,
    ContinuousLinearMap.comp_assoc]
end Formalism.FourierDecayAlt.P
