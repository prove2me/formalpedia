-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Orth.splitB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:49:58.727913+00:00
-- url     : https://prove2.me/submissions/ba7ce9b7-d23d-4da7-a0a8-8249efa70bbd

import Definitions.hex_3d.hex_02.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_LocDecompOf
import Definitions.hex_14.hex_8e.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_SigThConstOf
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_56.hex_06.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_SigThConstFin
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_5d.hex_b8.Thm_PositivityTheory_KCo_dictionary_extended
import Theorems.hex_59.hex_60.Thm_PositivityTheory_ThKF_L2_skew
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Orth
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl
open PositivityTheory.ThKEst PositivityTheory.KCo
namespace PositivityTheory.ThKEnd.Orth
theorem _root_.solution : SplitB := by
  intro F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hp v t
  obtain ⟨⟨ι, hι⟩, -, h2, h3⟩ := dictionary_extended F E σ n d B X W M om χX χW hp.base ⟨_, _, hp.herm⟩ ⟨_, _, hp.skew⟩ hp.weil v t
  exact ⟨h2, ι, hι.bij, fun g hg => ⟨Matrix.GeneralLinearGroup.map (piW t) g.1, (h3 ι hι).1 g hg _ rfl⟩, (h3 ι hι).2⟩
end PositivityTheory.ThKEnd.Orth
