-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.sigMod_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:50:00.274737+00:00
-- url     : https://prove2.me/submissions/7073a13a-58e4-47fb-85ab-ad933b2f2ece

import Definitions.hex_a5.hex_de.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_SigSplit
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_68.hex_ad.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneHerm
import Definitions.hex_df.hex_4d.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_SigSplitOf
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_d4.hex_7e.Thm_GlobalTheory_AdelicU_one_le_heightGL
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_81.hex_d8.Thm_PositivityTheory_ThKG_pairV
import Theorems.hex_eb.hex_30.Thm_PositivityTheory_ThKG_polData_le
import Theorems.hex_50.hex_07.Thm_PositivityTheory_ThKG_weilCondV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKG
namespace PositivityTheory.ThKEnd.Two
theorem _root_.solution (hW : WeilConv) (hD : KDecay) : SigMod := by
  rintro F E _ _ _ _ _ σ B a a' G X om om' t _ ⟨Φ, hΦ, Φ', hΦ', rfl⟩
  obtain ⟨-, C, k, h1⟩ := (hW F E σ B _ _ _ _ _ _ _ _ _ _ _ _ (pairV t) (weilCondV t)).1 Φ (polData_le t.geo.hM hΦ)
  obtain ⟨C', k', h2⟩ := ((hD F E σ B a a' G X om om' t).2 Φ' hΦ'.2).2.2
  refine ⟨max C 0 + max C' 0, max k k', fun h => ?_⟩
  have o : (1 : ℝ) ≤ ht h := by exact_mod_cast one_le_heightGL F h.1
  rw [add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (((norm_integral_le_integral_norm _).trans (h1 h)).trans ?_) ((h2 h).trans ?_))
  · exact mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ o (le_max_left _ _)) (by positivity) (le_max_right _ _)
  · exact mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ o (le_max_right _ _)) (by positivity) (le_max_right _ _)
end PositivityTheory.ThKEnd.Two
