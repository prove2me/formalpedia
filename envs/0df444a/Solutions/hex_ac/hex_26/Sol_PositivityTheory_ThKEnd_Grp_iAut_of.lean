-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Grp.iAut_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:12:15.072165+00:00
-- url     : https://prove2.me/submissions/812a37fc-6232-4d73-a6df-919f17ed5180

import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_6d.hex_90.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_PerpZeroOf
import Theorems.hex_c0.hex_77.Thm_PositivityTheory_ThKEnd_Grp_I_inv
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_d2.hex_63.Thm_P2M_PositivityTheory_ThKG_pairV__640b72633b7a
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG
namespace PositivityTheory.ThKEnd.Grp
theorem _root_.solution (hT : ThetaBasic) (hC : PositivityTheory.ThKF.ICont) (hS : PositivityTheory.ThKCT.SoStab) : IAut := by
  intro F E _ _ _ _ _ σ B a a' G X om om' t
  exact ⟨fun Φ hΦ => ⟨(hC F E σ B _ _ _ _ _ _ _ _ _ _ _ _ (pairV t)).1 (weilCondV t) Φ (polData_le t.geo.hM hΦ),
      I_inv hT (pairV t) (polData_le t.geo.hM hΦ)⟩,
    fun Φ hΦ => ⟨(hC F E σ B _ _ _ _ _ _ _ _ _ _ _ _ (pairV' t)).2 (hS F E σ B _ _ _ _ _ _ _ _ _ _ _ _ (pairV' t)) Φ hΦ.2,
      I_inv hT (pairV' t) (polData_le t.geo.hM' hΦ.1)⟩⟩
end PositivityTheory.ThKEnd.Grp
