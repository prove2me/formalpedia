-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Grp.unipGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:06:11.721187+00:00
-- url     : https://prove2.me/submissions/a2e6dbf1-b524-4744-bfb5-3a2fd9bb3dae

import Definitions.hex_2d.hex_b4.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ContinuousExpG
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Theorems.hex_e2.hex_c4.Thm_PositivityTheory_ThKEnd_Grp_unipLine
import Theorems.hex_7d.hex_1b.Thm_PositivityTheory_ThKEnd_Grp_unipUGood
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
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Tow.Levi
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁}
namespace PositivityTheory.ThKEnd.Grp
theorem _root_.solution (h : IsCMExt F E σ) (hJ : (∀ i j, σ (W.J j i) = W.J i j) ∨ ∀ i j, σ (W.J j i) = -W.J i j) (hd : W.J.det ≠ 0)
    (hH : IsPlane σ H W W₁) : UnipGood (unip σ W H) :=
  unipLine F E σ h d d₁ W W₁ H hJ hH ▸ (unipUGood F E σ h d W hJ hd _).1
end PositivityTheory.ThKEnd.Grp
