-- Prove2me | solution 1 for PositivityTheory.ThKF.clsV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:33:00.947946+00:00
-- url     : https://prove2.me/submissions/62b1d4d9-8f51-49e0-a88d-eeb1d04f9409

import Definitions.hex_84.hex_64.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_UpdSelf
import Definitions.hex_90.hex_06.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ActsComp
import Definitions.hex_49.hex_7b.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RinfZero
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_4b.hex_9d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsMaximalCompactInfinite
import Definitions.hex_58.hex_d2.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv
import Definitions.hex_3c.hex_90.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Kills0Of
import Theorems.hex_81.hex_d8.Thm_PositivityTheory_ThKG_pairV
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
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}
namespace PositivityTheory.ThKF
theorem _root_.solution (hW : WeilConv) (hC : ICont) (hS : SqInt) (t : IsTriple B G X om om') : Cls B G.M om (schA F _) :=
  have p := PositivityTheory.ThKG.pairV t
  have w := hW F E σ B _ _ _ _ _ _ _ _ _ _ _ _ p (PositivityTheory.ThKG.weilCondV t)
  ⟨le_rfl, fun Φ h => (w.1 Φ h).1, (hC F E σ B _ _ _ _ _ _ _ _ _ _ _ _ p).1 (PositivityTheory.ThKG.weilCondV t), fun ψ hψ _ => w.2 ψ hψ,
    fun μ 𝓕 h1 h2 Φ _ h => (hS F E σ B a a' G X om om' t μ 𝓕 h1 h2).1 Φ h⟩
end PositivityTheory.ThKF
