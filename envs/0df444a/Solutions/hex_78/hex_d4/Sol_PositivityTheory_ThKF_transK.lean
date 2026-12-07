-- Prove2me | solution 1 for PositivityTheory.ThKF.transK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:33:07.029086+00:00
-- url     : https://prove2.me/submissions/451598fa-c442-4027-8436-7ea64bf08d96

import Definitions.hex_90.hex_06.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ActsComp
import Definitions.hex_49.hex_7b.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RinfZero
import Definitions.hex_48.hex_38.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CountableCompactOpen
import Definitions.hex_a1.hex_9e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CommuteConj
import Theorems.hex_2b.hex_46.Thm_PositivityTheory_ThKF_acts_comp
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
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X X₂ : Spc F E n} {W W₂ : Spc F E d} {B : Base F E} {M : Model σ X W} {M₂ : Model σ (reS X X₂) (reS W W₂)}
  {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}
namespace PositivityTheory.ThKF
theorem _root_.solution (hO : ArchOp) (hQ : ArchUniq) (hp : IsPair B M χX χW om r s r' s') {g h T} (hT : IsArchOp om (g, h) T)
    {x₁ x₂ y₁ y₂} (h1 : x₁ ∈ UAt σ X (evI F)) (h2 : x₂ ∈ UAt σ W (evI F)) (e : (x₁, x₂) * (g, h) = (g, h) * (y₁, y₂))
    {f f₁ : SInf F (Fin n × Fin d)} (ha : Acts (evI F) (om (y₁, y₂)) f f₁) : Acts (evI F) (om (x₁, x₂)) (T f) (T f₁) := by
  obtain ⟨T₁, hT₁, -⟩ := hO F E σ B n d X W M χX χW om r s r' s' hp x₁ h1 x₂ h2
  have a := acts_comp hp (hT.2 f) (hT₁.2 (T f))
  rw [e] at a
  rw [(hQ F _ f _ _).1 _ (acts_comp hp ha (hT.2 f₁)) a]
  exact hT₁.2 _
end PositivityTheory.ThKF
