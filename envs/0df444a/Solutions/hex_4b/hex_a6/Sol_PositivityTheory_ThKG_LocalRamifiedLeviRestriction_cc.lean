-- Prove2me | solution 1 for PositivityTheory.ThKG.LocalRamifiedLeviRestriction.cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:47:37.867477+00:00
-- url     : https://prove2.me/submissions/9c1a3dc3-031a-4eb3-8a36-b6b4fba99e30

import Definitions.hex_87.hex_77.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_KilEmpty
import Definitions.hex_5d.hex_63.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_LocalMultiplicityOneIrreducibleGL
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [T2Space k]
  {n d d₁ : ℕ} (e : Fin d₁ ⊕ Bool ≃ Fin d) {W : Type} [AddCommGroup W] [Module ℂ W]
variable {e} {ν : kˣ →* ℂˣ} {L : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] W}
namespace PositivityTheory.ThKG.LocalRamifiedLeviRestriction
theorem _root_.solution (t : Bool) : Continuous (cl e t : Matrix (Fin n) (Fin d) k → _) := continuous_pi fun i => continuous_id.matrix_elem i _
end PositivityTheory.ThKG.LocalRamifiedLeviRestriction
