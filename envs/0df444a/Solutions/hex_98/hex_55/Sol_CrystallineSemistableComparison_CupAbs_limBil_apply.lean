-- Prove2me | solution 1 for CrystallineSemistableComparison.CupAbs.limBil_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:14:38.304452+00:00
-- url     : https://prove2.me/submissions/f4105a26-1e49-4321-b52d-3923d5f67cab

import Mathlib
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_68.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_CupAbs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open TensorProduct CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.CupAbs
universe w₁ w₂ w₃ u₁ u₂ u₃
variable {R : Type} [CommRing R] {S₁ : Sys.{w₁} R} {S₂ : Sys.{w₂} R} {S₃ : Sys.{w₃} R}
namespace CrystallineSemistableComparison.CupAbs
theorem _root_.solution (b : ∀ m, S₁.M m →ₗ[R] S₂.M m →ₗ[R] S₃.M m)
    (hb : ∀ m x y, S₃.r m (b (m + 1) x y) = b m (S₁.r m x) (S₂.r m y)) (x : S₁.lim) (y : S₂.lim) (m : ℕ) :
    (limBil b hb x y).1 m = b m (x.1 m) (y.1 m) := rfl
end CrystallineSemistableComparison.CupAbs
