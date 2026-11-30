-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.loweringWord_mem_weightSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:37:20.460136+00:00
-- url     : https://prove2.me/submissions/e8878ccb-5b0a-4621-be61-5a0d8178a077

import Definitions.hex_9f.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_RaiseLowerPowCommutatorOnWeight
import Definitions.hex_29.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringSpanLowerDividedPowerMem
import Theorems.hex_fc.hex_8d.Thm_Formalism_MainNotions_G_GLWeightTheory_dividedPower_mem_shifted_weight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {E : GLOps n (KK O) V} (hE : IsGLRep E) {lam : Fin n → ℤ} {v : V} (hv : v ∈ weightSp E lam)
    {nu : Fin n → ℤ} {x : V} (h : IsLoweringWord E lam v nu x) : x ∈ weightSp E nu := by
  induction h with
  | base => exact hv
  | step c d _ l _ nu x _ ih => exact dividedPower_mem_shifted_weight hE ih c d l
end Formalism.MainNotions.G.GLWeightTheory
