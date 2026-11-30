-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.weight_mem_weights_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:37:55.899173+00:00
-- url     : https://prove2.me/submissions/02867653-e3a0-405a-8b64-f44ba5ad3cf4

import Definitions.hex_1d.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LatticeTheoremOfAdmitted
import Definitions.hex_41.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightEntriesBetweenExtremeHighest
import Definitions.hex_1f.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantDenominatorLinftyBound
import Definitions.hex_46.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightMemWeightsOfNeZero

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
variable {n : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {E : GLOps n (KK O) V} {nu : Fin n → ℤ} {x : V} (hx : x ∈ weightSp E nu) (h0 : x ≠ 0) :
    nu ∈ wtsOf E ⊤ := by
  show weightSp E nu ⊓ ⊤ ≠ ⊥
  rw [inf_top_eq]
  intro hb
  rw [hb] at hx
  exact h0 ((Submodule.mem_bot _).mp hx)
end Formalism.MainNotions.G.GLWeightTheory
