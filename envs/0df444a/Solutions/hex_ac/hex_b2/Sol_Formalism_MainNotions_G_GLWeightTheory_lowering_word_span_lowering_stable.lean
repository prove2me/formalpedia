-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.lowering_word_span_lowering_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:18:41.564805+00:00
-- url     : https://prove2.me/submissions/a6281c21-b327-409c-b674-f92a93325c34

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_6b.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringWordWeightOrNMinus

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
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {E : GLOps n K V} {v : V} {a b : Fin n} (hab : b < a) :
    ∀ y ∈ loweringWordSpan E v, E a b y ∈ loweringWordSpan E v := by
  intro y hy
  have key : loweringWordSpan E v ≤ (loweringWordSpan E v).comap (E a b) := by
    unfold loweringWordSpan
    rw [Submodule.span_le]
    rintro x ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    exact Submodule.subset_span ⟨E a b * u, mul_mem (Submonoid.subset_closure ⟨a, b, hab, rfl⟩) hu, rfl⟩
  exact key hy
end Formalism.MainNotions.G.GLWeightTheory
