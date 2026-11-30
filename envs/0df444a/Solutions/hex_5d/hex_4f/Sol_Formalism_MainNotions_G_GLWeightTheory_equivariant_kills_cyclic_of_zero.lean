-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.equivariant_kills_cyclic_of_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:15:56.588647+00:00
-- url     : https://prove2.me/submissions/a9d69a26-0b05-48fa-85e3-7a9e2e2d973f

import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
import Definitions.hex_25.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantKillsCyclicOfZero
import Theorems.hex_6c.hex_a3.Thm_Formalism_MainNotions_G_GLWeightTheory_equivariant_intertwines_monoid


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
variable {n : ℕ} {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (E : GLOps n K V) (E' : GLOps n K V') (T : V →ₗ[K] V') (hT : IsEquivariantMap E E' T) (v : V)
    (h0 : T v = 0) : ∀ x ∈ cyclicSubmodule E v, T x = 0 := by
  intro x hx
  have hle : cyclicSubmodule E v ≤ LinearMap.ker T := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨u, hu, rfl⟩
    obtain ⟨u', -, hu'⟩ := equivariant_intertwines_monoid E E' T hT hu
    show T (u v) = 0
    rw [hu' v, h0, map_zero]
  exact hle hx
end Formalism.MainNotions.G.GLWeightTheory
