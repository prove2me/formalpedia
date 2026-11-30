-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.equivariant_intertwines_monoid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:07:25.515568+00:00
-- url     : https://prove2.me/submissions/6ff95fc1-3cd4-40b4-81ed-e075ff21c1cb

import Definitions.hex_6f.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HomLatticeDividedPowerStable
import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
theorem _root_.solution (E : GLOps n K V) (E' : GLOps n K V') (T : V →ₗ[K] V') (hT : IsEquivariantMap E E' T)
    {u : Module.End K V} (hu : u ∈ Umon E) : ∃ u' ∈ Umon E', ∀ y, T (u y) = u' (T y) :=  by
  have hu' : u ∈ Submonoid.closure (Set.range fun ab : Fin n × Fin n => E ab.1 ab.2) := hu
  clear hu
  induction hu' using Submonoid.closure_induction with
  | mem y hy =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hy
    exact ⟨E' a b, Submonoid.subset_closure ⟨(a, b), rfl⟩, fun z => hT a b z⟩
  | one => exact ⟨1, one_mem _, fun z => rfl⟩
  | mul y z _ _ hy hz =>
    obtain ⟨y', hy', hy''⟩ := hy
    obtain ⟨z', hz', hz''⟩ := hz
    refine ⟨y' * z', mul_mem hy' hz', fun w => ?_⟩
    show T (y (z w)) = y' (z' (T w))
    rw [hy'', hz'']
end Formalism.MainNotions.G.GLWeightTheory
