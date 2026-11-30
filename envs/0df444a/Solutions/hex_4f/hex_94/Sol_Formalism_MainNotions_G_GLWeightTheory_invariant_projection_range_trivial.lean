-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.invariant_projection_range_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:25:25.816193+00:00
-- url     : https://prove2.me/submissions/b4cf90e5-8ef9-4ecd-9946-fd5364eef082

import Definitions.hex_6f.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HomLatticeDividedPowerStable
import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
import Theorems.hex_11.hex_28.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_submodules_span_top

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
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) {n : ℕ} {K V : Type} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (E : GLOps n K V) (hE : IsGLRep E) (P : Module.End K V)
    (hP : IsInvProj E P) (x : V) : P x ∈ isoSub E 0 :=  by
  have htop := isotypic_submodules_span_top D h2 n K V E hE
  have hx : x ∈ ⨆ mu, isoSub E mu := by
    rw [htop]
    trivial
  refine Submodule.iSup_induction (fun mu => isoSub E mu) (motive := fun x => P x ∈ isoSub E 0) hx ?_ ?_ ?_
  · intro mu y hy
    by_cases hmu : mu = 0
    · subst hmu
      rw [hP.1 y hy]
      exact hy
    · rw [hP.2 mu hmu y hy]
      exact Submodule.zero_mem _
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz
end Formalism.MainNotions.G.GLWeightTheory
