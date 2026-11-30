-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.binomial_subring_preserves_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:12:43.09274+00:00
-- url     : https://prove2.me/submissions/ceb1d3e9-3a1c-47d5-b549-66be7fb63160

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_15.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialPreservesDiagonalStable
import Theorems.hex_df.hex_e5.Thm_Formalism_MainNotions_G_GLWeightTheory_binomial_preserves_diagonal_stable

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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (E : GLOps n K V) (W : Submodule K V) (hW : ∀ a, ∀ x ∈ W, E a a x ∈ W)
    (u : Module.End K V) (hu : u ∈ binomialDiagonalSubring E) : ∀ x ∈ W, u x ∈ W := by
  unfold binomialDiagonalSubring at hu
  let S : Subring (Module.End K V) :=
    { carrier := {u | ∀ x ∈ W, u x ∈ W}
      mul_mem' := fun {u v} hu hv x hx => hu _ (hv x hx)
      one_mem' := fun x hx => hx
      add_mem' := fun {u v} hu hv x hx => W.add_mem (hu x hx) (hv x hx)
      zero_mem' := fun x _ => W.zero_mem
      neg_mem' := fun {u} hu x hx => W.neg_mem (hu x hx) }
  have hle : Subring.closure {u | ∃ a k, u = binomE E a k} ≤ S := by
    rw [Subring.closure_le]
    rintro v ⟨a, k, rfl⟩
    exact binomial_preserves_diagonal_stable E W hW a k
  intro x hx
  exact (hle hu : u ∈ S) x hx
end Formalism.MainNotions.G.GLWeightTheory
