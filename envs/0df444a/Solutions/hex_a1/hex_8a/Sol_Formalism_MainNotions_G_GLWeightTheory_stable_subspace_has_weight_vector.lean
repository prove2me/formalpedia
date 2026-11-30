-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.stable_subspace_has_weight_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:50:58.420654+00:00
-- url     : https://prove2.me/submissions/8494a203-ad27-4845-8ea2-68bd5b9e3097

import Definitions.hex_b3.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorFixedMem
import Definitions.hex_3e.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsotypicStableUnderOperators
import Definitions.hex_f9.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LagrangeProjectorPreservesStable
import Theorems.hex_eb.hex_11.Thm_Formalism_MainNotions_G_GLWeightTheory_lagrange_projector_preserves_stable
import Theorems.hex_8e.hex_62.Thm_Formalism_MainNotions_G_GLWeightTheory_sum_lagrange_projectors_eq_self
import Theorems.hex_00.hex_de.Thm_Formalism_MainNotions_G_GLWeightTheory_lagrange_projector_mem_weightSpace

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
variable {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (E : GLOps n K V) (t : Finset (Fin n → ℤ))
    (ht : (⊤ : Submodule K V) ≤ ⨆ mu ∈ t, weightSp E mu) (U : Submodule K V)
    (hU : ∀ a, ∀ x ∈ U, E a a x ∈ U) (hne : U ≠ ⊥) :
    ∃ mu ∈ t, ∃ x ∈ U, x ≠ 0 ∧ x ∈ weightSp E mu := by
  obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  by_contra hcon
  push Not at hcon
  apply h0
  rw [← sum_lagrange_projectors_eq_self E t ht x]
  apply Finset.sum_eq_zero
  intro mu hmu
  by_contra hP
  exact hcon mu hmu _ (lagrange_projector_preserves_stable E mu _ U hU hx) hP (lagrange_projector_mem_weightSpace E t ht mu x)
end Formalism.MainNotions.G.GLWeightTheory
