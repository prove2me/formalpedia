-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.nonzero_weight_mem_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:51:27.622039+00:00
-- url     : https://prove2.me/submissions/19827176-7e71-4387-bdc9-2e286681d2dc

import Definitions.hex_b3.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorFixedMem
import Definitions.hex_3e.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsotypicStableUnderOperators
import Definitions.hex_f9.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LagrangeProjectorPreservesStable
import Theorems.hex_08.hex_95.Thm_Formalism_MainNotions_G_GLWeightTheory_weightSpace_disjoint
import Theorems.hex_c3.hex_bf.Thm_Formalism_MainNotions_G_GLWeightTheory_lagrange_projector_acts_scalar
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
    (ht : (⊤ : Submodule K V) ≤ ⨆ mu ∈ t, weightSp E mu) {ka : Fin n → ℤ} {y : V}
    (hy : y ∈ weightSp E ka) (h0 : y ≠ 0) : ka ∈ t := by
  by_contra hk
  apply h0
  rw [← sum_lagrange_projectors_eq_self E t ht y]
  apply Finset.sum_eq_zero
  intro mu hmu
  obtain ⟨c, hc⟩ := lagrange_projector_acts_scalar E mu ka t.toList hy
  have h1 := lagrange_projector_mem_weightSpace E t ht mu y
  have h2 : lagrangeProjector E mu t.toList y ∈ weightSp E ka := by rw [hc]; exact Submodule.smul_mem _ _ hy
  exact weightSpace_disjoint E (by rintro rfl; exact hk hmu) h1 h2
end Formalism.MainNotions.G.GLWeightTheory
