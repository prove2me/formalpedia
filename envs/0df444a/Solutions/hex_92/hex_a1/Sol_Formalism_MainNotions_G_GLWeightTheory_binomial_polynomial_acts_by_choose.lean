-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.binomial_polynomial_acts_by_choose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:52:39.563607+00:00
-- url     : https://prove2.me/submissions/15cfe033-1e1f-47a0-9cda-fabcc8806740

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_6b.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalEigen
import Theorems.hex_14.hex_03.Thm_Formalism_MainNotions_G_GLWeightTheory_binomial_diagonal_apply_weight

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
theorem _root_.solution [CharZero K] (E : GLOps n K V) (a : Fin n) (i : ℕ) :
    ActsByIntegralPolynomial E a (fun z => Ring.choose z i) := ⟨binomE E a i, Subring.subset_closure ⟨a, i, rfl⟩,
    fun ν x hx => binomial_diagonal_apply_weight E a ν x hx i⟩
end Formalism.MainNotions.G.GLWeightTheory
