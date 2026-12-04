-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.J.exists_norm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:36:12.269964+00:00
-- url     : https://prove2.me/submissions/36c90f81-9ac0-4b9b-9366-db99b92d39ef

import Definitions.hex_96.hex_16.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_PullIopOf
import Definitions.hex_ef.hex_a9.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_NormOne
import Theorems.hex_09.hex_22.Thm_Formalism_L2_PairingIndexBounds_Eq_J_cay_norm
import Theorems.hex_aa.hex_9e.Thm_Formalism_L2_PairingIndexBounds_Eq_J_cay_inj
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Polynomial
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
variable {E : Type} [Field E] [CharZero E] [StarRing E]
namespace Formalism.L2.PairingIndexBounds.Eq.J
theorem _root_.solution (s : E) (hs : star s = -s) (hs0 : s ≠ 0) (p : E[X]) (hp : p ≠ 0) :
    ∃ z : E, star z * z = 1 ∧ z ≠ 1 ∧ p.eval z ≠ 0 := by
  have hinf := Set.infinite_range_of_injective (cay_inj s hs hs0)
  obtain ⟨z, ⟨t, rfl⟩, hz⟩ := hinf.exists_notMem_finset (p.roots.toFinset ∪ {1})
  rw [Finset.mem_union, not_or, Multiset.mem_toFinset, Finset.mem_singleton, mem_roots hp] at hz
  exact ⟨_, cay_norm s hs t, hz.2, hz.1⟩
end Formalism.L2.PairingIndexBounds.Eq.J
