-- Prove2me | solution 2 for GlobalTheory.wittKbar_eq_zero_of_forall_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:35:56.234353+00:00
-- url     : https://prove2.me/submissions/3be961bb-ce05-401e-9b54-b06932fe9fa7

import Mathlib
import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_35.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingHomWittAlgClosureEqOfCongrModPrime
import Theorems.hex_7c.hex_59.Thm_Formalism_L2_G_Pend_norm_wToC_pow_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Formalism.L2.G.Pend
namespace GlobalTheory
theorem _root_.solution (p : ℕ) [Fact p.Prime] (z : WW p)
    (h : ∀ N : ℕ, (p : WW p) ^ N ∣ z) : z = 0 := by
  have hc : wToC p z = wToC p 0 := by
    rw [map_zero]
    apply eq_of_close
    intro N
    obtain ⟨b, hb⟩ := h N
    rw [sub_zero, hb]
    exact norm_wToC_pow_mul p N b
  exact wToC_injective p hc
end GlobalTheory
