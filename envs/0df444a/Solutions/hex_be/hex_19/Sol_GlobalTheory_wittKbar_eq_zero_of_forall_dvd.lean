-- Prove2me | solution 1 for GlobalTheory.wittKbar_eq_zero_of_forall_dvd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:41:35.707931+00:00
-- url     : https://prove2.me/submissions/acbc9389-25ef-4211-9ef9-87cc8a9b91c6

import Mathlib
import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_35.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingHomWittAlgClosureEqOfCongrModPrime
import Theorems.hex_7c.hex_59.Thm_Formalism_L2_G_Pend_norm_wToC_pow_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Polynomial IsLocalRing Filter Topology
noncomputable section
namespace Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
attribute [local instance] algZW algQK
attribute [local instance] _root_.Formalism.L2.G.Pend.towerZQK
end Formalism.L2.G.Pend
end
end
section
open Polynomial IsLocalRing Filter Topology
noncomputable section
namespace Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
attribute [local instance] algZW algQK
attribute [local instance] _root_.Formalism.L2.G.Pend.towerZQK
end Formalism.L2.G.Pend
end
end
section
open Polynomial IsLocalRing Filter Topology
noncomputable section
namespace Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
attribute [local instance] algZW algQK
attribute [local instance] _root_.Formalism.L2.G.Pend.towerZQK
end Formalism.L2.G.Pend
end
end
section
open Polynomial IsLocalRing Filter Topology
noncomputable section
namespace Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
attribute [local instance] algZW algQK
attribute [local instance] _root_.Formalism.L2.G.Pend.towerZQK
end Formalism.L2.G.Pend
end
end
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
theorem solution (p : ℕ) [Fact p.Prime] (z : WW p)
    (h : ∀ N : ℕ, (p : WW p) ^ N ∣ z) : z = 0 := by
  have hc : wToC p z = wToC p 0 := by
    rw [map_zero]
    apply eq_of_close
    intro N
    obtain ⟨b, hb⟩ := h N
    rw [sub_zero, hb]
    exact norm_wToC_pow_mul p N b
  exact wToC_injective p hc
