-- Prove2me | solution 1 for Formalism.L2.G.Pend.root_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:27:29.935808+00:00
-- url     : https://prove2.me/submissions/fb5997fc-b973-4903-85bd-7bacf7dabdee

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_35.hex_b7.Thm_Formalism_L2_G_Pend_teich_injective
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.L2.G.Pend
theorem _root_.solution {ζ : ℂ_[p]} {n : ℕ} (hn : 0 < n) (hc : Nat.Coprime n p) (hζ : ζ ^ n = 1) :
    ζ ∈ Set.range (wToC p) := by
  have : NeZero ((n : ℕ) : kb p) := ⟨by
    intro h0
    rw [CharP.cast_eq_zero_iff (kb p) p] at h0
    exact hp.out.ne_one (hc.symm.eq_one_of_dvd h0)⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (kb p) n
  have h1 : IsPrimitiveRoot (WittVector.teichmuller p η) n := hη.map_of_injective (teich_injective p)
  have h2 : IsPrimitiveRoot (wToC p (WittVector.teichmuller p η)) n := h1.map_of_injective (wToC_injective p)
  obtain ⟨i, _, hi⟩ := h2.eq_pow_of_pow_eq_one hζ
  exact ⟨WittVector.teichmuller p η ^ i, by rw [map_pow, hi]⟩
end Formalism.L2.G.Pend
