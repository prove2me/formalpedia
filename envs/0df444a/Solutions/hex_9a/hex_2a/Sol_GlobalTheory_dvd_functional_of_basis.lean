-- Prove2me | solution 1 for GlobalTheory.dvd_functional_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:41:48.707515+00:00
-- url     : https://prove2.me/submissions/699aa8dc-f147-4dd1-a19f-3e4617a3f997

import Mathlib
import Definitions.hex_bd.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepresentModRingOfIntegers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {M ι : Type*} [AddCommGroup M] (b : Module.Basis ι ℤ M)
    (N : ℕ) (g : M →+ ℤ) (h : ∀ k, (N : ℤ) ∣ g (b k)) (c : M) : (N : ℤ) ∣ g c := by
  have hc : c ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq]; trivial
  induction hc using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact h k
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact dvd_add hx hy
  | smul a x _ hx => rw [map_zsmul, smul_eq_mul]; exact Dvd.dvd.mul_left hx a
end GlobalTheory
