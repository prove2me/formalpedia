-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.card_primes_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:51:58.784332+00:00
-- url     : https://prove2.me/submissions/91fcf725-9c22-4d55-a87d-6216a0f12ca1

import Mathlib
import Definitions.hex_6c.hex_99.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigTot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzDig
open Finset
namespace DiscreteGroups.sglob.DzDig
theorem _root_.solution {s : Finset ℕ} {a : ℕ} (hs : ∀ q ∈ s, q.Prime) (ha : ∀ q ∈ s, q ≤ a)
    (h2 : 2 ≤ a) : 2 * #s ≤ a + 1 := by
  have h : #s ≤ #(range ((a - 1) / 2 + 1)) := by
    apply card_le_card_of_injOn (fun x => (x - 1) / 2)
    · intro x hx
      have := ha x (mem_coe.mp hx)
      simp only [mem_coe, mem_range]
      omega
    · intro x hx y hy hxy
      have hx2 := (hs x (mem_coe.mp hx)).two_le
      have hy2 := (hs y (mem_coe.mp hy)).two_le
      have ox := (hs x (mem_coe.mp hx)).eq_two_or_odd
      have oy := (hs y (mem_coe.mp hy)).eq_two_or_odd
      simp only at hxy
      omega
  rw [card_range] at h
  omega
end DiscreteGroups.sglob.DzDig
