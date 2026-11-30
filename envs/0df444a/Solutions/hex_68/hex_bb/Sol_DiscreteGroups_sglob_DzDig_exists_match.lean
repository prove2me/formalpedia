-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.exists_match
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:50:55.179457+00:00
-- url     : https://prove2.me/submissions/5c75797f-a00d-4401-9e73-c7a6ee5c7733

import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_ae.hex_a8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigShift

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
theorem _root_.solution {p n x x' : ℕ} (hx' : x' < p ^ n - 1)
    (h0 : cnt p n x (x' / ee p n) = cnt p n x' (x' / ee p n))
    (h1 : cnt p n x (x' / ee p n + 1) = cnt p n x' (x' / ee p n + 1)) (hn : 1 ≤ n) :
    ∃ j < n, p ^ j * x % (p ^ n - 1) / ee p n = x' / ee p n := by
  by_contra hne
  push_neg at hne
  have hA : (range n).filter (fun i => x' / ee p n ≤ p ^ i * x % (p ^ n - 1) / ee p n)
      = (range n).filter (fun i => x' / ee p n + 1 ≤ p ^ i * x % (p ^ n - 1) / ee p n) := by
    apply filter_congr
    intro i hi
    have := hne i (mem_range.mp hi)
    omega
  have hz : p ^ 0 * x' % (p ^ n - 1) = x' := by
    rw [pow_zero, one_mul, Nat.mod_eq_of_lt hx']
  have hB : (range n).filter (fun i => x' / ee p n + 1 ≤ p ^ i * x' % (p ^ n - 1) / ee p n)
      ⊆ ((range n).filter (fun i => x' / ee p n ≤ p ^ i * x' % (p ^ n - 1) / ee p n)).erase 0 := by
    intro i hi
    rw [mem_filter, mem_range] at hi
    rw [mem_erase, mem_filter, mem_range]
    refine ⟨?_, hi.1, by omega⟩
    rintro rfl
    have h2 := hi.2
    rw [hz] at h2
    omega
  have h0mem : 0 ∈ (range n).filter (fun i => x' / ee p n ≤ p ^ i * x' % (p ^ n - 1) / ee p n) := by
    rw [mem_filter, mem_range, hz]
    exact ⟨by omega, le_refl _⟩
  have hle := card_le_card hB
  rw [card_erase_of_mem h0mem] at hle
  have hpos := card_pos.mpr ⟨0, h0mem⟩
  unfold cnt at h0 h1
  rw [hA] at h0
  omega
end DiscreteGroups.sglob.DzDig
