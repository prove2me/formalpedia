-- Prove2me | solution 1 for N4Code.w3_flip35
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:17:46.405806+00:00
-- url     : https://prove2.me/submissions/9180d580-ebac-4ee3-a064-482b47e07c82

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_a1.hex_2e.Thm_N4Code_linear_fiber_3
import Theorems.hex_43.hex_c4.Thm_N4Code_linear_count_3
import Theorems.hex_d3.hex_44.Thm_N4Code_fiber_card_eq_count
import Theorems.hex_7f.hex_1b.Thm_N4Code_w_i_eq_card_onesOn


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    w_i (linearCode n3 n5 n6) 3 (flip35 y) = n3 - w_i (linearCode n3 n5 n6) 3 y := by
  let C := linearCode n3 n5 n6
  have hfib : fiber C 3 = (Finset.univ : Finset (Fin (n3 + n5 + n6))).filter (fun t => t.val < n3) := by
    simpa [C] using linear_fiber_3 (n3 := n3) (n5 := n5) (n6 := n6)
  have hsubset : (Finset.univ.filter fun t : Fin (n3 + n5 + n6) => t.val < n3) ⊆
      Finset.univ.filter fun t : Fin (n3 + n5 + n6) => t.val < n3 + n5 := by
    intro t ht
    simp at ht ⊢
    omega
  have hones : onesOn (fiber C 3) (flip35 y) = (fiber C 3) \ onesOn (fiber C 3) y := by
    ext t
    rw [Finset.mem_sdiff]
    constructor
    · intro ht
      have htC : t ∈ fiber C 3 := (Finset.mem_filter.mp ht).1
      have hflip : flip35 y t = true := (Finset.mem_filter.mp ht).2
      have ht3 : t.val < n3 := by
        have hmem : t ∈ (Finset.univ.filter fun t : Fin (n3 + n5 + n6) => t.val < n3) := by
          simpa [hfib] using htC
        exact (Finset.mem_filter.mp hmem).2
      have htflip : t.val < n3 + n5 := by omega
      constructor
      · exact htC
      · intro hty
        have hy : y t = true := (Finset.mem_filter.mp hty).2
        have : flip35 y t = !(y t) := by simp [flip35, htflip]
        simp [this, hy] at hflip
    · intro ht
      have htC : t ∈ fiber C 3 := ht.1
      have htny : t ∉ onesOn (fiber C 3) y := ht.2
      have ht3 : t.val < n3 := by
        have hmem : t ∈ (Finset.univ.filter fun t : Fin (n3 + n5 + n6) => t.val < n3) := by
          simpa [hfib] using htC
        exact (Finset.mem_filter.mp hmem).2
      have htflip : t.val < n3 + n5 := by omega
      have hy : y t = false := by
        by_contra h
        have hyt : y t = true := by
          cases hb : y t
          · exfalso; exact h hb
          · rfl
        exact htny (Finset.mem_filter.mpr ⟨htC, hyt⟩)
      exact Finset.mem_filter.mpr ⟨htC, by simp [flip35, htflip, hy]⟩
  have hcard := congrArg Finset.card hones
  rw [← w_i_eq_card_onesOn] at hcard
  -- hcard : |onesOn C3 (flip35 y)| = |C3 \ onesOn C3 y|
  have hcard' : ((fiber C 3) \ onesOn (fiber C 3) y).card =
      (fiber C 3).card - (onesOn (fiber C 3) y).card := by
    rw [Finset.card_sdiff]
    have hsub2 : onesOn (fiber C 3) y ⊆ fiber C 3 := by
      intro t ht
      exact (Finset.mem_filter.mp ht).1
    have heq : onesOn (fiber C 3) y ∩ fiber C 3 = onesOn (fiber C 3) y :=
      Finset.inter_eq_left.mpr hsub2
    rw [heq]
  rw [hcard'] at hcard
  have hcount : (fiber C 3).card = n3 := by
    simpa [C] using (fiber_card_eq_count (linearCode n3 n5 n6) 3).trans
      (linear_count_3 (n3 := n3) (n5 := n5) (n6 := n6))
  rw [w_i_eq_card_onesOn, hcount] at hcard
  exact hcard
end N4Code
