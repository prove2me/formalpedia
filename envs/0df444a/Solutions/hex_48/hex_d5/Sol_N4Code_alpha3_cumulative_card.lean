-- Prove2me | solution 1 for N4Code.alpha3_cumulative_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:00:31.826037+00:00
-- url     : https://prove2.me/submissions/edb0766a-f2a0-43f2-a120-09d5a247dd74

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) :
    (∑ i ∈ Finset.Icc 1 d, alpha3 C t i) =
      (Finset.univ.filter fun y : Word n => Y3 C t y ∧ 1 ≤ dCode C y ∧ dCode C y ≤ d).card := by
  let V : ℕ → Finset (Word n) := fun i =>
    (Finset.univ : Finset (Word n)).filter fun y => Y3 C t y ∧ dCode C y = i
  have hU : (Finset.univ.filter fun y : Word n => Y3 C t y ∧ 1 ≤ dCode C y ∧ dCode C y ≤ d) =
      (Finset.Icc 1 d).biUnion V := by
    ext y
    constructor
    · intro hy
      have hc := (Finset.mem_filter.mp hy).2
      refine Finset.mem_biUnion.mpr ⟨dCode C y, ?_, ?_⟩
      · exact Finset.mem_Icc.mpr ⟨hc.2.1, hc.2.2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨hc.1, rfl⟩⟩
    · intro hy
      rcases Finset.mem_biUnion.mp hy with ⟨i, hi, hyv⟩
      have hc := (Finset.mem_filter.mp hyv).2
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hid : i ≤ d := (Finset.mem_Icc.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨hc.1, by
        rw [hc.2]
        exact ⟨hi1, hid⟩⟩⟩
  have hdisj : ((Finset.Icc 1 d : Set ℕ)).PairwiseDisjoint V := by
    intro a ha b hb hab
    change Disjoint (V a) (V b)
    rw [Finset.disjoint_left]
    intro y hya hyb
    have ha' := (Finset.mem_filter.mp hya).2
    have hb' := (Finset.mem_filter.mp hyb).2
    exact hab (ha'.2.symm.trans hb'.2)
  rw [hU, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro i hi
  rfl
end N4Code
