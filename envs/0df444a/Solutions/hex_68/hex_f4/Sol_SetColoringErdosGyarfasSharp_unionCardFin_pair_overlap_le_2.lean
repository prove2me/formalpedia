-- Prove2me | solution 2 for SetColoringErdosGyarfasSharp.unionCardFin_pair_overlap_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:39:54.710055+00:00
-- url     : https://prove2.me/submissions/2096b913-2737-411b-a593-4ae05d562785

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR
import Theorems.hex_18.hex_c0.Thm_SetColoringErdosGyarfasSharp_sumNat_le

open SetColoringErdosGyarfasSharp

theorem solution {n : Nat} (e1 e2 : Fin n → Bool) (v0 : Fin n)
    (he1 : countFin n e1 = 4) (he2 : countFin n e2 = 4)
    (hv1 : e1 v0 = true) (hv2 : e2 v0 = true) :
    unionCardFin [e1, e2] ≤ 7 := by
  have hsum : unionCardFin [e1, e2] + countFin n (fun v => e1 v && e2 v) = countFin n e1 + countFin n e2 := by
    unfold unionCardFin countFin unionMemFin sumFin
    rw [← sumNat_add, ← sumNat_add]
    apply sumNat_congr; intro i hi; simp only [dite_pos hi, List.any_cons, List.any_nil, Bool.or_false]
    rcases Bool.eq_false_or_eq_true (e1 ⟨i, hi⟩) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (e2 ⟨i, hi⟩) with h2 | h2 <;>
      simp [h1, h2]
  have hinter : 1 ≤ countFin n (fun v => e1 v && e2 v) := by
    unfold countFin sumFin
    have hle : sumNat n (fun i => if i = v0.val then 1 else 0) ≤
        sumNat n (fun i => if hi : i < n then if (e1 ⟨i, hi⟩ && e2 ⟨i, hi⟩) = true then 1 else 0 else 0) := by
      apply sumNat_le; intro i hi
      by_cases heq : i = v0.val
      · rw [ite_pos heq, dite_pos hi]
        have hfin : (⟨i, hi⟩ : Fin n) = v0 := Fin.ext heq
        rw [hfin, hv1, hv2]; decide
      · rw [ite_neg heq]; exact Nat.zero_le _
    rw [sumNat_indicator_eq n v0.val 1 v0.isLt] at hle
    exact hle
  omega
