-- Prove2me | solution 2 for SetColoringErdosGyarfasSharp.disjoint_4sets_length_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:40:45.272779+00:00
-- url     : https://prove2.me/submissions/9ab498e8-d151-4fc2-a075-b98c52d286b0

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp

theorem solution {n : Nat} :
    ∀ (H : List (Fin n → Bool)),
    (∀ e, e ∈ H → countFin n e = 4) →
    (∀ i j (hi : i < H.length) (hj : j < H.length), i < j →
      ∀ v : Fin n, ¬ (H[i] v = true ∧ H[j] v = true)) →
    4 * H.length ≤ countFin n (unionMemFin H)
  | [], _, _ => by simp
  | e :: rest, h4, hdisj => by
    have hrest := solution rest
      (fun f hf => h4 f (List.Mem.tail e hf))
      (fun i j hi hj hij v => hdisj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij) v)
    have hdisj_e : ∀ v : Fin n, ¬ (e v = true ∧ unionMemFin rest v = true) := by
      intro v ⟨hev, hrv⟩
      unfold unionMemFin at hrv
      rw [List.any_eq_true] at hrv
      rcases hrv with ⟨f, hfm, hfv⟩
      rcases List.getElem_of_mem hfm with ⟨idx, hidx, rfl⟩
      exact hdisj 0 (idx + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hidx) (Nat.zero_lt_succ _) v ⟨hev, hfv⟩
    have hadd : countFin n (unionMemFin (e :: rest)) = countFin n e + countFin n (unionMemFin rest) := by
      unfold countFin unionMemFin sumFin
      rw [← sumNat_add]
      apply sumNat_congr; intro i hi; simp only [dite_pos hi, List.any_cons]
      have hd := hdisj_e ⟨i, hi⟩
      unfold unionMemFin at hd
      rcases Bool.eq_false_or_eq_true (e ⟨i, hi⟩) with hev | hev <;>
        rcases Bool.eq_false_or_eq_true (rest.any (fun f => f ⟨i, hi⟩)) with hrv | hrv
      · exact False.elim (hd ⟨hev, hrv⟩)
      · simp [hev, hrv]
      · simp [hev, hrv]
      · simp [hev, hrv]
    have he4 := h4 e (List.Mem.head rest)
    simp only [List.length_cons]
    omega
