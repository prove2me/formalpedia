-- Prove2me | solution 1 for MultiSecretary.BR.br_selection_probability
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:25.683213+00:00
-- url     : https://prove2.me/submissions/e4581370-e974-4fe8-a9bf-13625b26bbf3

import Mathlib
import Definitions.hex_48.hex_cc.Def_MultiSecretary_BR_Model
import Definitions.hex_85.hex_7a.Def_MultiSecretary_BR_Policy

open MultiSecretary.BR Finset

theorem solution {m : ℕ} (I : Instance m) (n k : ℕ) (x : Fin n → Fin m)
    (t : Fin n) :
    ∑ v : Fin m, I.f v * (if I.brPolicy n k (Function.update x t v) t = true then 1 else 0) =
      if 0 < I.budget n k x t.val then
        ∑ i ∈ univ.filter (fun i => i ≤ I.brIndex (I.ratio n k x t.val)), I.f i
      else 0 := by
  have unchanged (v : Fin m) (s : ℕ) (hs : s ≤ t.val) :
      I.budget n k (Function.update x t v) s = I.budget n k x s := by
    induction s with
    | zero => rfl
    | succ s ih =>
      have hst : s < t.val := hs
      have hsn : s < n := hst.trans t.isLt
      have hne : (⟨s, hsn⟩ : Fin n) ≠ t := fun e => hst.ne (congrArg Fin.val e)
      simp only [Instance.budget, dif_pos hsn, Function.update_of_ne hne, ih hst.le]
  have ht (v : Fin m) := unchanged v t.val le_rfl
  by_cases hb : 0 < I.budget n k x t.val
  · rw [if_pos hb, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hr : I.ratio n k (Function.update x t v) t.val = I.ratio n k x t.val := by
      simp only [Instance.ratio, ht]
    by_cases hv : v ≤ I.brIndex (I.ratio n k x t.val) <;>
      simp [Instance.brPolicy, ht, hr, hb, hv]
  · simp [Instance.brPolicy, ht, hb]
