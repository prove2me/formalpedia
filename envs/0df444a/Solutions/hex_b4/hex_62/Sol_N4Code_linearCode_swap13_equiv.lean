-- Prove2me | solution 1 for N4Code.linearCode_swap13_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:43:27.039095+00:00
-- url     : https://prove2.me/submissions/982dba63-9118-4f20-9554-66e60c092db5

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_4a.hex_9b.Thm_N4Code_cast_code_apply
import Theorems.hex_55.hex_a1.Thm_N4Code_rowSwap13_col3
import Theorems.hex_f8.hex_f4.Thm_N4Code_rowSwap13_col6
import Theorems.hex_13.hex_03.Thm_N4Code_rowSwap13_col5

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution (a b c : ℕ) :
    let n := a + b + c
    Equivalent (cast (congrArg Code (by omega : c + b + a = n)) (linearCode c b a))
      (cast (congrArg Code (by omega : a + b + c = n)) (linearCode a b c)) := by
  intro n
  let ρ : Equiv (Fin 4) (Fin 4) := Equiv.swap ⟨1, by decide⟩ ⟨3, by decide⟩
  let f : Fin n → Fin n := fun t => if h1 : t.val < c then ⟨t.val + a + b, by omega⟩
    else if h2 : t.val < c + b then ⟨t.val - c + a, by omega⟩
    else ⟨t.val - c - b, by omega⟩
  let g : Fin n → Fin n := fun t => if h1 : t.val < a then ⟨t.val + b + c, by omega⟩
    else if h2 : t.val < a + b then ⟨t.val - a + c, by omega⟩
    else ⟨t.val - a - b, by omega⟩
  let p : Equiv (Fin n) (Fin n) :=
    { toFun := f
      invFun := g
      left_inv := by
        intro t
        by_cases h1 : t.val < c
        · apply Fin.ext
          have hto : f t = ⟨t.val + a + b, by omega⟩ := by
            simp [f, h1]
          rw [hto]
          have hn1 : ¬ t.val + a + b < a := by omega
          have hn2 : ¬ t.val + a + b < a + b := by omega
          have hinv : g ⟨t.val + a + b, by omega⟩ = ⟨(t.val + a + b) - a - b, by omega⟩ := by
            simp [g, hn1, hn2]
          rw [hinv]
          change (t.val + a + b) - a - b = t.val
          omega
        · have h1' : c ≤ t.val := by omega
          by_cases h2 : t.val < c + b
          · have hto : f t = ⟨t.val - c + a, by omega⟩ := by
              simp [f, h1, h2]
            rw [hto]
            have hn1 : ¬ t.val - c + a < a := by omega
            have hn2 : t.val - c + a < a + b := by omega
            have hinv : g ⟨t.val - c + a, by omega⟩ = ⟨(t.val - c + a) - a + c, by omega⟩ := by
              simp [g, hn1, hn2]
            rw [hinv]
            apply Fin.ext
            change (t.val - c + a) - a + c = t.val
            have hsub1 : (t.val - c + a) - a = t.val - c := by
              exact Nat.add_sub_cancel_right (t.val - c) a
            have hc : c ≤ t.val := by omega
            rw [hsub1, Nat.sub_add_cancel hc]
          · have hto : f t = ⟨t.val - c - b, by omega⟩ := by
              simp [f, h1, h2]
            rw [hto]
            have h1'' : t.val - c - b < a := by omega
            have hinv : g ⟨t.val - c - b, by omega⟩ = ⟨(t.val - c - b) + b + c, by omega⟩ := by
              simp [g, h1'']
            rw [hinv]
            apply Fin.ext
            change (t.val - c - b) + b + c = t.val
            have hcb : c + b ≤ t.val := by omega
            omega
      right_inv := by
        intro t
        by_cases h1 : t.val < a
        · apply Fin.ext
          have hinv : g t = ⟨t.val + b + c, by omega⟩ := by
            simp [g, h1]
          rw [hinv]
          have hn1 : ¬ t.val + b + c < c := by omega
          have hn2 : ¬ t.val + b + c < c + b := by omega
          have hto : f ⟨t.val + b + c, by omega⟩ = ⟨(t.val + b + c) - c - b, by omega⟩ := by
            simp [f, hn1, hn2]
          rw [hto]
          change (t.val + b + c) - c - b = t.val
          omega
        · have h1' : a ≤ t.val := by omega
          by_cases h2 : t.val < a + b
          · have hinv : g t = ⟨t.val - a + c, by omega⟩ := by
              simp [g, h1, h2]
            rw [hinv]
            have hn1 : ¬ t.val - a + c < c := by omega
            have hn2 : t.val - a + c < c + b := by omega
            have hto : f ⟨t.val - a + c, by omega⟩ = ⟨(t.val - a + c) - c + a, by omega⟩ := by
              simp [f, hn1, hn2]
            rw [hto]
            apply Fin.ext
            change (t.val - a + c) - c + a = t.val
            have hsub1 : (t.val - a + c) - c = t.val - a := by
              exact Nat.add_sub_cancel_right (t.val - a) c
            have ha : a ≤ t.val := by omega
            rw [hsub1, Nat.sub_add_cancel ha]
          · have hinv : g t = ⟨t.val - a - b, by omega⟩ := by
              simp [g, h1, h2]
            rw [hinv]
            have h1'' : t.val - a - b < c := by omega
            have hto : f ⟨t.val - a - b, by omega⟩ = ⟨(t.val - a - b) + a + b, by omega⟩ := by
              simp [f, h1'']
            rw [hto]
            apply Fin.ext
            change (t.val - a - b) + a + b = t.val
            have hab : a + b ≤ t.val := by omega
            omega
    }
  refine ⟨ρ, p, fun _ => false, ?_⟩
  intro t
  have hcast1 : (cast (congrArg Code (by omega : a + b + c = n)) (linearCode a b c)) (p t) =
      (linearCode a b c) (Fin.cast (by omega : a + b + c = n).symm (p t)) := by
    exact cast_code_apply (by omega : a + b + c = n) (linearCode a b c) (p t)
  have hcast2 : (cast (congrArg Code (by omega : c + b + a = n)) (linearCode c b a)) t =
      (linearCode c b a) (Fin.cast (by omega : c + b + a = n).symm t) := by
    exact cast_code_apply (by omega : c + b + a = n) (linearCode c b a) t
  rw [hcast1]
  rw [hcast2]
  by_cases ht1 : t.val < c
  · have hp : p t = ⟨t.val + a + b, by omega⟩ := by
      apply Fin.ext
      simp [p, f, ht1]
    rw [hp]
    have hval1 : (Fin.cast (by omega : a + b + c = n).symm ⟨t.val + a + b, by omega⟩).val = t.val + a + b := rfl
    have hval2 : (Fin.cast (by omega : c + b + a = n).symm t).val = t.val := rfl
    have hL : (linearCode a b c) (Fin.cast (by omega : a + b + c = n).symm ⟨t.val + a + b, by omega⟩) = col6 := by
      have hn1 : ¬ t.val + a + b < a := by omega
      have hn2 : ¬ t.val + a + b < a + b := by omega
      simp [linearCode, hn1, hn2]
    have hR : (linearCode c b a) (Fin.cast (by omega : c + b + a = n).symm t) = col3 := by
      simp [linearCode, ht1]
    rw [hL, hR]
    exact (rowSwap13_col3).symm
  · have ht1' : c ≤ t.val := by omega
    by_cases ht2 : t.val < c + b
    · have hp : p t = ⟨t.val - c + a, by omega⟩ := by
        apply Fin.ext
        simp [p, f, ht1, ht2]
      rw [hp]
      have hval1 : (Fin.cast (by omega : a + b + c = n).symm ⟨t.val - c + a, by omega⟩).val = t.val - c + a := rfl
      have hval2 : (Fin.cast (by omega : c + b + a = n).symm t).val = t.val := rfl
      have hL : (linearCode a b c) (Fin.cast (by omega : a + b + c = n).symm ⟨t.val - c + a, by omega⟩) = col5 := by
        have hn1 : ¬ t.val - c + a < a := by omega
        have h2 : t.val - c + a < a + b := by omega
        simp [linearCode, hn1, h2]
      have hR : (linearCode c b a) (Fin.cast (by omega : c + b + a = n).symm t) = col5 := by
        have hn1 : ¬ t.val < c := by omega
        simp [linearCode, ht2, hn1]
      rw [hL, hR]
      exact (rowSwap13_col5).symm
    · have ht2' : c + b ≤ t.val := by omega
      have hp : p t = ⟨t.val - c - b, by omega⟩ := by
        apply Fin.ext
        simp [p, f, ht1, ht2]
      rw [hp]
      have hval1 : (Fin.cast (by omega : a + b + c = n).symm ⟨t.val - c - b, by omega⟩).val = t.val - c - b := rfl
      have hval2 : (Fin.cast (by omega : c + b + a = n).symm t).val = t.val := rfl
      have hL : (linearCode a b c) (Fin.cast (by omega : a + b + c = n).symm ⟨t.val - c - b, by omega⟩) = col3 := by
        have h1 : t.val - c - b < a := by omega
        simp [linearCode, h1]
      have hR : (linearCode c b a) (Fin.cast (by omega : c + b + a = n).symm t) = col6 := by
        have hn1 : ¬ t.val < c := by omega
        have hn2 : ¬ t.val < c + b := by omega
        simp [linearCode, hn1, hn2]
      rw [hL, hR]
      exact (rowSwap13_col6).symm
end N4Code
