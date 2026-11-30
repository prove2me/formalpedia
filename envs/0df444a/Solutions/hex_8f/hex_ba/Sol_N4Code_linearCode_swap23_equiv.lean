-- Prove2me | solution 1 for N4Code.linearCode_swap23_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:43:17.126022+00:00
-- url     : https://prove2.me/submissions/eeed0647-3a40-45e3-a986-de9c04cc5528

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_4a.hex_9b.Thm_N4Code_cast_code_apply
import Theorems.hex_6e.hex_e7.Thm_N4Code_rowSwap23_col5
import Theorems.hex_a1.hex_5a.Thm_N4Code_rowSwap23_col6
import Theorems.hex_a4.hex_96.Thm_N4Code_rowSwap23_col3

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution (a b c : ℕ) :
    let n := a + b + c
    Equivalent (cast (congrArg Code (by omega : a + c + b = n)) (linearCode a c b))
      (cast (congrArg Code (by omega : a + b + c = n)) (linearCode a b c)) := by
  intro n
  let ρ : Equiv (Fin 4) (Fin 4) := Equiv.swap ⟨2, by decide⟩ ⟨3, by decide⟩
  let f := fun t : Fin n => if h1 : t.val < a then t
    else if h2 : t.val < a + b then ⟨t.val + c, by omega⟩
    else ⟨t.val - b, by omega⟩
  let g := fun t : Fin n => if h1 : t.val < a then t
    else if h2 : t.val < a + c then ⟨t.val + b, by omega⟩
    else ⟨t.val - c, by omega⟩
  let p : Equiv (Fin n) (Fin n) :=
    { toFun := g
      invFun := f
      left_inv := by
        intro t
        by_cases h1 : t.val < a
        · simp [f, g, h1]
        · have h1' : a ≤ t.val := by omega
          by_cases h2 : t.val < a + c
          · have hinv : g t = ⟨t.val + b, by omega⟩ := by
              simp [g, h1, h2]
            rw [hinv]
            have hn1 : ¬ t.val + b < a := by omega
            have hn2 : ¬ t.val + b < a + b := by omega
            have hto : f ⟨t.val + b, by omega⟩ = ⟨(t.val + b) - b, by omega⟩ := by
              simp [f, hn1, hn2]
            rw [hto]
            apply Fin.ext
            simp
          · have hinv : g t = ⟨t.val - c, by omega⟩ := by
              simp [g, h1, h2]
            rw [hinv]
            have hn1 : ¬ t.val - c < a := by omega
            have h2' : t.val - c < a + b := by omega
            have hto : f ⟨t.val - c, by omega⟩ = ⟨(t.val - c) + c, by omega⟩ := by
              simp [f, hn1, h2']
            rw [hto]
            apply Fin.ext
            change (t.val - c) + c = t.val
            have hge : c ≤ t.val := by omega
            rw [Nat.sub_add_cancel hge]
      right_inv := by
        intro t
        by_cases h1 : t.val < a
        · simp [f, g, h1]
        · have h1' : a ≤ t.val := by omega
          by_cases h2 : t.val < a + b
          · have hto : f t = ⟨t.val + c, by omega⟩ := by
              simp [f, h1, h2]
            rw [hto]
            have hn1 : ¬ t.val + c < a := by omega
            have hn2 : ¬ t.val + c < a + c := by omega
            have hinv : g ⟨t.val + c, by omega⟩ = ⟨(t.val + c) - c, by omega⟩ := by
              simp [g, hn1, hn2]
            rw [hinv]
            apply Fin.ext
            simp
          · have hto : f t = ⟨t.val - b, by omega⟩ := by
              simp [f, h1, h2]
            rw [hto]
            have hn1 : ¬ t.val - b < a := by omega
            have h2' : t.val - b < a + c := by omega
            have hinv : g ⟨t.val - b, by omega⟩ = ⟨(t.val - b) + b, by omega⟩ := by
              simp [g, hn1, h2']
            rw [hinv]
            apply Fin.ext
            change (t.val - b) + b = t.val
            have hge : b ≤ t.val := by omega
            rw [Nat.sub_add_cancel hge]
    }
  refine ⟨ρ, p, fun _ => false, ?_⟩
  intro t
  have hcast1 : (cast (congrArg Code (by omega : a + b + c = n)) (linearCode a b c)) (p t) =
      (linearCode a b c) (Fin.cast (by omega : a + b + c = n).symm (p t)) := by
    exact cast_code_apply (by omega : a + b + c = n) (linearCode a b c) (p t)
  have hcast2 : (cast (congrArg Code (by omega : a + c + b = n)) (linearCode a c b)) t =
      (linearCode a c b) (Fin.cast (by omega : a + c + b = n).symm t) := by
    exact cast_code_apply (by omega : a + c + b = n) (linearCode a c b) t
  rw [hcast1]
  rw [hcast2]
  by_cases ht1 : t.val < a
  · have hp : p t = t := by simp [p, g, ht1]
    rw [hp]
    have hval1 : (Fin.cast (by omega : a + b + c = n).symm t).val = t.val := rfl
    have hval2 : (Fin.cast (by omega : a + c + b = n).symm t).val = t.val := rfl
    have hL : (linearCode a b c) (Fin.cast (by omega : a + b + c = n).symm t) = col3 := by
      simp [linearCode, ht1]
    have hR : (linearCode a c b) (Fin.cast (by omega : a + c + b = n).symm t) = col3 := by
      simp [linearCode, ht1]
    rw [hL, hR]
    exact (rowSwap23_col3).symm
  · have ht1' : a ≤ t.val := by omega
    by_cases ht2 : t.val < a + c
    · have hp : p t = ⟨t.val + b, by omega⟩ := by
        apply Fin.ext
        simp [p, g, ht1, ht2]
      rw [hp]
      have hval1 : (Fin.cast (by omega : a + b + c = n).symm ⟨t.val + b, by omega⟩).val = t.val + b := rfl
      have hval2 : (Fin.cast (by omega : a + c + b = n).symm t).val = t.val := rfl
      have hL : (linearCode a b c) (Fin.cast (by omega : a + b + c = n).symm ⟨t.val + b, by omega⟩) = col6 := by
        have hn1 : ¬ t.val + b < a := by omega
        have hn2 : ¬ t.val + b < a + b := by omega
        simp [linearCode, hn1, hn2]
      have hR : (linearCode a c b) (Fin.cast (by omega : a + c + b = n).symm t) = col5 := by
        have hn1 : ¬ t.val < a := by omega
        simp [linearCode, ht2, hn1]
      rw [hL, hR]
      exact (rowSwap23_col5).symm
    · have ht2' : a + c ≤ t.val := by omega
      have hp : p t = ⟨t.val - c, by omega⟩ := by
        apply Fin.ext
        simp [p, g, ht1, ht2]
      rw [hp]
      have hval1 : (Fin.cast (by omega : a + b + c = n).symm ⟨t.val - c, by omega⟩).val = t.val - c := rfl
      have hval2 : (Fin.cast (by omega : a + c + b = n).symm t).val = t.val := rfl
      have hL : (linearCode a b c) (Fin.cast (by omega : a + b + c = n).symm ⟨t.val - c, by omega⟩) = col5 := by
        have hn1 : ¬ t.val - c < a := by omega
        have h2 : t.val - c < a + b := by omega
        simp [linearCode, hn1, h2]
      have hR : (linearCode a c b) (Fin.cast (by omega : a + c + b = n).symm t) = col6 := by
        have hn1 : ¬ t.val < a := by omega
        have hn2 : ¬ t.val < a + c := by omega
        simp [linearCode, hn1, hn2]
      rw [hL, hR]
      exact (rowSwap23_col6).symm
end N4Code
