-- Prove2me | solution 1 for ProperEqExtensive.Sec22.repeated_squaring
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:10:22.386697+00:00
-- url     : https://prove2.me/submissions/3bb1254d-035c-46b9-97e0-ddfcaa8a44c8

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.Sec22

open ProperEqExtensive

def sqG (i : ℕ) : Gate := if i = 0 then Gate.const 2 else Gate.mul (i - 1) (i - 1)

lemma getD_vals (n : ℕ) : ((List.range (n + 1)).map fun i => (2 : ℝ) ^ 2 ^ i).getD n 0 = 2 ^ 2 ^ n := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

lemma vals_eq (inp : ℕ → ℝ) (n : ℕ) :
    ((List.range (n + 1)).map sqG).foldl (fun vals g => vals ++ [g.eval inp vals]) [] =
      (List.range (n + 1)).map fun i => (2 : ℝ) ^ 2 ^ i := by
  induction n with
  | zero => simp [sqG, Gate.eval]
  | succ n ih =>
    rw [show n + 1 + 1 = (n + 1).succ from rfl, List.range_succ, List.map_append, List.foldl_append, ih, List.map_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    congr 1
    simp only [sqG, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, Gate.eval, getD_vals]
    rw [← pow_two, ← pow_mul, pow_succ]

theorem repeated_squaring' (n : ℕ) :
    (Circuit.mk 0 ((List.range (n + 1)).map fun i =>
        if i = 0 then Gate.const 2 else Gate.mul (i - 1) (i - 1)) [n]).HasShape 0 1 ∧
    (Circuit.mk 0 ((List.range (n + 1)).map fun i =>
        if i = 0 then Gate.const 2 else Gate.mul (i - 1) (i - 1)) [n]).gates.length = n + 1 ∧
    ∀ x : Fin 0 → ℝ, (Circuit.mk 0 ((List.range (n + 1)).map fun i =>
        if i = 0 then Gate.const 2 else Gate.mul (i - 1) (i - 1)) [n]).toFun 1 x 0 = 2 ^ 2 ^ n := by
  have hg : (List.range (n + 1)).map (fun i =>
      if i = 0 then Gate.const 2 else Gate.mul (i - 1) (i - 1)) = (List.range (n + 1)).map sqG := rfl
  rw [hg]
  refine ⟨⟨⟨fun i hi => ⟨fun k hk => ?_, fun a ha => ?_⟩, ?_⟩, rfl, rfl⟩, by simp, fun x => ?_⟩
  · simp only [List.getElem_map, List.getElem_range, sqG] at hk
    split_ifs at hk
  · simp only [List.getElem_map, List.getElem_range, sqG] at ha
    split_ifs at ha with h0
    · simp [Gate.args] at ha
    · simp only [Gate.args, List.mem_cons, List.not_mem_nil, or_false, or_self] at ha
      omega
  · simp
  · simp only [Circuit.toFun, Circuit.outVal, Circuit.values]
    rw [vals_eq]
    simpa using getD_vals n

end ProperEqExtensive.Sec22

open ProperEqExtensive in
theorem solution (n : ℕ) :
    (Circuit.mk 0 ((List.range (n + 1)).map fun i =>
        if i = 0 then Gate.const 2 else Gate.mul (i - 1) (i - 1)) [n]).HasShape 0 1 ∧
    (Circuit.mk 0 ((List.range (n + 1)).map fun i =>
        if i = 0 then Gate.const 2 else Gate.mul (i - 1) (i - 1)) [n]).gates.length = n + 1 ∧
    ∀ x : Fin 0 → ℝ, (Circuit.mk 0 ((List.range (n + 1)).map fun i =>
        if i = 0 then Gate.const 2 else Gate.mul (i - 1) (i - 1)) [n]).toFun 1 x 0 = 2 ^ 2 ^ n :=
  ProperEqExtensive.Sec22.repeated_squaring' n
