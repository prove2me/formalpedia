-- Prove2me | solution 1 for ProperEqExtensive.L56.doubly_exp_needed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:47:23.774651+00:00
-- url     : https://prove2.me/submissions/15e68d40-fcd8-44c4-a363-58952b4c50e9

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit
namespace ProperEqExtensive.DXN
open ProperEqExtensive
def stepF (inp : ℕ → ℝ) : List ℝ → Gate → List ℝ := fun vals g => vals ++ [g.eval inp vals]
def sqGates (m : ℕ) : List Gate := (List.range m).map (fun k => Gate.mul (k + 1) (k + 1))
def F (m : ℕ) : Circuit :=
  ⟨2, [Gate.input 0, Gate.const 2] ++ sqGates m ++ [Gate.mul 0 (m + 1), Gate.const 1, Gate.min (m + 2) (m + 3)],
    [m + 4]⟩
def gf (m i : ℕ) : Option Gate :=
  if i = 0 then some (Gate.input 0) else if i = 1 then some (Gate.const 2)
  else if i < m + 2 then some (Gate.mul (i - 1) (i - 1)) else if i = m + 2 then some (Gate.mul 0 (m + 1))
  else if i = m + 3 then some (Gate.const 1) else if i = m + 4 then some (Gate.min (m + 2) (m + 3)) else none
lemma gget (m i : ℕ) : (F m).gates[i]? = gf m i := by
  simp only [F, gf, sqGates]
  rw [List.getElem?_append, List.getElem?_append]
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
  by_cases h0 : i = 0
  · subst h0; simp
  by_cases h1 : i = 1
  · subst h1; simp; omega
  by_cases h2 : i < m + 2
  · rw [if_pos (by omega), if_neg (by omega), if_neg h0, if_neg h1, if_pos h2]
    rw [List.getElem?_map, List.getElem?_range (by omega)]
    simp; omega
  · rw [if_neg (by omega), if_neg h0, if_neg h1, if_neg h2]
    have : i - (2 + m) = 0 ∨ i - (2 + m) = 1 ∨ i - (2 + m) = 2 ∨ 3 ≤ i - (2 + m) := by omega
    rcases this with h | h | h | h
    · rw [h, if_pos (by omega)]; simp
    · rw [h, if_neg (by omega), if_pos (by omega)]; simp
    · rw [h, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [List.getElem?_eq_none (by simp; omega)]
lemma W_spec (inp : ℕ → ℝ) : ∀ m : ℕ, ((sqGates m).foldl (stepF inp) [inp 0, 2]).length = m + 2 ∧
    ((sqGates m).foldl (stepF inp) [inp 0, 2]).getD 0 0 = inp 0 ∧
    ∀ j, j ≤ m → ((sqGates m).foldl (stepF inp) [inp 0, 2]).getD (j + 1) 0 = 2 ^ (2 ^ j) := by
  intro m
  induction m with
  | zero =>
    refine ⟨rfl, rfl, fun j hj => ?_⟩
    have : j = 0 := by omega
    subst this; norm_num [sqGates]
  | succ m ih =>
    obtain ⟨hl, h0, hj⟩ := ih
    have hfold : (sqGates (m + 1)).foldl (stepF inp) [inp 0, 2] =
        (sqGates m).foldl (stepF inp) [inp 0, 2] ++
          [Gate.eval inp ((sqGates m).foldl (stepF inp) [inp 0, 2]) (Gate.mul (m + 1) (m + 1))] := by
      simp only [sqGates, List.range_succ, List.map_append, List.foldl_append, List.map_cons,
        List.map_nil, List.foldl_cons, List.foldl_nil]
      rfl
    set W := (sqGates m).foldl (stepF inp) [inp 0, 2] with hW
    rw [hfold]
    refine ⟨by simp [hl], ?_, fun j hj' => ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, h0]
    · rcases Nat.lt_or_ge j (m + 1) with h | h
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD,
          hj j (by omega)]
      · have hjm : j = m + 1 := by omega
        subst hjm
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        simp only [hl, show m + 1 + 1 - (m + 2) = 0 by omega, List.getElem?_cons_zero, Option.getD_some,
          Gate.eval]
        rw [hj m le_rfl, ← pow_two, ← pow_mul, pow_succ]

lemma out_val (m : ℕ) (inp : ℕ → ℝ) : (F m).outVal inp 0 = min (inp 0 * 2 ^ (2 ^ m)) 1 := by
  obtain ⟨hl, h0, hj⟩ := W_spec inp m
  have hv : (F m).values inp = (sqGates m).foldl (stepF inp) [inp 0, 2] ++
      [inp 0 * 2 ^ (2 ^ m), 1, min (inp 0 * 2 ^ (2 ^ m)) 1] := by
    show ([Gate.input 0, Gate.const 2] ++ sqGates m ++ [Gate.mul 0 (m + 1), Gate.const 1,
      Gate.min (m + 2) (m + 3)]).foldl (stepF inp) [] = _
    rw [List.foldl_append, List.foldl_append]
    set W := (sqGates m).foldl (stepF inp) [inp 0, 2] with hW
    have hpre : List.foldl (stepF inp) [] [Gate.input 0, Gate.const 2] = [inp 0, 2] := by
      simp [stepF, Gate.eval]
    rw [hpre, ← hW]
    have g0 : W.getD 0 0 = inp 0 := h0
    have gm : W.getD (m + 1) 0 = 2 ^ (2 ^ m) := hj m le_rfl
    simp only [List.foldl_cons, List.foldl_nil, stepF, Gate.eval]
    have a1 : ((W ++ [W.getD 0 0 * W.getD (m + 1) 0] : List ℝ)).getD (m + 2) 0 = W.getD 0 0 * W.getD (m + 1) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp [hl]
    have a2 : ((W ++ [W.getD 0 0 * W.getD (m + 1) 0] ++ [((1 : ℚ) : ℝ)] : List ℝ)).getD (m + 3) 0 = 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hl])]; simp [hl]
    have a3 : ((W ++ [W.getD 0 0 * W.getD (m + 1) 0] ++ [((1 : ℚ) : ℝ)] : List ℝ)).getD (m + 2) 0 =
        W.getD 0 0 * W.getD (m + 1) 0 := by
      rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp [hl]
    rw [a2, a3, g0, gm]; simp
  unfold Circuit.outVal
  rw [hv]
  have ho : (F m).outs.getD 0 0 = m + 4 := rfl
  rw [ho, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [hl]

lemma gate_eq (m i : ℕ) (h : i < (F m).gates.length) : some ((F m).gates[i]) = gf m i := by
  rw [← gget, List.getElem?_eq_getElem h]

lemma F_shape (m : ℕ) : (F m).HasShape 2 1 := by
  refine ⟨⟨fun i hi => ?_, fun o ho => ?_⟩, rfl, rfl⟩
  · have hs := gate_eq m i hi
    generalize (F m).gates[i] = g at hs ⊢
    unfold gf at hs
    split_ifs at hs <;> simp only [Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;>
      refine ⟨by simp [F], ?_⟩ <;> simp [Gate.args] <;> omega
  · simp [F] at ho; subst ho; simp [F, sqGates]

theorem main (m : ℕ) : ∃ F : Circuit, F.HasShape 2 1 ∧ F.gates.length = m + 5 ∧
      (∀ i (h : i < F.gates.length) (q : ℚ), F.gates[i] = Gate.const q → q = 1 ∨ q = 2) ∧
      ∃ v : ℕ → ℝ, v 1 = 1 ∧ F.outVal (Function.update v 0 ((1 / 2 : ℝ) ^ (2 ^ m))) 0 = v 1 ∧
        ∀ w : ℝ, (∀ η : ℝ, 0 < η → ∃ ε' : ℝ, 0 < ε' ∧ ε' < η ∧ ∃ v' : ℕ → ℝ,
            v' 1 ∈ Set.Icc (0 : ℝ) 1 ∧ F.outVal (Function.update v' 0 ε') 0 = v' 1 ∧
            |w - v' 1| < η) → w = 0 := by
  refine ⟨F m, F_shape m, by simp [F, sqGates], ?_, ?_⟩
  · intro i h q hq
    have hs := gate_eq m i h
    rw [hq] at hs
    unfold gf at hs
    split_ifs at hs <;> simp at hs
    all_goals first | (right; exact hs) | (left; exact hs) | skip
  · refine ⟨fun _ => 1, rfl, ?_, ?_⟩
    · rw [out_val]
      simp only [Function.update_self]
      rw [← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, min_self]
    · intro w hw
      by_contra hne
      have hpos : 0 < |w| := abs_pos.2 hne
      set K : ℝ := 2 ^ (2 ^ m) with hK
      have hK1 : 1 ≤ K := one_le_pow₀ (by norm_num)
      obtain ⟨e, he, hlt, v', hv'I, hfp, hwv⟩ := hw (|w| / (2 * K)) (by positivity)
      rw [out_val] at hfp
      simp only [Function.update_self] at hfp
      have hle : v' 1 ≤ e * K := by rw [← hfp]; exact min_le_left _ _
      have h1 : e * K < |w| / 2 := by
        calc e * K < |w| / (2 * K) * K := by gcongr
          _ = |w| / 2 := by field_simp
      have h0 := hv'I.1
      have := abs_sub_abs_le_abs_sub w (v' 1)
      rw [abs_of_nonneg h0] at this
      have : |w| / (2 * K) ≤ |w| / 2 := by
        apply div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
      linarith

end ProperEqExtensive.DXN

open ProperEqExtensive in
theorem solution (m : ℕ) : ∃ F : Circuit, F.HasShape 2 1 ∧ F.gates.length = m + 5 ∧
      (∀ i (h : i < F.gates.length) (q : ℚ), F.gates[i] = Gate.const q → q = 1 ∨ q = 2) ∧
      ∃ v : ℕ → ℝ, v 1 = 1 ∧ F.outVal (Function.update v 0 ((1 / 2 : ℝ) ^ (2 ^ m))) 0 = v 1 ∧
        ∀ w : ℝ, (∀ η : ℝ, 0 < η → ∃ ε' : ℝ, 0 < ε' ∧ ε' < η ∧ ∃ v' : ℕ → ℝ,
            v' 1 ∈ Set.Icc (0 : ℝ) 1 ∧ F.outVal (Function.update v' 0 ε') 0 = v' 1 ∧
            |w - v' 1| < η) → w = 0 :=
  ProperEqExtensive.DXN.main m
