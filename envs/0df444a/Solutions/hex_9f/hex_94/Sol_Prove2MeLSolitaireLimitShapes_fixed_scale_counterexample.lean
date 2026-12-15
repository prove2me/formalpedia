-- Prove2me | solution 1 for Prove2MeLSolitaireLimitShapes.fixed_scale_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:35:06.062922+00:00
-- url     : https://prove2.me/submissions/c77af9e2-9e47-4330-a8b5-7c5b5cc8351c

import Mathlib
import Definitions.hex_72.hex_be.Def_Prove2MeLSolitaireLimitShapes

open Prove2MeLSolitaireLimitShapes

open scoped BigOperators

lemma removed_layers (n : ℕ) : removed (layers n) = fun j => min j (n/2+1) := by
  funext j
  unfold removed layers
  rw [Set.Icc_inter_Icc, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  simp
  omega

lemma move_layers (n : ℕ) (a : List ℕ) : move (layers n) a =
    (((a.map fun j => min j (n/2+1)).sum :: a.map (fun j => j - min j (n/2+1))).filter (0 < ·)).mergeSort (· ≥ ·) := by
  simp only [move, removed_layers]

lemma ms2 (p q : ℕ) (h : q ≤ p) : List.mergeSort [p,q] (fun a b => decide (a ≥ b)) = [p,q] := by
  apply List.mergeSort_eq_self
  simp [h]

lemma ref_fixed (n : ℕ) (hn : 3 ≤ n) : move (layers n) (reference n) = reference n := by
  unfold reference
  rw [move_layers]
  simp only
  generalize hB : n/2+1 = B
  generalize hh : (n+B)/2 = h
  have hhB : B ≤ h := by omega
  have h0 : 0 < h := by omega
  by_cases hp : 0 < h - B
  · have e : List.filter (fun x => decide (0 < x)) [h, h-B] = [h, h-B] := by
      simp [List.filter, hp, h0]
    rw [e]
    have h1 : min h B = B := by omega
    have h2 : min (h - B) B = h - B := by omega
    have h3 : B + (h - B) = h := by omega
    simp [h1, h2, h3, List.filter, hp, h0]
    exact ms2 _ _ (by omega)
  · have e : List.filter (fun x => decide (0 < x)) [h, h-B] = [h] := by
      simp [List.filter, hp, h0]
    rw [e]
    have h1 : min h B = h := by omega
    simp [h1, List.filter, h0]

lemma ref_sum (n : ℕ) (hn : 3 ≤ n) : (reference n).sum = 2 * ((n + (n/2+1))/2) - (n/2+1) := by
  unfold reference
  simp only
  have h0 : 0 < (n + (n/2+1))/2 := by omega
  by_cases hp : 0 < (n + (n/2+1))/2 - (n/2+1)
  · simp [List.filter, hp, h0]; omega
  · simp [List.filter, hp, h0]; omega

lemma filt_len (N a : ℕ) (L : List ℕ) :
    (List.filter (fun x => decide (0 < x)) (N :: a :: 0 :: 0 :: L)).length ≤ 2 + L.length := by
  have hl := List.length_filter_le (fun x => decide (0 < x)) L
  by_cases h1 : 0 < N <;> by_cases h2 : 0 < a <;> simp [h1, h2] <;> omega

lemma maximal (n : ℕ) (hn : 3 ≤ n) (b : List ℕ) (hb : Partition b) (hs : b.sum ≤ n)
    (hf : move (layers n) b = b) : b.sum ≤ 2 * ((n + (n/2+1))/2) - (n/2+1) := by
  rw [move_layers] at hf
  obtain ⟨hpw, hpos⟩ := hb
  match b, hpw, hpos, hs, hf with
  | [], _, _, _, _ => simp
  | [c], _, _, hs, hf =>
    simp at hs ⊢
    by_contra hc
    have h1 : min c (n/2+1) = n/2+1 := by omega
    have h2 : 0 < c - (n/2+1) := by omega
    have := congrArg List.length hf
    simp [h1, h2, List.filter] at this
  | [p, q], hpw, hpos, hs, hf =>
    simp at hs hpw hpos ⊢
    have hq : q ≤ n/2+1 := by omega
    have hq' : min q (n/2+1) = q := by omega
    by_cases hp : p ≤ n/2+1
    · have h1 : min p (n/2+1) = p := by omega
      have := congrArg List.length hf
      simp [h1, hq', List.filter, hpos.1] at this
    · have h1 : min p (n/2+1) = n/2+1 := by omega
      have hm : n/2+1+q ∈ [p, q] := by
        rw [← hf]
        simp [h1, hq']
      simp at hm
      omega
  | p :: q :: r :: rest, hpw, hpos, hs, hf =>
    exfalso
    simp at hs hpw hpos
    have hq : q ≤ n/2+1 := by omega
    have hr : r ≤ n/2+1 := by omega
    have hq0 : q - min q (n/2+1) = 0 := by omega
    have hr0 : r - min r (n/2+1) = 0 := by omega
    have := congrArg List.length hf
    simp only [List.length_mergeSort, List.map_cons, hq0, hr0] at this
    have h2 := filt_len (List.map (fun j => min j (n / 2 + 1)) (p :: q :: r :: rest)).sum (p - min p (n / 2 + 1)) (List.map (fun j => j - min j (n / 2 + 1)) rest)
    simp only [List.map_cons] at h2
    rw [this] at h2
    simp at h2
    omega

lemma move_n (n : ℕ) (hn : 3 ≤ n) : move (layers n) [n] = [n/2+1, n - (n/2+1)] := by
  rw [move_layers]
  have h1 : min n (n/2+1) = n/2+1 := by omega
  have h2 : 0 < n - (n/2+1) := by omega
  simp [h1, List.filter, h2]
  exact ms2 _ _ (by omega)

lemma move_n2 (n : ℕ) (hn : 3 ≤ n) : move (layers n) [n/2+1, n - (n/2+1)] = [n] := by
  rw [move_layers]
  have h1 : min (n - (n/2+1)) (n/2+1) = n - (n/2+1) := by omega
  have h3 : n / 2 + 1 + (n - (n / 2 + 1)) = n := by omega
  have h2 : 0 < n := by omega
  simp [h1, List.filter, h3, h2]

section Lim
open Filter

lemma ratio_lim (a : ℕ → ℕ) (c : ℝ) (h : ∀ᶠ n in atTop, |(a n : ℝ) - c * n| ≤ 8) :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (nhds c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat 8)
  filter_upwards [h, eventually_ge_atTop 1] with n hn h1
  have hn0 : (0:ℝ) < n := by exact_mod_cast h1
  rw [Real.norm_eq_abs, show (a n : ℝ) / n - c = ((a n : ℝ) - c * n) / n by field_simp,
    abs_div, abs_of_pos hn0]
  exact div_le_div_of_nonneg_right hn (le_of_lt hn0)

def hh (n : ℕ) : ℕ := (n + (n/2+1))/2
def uu (n : ℕ) : ℕ := hh n - (n/2+1)

lemma ref_eq (n : ℕ) (hn : 5 ≤ n) : reference n = [hh n, uu n] := by
  unfold reference uu hh
  have h0 : 0 < (n + (n/2+1))/2 := by omega
  have hp : 0 < (n + (n/2+1))/2 - (n/2+1) := by omega
  simp [List.filter, hp, h0]

lemma sum_lim : Tendsto (fun n : ℕ => ((hh n + uu n : ℕ) : ℝ) / n) atTop (nhds 1) := by
  apply ratio_lim
  filter_upwards [eventually_ge_atTop 5] with n hn
  have h1 : n ≤ hh n + uu n + 8 := by unfold uu hh; omega
  have h2 : hh n + uu n ≤ n + 8 := by unfold uu hh; omega
  have h1' : (n:ℝ) ≤ ((hh n + uu n : ℕ):ℝ) + 8 := by exact_mod_cast h1
  have h2' : ((hh n + uu n : ℕ):ℝ) ≤ n + 8 := by exact_mod_cast h2
  rw [abs_le]; constructor <;> linarith

lemma hh_lim : Tendsto (fun n : ℕ => ((hh n : ℕ) : ℝ) / n) atTop (nhds (3/4)) := by
  apply ratio_lim
  filter_upwards [eventually_ge_atTop 5] with n hn
  have h1 : 3 * n ≤ 4 * hh n + 8 := by unfold hh; omega
  have h2 : 4 * hh n ≤ 3 * n + 8 := by unfold hh; omega
  have h1' : 3 * (n:ℝ) ≤ 4 * (hh n:ℝ) + 8 := by exact_mod_cast h1
  have h2' : 4 * (hh n:ℝ) ≤ 3 * n + 8 := by exact_mod_cast h2
  rw [abs_le]; constructor <;> linarith

lemma uu_lim : Tendsto (fun n : ℕ => ((uu n : ℕ) : ℝ) / n) atTop (nhds (1/4)) := by
  apply ratio_lim
  filter_upwards [eventually_ge_atTop 5] with n hn
  have h1 : n ≤ 4 * uu n + 8 := by unfold uu hh; omega
  have h2 : 4 * uu n ≤ n + 8 := by unfold uu hh; omega
  have h1' : (n:ℝ) ≤ 4 * (uu n:ℝ) + 8 := by exact_mod_cast h1
  have h2' : 4 * (uu n:ℝ) ≤ n + 8 := by exact_mod_cast h2
  rw [abs_le]; constructor <;> linarith

lemma prof_eq (n : ℕ) (hn : 5 ≤ n) (k : ℕ) :
    ((((reference n).sum : ℕ) : ℝ))⁻¹ * (((reference n)[k]?.getD 0 : ℕ) : ℝ) =
      (((([hh n, uu n])[k]?.getD 0 : ℕ) : ℝ) / n) / (((hh n + uu n : ℕ) : ℝ) / n) := by
  rw [ref_eq n hn]
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  simp only [List.sum_cons, List.sum_nil, add_zero]
  field_simp

lemma part2 (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n : ℕ => profile 1 (reference n) x) atTop
        (nhds (if x < 1 then 3/4 else if x < 2 then 1/4 else 0)) ∧
      Tendsto (fun n : ℕ => profile 1 [n] x) atTop
        (nhds (if x < 1 then 1 else 0)) := by
  have hlim : ∀ (c : ℝ), Tendsto (fun n : ℕ => ((([hh n, uu n])[⌊(1:ℝ) * x⌋₊]?.getD 0 : ℕ) : ℝ) / n) atTop (nhds c) →
      Tendsto (fun n : ℕ => profile 1 (reference n) x) atTop (nhds c) := by
    intro c hk
    have := hk.div sum_lim one_ne_zero
    rw [div_one] at this
    apply this.congr'
    filter_upwards [eventually_ge_atTop 5] with n hn
    unfold profile
    rw [one_div, prof_eq n hn]
    rfl
  constructor
  · apply hlim
    rw [one_mul]
    split_ifs with h1 h2
    · have : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr h1
      simpa [this] using hh_lim
    · have : ⌊x⌋₊ = 1 := by
        rw [Nat.floor_eq_iff hx.le]; push_cast; constructor <;> linarith
      simpa [this] using uu_lim
    · have : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
      have e : ∀ n : ℕ, (([hh n, uu n])[⌊x⌋₊]?.getD 0 : ℕ) = 0 := by
        intro n
        rw [List.getElem?_eq_none (by simp; omega)]
        rfl
      simp only [e, Nat.cast_zero, zero_div]
      exact tendsto_const_nhds
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    unfold profile
    rw [one_mul]
    split_ifs with h1
    · have : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr h1
      simp [this, hn0]
    · have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
      rw [List.getElem?_eq_none (by simpa using this)]
      simp

end Lim

theorem solution :
    (∀ n : ℕ, 3 ≤ n → Recurrent (layers n) n [n] ∧ StableReference (layers n) n (reference n)) ∧
    ∀ x : ℝ, 0 < x →
      Filter.Tendsto (fun n : ℕ => profile 1 (reference n) x) Filter.atTop
        (nhds (if x < 1 then 3/4 else if x < 2 then 1/4 else 0)) ∧
      Filter.Tendsto (fun n : ℕ => profile 1 [n] x) Filter.atTop
        (nhds (if x < 1 then 1 else 0)) := by
  refine ⟨fun n hn => ⟨⟨⟨by simp, by simp; omega⟩, by simp, 2, by norm_num, ?_⟩,
    ⟨?_, ?_, ref_fixed n hn, ?_⟩⟩, part2⟩
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [move_n n hn, move_n2 n hn]
  · unfold reference
    exact ⟨List.Pairwise.filter _ (by simp), fun j hj => by simp at hj; exact hj.2⟩
  · rw [ref_sum n hn]; omega
  · intro b hb hs hf
    rw [ref_sum n hn]
    exact maximal n hn b hb hs hf
