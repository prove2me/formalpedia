-- Prove2me | solution 1 for PolynomialSampling137.OneThird.Supplement.lemma_29
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T06:33:46.583839+00:00
-- url     : https://prove2.me/submissions/c9ecc327-4fa3-4014-a6e1-9883510f2462

import Definitions.hex_be.hex_29.Def_PolynomialSampling137_OneThird_Supplement_Circuits

noncomputable section
open Finset PolynomialSampling137.OneThird.Supplement
namespace Gap86

def Grid (u z : ℝ) : Prop := ∃ k : ℤ, z = k * u

lemma gridPower {i j : ℤ} (h : i ≤ j) : Grid (2 ^ i) (2 ^ j) := by
  refine ⟨(2 : ℤ) ^ (j-i).toNat, ?_⟩
  push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
    sub_add_cancel]

lemma Grid.pos {u z : ℝ} (h : Grid u z) (hu : 0 < u) (hz : 0 < z) : u ≤ z := by
  obtain ⟨k, rfl⟩ := h
  have hk : (0:ℝ) < k := pos_of_mul_pos_left hz hu.le
  have hk' : (0:ℤ) < k := by exact_mod_cast hk
  have h1 : (1:ℤ) ≤ k := by omega
  exact le_mul_of_one_le_left hu.le (by exact_mod_cast h1)

lemma gridGap (m : ℕ) {z : ℝ} (hz : Grid (1 / (4:ℝ)^m) z) :
    1 / (3 * (4:ℝ)^m) ≤ |z - 1/3| := by
  obtain ⟨k, rfl⟩ := hz
  have h4 : (4 : ℤ)^m % 3 = 1 := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ, Int.mul_emod, ih]; decide
  have hk : 1 ≤ |3*k - (4:ℤ)^m| := Int.one_le_abs (by omega)
  have hr : (1:ℝ) ≤ |3 * (k:ℝ) - (4:ℝ)^m| := by exact_mod_cast hk
  apply (div_le_iff₀ (by positivity : 0 < 3*(4:ℝ)^m)).mpr
  rw [← abs_of_pos (by positivity : 0 < 3*(4:ℝ)^m), ← abs_mul]
  rw [show (k * (1 / (4:ℝ)^m) - 1 / 3) * (3 * (4:ℝ)^m) = 3 * k - (4:ℝ)^m by
    field_simp
    ]
  exact hr

lemma gridSum {l : ℕ} (σ j : Fin l → ℤ) {b : ℤ} (h : ∀ i, b ≤ j i) :
    Grid (2 ^ b) (∑ i, (σ i : ℝ) * 2 ^ j i) := by
  choose k hk using fun i => gridPower (h i)
  refine ⟨∑ i, σ i * k i, ?_⟩
  push_cast
  rw [sum_mul]
  simp_rw [hk, mul_assoc]

lemma empty {z : ℝ} (h : SignedDyadic 0 z) : z = 0 := by
  obtain ⟨l, σ, j, hl, _, rfl⟩ := h
  have : l = 0 := by omega
  subst l
  simp

lemma peel {m : ℕ} {z : ℝ} (h : SignedDyadic (m+1) z) (hz : z ≠ 0) :
    ∃ (b s : ℤ), (s = 1 ∨ s = -1) ∧ Grid (2^b) z ∧
      SignedDyadic m (z - (s:ℝ) * 2 ^ b) := by
  obtain ⟨l, σ, j, hl, hs, rfl⟩ := h
  cases l with
  | zero => simp at hz
  | succ l =>
    obtain ⟨i, _, hi⟩ := univ.exists_min_image j univ_nonempty
    refine ⟨j i, σ i, hs i, gridSum σ j (fun x => hi x (mem_univ x)),
      l, fun x => σ (i.succAbove x), fun x => j (i.succAbove x), by omega,
      fun x => hs _, ?_⟩
    rw [Fin.sum_univ_succAbove _ i, add_sub_cancel_left]

lemma pow4 (m : ℕ) : (2:ℝ) ^ (-(2 * (m:ℤ))) = 1 / (4:ℝ)^m := by
  rw [zpow_neg, one_div, show 2 * (m:ℤ) = ((2*m:ℕ):ℤ) by omega, zpow_natCast, pow_mul]
  norm_num

lemma gap (m : ℕ) (z : ℝ) (hz : SignedDyadic m z) :
    1 / (3 * (4:ℝ)^m) ≤ |z - 1/3| := by
  induction m generalizing z with
  | zero => rw [empty hz]; norm_num
  | succ m ih =>
    by_cases h0 : z = 0
    · exact gridGap _ ⟨0, by simp [h0]⟩
    obtain ⟨b,s,hs,⟨k,hk⟩,ht⟩ := peel hz h0
    rcases le_total (-(2 * ((m+1:ℕ):ℤ))) b with hb|hb
    · apply gridGap
      rw [← pow4]
      obtain ⟨r,hr⟩ := gridPower hb
      exact ⟨k*r, by rw [hk, hr, Int.cast_mul, mul_assoc]⟩
    have hu := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb
    rw [pow4] at hu
    have hA : |(s:ℝ) * 2 ^ b| ≤ 1 / (4:ℝ)^(m+1) := by
      rcases hs with rfl|rfl <;> simpa [abs_of_pos (by positivity : (0:ℝ) < 2 ^ b)] using hu
    have hB := ih _ ht
    rw [sub_right_comm] at hB
    have hC := hB.trans (abs_sub _ _)
    have hD : 1 / (3 * (4:ℝ)^m) =
        1 / (3 * (4:ℝ)^(m+1)) + 1 / (4:ℝ)^(m+1) := by
      rw [pow_succ]
      field_simp
      ring
    linarith

lemma prepend {m : ℕ} {z : ℝ} (h : NormalizedSignedDyadic m z)
    {s b : ℤ} (hs : s = 1 ∨ s = -1) (hb : b ≤ 0) :
    NormalizedSignedDyadic (m+1) ((s:ℝ) * 2 ^ b + z) := by
  obtain ⟨l,σ,a,hl,hσ,ha,rfl⟩ := h
  refine ⟨l+1, Fin.cons s σ, Fin.cons (2 ^ b) a, by omega, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hs
    | succ j => simpa using hσ j
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      exact Or.inr ⟨(-b).toNat, by rw [show -(((-b).toNat):ℤ) = b by omega]⟩
    | succ j => simpa using ha j
  · rw [Fin.sum_univ_succ]
    simp

lemma trivialZero (m : ℕ) : NormalizedSignedDyadic m 0 :=
  ⟨0, fun _ => 1, fun _ => 0, Nat.zero_le _, fun _ => Or.inl rfl, fun _ => Or.inl rfl, by simp⟩

lemma normalizeSum (m : ℕ) (z : ℝ) (hz : SignedDyadic m z) (hl : 0 ≤ z) (hu : z ≤ 1) :
    NormalizedSignedDyadic m z := by
  induction m generalizing z with
  | zero => rw [empty hz]; exact trivialZero _
  | succ m ih =>
    rcases hl.eq_or_lt with e|hp
    · rw [← e]; exact trivialZero _
    rcases hu.eq_or_lt with e|hlt
    · rw [e]
      simpa using prepend (trivialZero m) (s := 1) (b := 0) (Or.inl rfl) le_rfl
    obtain ⟨b,s,hs,hg,ht⟩ := peel hz hp.ne'
    have hd : (2:ℝ)^b ≤ z := hg.pos (by positivity) hp
    have hb : b ≤ 0 := by
      by_contra! hn
      have : (2:ℝ)^(1:ℤ) ≤ 2^b := zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at this
      linarith
    have hgz : Grid (2^b) (1-z) := by
      obtain ⟨k,hk⟩ := hg
      obtain ⟨r,hr⟩ := gridPower hb
      rw [zpow_zero] at hr
      exact ⟨r-k, by rw [Int.cast_sub, sub_mul, ← hr, ← hk]⟩
    have hd' : (2:ℝ)^b ≤ 1-z := hgz.pos (by positivity) (by linarith)
    have hs' : (s:ℝ) = 1 ∨ (s:ℝ) = -1 := by exact_mod_cast hs
    have hpos : (0:ℝ) < 2^b := by positivity
    have hm := ih _ ht (by rcases hs' with h|h <;> rw [h] <;> linarith)
      (by rcases hs' with h|h <;> rw [h] <;> linarith)
    simpa using prepend hm hs hb

lemma attain (m : ℕ) :
    SignedDyadic m (∑ j ∈ range m, (4:ℝ) ^ (-((j:ℤ)+1))) := by
  refine ⟨m, fun _ => 1, fun i => -(2 * ((i.val:ℤ)+1)), le_rfl, fun _ => Or.inl rfl, ?_⟩
  rw [Finset.sum_range]
  apply sum_congr rfl
  intro i _
  simp only [Int.cast_one, one_mul]
  rw [show (4:ℝ) = 2^(2:ℤ) by norm_num, ← zpow_mul, mul_neg]

lemma exactGap (m : ℕ) :
    |(∑ j ∈ range m, (4:ℝ) ^ (-((j:ℤ)+1))) - 1/3| = 1 / (3 * (4:ℝ)^m) := by
  have he : (∑ j ∈ range m, (4:ℝ) ^ (-((j:ℤ)+1))) - 1/3 = -(1 / (3 * (4:ℝ)^m)) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ, add_sub_right_comm, ih, zpow_neg,
        zpow_add₀ (by norm_num : (4:ℝ) ≠ 0), zpow_natCast, zpow_one, pow_succ]
      field_simp
      ring
  rw [he, abs_neg, abs_of_pos (by positivity)]

end Gap86
open Gap86 PolynomialSampling137.OneThird.Supplement Finset

theorem solution (m : ℕ) :
    (∀ z : ℝ, SignedDyadic m z → |z - 1/3| ≥ 1 / (3 * (4 : ℝ) ^ m)) ∧
    (SignedDyadic m (∑ j ∈ Finset.range m, (4 : ℝ) ^ (-((j : ℤ) + 1))) ∧
      |(∑ j ∈ Finset.range m, (4 : ℝ) ^ (-((j : ℤ) + 1))) - 1/3| =
        1 / (3 * (4 : ℝ) ^ m)) ∧
    (∀ z : ℝ, SignedDyadic m z → 0 ≤ z → z ≤ 1 → NormalizedSignedDyadic m z) := by
  exact ⟨gap m, ⟨attain m, exactGap m⟩, normalizeSum m⟩

end
