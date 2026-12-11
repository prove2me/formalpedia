-- Prove2me | solution 1 for MFInterchange.lemma_C_6
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:24:46.882701+00:00
-- url     : https://prove2.me/submissions/83566007-e63f-44f8-ab28-02e9ab9d3e3c

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
open Matrix Filter Topology MFInterchange

namespace C6Aux

lemma psi_bound (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1/2) :
    (1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s) ≤ s ^ 2 + 4 * s ^ 3 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := s) (by rw [abs_of_pos hs0]; linarith) 2
  have h2 := Real.abs_log_sub_add_sum_range_le (x := -s)
    (by rw [abs_neg, abs_of_pos hs0]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, abs_of_pos hs0,
    sub_neg_eq_add] at h1 h2
  norm_num at h1 h2
  have e : s ^ 3 / (1 - s) ≤ 2 * s ^ 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_pos hs0 3]
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have L1 : Real.log (1 + s) ≤ s - s ^ 2 / 2 + 2 * s ^ 3 := by linarith [a2.2]
  have L2 : Real.log (1 - s) ≤ -s - s ^ 2 / 2 + 2 * s ^ 3 := by linarith [a1.2]
  have m1 := mul_le_mul_of_nonneg_left L1 (show (0:ℝ) ≤ 1 + s by linarith)
  have m2 := mul_le_mul_of_nonneg_left L2 (show (0:ℝ) ≤ 1 - s by linarith)
  nlinarith

lemma gain (a β s : ℝ) (ha : 0 < a) (hs0 : 0 < s) (hs1 : s ≤ 1/2) (hs2 : 4 * s < β * a - 1) :
    0 < β / 2 * (((a + a * s) ^ 2 - a ^ 2) + ((a + -(a * s)) ^ 2 - a ^ 2)) +
      ((Real.negMulLog (a + a * s) - Real.negMulLog a) +
        (Real.negMulLog (a + -(a * s)) - Real.negMulLog a)) := by
  have e1 : a + a * s = a * (1 + s) := by ring
  have e2 : a + -(a * s) = a * (1 - s) := by ring
  rw [e1, e2]
  simp only [Real.negMulLog]
  rw [Real.log_mul ha.ne' (by linarith), Real.log_mul ha.ne' (by linarith)]
  have hp := mul_le_mul_of_nonneg_left (psi_bound s hs0 hs1) ha.le
  have hq := mul_pos (mul_pos ha (pow_pos hs0 2)) (show 0 < β * a - 1 - 4 * s by linarith)
  nlinarith

lemma sum_x (d k : ℕ) (hkd : k < d) (a b : ℝ) (hsum : (k : ℝ) * a + ((d : ℝ) - k) * b = 1) :
    ∑ i : Fin d, (if (i : ℕ) < k then a else b) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then a else b)]
  obtain ⟨m, rfl⟩ : ∃ m, d = k + m := ⟨d - k, by omega⟩
  rw [Finset.sum_range_add]
  rw [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi)),
    Finset.sum_congr rfl (fun i _ => if_neg (by omega : ¬ (k + i < k)))]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast at hsum
  linarith

lemma not_max (d k : ℕ) (hk : 2 ≤ k) (hkd : k < d) (a b β : ℝ) (hb : 0 < b)
    (hab : b < a) (hsum : (k : ℝ) * a + ((d : ℝ) - k) * b = 1) (hβa : 1 < β * a)
    (S : Set (Fin d → ℝ)) (hS : orderedSimplex d ⊆ S) :
    ¬ IsLocalMaxOn (Fβ β) S (fun i : Fin d => if (i : ℕ) < k then a else b) := by
  have ha : 0 < a := hb.trans hab
  set x : Fin d → ℝ := fun i => if (i : ℕ) < k then a else b with hx
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨k - 1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this; omega
  have hk1 : k - 1 < k := by omega
  have hk0 : k - 1 ≠ 0 := by omega
  have hk0' : 0 < k := by omega
  let z : ℝ → Fin d → ℝ := fun s i =>
    if (i : ℕ) = 0 then a * s else if (i : ℕ) = k - 1 then -(a * s) else 0
  let y : ℝ → Fin d → ℝ := fun s i => x i + z s i
  have hz0 : ∀ s (j : Fin d), j ≠ i0 ∧ j ≠ i1 → z s j = 0 := by
    intro s j hj
    have h0 : (j : ℕ) ≠ 0 := fun h => hj.1 (Fin.ext h)
    have h1 : (j : ℕ) ≠ k - 1 := fun h => hj.2 (Fin.ext h)
    simp [z, h0, h1]
  have hzi0 : ∀ s, z s i0 = a * s := by intro s; simp [z, i0]
  have hzi1 : ∀ s, z s i1 = -(a * s) := by intro s; simp [z, i1, hk0]
  have hxi0 : x i0 = a := by simp [x, i0, hk0']
  have hxi1 : x i1 = a := by simp [x, i1, hk1]
  have hcont : Continuous y := by
    refine continuous_pi fun i => ?_
    simp only [y, z]
    split_ifs <;> fun_prop
  have hy0 : y 0 = x := by funext i; simp [y, z]
  have hmem : ∀ᶠ s in 𝓝[>] (0:ℝ), y s ∈ orderedSimplex d := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < (a - b) / a by
      exact div_pos (by linarith) ha)] with s hs
    have hs0 : 0 < a * s := mul_pos ha hs.1
    have hs1 : a * s < a - b := by
      have := hs.2; rw [lt_div_iff₀ ha] at this; linarith
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      rw [Fin.le_iff_val_le_val] at hij
      simp only [y, z, x]
      split_ifs <;> first | (exfalso; omega) | linarith
    · intro i
      simp only [y, z, x]
      split_ifs <;> linarith
    · simp only [y]
      rw [Finset.sum_add_distrib, sum_x d k hkd a b hsum, Fintype.sum_eq_add i0 i1 h01 (hz0 s),
        hzi0, hzi1]
      ring
  intro hmax
  have htend : Tendsto y (𝓝[>] 0) (𝓝[S] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hmem.mono fun s hs => hS hs⟩
    have : Tendsto y (𝓝[>] 0) (𝓝 (y 0)) := (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [hy0] at this
  have h1 : ∀ᶠ s in 𝓝[>] (0:ℝ), Fβ β (y s) ≤ Fβ β x := htend.eventually hmax
  have hpos : (0:ℝ) < min (1/2) ((β * a - 1) / 8) := lt_min (by norm_num) (by linarith)
  have h2 : ∀ᶠ s in 𝓝[>] (0:ℝ), Fβ β x < Fβ β (y s) := by
    filter_upwards [Ioo_mem_nhdsGT hpos] with s hs
    have hsa : s ≤ 1/2 := hs.2.le.trans (min_le_left _ _)
    have hsb : s < (β * a - 1) / 8 := hs.2.trans_le (min_le_right _ _)
    have hg := gain a β s ha hs.1 hsa (by linarith)
    have hd : Fβ β (y s) - Fβ β x = β / 2 * ∑ i, ((y s i) ^ 2 - (x i) ^ 2) +
        ∑ i, (Real.negMulLog (y s i) - Real.negMulLog (x i)) := by
      simp only [Fβ, entropy, Finset.sum_sub_distrib]; ring
    have hq : ∀ j : Fin d, j ≠ i0 ∧ j ≠ i1 → y s j = x j := by
      intro j hj; simp only [y, hz0 s j hj, add_zero]
    rw [Fintype.sum_eq_add i0 i1 h01 (fun j hj => by rw [hq j hj]; ring),
      Fintype.sum_eq_add i0 i1 h01 (fun j hj => by rw [hq j hj]; ring)] at hd
    simp only [y, hzi0, hzi1, hxi0, hxi1] at hd
    linarith
  obtain ⟨s, hs1, hs2⟩ := (h1.and h2).exists
  linarith

end C6Aux

theorem solution (d k : ℕ) (hd : 3 ≤ d) (hk : 2 ≤ k) (hkd : k < d) (a b β : ℝ) (hb : 0 < b)
    (hab : b < a) (hsum : (k : ℝ) * a + ((d : ℝ) - k) * b = 1)
    (hβ : β = Real.log (a / b) / (a - b)) :
    (∀ v : Fin d → ℝ, ∑ i : Fin d, v i = 0 →
      ∑ i : Fin d, (β * (if (i : ℕ) < k then a else b) - Real.log (if (i : ℕ) < k then a else b)) * v i = 0) ∧
    (∃ v : Fin d → ℝ, ∑ i : Fin d, v i = 0 ∧
      0 < ∑ i : Fin d, (β - 1 / (if (i : ℕ) < k then a else b)) * v i ^ 2) ∧
    ¬ IsLocalMaxOn (Fβ β) (orderedSimplex d) (fun i : Fin d => if (i : ℕ) < k then a else b) ∧
    ¬ IsLocalMaxOn (Fβ β) (simplex d) (fun i : Fin d => if (i : ℕ) < k then a else b) := by
  have ha : 0 < a := hb.trans hab
  have hβab : β * (a - b) = Real.log a - Real.log b := by
    rw [hβ, div_mul_cancel₀ _ (sub_pos.mpr hab).ne', Real.log_div ha.ne' hb.ne']
  have hβa : 1 < β * a := by
    have hl : Real.log (b / a) < b / a - 1 :=
      Real.log_lt_sub_one_of_pos (by positivity) ((div_lt_one ha).mpr hab).ne
    rw [Real.log_div hb.ne' ha.ne'] at hl
    have : b / a * a = b := div_mul_cancel₀ _ ha.ne'
    have h2 : (b / a - 1) * a = b - a := by rw [sub_mul, this, one_mul]
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    have hc : ∀ i : Fin d, (β * (if (i : ℕ) < k then a else b) -
        Real.log (if (i : ℕ) < k then a else b)) = β * a - Real.log a := by
      intro i; split_ifs
      · rfl
      · linarith
    rw [Finset.sum_congr rfl (fun i _ => by rw [hc i]), ← Finset.mul_sum, hv, mul_zero]
  · let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by
      intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    let v : Fin d → ℝ := fun i => if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then -1 else 0
    have hv0 : ∀ j : Fin d, j ≠ i0 ∧ j ≠ i1 → v j = 0 := by
      intro j hj
      have h0 : (j : ℕ) ≠ 0 := fun h => hj.1 (Fin.ext h)
      have h1 : (j : ℕ) ≠ 1 := fun h => hj.2 (Fin.ext h)
      simp [v, h0, h1]
    have hvi0 : v i0 = 1 := by simp [v, i0]
    have hvi1 : v i1 = -1 := by simp [v, i1]
    refine ⟨v, ?_, ?_⟩
    · rw [Fintype.sum_eq_add i0 i1 h01 hv0, hvi0, hvi1]; ring
    · rw [Fintype.sum_eq_add i0 i1 h01 (fun j hj => by rw [hv0 j hj]; ring), hvi0, hvi1]
      have e0 : ((i0 : ℕ) < k) := by simp [i0]; omega
      have e1 : ((i1 : ℕ) < k) := by simp [i1]; omega
      rw [if_pos e0, if_pos e1]
      have : 1 / a < β := by rw [div_lt_iff₀ ha]; linarith
      nlinarith
  · exact C6Aux.not_max d k hk hkd a b β hb hab hsum hβa _ subset_rfl
  · exact C6Aux.not_max d k hk hkd a b β hb hab hsum hβa _ (fun y hy => ⟨hy.2.1, hy.2.2⟩)
