-- Prove2me | solution 1 for OptimisticPSRL.Concentration.fact1_stick_breaking
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:46:37.785236+00:00
-- url     : https://prove2.me/submissions/f1cd84dd-a717-44d9-8879-78d439e43bd6

import Mathlib
import Definitions.hex_2a.hex_09.Def_OptimisticPSRL_Concentration_Setting

namespace Fact1Proof

open OptimisticPSRL.Concentration

/-- Tail sum over the indices with value at least `k`. -/
noncomputable def T {S : ℕ} (q : Fin S → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin S => k ≤ (j : ℕ)), q j

/-- Weighted tail sum `∑_{j ≥ k} h_j q_j`. -/
noncomputable def W {S : ℕ} (q h : Fin S → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin S => k ≤ (j : ℕ)), h j * q j

theorem T_nonneg {S : ℕ} (q : Fin S → ℝ) (hq : ∀ i, 0 ≤ q i) (k : ℕ) : 0 ≤ T q k :=
  Finset.sum_nonneg fun j _ => hq j

theorem W_eq_zero {S : ℕ} (q h : Fin S → ℝ) (hq : ∀ i, 0 ≤ q i) (k : ℕ) (hT : T q k = 0) :
    W q h k = 0 := by
  unfold T at hT
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hq j)] at hT
  unfold W
  exact Finset.sum_eq_zero fun j hj => by rw [hT j hj, mul_zero]

theorem tail_eq {S : ℕ} (q : Fin S → ℝ) (i : Fin S) : tail q i = T q i := by
  unfold tail T
  congr 1

theorem tailAfter_eq {S : ℕ} (q : Fin S → ℝ) (i : Fin S) : tailAfter q i = T q (i + 1) := by
  unfold tailAfter T
  congr 1

theorem Hnext_eq {S : ℕ} (q h : Fin S → ℝ) (i : Fin S) :
    Hnext q h i = W q h (i + 1) / T q (i + 1) := by
  rw [Hnext, tailAfter_eq]
  congr 1

theorem T_split {S : ℕ} (q : Fin S → ℝ) (i : Fin S) : T q i = q i + T q (i + 1) := by
  unfold T
  have hqi : q i = ∑ j, if j = i then q j else 0 := by simp
  rw [Finset.sum_filter, Finset.sum_filter, hqi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst hji; simp
  · have : (j : ℕ) ≠ i := fun h => hji (Fin.ext h)
    by_cases hk : (i : ℕ) ≤ j
    · rw [if_pos hk, if_neg hji, if_pos (by omega)]; ring
    · rw [if_neg hk, if_neg hji, if_neg (by omega)]; ring

theorem W_split {S : ℕ} (q h : Fin S → ℝ) (i : Fin S) :
    W q h i = h i * q i + W q h (i + 1) := by
  have := T_split (fun j => h j * q j) i
  simpa [T, W] using this

theorem T_zero {S : ℕ} (q : Fin S → ℝ) : T q 0 = ∑ j, q j := by
  unfold T; simp

theorem W_zero {S : ℕ} (q h : Fin S → ℝ) : W q h 0 = ∑ j, h j * q j := by
  unfold W; simp

theorem T_S {S : ℕ} (q : Fin S → ℝ) : T q S = 0 := by
  unfold T
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_filter] at hj
  exact absurd j.isLt (by omega)

theorem W_S {S : ℕ} (q h : Fin S → ℝ) : W q h S = 0 := by
  unfold W
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_filter] at hj
  exact absurd j.isLt (by omega)

/-- The scalar identity behind each term of Fact 1. -/
theorem scalar_identity (a A b B h w : ℝ) (ha : 0 ≤ a) (hA : 0 ≤ A) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hw : A = 0 → w = 0) :
    (a / (a + A) - b / (b + B)) * (h - w / A) * (b + B) =
      (b + B) * ((h * a + w) / (a + A)) - B * (w / A) - b * h := by
  rcases hA.eq_or_lt with hA0 | hApos
  · subst hA0
    rw [hw rfl]
    simp only [add_zero, div_zero, sub_zero, mul_zero]
    rcases ha.eq_or_lt with ha0 | hapos
    · subst ha0
      rcases (add_nonneg hb hB).eq_or_lt with hbB | hbB
      · have hb0 : b = 0 := by linarith
        have hB0 : B = 0 := by linarith
        subst hb0; subst hB0; simp
      · field_simp
    · rcases (add_nonneg hb hB).eq_or_lt with hbB | hbB
      · have hb0 : b = 0 := by linarith
        have hB0 : B = 0 := by linarith
        subst hb0; subst hB0; simp
      · field_simp
  · have haA : 0 < a + A := by linarith
    rcases (add_nonneg hb hB).eq_or_lt with hbB | hbB
    · have hb0 : b = 0 := by linarith
      have hB0 : B = 0 := by linarith
      subst hb0; subst hB0; simp
    · field_simp; ring

/-- First identity of Fact 1. -/
theorem fact1_first {S : ℕ} (pt pb h : Fin S → ℝ) (hpt : IsProbVec pt) (hpb : IsProbVec pb) :
    ∑ i, (pt i - pb i) * h i =
      ∑ i, (yRatio pt i - yRatio pb i) * (h i - Hnext pt h i) * tail pb i := by
  set F : ℕ → ℝ := fun k => T pb k * (W pt h k / T pt k) with hF
  have hterm : ∀ i : Fin S, (yRatio pt i - yRatio pb i) * (h i - Hnext pt h i) * tail pb i =
      F i - F (i + 1) - pb i * h i := by
    intro i
    simp only [yRatio, tail_eq, Hnext_eq, hF]
    rw [T_split pt i, T_split pb i, W_split pt h i]
    have := scalar_identity (pt i) (T pt (i + 1)) (pb i) (T pb (i + 1)) (h i) (W pt h (i + 1))
      (hpt.1 i) (T_nonneg pt hpt.1 _) (hpb.1 i) (T_nonneg pb hpb.1 _)
      (W_eq_zero pt h hpt.1 _)
    rw [this]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => F k - F (k + 1)), Finset.sum_range_sub']
  simp only [hF, T_S, zero_mul, sub_zero, T_zero, W_zero, hpt.2, hpb.2, div_one, one_mul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Fact1Proof

open OptimisticPSRL.Concentration in
theorem solution {S : ℕ} (pt pb h : Fin S → ℝ) (hpt : IsProbVec pt)
    (hpb : IsProbVec pb) :
    (∑ i, (pt i - pb i) * h i =
        ∑ i, (yRatio pt i - yRatio pb i) * (h i - Hnext pt h i) * tail pb i) ∧
      (∑ i, (pt i - pb i) * h i =
        ∑ i, (yRatio pt i - yRatio pb i) * (h i - Hnext pb h i) * tail pt i) := by
  refine ⟨Fact1Proof.fact1_first pt pb h hpt hpb, ?_⟩
  have h2 := Fact1Proof.fact1_first pb pt h hpb hpt
  have e1 : ∑ i, (pt i - pb i) * h i = -∑ i, (pb i - pt i) * h i := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [e1, h2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
