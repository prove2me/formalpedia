-- Prove2me | solution 1 for MinimaxAltRegret.Main.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:21:39.804497+00:00
-- url     : https://prove2.me/submissions/6ec52f02-ebb9-4abb-9867-f8eb5d496579

import Theorems.hex_a7.hex_14.Thm_MinimaxAltRegret_Main_lemma_3_2

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace MinimaxAltRegret.Main.AltB33

open MinimaxAltRegret.Main

variable {d : ℕ}

lemma var_neg (q v : ExpertVector d) : expertVariance q (fun i => -v i) = expertVariance q v := by
  simp only [expertVariance, expertMean, expertCentered]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∑ j, q j * -v j = -∑ j, q j * v j := by simp [Finset.sum_neg_distrib]
  rw [this]; ring

lemma var_zero (q : ExpertVector d) : expertVariance q 0 = 0 := by
  simp [expertVariance, expertMean, expertCentered]

/-- One step of the corrected potential argument (13). -/
lemma one_step (hd : 0 < d) (R ℓ ℓ' : ExpertVector d)
    (hℓ : ∀ i, ℓ i ∈ Set.Icc (-1 : ℝ) 1) (hℓ' : ∀ i, ℓ' i ∈ Set.Icc (-1 : ℝ) 1) :
    expertDot (expertCorrection (1/10) R ℓ) (fun i => ℓ i + ℓ' i) ≤
      expertU 2 (1/10) R ℓ - expertU 2 (1/10) (fun i => R i - (ℓ i + ℓ' i)) ℓ' := by
  set z : ExpertVector d := fun i => ℓ i + ℓ' i
  have hend : ∀ i, ℓ i - z i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i; have := hℓ' i; simp only [z, Set.mem_Icc] at *; constructor <;> linarith
  obtain ⟨hconc, hder, -, -⟩ := lemma_3_2 d hd R ℓ z hℓ hend
  have hconv := hconc.neg
  have h := hconv.le_slope_of_hasDerivAt (x := 0) (y := 1) ⟨le_refl _, zero_le_one⟩
    ⟨zero_le_one, le_refl _⟩ zero_lt_one hder.neg
  simp only [slope_def_field, Pi.neg_apply, sub_zero, div_one] at h
  have h0 : expertG 2 (1/10) R ℓ z 0 = expertU 2 (1/10) R ℓ := by
    simp only [expertG, zero_mul, sub_zero]
  have h1 : expertG 2 (1/10) R ℓ z 1 = expertU 2 (1/10) (fun i => R i - z i) ℓ' := by
    simp only [expertG, one_mul, expertU]
    have : (fun i => ℓ i - z i) = fun i => -ℓ' i := by funext i; simp only [z]; ring
    rw [this, var_neg]
  rw [h0, h1] at h
  linarith

lemma dot_add (p a b : ExpertVector d) : expertDot p (fun i => a i + b i) = expertDot p a + expertDot p b := by
  simp only [expertDot, mul_add, Finset.sum_add_distrib]

lemma dot_zero (p : ExpertVector d) : expertDot p 0 = 0 := by simp [expertDot]

lemma reindex (T : ℕ) (ℓ : ℕ → ExpertVector d) (V : ℕ → ExpertVector d) :
    ∑ t ∈ Finset.range (T+1), expertDot (V t)
        (fun i => expertPrevious T ℓ t i + expertPadded T ℓ t i) =
      ∑ t ∈ Finset.range T, expertDot (V t) (ℓ t) + ∑ t ∈ Finset.range T, expertDot (V (t+1)) (ℓ t) := by
  simp only [dot_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_range_succ]
    have hT : expertPadded T ℓ T = 0 := by simp [expertPadded]
    rw [hT, dot_zero, add_zero]
    refine Finset.sum_congr rfl fun t ht => ?_
    have : expertPadded T ℓ t = ℓ t := by simp [expertPadded, Finset.mem_range.mp ht]
    rw [this]
  · rw [Finset.sum_range_succ']
    have h0 : expertPrevious T ℓ 0 = 0 := rfl
    rw [h0, dot_zero, add_zero]
    refine Finset.sum_congr rfl fun t ht => ?_
    have : expertPrevious T ℓ (t+1) = ℓ t := by
      simp [expertPrevious, expertPadded, Finset.mem_range.mp ht]
    rw [this]

lemma F_ge (hd : 0 < d) (R : ExpertVector d) (i : Fin d) :
    R i - Real.log d / (1/10) ≤ expertF (1/10) R := by
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have hle : Real.exp ((1/10) * R i) ≤ ∑ j, Real.exp ((1/10) * R j) :=
    Finset.single_le_sum (f := fun j => Real.exp ((1/10) * R j)) (fun j _ => (Real.exp_pos _).le)
      (Finset.mem_univ i)
  have hpos : 0 < Real.exp ((1/10) * R i) / d := div_pos (Real.exp_pos _) hdpos
  have hlog : Real.log (Real.exp ((1/10) * R i) / d) ≤ Real.log ((∑ j, Real.exp ((1/10) * R j)) / d) :=
    Real.log_le_log hpos (div_le_div_of_nonneg_right hle hdpos.le)
  rw [Real.log_div (Real.exp_pos _).ne' hdpos.ne', Real.log_exp] at hlog
  simp only [expertF]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1/10)]
  nlinarith

theorem t33 : ∀ (d T : ℕ), 0 < d → 0 < T → ∀ ℓ : ℕ → ExpertVector d,
    expertLosses d T ℓ → expertRegret T ℓ (expertAlgorithm T ℓ) ≤ 10*Real.log (d : ℝ) := by
  intro d T hd hT ℓ hℓ
  set S := expertScore T ℓ with hSdef
  set P := expertPrevious T ℓ with hPdef
  set Q := expertPadded T ℓ with hQdef
  set p := expertAlgorithm T ℓ with hpdef
  have hQb : ∀ t i, Q t i ∈ Set.Icc (-1:ℝ) 1 := by
    intro t i
    simp only [hQdef, expertPadded]
    split_ifs with h
    · exact hℓ t h i
    · simp
  have hPb : ∀ t i, P t i ∈ Set.Icc (-1:ℝ) 1 := by
    intro t i
    cases t with
    | zero => simp [hPdef, expertPrevious]
    | succ t => exact hQb t i
  have hS : ∀ t, S (t+1) = fun i => S t i - (P t i + Q t i) := by
    intro t; funext i
    simp only [hSdef, hPdef, hQdef, expertScore, Finset.sum_range_succ]; ring
  have step : ∀ t, expertDot (p t) (fun i => P t i + Q t i) ≤
      expertU 2 (1/10) (S t) (P t) - expertU 2 (1/10) (S (t+1)) (P (t+1)) := by
    intro t
    have := one_step hd (S t) (P t) (Q t) (hPb t) (hQb t)
    rw [hS t]
    exact this
  have hsum : ∑ t ∈ Finset.range (T+1), expertDot (p t) (fun i => P t i + Q t i) ≤
      expertU 2 (1/10) (S 0) (P 0) - expertU 2 (1/10) (S (T+1)) (P (T+1)) := by
    rw [← Finset.sum_range_sub' (fun t => expertU 2 (1/10) (S t) (P t))]
    exact Finset.sum_le_sum fun t _ => step t
  have hU0 : expertU 2 (1/10) (S 0) (P 0) = 0 := by
    have hdne : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hP0 : P 0 = 0 := rfl
    rw [hP0]
    simp [expertU, var_zero, expertF, hSdef, expertScore, hdne]
  have hUT : expertU 2 (1/10) (S (T+1)) (P (T+1)) = expertF (1/10) (S (T+1)) := by
    have : P (T+1) = 0 := by simp [hPdef, expertPrevious, expertPadded]
    rw [this]; simp [expertU, var_zero]
  rw [hU0, hUT] at hsum
  -- regret
  have hmem0 : p 0 ∈ stdSimplex ℝ (Fin d) :=
    (lemma_3_2 d hd (S 0) (P 0) 0 (hPb 0) (by intro i; simpa using hPb 0 i)).2.2.1
  unfold expertRegret alternatingRegret
  apply csSup_le (Set.Nonempty.image _ ⟨p 0, hmem0⟩)
  rintro _ ⟨u, hu, rfl⟩
  simp only
  have hA := reindex T ℓ p
  have hB := reindex T ℓ (fun _ => u)
  -- telescoping of the score against u
  have hSu : ∀ n, expertDot u (S n) = -∑ t ∈ Finset.range n, expertDot u (fun i => P t i + Q t i) := by
    intro n
    induction n with
    | zero => simp [hSdef, expertScore, expertDot]
    | succ n ih =>
      rw [Finset.sum_range_succ, hS n]
      have : expertDot u (fun i => S n i - (P n i + Q n i)) =
          expertDot u (S n) - expertDot u (fun i => P n i + Q n i) := by
        simp only [expertDot, mul_sub, Finset.sum_sub_distrib]
      rw [this, ih]; ring
  have hFu : expertDot u (S (T+1)) ≤ expertF (1/10) (S (T+1)) + Real.log d / (1/10) := by
    obtain ⟨hu0, hu1⟩ := hu
    calc expertDot u (S (T+1)) = ∑ i, u i * S (T+1) i := rfl
      _ ≤ ∑ i, u i * (expertF (1/10) (S (T+1)) + Real.log d / (1/10)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (by linarith [F_ge hd (S (T+1)) i]) (hu0 i)
      _ = _ := by rw [← Finset.sum_mul, hu1, one_mul]
  rw [hSu, hB] at hFu
  have hsplit : ∑ t ∈ Finset.range T, (expertDot (p t) (ℓ t) + expertDot (p (t+1)) (ℓ t) -
      2 * expertDot u (ℓ t)) = (∑ t ∈ Finset.range T, expertDot (p t) (ℓ t) +
        ∑ t ∈ Finset.range T, expertDot (p (t+1)) (ℓ t)) - 2 * ∑ t ∈ Finset.range T, expertDot u (ℓ t) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [hsplit, ← hA]
  linarith

end MinimaxAltRegret.Main.AltB33

open MinimaxAltRegret.Main in
theorem solution :
  ∀ (d T : ℕ), 0 < d → 0 < T → ∀ ℓ : ℕ → ExpertVector d,
  expertLosses d T ℓ → expertRegret T ℓ (expertAlgorithm T ℓ) ≤ 10*Real.log (d : ℝ) :=
  MinimaxAltRegret.Main.AltB33.t33
