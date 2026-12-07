-- Prove2me | solution 1 for DealerDissem.RankFree.proof_thm2_point1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:38:27.561313+00:00
-- url     : https://prove2.me/submissions/fcb95ee0-6604-4b32-b583-a055a042b519

import Mathlib
import Definitions.hex_47.hex_df.Def_DealerDissem_RankFree_Model

open MeasureTheory DealerDissem.RankFree


theorem dd_le_q_mul (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ)
    (Ω : ℝ → ℝ) (hΩb : BoundedOnNonneg Ω) (hΩc : ContinuousOn Ω (Set.Ici 0))
    (hΩ : SolvesCollected P μ Ω) :
    ∀ z, 0 ≤ z → Ω z ≤ P.q * z := by
  have := hμ.prob
  obtain ⟨C, hC⟩ := hΩb
  have hq0 := P.hq0
  have hq1 := P.hq1
  set S := (fun z => Ω z - P.q * z) '' Set.Ici 0 with hS
  have hbdd : BddAbove S := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h1 := (abs_le.mp (hC z hz)).2
    have : 0 ≤ P.q * z := mul_nonneg hq0.le hz
    simp only; linarith
  have hne : S.Nonempty := ⟨_, 0, Set.self_mem_Ici, rfl⟩
  set D := sSup S
  have hle : ∀ z, 0 ≤ z → Ω z - P.q * z ≤ D := fun z hz =>
    le_csSup hbdd ⟨z, hz, rfl⟩
  have hD0 : 0 ≤ D := by
    have := hle 0 le_rfl
    rw [hΩ.1] at this; simpa using this
  have hstep : ∀ y, 0 ≤ y → Ω y - P.q * y ≤ P.q * D := by
    intro y hy
    rcases hy.eq_or_lt with rfl | hy'
    · rw [hΩ.1]; simp; exact mul_nonneg hq0.le hD0
    rw [hΩ.2 y hy']
    have : sSup (objective P μ Ω y '' Set.Icc 0 y) ≤ P.q * y + P.q * D := by
      apply csSup_le ((Set.nonempty_Icc.mpr hy'.le).image _)
      rintro _ ⟨ω, ⟨hω0, hωy⟩, rfl⟩
      unfold objective
      have hH0 : 0 ≤ survival μ ω := ENNReal.toReal_nonneg
      have hH1 : survival μ ω ≤ 1 := by
        unfold survival
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      have hO := hle (y - ω) (by linarith)
      rcases le_or_gt 0 (ω + Ω (y - ω)) with hpos | hneg
      · have h1 : P.q * survival μ ω * (ω + Ω (y - ω)) ≤ P.q * (ω + Ω (y - ω)) := by
          have := mul_le_mul_of_nonneg_right hH1 hpos
          nlinarith
        have h2 : P.q * (y - ω) ≤ y - ω := by nlinarith
        nlinarith
      · have : P.q * survival μ ω * (ω + Ω (y - ω)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hq0.le hH0) hneg.le
        nlinarith [mul_nonneg hq0.le hy, mul_nonneg hq0.le hD0]
    linarith
  have hDq : D ≤ P.q * D := csSup_le hne (by rintro _ ⟨z, hz, rfl⟩; exact hstep z hz)
  have hD : D ≤ 0 := by nlinarith
  intro z hz
  linarith [hle z hz]

theorem dd_survival_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (ω : ℝ) :
    survival μ ω ≤ 1 := by
  unfold survival
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

theorem dd_eq_obj (P : Params) (μ : Measure ℝ) (Ω T : ℝ → ℝ)
    (hΩ : SolvesCollected P μ Ω) (hT : IsSelection P μ Ω T) (y : ℝ) (hy : 0 < y) :
    Ω y = objective P μ Ω y (T y) := by
  rw [hΩ.2 y hy]
  obtain ⟨hmem, hmax⟩ := hT y hy.le
  refine IsGreatest.csSup_eq ⟨⟨T y, hmem, rfl⟩, ?_⟩
  rintro _ ⟨ω, hω, rfl⟩
  exact hmax ω hω

theorem dd_nonneg (P : Params) (μ : Measure ℝ) (Ω T : ℝ → ℝ)
    (hΩ : SolvesCollected P μ Ω) (hT : IsSelection P μ Ω T) (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ Ω z := by
  rcases hz.eq_or_lt with rfl | hz'
  · rw [hΩ.1]
  rw [dd_eq_obj P μ Ω T hΩ hT z hz']
  have h := (hT z hz).2 z ⟨hz, le_rfl⟩
  refine le_trans ?_ h
  unfold objective
  rw [sub_self, hΩ.1, add_zero]
  exact mul_nonneg (mul_nonneg P.hq0.le ENNReal.toReal_nonneg) hz

theorem solution (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ)
    (Ω : ℝ → ℝ) (hΩb : BoundedOnNonneg Ω) (hΩc : ContinuousOn Ω (Set.Ici 0))
    (hΩ : SolvesCollected P μ Ω) (T : ℝ → ℝ) (hT : IsSelection P μ Ω T)
    (p v ω : ℝ) (hp : 0 ≤ p) (hv : 0 ≤ v) (hω : 0 ≤ ω) (hacc : thmAccept P Ω p v ω)
    (hy : 0 < finNeeds p v ω) :
    0 ≤ offerV P Ω T (finNeeds p v ω) ∧ offerV P Ω T (finNeeds p v ω) ≤ v - ω / P.ρ := by
  have := hμ.prob
  have hyeq : finNeeds p v ω = p * v - ω := by
    unfold finNeeds at hy ⊢
    rcases le_total (p * v - ω) 0 with h | h
    · rw [max_eq_right h] at hy; exact absurd hy (lt_irrefl 0)
    · exact max_eq_left h
  set y := finNeeds p v ω with hydef
  obtain ⟨⟨hT0, hTy⟩, -⟩ := hT y hy.le
  have hq := dd_le_q_mul P μ hμ Ω hΩb hΩc hΩ (y - T y) (by linarith)
  have hn := dd_nonneg P μ Ω T hΩ hT (y - T y) (by linarith)
  have hq1 := P.hq1
  have hr := P.hr
  have hρ := P.hρ
  have hqy : P.q * (y - T y) ≤ y - T y := by nlinarith
  have hobj : Ω y ≤ T y + Ω (y - T y) := by
    rw [dd_eq_obj P μ Ω T hΩ hT y hy]
    unfold objective
    have h1 := dd_survival_le_one μ (T y)
    have h0 : 0 ≤ survival μ (T y) := ENNReal.toReal_nonneg
    have hpos : 0 ≤ T y + Ω (y - T y) := by linarith
    have : P.q * survival μ (T y) ≤ 1 := by nlinarith
    nlinarith
  have hacc' : 0 ≤ (P.ρ - p) * v - P.r * y + P.r * Ω y := hacc
  unfold offerV
  constructor
  · apply div_nonneg _ hρ.le
    nlinarith
  · rw [div_le_iff₀ hρ, sub_mul, div_mul_cancel₀ _ hρ.ne']
    nlinarith
