-- Prove2me | solution 1 for MoneyBurningTrade.IndependentSurplus.Supplement.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T15:05:40.279081+00:00
-- url     : https://prove2.me/submissions/7860f808-027c-41bb-8e6f-f18e0bf77f74

import Mathlib
import Definitions.hex_45.hex_7e.Def_MoneyBurningTrade_IndependentSurplus_IsDSIC
import Definitions.hex_6e.hex_45.Def_MoneyBurningTrade_IndependentSurplus_IsIR
import Definitions.hex_ae.hex_a2.Def_MoneyBurningTrade_IndependentSurplus_IsWBB

set_option autoImplicit false
open MoneyBurningTrade.IndependentSurplus

lemma envA (g U : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hstep : ∀ y ∈ Set.Icc a b, ∀ z ∈ Set.Icc a b, y ≤ z →
      g y * (z - y) ≤ U z - U y ∧ U z - U y ≤ g z * (z - y)) :
    ∫ z in a..b, g z ≤ U b - U a := by
  have hmono : MonotoneOn g (Set.Icc a b) := by
    intro y hy z hz hyz
    rcases eq_or_lt_of_le hyz with h | h
    · rw [h]
    obtain ⟨h1, h2⟩ := hstep y hy z hz hyz
    have : 0 ≤ (g z - g y) * (z - y) := by nlinarith
    by_contra hc; push_neg at hc
    nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 h)]
  have hint : ∀ c d, c ∈ Set.Icc a b → d ∈ Set.Icc a b → IntervalIntegrable g MeasureTheory.volume c d := by
    intro c d hc hd
    apply MonotoneOn.intervalIntegrable
    exact hmono.mono (Set.uIcc_subset_Icc hc hd)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ((g b - g a) * (b - a) / ε)
  have hn0 : (0 : ℝ) < n := by
    have : 0 ≤ (g b - g a) * (b - a) / ε := by
      apply div_nonneg _ hε.le
      exact mul_nonneg (sub_nonneg.2 (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)) (sub_nonneg.2 hab)
    linarith
  have hnpos : 0 < n := by exact_mod_cast hn0
  set h := (b - a) / n with hh
  have h0 : 0 ≤ h := div_nonneg (sub_nonneg.2 hab) hn0.le
  set z : ℕ → ℝ := fun i => a + i * h with hz
  have zmem : ∀ i, i ≤ n → z i ∈ Set.Icc a b := by
    intro i hi
    have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
    refine ⟨by simp only [hz]; nlinarith, ?_⟩
    simp only [hz]
    have : (i : ℝ) * h ≤ n * h := mul_le_mul_of_nonneg_right hi' h0
    have e : (n : ℝ) * h = b - a := by rw [hh]; field_simp
    linarith
  have zn : z n = b := by simp only [hz, hh]; field_simp; ring
  have z0 : z 0 = a := by simp [hz]
  have zs : ∀ i, z (i + 1) - z i = h := by intro i; simp only [hz]; push_cast; ring
  have zle : ∀ i, z i ≤ z (i + 1) := by intro i; linarith [zs i]
  have S1 : ∑ i ∈ Finset.range n, (U (z (i + 1)) - U (z i)) = U b - U a := by
    rw [Finset.sum_range_sub (fun i => U (z i)), zn, z0]
  have S2 : ∑ i ∈ Finset.range n, ∫ t in z i..z (i + 1), g t = ∫ t in a..b, g t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals, zn, z0]
    intro i hi
    exact hint _ _ (zmem i (by omega)) (zmem (i + 1) (by omega))
  have S3 : ∀ i ∈ Finset.range n, ∫ t in z i..z (i + 1), g t ≤ g (z (i + 1)) * h := by
    intro i hi
    rw [Finset.mem_range] at hi
    have := intervalIntegral.integral_mono_on (zle i) (hint _ _ (zmem i (by omega)) (zmem (i + 1) (by omega)))
      (intervalIntegrable_const (c := g (z (i + 1))))
      (fun t ht => hmono ⟨(zmem i (by omega)).1.trans ht.1, ht.2.trans (zmem (i + 1) (by omega)).2⟩
        (zmem (i + 1) (by omega)) ht.2)
    rw [intervalIntegral.integral_const, smul_eq_mul, zs] at this
    linarith
  have S4 : ∀ i ∈ Finset.range n, g (z i) * h ≤ U (z (i + 1)) - U (z i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have := (hstep _ (zmem i (by omega)) _ (zmem (i + 1) (by omega)) (zle i)).1
    rwa [zs] at this
  have S5 : ∑ i ∈ Finset.range n, (g (z (i + 1)) * h - g (z i) * h) = (g b - g a) * h := by
    rw [Finset.sum_range_sub (fun i => g (z i) * h), zn, z0]; ring
  have hlt : (g b - g a) * h ≤ ε := by
    rw [hh, mul_div_assoc']
    rw [div_le_iff₀ hn0]
    rw [div_lt_iff₀ hε] at hn
    linarith
  have A1 := Finset.sum_le_sum S3
  have A2 := Finset.sum_le_sum S4
  rw [S2] at A1
  rw [S1] at A2
  have : ∑ i ∈ Finset.range n, g (z (i + 1)) * h =
      ∑ i ∈ Finset.range n, g (z i) * h + (g b - g a) * h := by
    rw [← S5, ← Finset.sum_add_distrib]; congr 1; ext i; ring
  linarith

theorem solution (T : Set ℝ) (hT0 : T ⊆ Set.Ici 0) (hT : T.OrdConnected)
    (M : SecondBestBT.Mechanism)
    (hM : IsMechanism T M) (hdsic : IsDSIC T M) (hir : IsIR T M) (hwbb : IsWBB T M)
    (vs vb : ℝ) (hvs : vs ∈ T) (hvb : vb ∈ T) (hle : vs ≤ vb) :
    (∫ z in vs..vb, M.x (z, vb)) + (∫ z in vs..vb, M.x (vs, z)) ≤
      (vb - vs) * M.x (vs, vb) := by
  have memT : ∀ y ∈ Set.Icc vs vb, y ∈ T := fun y hy => hT.out hvs hvb hy
  -- buyer side
  have hB := envA (fun z => M.x (vs, z)) (fun z => z * M.x (vs, z) - M.pB (vs, z)) vs vb hle (by
    intro y hy z hz hyz
    have d1 := hdsic.1 z (memT z hz) y (memT y hy) vs hvs
    have d2 := hdsic.1 y (memT y hy) z (memT z hz) vs hvs
    constructor <;> nlinarith)
  -- seller side via reflection
  have hS := envA (fun u => M.x (-u, vb))
    (fun u => M.pS (-u, vb) - (-u) * M.x (-u, vb)) (-vb) (-vs) (by linarith) (by
    intro u hu w hw huw
    have hu' : -u ∈ Set.Icc vs vb := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hw' : -w ∈ Set.Icc vs vb := ⟨by linarith [hw.2], by linarith [hw.1]⟩
    have d1 := hdsic.2 (-w) (memT _ hw') (-u) (memT _ hu') vb hvb
    have d2 := hdsic.2 (-u) (memT _ hu') (-w) (memT _ hw') vb hvb
    constructor <;> nlinarith)
  have eS : ∫ u in -vb..-vs, M.x (-u, vb) = ∫ z in vs..vb, M.x (z, vb) := by
    rw [intervalIntegral.integral_comp_neg (fun z => M.x (z, vb))]; simp
  rw [eS] at hS
  have i1 := (hir vs hvs vs hvs).1
  have i2 := (hir vb hvb vb hvb).2
  have w := hwbb vs hvs vb hvb
  simp only [neg_neg] at hS
  linarith
