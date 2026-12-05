-- Prove2me | solution 1 for RegretMatching.Main.step_M9
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:54:38.066513+00:00
-- url     : https://prove2.me/submissions/5ae1d4b5-735a-48f0-96f3-6d80693f3a02

import Mathlib
import Definitions.hex_59.hex_e8.Def_RegretMatching_Main_Setting
import Theorems.hex_38.hex_2b.Thm_RegretMatching_Main_step_M8

open MeasureTheory ProbabilityTheory Filter Topology RegretMatching.Main

private lemma increment_bounds (x : ℝ) (hx : 1 ≤ x) :
    1 ≤ (x + 1) ^ (5/3 : ℝ) - x ^ (5/3 : ℝ) ∧
    (x + 1) ^ (5/3 : ℝ) - x ^ (5/3 : ℝ) ≤ (10/3 : ℝ) * x ^ (2/3 : ℝ) := by
  have hd (z : ℝ) := Real.hasDerivAt_rpow_const (x := z) (p := (5/3 : ℝ)) (Or.inr (by norm_num))
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z ^ (5/3 : ℝ))
    (fun z : ℝ => (5/3 : ℝ) * z ^ ((5/3 : ℝ) - 1)) (show x < x+1 by linarith)
    ((show Continuous (fun z : ℝ => z ^ (5/3 : ℝ)) from continuous_iff_continuousAt.mpr
      (fun z => (hd z).continuousAt)).continuousOn) (fun z _ => hd z)
  change (5/3 : ℝ) * c ^ ((5/3 : ℝ) - 1) = ((x+1) ^ (5/3 : ℝ) - x ^ (5/3 : ℝ)) / (x+1-x) at hs
  rw [show (5/3 : ℝ)-1 = 2/3 by norm_num, show x+1-x = 1 by ring, div_one] at hs
  have hc1 := hx.trans hc.1.le
  have hl := Real.one_le_rpow hc1 (show 0 ≤ (2/3 : ℝ) by norm_num)
  have h2 : (2 : ℝ) ^ (2/3 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (show (2/3 : ℝ) ≤ 1 by norm_num)
  have hu : c ^ (2/3 : ℝ) ≤ 2 * x ^ (2/3 : ℝ) := calc
    _ ≤ (2*x) ^ (2/3 : ℝ) := Real.rpow_le_rpow (by linarith) (by linarith [hc.2]) (by norm_num)
    _ = 2 ^ (2/3 : ℝ) * x ^ (2/3 : ℝ) := Real.mul_rpow (by norm_num) (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by linarith) _)
  constructor <;> linarith

theorem solution
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (u : ι → (∀ i, S i) → ℝ) (M : ι → ℝ) (hM : ∀ i s, |u i s| ≤ M i)
    (μ : ℝ) (hμ : ∀ i, 2 * M i * ((Fintype.card (S i) : ℝ) - 1) < μ)
    (i : ι) :
    ∃ C : ℝ, ∀ (p₁ : ∀ i, S i → ℝ), (∀ i, p₁ i ∈ stdSimplex ℝ (S i)) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (play : ℕ → Ω → (∀ i, S i)), IsPlay (rmMixed u μ p₁) P play →
        ∀ n : ℕ, 1 ≤ n → ∀ h : Fin (tSeq n) → (∀ i, S i),
          P {ω | hist play (tSeq n) ω = h} ≠ 0 →
          condExpHist P play h
              (fun ω => ((tSeq (n + 1) : ℕ) : ℝ) ^ 2 * rho u i (hist play (tSeq (n + 1)) ω))
            ≤ ((tSeq n : ℕ) : ℝ) ^ 2 * rho u i h + C * (n : ℝ) ^ 2 := by
  obtain ⟨K, hK⟩ := step_M8 u M hM μ hμ i
  refine ⟨|K| * 732, ?_⟩
  intro p hp Ω m P hP play hplay n hn h hh
  have hx : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx0 := Nat.cast_nonneg (α := ℝ) n
  have ht : 1 ≤ tSeq n := (Nat.one_le_floor_iff _).2 (Real.one_le_rpow hx (by norm_num))
  have ht0 : (tSeq n : ℝ) ≤ (n : ℝ) ^ (5/3 : ℝ) := Nat.floor_le (Real.rpow_nonneg hx0 _)
  have ht1 : (n : ℝ) ^ (5/3 : ℝ) < (tSeq n : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨hl, hu⟩ := increment_bounds n hx
  have hs : tSeq n + 1 ≤ tSeq (n+1) := by
    apply Nat.le_floor
    push_cast
    linarith only [ht0, hl]
  let v := tSeq (n+1) - tSeq n
  have hv : 1 ≤ v := by dsimp [v]; omega
  have he : tSeq n + v = tSeq (n+1) := by dsimp [v]; omega
  have he' : (tSeq n : ℝ) + v = (tSeq (n+1) : ℝ) := by exact_mod_cast he
  have hnext : (tSeq (n+1) : ℝ) ≤ ((n : ℝ)+1) ^ (5/3 : ℝ) := by
    simpa only [tSeq, Nat.cast_add, Nat.cast_one] using
      (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (n+1)) (5/3 : ℝ)))
  have hvu : (v : ℝ) ≤ 9 * (n : ℝ) ^ (2/3 : ℝ) := by
    linarith only [he', hnext, ht1, hu, Real.one_le_rpow hx (show 0 ≤ (2/3 : ℝ) by norm_num)]
  have hp3 : ((n : ℝ) ^ (2/3 : ℝ)) ^ 3 = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_mul_natCast hx0]; norm_num
  have hp2 : ((n : ℝ) ^ (1/3 : ℝ)) ^ 2 = (n : ℝ) ^ (2/3 : ℝ) := by
    rw [← Real.rpow_mul_natCast hx0]; norm_num
  have hcub : (v : ℝ)^3 ≤ 729 * (n : ℝ)^2 := calc
    _ ≤ (9 * (n : ℝ) ^ (2/3 : ℝ)) ^ 3 := by gcongr
    _ = _ := by rw [mul_pow, hp3]; norm_num
  have hroot : Real.sqrt v ≤ 3 * (n : ℝ) ^ (1/3 : ℝ) := by
    have ha : 0 ≤ 3 * (n : ℝ) ^ (1/3 : ℝ) := by positivity
    exact (Real.sqrt_le_iff).2 ⟨ha, by simpa only [mul_pow, hp2, show (3 : ℝ)^2 = 9 by norm_num] using hvu⟩
  have hprod : (tSeq n : ℝ) * Real.sqrt v ≤ 3 * (n : ℝ)^2 := calc
    _ ≤ (n : ℝ) ^ (5/3 : ℝ) * (3 * (n : ℝ) ^ (1/3 : ℝ)) := by gcongr
    _ = 3 * ((n : ℝ) ^ (5/3 : ℝ) * (n : ℝ) ^ (1/3 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add (by linarith : 0 < (n : ℝ))]; norm_num
  have hb := hK p hp Ω P play hplay (tSeq n) v ht hv h hh
  rw [he] at hb
  refine hb.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ |K| * ((v : ℝ)^3 + (tSeq n : ℝ) * Real.sqrt v) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |K| * (732 * (n : ℝ)^2) := mul_le_mul_of_nonneg_left (by linarith only [hcub, hprod]) (abs_nonneg _)
    _ = _ := by ring
