-- Prove2me | solution 1 for ReputationExit.lemma_B1_exit_characterization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:35:40.155998+00:00
-- url     : https://prove2.me/submissions/7cd3ced5-27ff-40e2-97e0-dc356eb5bdde

import Theorems.hex_ee.hex_b1.Thm_ReputationExit_no_exit_normalized_payoff_limit
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

set_option autoImplicit false



namespace ReputationExit.LBTAux

open Filter Topology ReputationExit

/-- Abel limit of `w t * g t` for bounded `w` and `g → 0`. -/
lemma abel_zero (g w : ℕ → ℝ) (g_nonneg : ∀ t, 0 ≤ g t) (g_le_one : ∀ t, g t ≤ 1)
    (hg0 : Tendsto g atTop (𝓝 0)) (B : ℝ) (hB : ∀ t, |w t| ≤ B) :
    Tendsto (fun δ : ℝ ↦ (1 - δ) * ∑' t : ℕ, δ ^ t * w t * g t)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0) := by
  have hvg : Tendsto (fun t => w t * g t) atTop (𝓝 0) := by
    have hBg : Tendsto (fun t => B * g t) atTop (𝓝 0) := by simpa using hg0.const_mul B
    refine squeeze_zero_norm (fun t => ?_) hBg
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (g_nonneg t)]
    exact mul_le_mul_of_nonneg_right (hB t) (g_nonneg t)
  have hbound : ∀ t, |w t * g t| ≤ B := fun t => by
    rw [abs_mul, abs_of_nonneg (g_nonneg t)]
    calc |w t| * g t ≤ |w t| * 1 := mul_le_mul_of_nonneg_left (g_le_one t) (abs_nonneg _)
      _ = |w t| := mul_one _
      _ ≤ B := hB t
  have hA := no_exit_normalized_payoff_limit (fun t => w t * g t) B 0 hbound
    (Filter.Tendsto.cesaro hvg)
  refine (hA.mono_left (nhdsWithin_mono _ Set.Ioo_subset_Iio_self)).congr'
    (Eventually.of_forall fun δ => ?_)
  show (1 - δ) * ∑' t, δ ^ t * (w t * g t) = (1 - δ) * ∑' t, δ ^ t * w t * g t
  congr 1
  exact tsum_congr fun t => by rw [mul_assoc]

theorem main (f : ℕ → ℝ) (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1) :
    (∀ v : ℕ → ℝ, (∃ B : ℝ, ∀ t, |v t| ≤ B) →
      Tendsto (fun δ : ℝ ↦
        (1 - δ) * ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
        (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0)) ↔
    Tendsto (fun t : ℕ => ∏ s ∈ Finset.range (t + 1), f s) atTop (nhds 0) := by
  set g : ℕ → ℝ := fun t => ∏ s ∈ Finset.range (t + 1), f s with hg
  have g_nonneg : ∀ t, 0 ≤ g t := fun t => Finset.prod_nonneg fun s _ => (hf s).1
  have g_le_one : ∀ t, g t ≤ 1 := fun t =>
    Finset.prod_le_one (fun s _ => (hf s).1) (fun s _ => (hf s).2)
  constructor
  · intro hall
    have g_succ : ∀ t, g (t + 1) = g t * f (t + 1) := fun t => by
      simp only [hg]; rw [Finset.prod_range_succ]
    have g_anti : Antitone g := antitone_nat_of_succ_le fun t => by
      rw [g_succ]; exact mul_le_of_le_one_right (g_nonneg t) (hf _).2
    have hbdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨t, rfl⟩; exact g_nonneg t⟩
    have hL := tendsto_atTop_ciInf g_anti hbdd
    -- with `v ≡ 1` the Abel limit is the limit of `g`
    have h1 := hall (fun _ => 1) ⟨1, fun t => by simp⟩
    have hbound : ∀ t, |g t| ≤ 1 := fun t => by
      rw [abs_of_nonneg (g_nonneg t)]; exact g_le_one t
    have hA := no_exit_normalized_payoff_limit g 1 (⨅ t, g t) hbound (Filter.Tendsto.cesaro hL)
    have hA' : Tendsto (fun δ : ℝ ↦ (1 - δ) * ∑' t : ℕ, δ ^ t * (fun _ => (1 : ℝ)) t * g t)
        (nhdsWithin 1 (Set.Ioo 0 1)) (𝓝 (⨅ t, g t)) := by
      refine (hA.mono_left (nhdsWithin_mono _ Set.Ioo_subset_Iio_self)).congr'
        (Eventually.of_forall fun δ => ?_)
      show (1 - δ) * ∑' t, δ ^ t * g t = (1 - δ) * ∑' t, δ ^ t * 1 * g t
      simp only [mul_one]
    have : NeBot (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)) := right_nhdsWithin_Ioo_neBot one_pos
    have heq : (⨅ t, g t) = 0 := tendsto_nhds_unique hA' h1
    rw [heq] at hL
    exact hL
  · rintro hg0 v ⟨B, hB⟩
    exact abel_zero g v g_nonneg g_le_one hg0 B hB

end ReputationExit.LBTAux


open Filter Topology in
theorem solution (f : ℕ → ℝ) (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1) :
    (∀ v : ℕ → ℝ, (∃ B : ℝ, ∀ t, |v t| ≤ B) →
      Tendsto (fun δ : ℝ ↦
        (1 - δ) * ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
        (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0)) ↔
    Tendsto (fun t : ℕ => ∏ s ∈ Finset.range (t + 1), f s) atTop (nhds 0) :=
  ReputationExit.LBTAux.main f hf
