-- Prove2me | solution 1 for ReputationExit.lemma_B1_signed_payoffs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:32:56.705206+00:00
-- url     : https://prove2.me/submissions/42e10191-5d4d-4219-8874-0009a4d029f3

import Theorems.hex_ee.hex_b1.Thm_ReputationExit_no_exit_normalized_payoff_limit
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

set_option autoImplicit false



namespace ReputationExit.LBSAux

open Filter Topology ReputationExit

theorem main (f v : ℕ → ℝ) (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∃ B : ℝ, ∀ t, |v t| ≤ B)
    (hlim : liminf f atTop < 1) :
    Tendsto (fun δ : ℝ ↦
      (1 - δ) * ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0) := by
  obtain ⟨B, hB⟩ := hv
  set g : ℕ → ℝ := fun t => ∏ s ∈ Finset.range (t + 1), f s with hg
  have g_nonneg : ∀ t, 0 ≤ g t := fun t => Finset.prod_nonneg fun s _ => (hf s).1
  have g_le_one : ∀ t, g t ≤ 1 := fun t =>
    Finset.prod_le_one (fun s _ => (hf s).1) (fun s _ => (hf s).2)
  have g_succ : ∀ t, g (t + 1) = g t * f (t + 1) := fun t => by
    simp only [hg]; rw [Finset.prod_range_succ]
  have g_anti : Antitone g := antitone_nat_of_succ_le fun t => by
    rw [g_succ]; exact mul_le_of_le_one_right (g_nonneg t) (hf _).2
  have hbdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨t, rfl⟩; exact g_nonneg t⟩
  have hL := tendsto_atTop_ciInf g_anti hbdd
  have hL0 : 0 ≤ ⨅ t, g t := le_ciInf g_nonneg
  have hLg : ∀ t, (⨅ t, g t) ≤ g t := fun t => ciInf_le hbdd t
  obtain ⟨r, hr1, hr2⟩ : ∃ r, liminf f atTop < r ∧ r < 1 :=
    ⟨(liminf f atTop + 1) / 2, by linarith, by linarith⟩
  have hfreq : ∃ᶠ t in atTop, f t < r :=
    frequently_lt_of_liminf_lt
      (isCoboundedUnder_ge_of_eventually_le atTop (Eventually.of_forall fun t => (hf t).2)) hr1
  have hr0 : 0 < r := by
    obtain ⟨t, ht⟩ := hfreq.exists
    linarith [(hf t).1]
  have hLz : (⨅ t, g t) = 0 := by
    by_contra hne
    have hLpos : 0 < ⨅ t, g t := lt_of_le_of_ne hL0 (Ne.symm hne)
    have hlt : (⨅ t, g t) < (⨅ t, g t) / r := by
      rw [lt_div_iff₀ hr0]; nlinarith
    have hev : ∀ᶠ t in atTop, g t < (⨅ t, g t) / r := hL (Iio_mem_nhds hlt)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨t, ht, hft⟩ := (frequently_atTop.1 hfreq) (N + 1)
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have h1 := hN t' (by omega)
    have h2 := hLg (t' + 1)
    rw [g_succ] at h2
    have h3 : g t' * f (t' + 1) ≤ g t' * r := mul_le_mul_of_nonneg_left hft.le (g_nonneg t')
    have h4 : g t' * r < ⨅ t, g t := by rwa [lt_div_iff₀ hr0] at h1
    linarith
  have hg0 : Tendsto g atTop (𝓝 0) := hLz ▸ hL
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hvg : Tendsto (fun t => v t * g t) atTop (𝓝 0) := by
    have hBg : Tendsto (fun t => B * g t) atTop (𝓝 0) := by simpa using hg0.const_mul B
    refine squeeze_zero_norm (fun t => ?_) hBg
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (g_nonneg t)]
    exact mul_le_mul_of_nonneg_right (hB t) (g_nonneg t)
  have hbound : ∀ t, |v t * g t| ≤ B := fun t => by
    rw [abs_mul, abs_of_nonneg (g_nonneg t)]
    calc |v t| * g t ≤ |v t| * 1 := mul_le_mul_of_nonneg_left (g_le_one t) (abs_nonneg _)
      _ = |v t| := mul_one _
      _ ≤ B := hB t
  have hA := no_exit_normalized_payoff_limit (fun t => v t * g t) B 0 hbound (Filter.Tendsto.cesaro hvg)
  refine (hA.mono_left (nhdsWithin_mono _ Set.Ioo_subset_Iio_self)).congr' (Eventually.of_forall fun δ => ?_)
  show (1 - δ) * ∑' t, δ ^ t * (v t * g t) = (1 - δ) * ∑' t, δ ^ t * v t * g t
  congr 1
  exact tsum_congr fun t => by rw [mul_assoc]

end ReputationExit.LBSAux


open Filter Topology in
theorem solution (f v : ℕ → ℝ) (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∃ B : ℝ, ∀ t, |v t| ≤ B)
    (hlim : liminf f atTop < 1) :
    Tendsto (fun δ : ℝ ↦
      (1 - δ) * ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0) :=
  ReputationExit.LBSAux.main f v hf hv hlim
