-- Prove2me | solution 1 for ReputationExit.lemma_B1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:52:54.691581+00:00
-- url     : https://prove2.me/submissions/1a3b5e85-038d-4c33-9a22-4bf6ed9ffec1

import Mathlib

set_option autoImplicit false

open Filter Set Topology

theorem solution (f v : ℕ → ℝ)
    (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, 0 ≤ v t ∧ |v t| ≤ B)
    (hlim : liminf f atTop < 1) :
    Tendsto (fun δ : ℝ ↦
      (1 - δ) * ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0) := by
  obtain ⟨B, hB0, hB⟩ := hv
  set P : ℕ → ℝ := fun t => ∏ s ∈ Finset.range (t + 1), f s with hPdef
  have hP0 : ∀ t, 0 ≤ P t := fun t => Finset.prod_nonneg (fun s _ => (hf s).1)
  have hP1 : ∀ t, P t ≤ 1 := fun t => Finset.prod_le_one (fun s _ => (hf s).1) (fun s _ => (hf s).2)
  have hPsucc : ∀ t, P (t + 1) = P t * f (t + 1) := fun t => by
    simp only [hPdef]; rw [Finset.prod_range_succ]
  have hPanti : Antitone P := by
    apply antitone_nat_of_succ_le
    intro t; rw [hPsucc]
    exact mul_le_of_le_one_right (hP0 t) (hf _).2
  -- a level `q < 1` crossed infinitely often
  set q := (liminf f atTop + 1) / 2 with hq
  have hq1 : q < 1 := by rw [hq]; linarith
  have hcob : IsCoboundedUnder (· ≥ ·) atTop f :=
    isCoboundedUnder_ge_of_le atTop (fun t => (hf t).2)
  have hfreq : ∃ᶠ t in atTop, f t < q :=
    frequently_lt_of_liminf_lt hcob (by rw [hq]; linarith)
  have hq0 : 0 ≤ q := by
    obtain ⟨t, ht⟩ := hfreq.exists
    exact le_trans (hf t).1 ht.le
  -- `P` is eventually below `q^m`
  have hPq : ∀ m : ℕ, ∃ T, P T ≤ q ^ m := by
    intro m
    induction m with
    | zero => exact ⟨0, by simpa using hP1 0⟩
    | succ m ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨t, hft, ht⟩ := (hfreq.and_eventually (eventually_gt_atTop T)).exists
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      refine ⟨t' + 1, ?_⟩
      rw [hPsucc, pow_succ]
      have := hPanti (show T ≤ t' by omega)
      exact mul_le_mul (this.trans hT) hft.le (hf _).1 (pow_nonneg hq0 _)
  have hPlim : ∀ ε > 0, ∃ T, ∀ t ≥ T, P t ≤ ε := by
    intro ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hq1
    obtain ⟨T, hT⟩ := hPq m
    exact ⟨T, fun t ht => (hPanti ht).trans (hT.trans hm.le)⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set ε' := ε / (2 * (B + 1)) with hε'
  have hε'pos : 0 < ε' := by positivity
  obtain ⟨T, hT⟩ := hPlim ε' hε'pos
  refine ⟨ε / (2 * (B + 1) * (T + 1)), by positivity, ?_⟩
  intro δ hδ hdist
  rw [Real.dist_eq, abs_lt] at hdist
  have hδ0 := hδ.1
  have hδ1 := hδ.2
  have h1δ : 0 < 1 - δ := by linarith
  have hsmall : 1 - δ < ε / (2 * (B + 1) * (T + 1)) := by linarith
  set g : ℕ → ℝ := fun t => δ ^ t * v t * P t with hg
  have hg0 : ∀ t, 0 ≤ g t := fun t =>
    mul_nonneg (mul_nonneg (pow_nonneg hδ0.le _) (hB t).1) (hP0 t)
  have hgle : ∀ t, g t ≤ B * δ ^ t := by
    intro t
    have hv' : v t ≤ B := (le_abs_self _).trans (hB t).2
    have := mul_le_mul hv' (hP1 t) (hP0 t) hB0
    calc g t = δ ^ t * (v t * P t) := by simp only [hg]; ring
      _ ≤ δ ^ t * (B * 1) := mul_le_mul_of_nonneg_left this (pow_nonneg hδ0.le _)
      _ = B * δ ^ t := by ring
  have hgeo : Summable (fun t : ℕ => δ ^ t) := summable_geometric_of_lt_one hδ0.le hδ1
  have hgs : Summable g := Summable.of_nonneg_of_le hg0 hgle (hgeo.mul_left B)
  have hsplit := hgs.sum_add_tsum_nat_add T
  have hfirst : ∑ t ∈ Finset.range T, g t ≤ B * T := by
    calc ∑ t ∈ Finset.range T, g t ≤ ∑ t ∈ Finset.range T, B := by
          apply Finset.sum_le_sum; intro t _
          exact (hgle t).trans (mul_le_of_le_one_right hB0 (pow_le_one₀ hδ0.le hδ1.le))
      _ = B * T := by simp [mul_comm]
  have hsecond : ∑' t, g (t + T) ≤ B * ε' / (1 - δ) := by
    have hle : ∀ t, g (t + T) ≤ B * ε' * δ ^ t := by
      intro t
      have hv' : v (t + T) ≤ B := (le_abs_self _).trans (hB _).2
      have hp := hT (t + T) (by omega)
      have hδp : δ ^ (t + T) ≤ δ ^ t := pow_le_pow_of_le_one hδ0.le hδ1.le (by omega)
      calc g (t + T) = δ ^ (t + T) * (v (t + T) * P (t + T)) := by simp only [hg]; ring
        _ ≤ δ ^ t * (B * ε') := mul_le_mul hδp (mul_le_mul hv' hp (hP0 _) hB0)
            (mul_nonneg ((hB _).1) (hP0 _)) (pow_nonneg hδ0.le _)
        _ = B * ε' * δ ^ t := by ring
    have hs2 : Summable (fun t => g (t + T)) := (summable_nat_add_iff T).mpr hgs
    calc ∑' t, g (t + T) ≤ ∑' t : ℕ, B * ε' * δ ^ t := hs2.tsum_le_tsum hle (hgeo.mul_left _)
      _ = B * ε' / (1 - δ) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hδ0.le hδ1]; ring
  have htot : ∑' t, g t ≤ B * T + B * ε' / (1 - δ) := by rw [← hsplit]; linarith
  have hnn : 0 ≤ ∑' t, g t := tsum_nonneg hg0
  have hval : (1 - δ) * ∑' t, g t ≤ (1 - δ) * (B * T) + B * ε' := by
    have := mul_le_mul_of_nonneg_left htot h1δ.le
    rw [mul_add, mul_div_cancel₀ _ h1δ.ne'] at this
    exact this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg h1δ.le hnn)]
  have e1 : (1 - δ) * (B * T) < ε / 2 := by
    have hBT : B * T ≤ (B + 1) * (T + 1) := by nlinarith
    calc (1 - δ) * (B * T) ≤ (1 - δ) * ((B + 1) * (T + 1)) := mul_le_mul_of_nonneg_left hBT h1δ.le
      _ < ε / (2 * (B + 1) * (T + 1)) * ((B + 1) * (T + 1)) := by
          apply mul_lt_mul_of_pos_right hsmall; positivity
      _ = ε / 2 := by field_simp
  have e2 : B * ε' < ε / 2 := by
    rw [hε']
    have : B * (ε / (2 * (B + 1))) = ε / 2 * (B / (B + 1)) := by field_simp
    rw [this]
    have : B / (B + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    nlinarith
  show (1 - δ) * ∑' t, g t < ε
  linarith
