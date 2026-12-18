-- Prove2me | solution 1 for NatInvMeasMWU.proposition_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:39:39.444394+00:00
-- url     : https://prove2.me/submissions/421c307a-39d3-41c5-821e-cd5e56460bc0

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace P43Aux
open NatInvMeasMWU

/-- Window sums of an `n`-periodic sequence do not depend on the starting index. -/
theorem window_sum_periodic (c : ℕ → ℝ) (n : ℕ) (hc : ∀ t, c (t + n) = c t) (i : ℕ) :
    ∑ j ∈ Finset.range n, c (i + j) = ∑ j ∈ Finset.range n, c j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun j => c (i + j)) n
    have h2 := Finset.sum_range_succ' (fun j => c (i + j)) n
    have h3 : ∑ j ∈ Finset.range n, c (i + 1 + j) = ∑ j ∈ Finset.range n, c (i + (j + 1)) :=
      Finset.sum_congr rfl fun j _ => by ring_nf
    rw [h3]
    have h4 : c (i + n) = c i := hc i
    simp only [add_zero] at h2
    linarith

/-- Core: a point attracted to the periodic orbit of `z` has time average equal to the orbit
average. -/
theorem hasTimeAvg_of_attracted {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X → X) (hf : Continuous f) (O : X → ℝ) (hO : Continuous O)
    (n : ℕ) (hn : 0 < n) (z : X) (hz : f^[n] z = z) (y : X) (hy : AttractedTo f n z y) :
    HasTimeAvg f O y ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, O (f^[j] z)) := by
  set L := (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, O (f^[j] z) with hL
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hO.continuousOn
  have hM' : ∀ x, |O x| ≤ M := fun x => by simpa using hM x (Set.mem_univ x)
  set A : X → ℝ := fun w => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, O (f^[j] w) with hA
  have hAc : Continuous A :=
    continuous_const.mul (continuous_finsetSum _ fun j _ => hO.comp (hf.iterate j))
  -- A is constant on the orbit
  have hAorb : ∀ w ∈ periodicOrbit f n z, A w = L := by
    rintro w ⟨i, -, rfl⟩
    simp only [hA, hL]
    congr 1
    have := window_sum_periodic (fun t => O (f^[t] z)) n (fun t => by
      simp only [Function.iterate_add_apply, hz]) i
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Function.iterate_add_apply, add_comm]
  -- A(f^k y) → L
  have hAlim : Tendsto (fun k => A (f^[k] y)) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hV : IsOpen {w | dist (A w) L < ε} := isOpen_lt (hAc.dist continuous_const)
      continuous_const
    have hSV : periodicOrbit f n z ⊆ {w | dist (A w) L < ε} := fun w hw => by
      simp [hAorb w hw, hε]
    have := hy (hV.mem_nhdsSet.2 hSV)
    obtain ⟨K, hK⟩ := eventually_atTop.1 this
    exact ⟨K, fun k hk => hK k hk⟩
  have hces := hAlim.cesaro
  -- compare Cesàro averages of A ∘ f^k and O ∘ f^k
  set S : ℕ → ℝ := fun m => ∑ k ∈ Finset.range m, O (f^[k] y) with hS
  have hdiff : ∀ m, |∑ k ∈ Finset.range m, A (f^[k] y) - S m| ≤ 2 * n * M := by
    intro m
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have e1 : ∑ k ∈ Finset.range m, A (f^[k] y) =
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (S (m + j) - S j) := by
      simp only [hA, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hS]
      rw [add_comm m j, Finset.sum_range_add, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Function.iterate_add_apply]
    have hb1 : ∀ j, |S (m + j) - S m| ≤ j * M := by
      intro j
      simp only [hS]
      rw [Finset.sum_range_add, add_sub_cancel_left]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.range j, |O (f^[m + k] y)| ≤ ∑ k ∈ Finset.range j, M :=
            Finset.sum_le_sum fun k _ => hM' _
        _ = j * M := by simp
    have hb2 : ∀ j, |S j| ≤ j * M := by
      intro j
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.range j, |O (f^[k] y)| ≤ ∑ k ∈ Finset.range j, M :=
            Finset.sum_le_sum fun k _ => hM' _
        _ = j * M := by simp
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' y)
    have e2 : (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (S (m + j) - S j) - S m =
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ((S (m + j) - S m) - S j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
      ring
    rw [e1, e2, abs_mul, abs_inv, Nat.abs_cast]
    have : |∑ j ∈ Finset.range n, ((S (m + j) - S m) - S j)| ≤ ∑ j ∈ Finset.range n, (2 * n * M) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.1 hj).le
      calc |(S (m + j) - S m) - S j| ≤ |S (m + j) - S m| + |S j| := abs_sub _ _
        _ ≤ j * M + j * M := add_le_add (hb1 j) (hb2 j)
        _ ≤ 2 * n * M := by nlinarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    calc (n : ℝ)⁻¹ * |∑ j ∈ Finset.range n, ((S (m + j) - S m) - S j)|
        ≤ (n : ℝ)⁻¹ * (n * (2 * n * M)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 * n * M := by field_simp
  have hgap : Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * (∑ k ∈ Finset.range m, A (f^[k] y) - S m))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m : ℕ => (m : ℝ)⁻¹ * (2 * n * M)) (fun m => ?_) ?_
    · rw [norm_mul, norm_inv, Real.norm_natCast, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hdiff m) (by positivity)
    · simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 * n * M)
  have := hces.sub hgap
  rw [sub_zero] at this
  refine this.congr (fun m => ?_)
  simp only [timeAvg, hS]
  ring

end P43Aux

open NatInvMeasMWU P43Aux

theorem solution {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    (ν : Measure X) (f : X → X) (hf : Continuous f) (O : X → ℝ) (hO : Continuous O)
    (n : ℕ) (z : X) (hz : IsAttractingPeriodicPt f n z)
    (hattr : ∀ᵐ x ∂ν, AttractedTo f n z x) :
    ∀ᵐ x ∂ν, ∃ L : ℝ, (∀ j < n, HasTimeAvg f O (f^[j] z) L) ∧
      ∃ g : ℕ → ℝ, (∀ i, HasTimeAvg f O (f^[i] x) (g i)) ∧ Tendsto g atTop (𝓝 L) := by
  obtain ⟨hn, hfix, -⟩ := hz
  filter_upwards [hattr] with x hx
  refine ⟨(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, O (f^[j] z), fun j hj => ?_, fun _ =>
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, O (f^[j] z), fun i => ?_, tendsto_const_nhds⟩
  · -- orbit points are attracted (they stay on the orbit)
    apply hasTimeAvg_of_attracted f hf O hO n hn z hfix
    have hmem : ∀ k, f^[k] (f^[j] z) ∈ periodicOrbit f n z := by
      intro k
      refine ⟨(k + j) % n, Nat.mod_lt _ hn, ?_⟩
      rw [← Function.iterate_add_apply]
      conv_rhs => rw [← Nat.mod_add_div (k + j) n]
      rw [Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed hfix]
    exact (tendsto_principal.2 (Eventually.of_forall hmem)).mono_right principal_le_nhdsSet
  · apply hasTimeAvg_of_attracted f hf O hO n hn z hfix
    have : Tendsto (fun k => f^[k + i] x) atTop (𝓝ˢ (periodicOrbit f n z)) :=
      hx.comp (tendsto_add_atTop_nat i)
    refine this.congr (fun k => ?_)
    rw [Function.iterate_add_apply]
