-- Prove2me | solution 1 for EuclidSPAgg.proposition_2_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:23:36.932466+00:00
-- url     : https://prove2.me/submissions/3359dc6f-5e13-47a1-99d7-0cf233fb1723

import Mathlib
import Definitions.hex_bc.hex_70.Def_SuperPolyak_solutionSet
import Definitions.hex_82.hex_76.Def_RBMSensitivity_E
open RBMSensitivity (E)
open Filter Topology

lemma EuclidSPAgg_aux_key {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a p c : V)
    (h : ‖a - p‖ ≤ ‖a - c‖) :
    inner ℝ a c - ‖c‖ ^ 2 / 2 ≤ inner ℝ a p - ‖p‖ ^ 2 / 2 := by
  have h2 : ‖a - p‖ ^ 2 ≤ ‖a - c‖ ^ 2 := by gcongr
  rw [norm_sub_sq_real, norm_sub_sq_real] at h2; linarith

lemma EuclidSPAgg_aux_closed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : V → V) (hSP : ∀ a b : V, ‖a - T a‖ ≤ ‖a - T b‖) : IsClosed (Set.range T) := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  refine ⟨y, ?_⟩
  have : ‖y - T y‖ ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [Metric.mem_closure_iff] at hy
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hy ε hε
    have := hSP y b
    rw [dist_eq_norm] at hb
    linarith
  have h0 : ‖y - T y‖ = 0 := le_antisymm this (norm_nonneg _)
  rw [norm_eq_zero, sub_eq_zero] at h0
  exact h0.symm

lemma EuclidSPAgg_aux_convex {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (T : V → V) (hT : Continuous T) (hSP : ∀ a b : V, ‖a - T a‖ ≤ ‖a - T b‖) :
    Convex ℝ (Set.range T) := by
  have hcl := EuclidSPAgg_aux_closed T hSP
  rintro _ ⟨b1, rfl⟩ _ ⟨b2, rfl⟩ l m hl hm hlm
  set y := l • T b1 + m • T b2 with hy
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  set φ : V → ℝ := fun x => inner ℝ x (T x) - ‖T x‖ ^ 2 / 2 with hφ
  set g : V → ℝ := fun x => φ x - inner ℝ x y + (ε / 2) * ‖x‖ with hg
  set K : ℝ := l * (‖T b1‖ ^ 2 / 2) + m * (‖T b2‖ ^ 2 / 2) with hK
  have hlow : ∀ x, (ε / 2) * ‖x‖ + (-K) ≤ g x := by
    intro x
    have h1 := EuclidSPAgg_aux_key x (T x) (T b1) (hSP x b1)
    have h2 := EuclidSPAgg_aux_key x (T x) (T b2) (hSP x b2)
    have h3 : inner ℝ x y = l * inner ℝ x (T b1) + m * inner ℝ x (T b2) := by
      rw [hy, inner_add_right, inner_smul_right, inner_smul_right]
    have h4 : φ x = l * φ x + m * φ x := by rw [← add_mul, hlm, one_mul]
    have h5 := mul_le_mul_of_nonneg_left h1 hl
    have h6 := mul_le_mul_of_nonneg_left h2 hm
    simp only [hg, hK]
    rw [h3, h4]
    simp only [hφ]
    linarith
  have hgc : Continuous g := by
    simp only [hg, hφ]; fun_prop
  have hco : Tendsto g (cocompact V) atTop := by
    refine tendsto_atTop_mono hlow ?_
    exact tendsto_atTop_add_const_right _ _
      (tendsto_norm_cocompact_atTop.const_mul_atTop (by positivity))
  obtain ⟨x0, hx0⟩ := hgc.exists_forall_le hco
  have hstep : ∀ h : V, -(ε / 2) * ‖h‖ ≤ inner ℝ h (T (x0 + h) - y) := by
    intro h
    have h1 := EuclidSPAgg_aux_key x0 (T x0) (T (x0 + h)) (hSP x0 (x0 + h))
    have h2 := hx0 (x0 + h)
    have h3 : ‖x0 + h‖ ≤ ‖x0‖ + ‖h‖ := norm_add_le _ _
    simp only [hg, hφ] at h2
    rw [inner_sub_right]
    rw [inner_add_left, inner_add_left] at h2
    nlinarith
  set v := T x0 - y with hv
  have hlim : Tendsto (fun t : ℝ => inner ℝ (-v) (T (x0 + t • (-v)) - y)) (𝓝[>] 0)
      (𝓝 (inner ℝ (-v) (T (x0 + (0:ℝ) • (-v)) - y))) := by
    have : Continuous (fun t : ℝ => inner ℝ (-v) (T (x0 + t • (-v)) - y)) := by fun_prop
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hge : -(ε / 2) * ‖v‖ ≤ inner ℝ (-v) (T (x0 + (0:ℝ) • (-v)) - y) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0:ℝ) < t := ht
    have := hstep (t • (-v))
    rw [inner_smul_left, norm_smul, norm_neg, Real.norm_of_nonneg ht'.le] at this
    simp only [conj_trivial] at this
    have h' : t * (-(ε / 2) * ‖v‖) ≤ t * inner ℝ (-v) (T (x0 + t • (-v)) - y) := by linarith
    exact le_of_mul_le_mul_left h' ht'
  rw [zero_smul, add_zero, ← hv, inner_neg_left, real_inner_self_eq_norm_sq] at hge
  refine ⟨T x0, ⟨x0, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, ← hv]
  have hvn := norm_nonneg v
  by_contra hcon
  push Not at hcon
  nlinarith

theorem solution {d : ℕ} (hd : 1 ≤ d) (T : E d → E d) (hT : Continuous T)
    (hSP : ∀ a b : E d, ‖a - T a‖ ≤ ‖a - T b‖) :
    IsClosed (Set.range T) ∧ Convex ℝ (Set.range T) ∧
      ∀ a : E d, SuperPolyak.nearestPoints (Set.range T) a = {T a} := by
  have hcv := EuclidSPAgg_aux_convex T hT hSP
  refine ⟨EuclidSPAgg_aux_closed T hSP, hcv, ?_⟩
  intro a
  ext z
  simp only [SuperPolyak.nearestPoints, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz, hmin⟩
    have h1 := hmin (T a) ⟨a, rfl⟩
    have hmid : (1/2 : ℝ) • z + (1/2 : ℝ) • T a ∈ Set.range T :=
      hcv hz ⟨a, rfl⟩ (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨b, hb⟩ := hmid
    have h2 := hSP a b
    rw [hb] at h2
    have h3 : ‖T a - a‖ = ‖a - T a‖ := norm_sub_rev _ _
    have h4 : ‖z - a‖ = ‖a - z‖ := norm_sub_rev _ _
    have e1 : a - ((1/2 : ℝ) • z + (1/2 : ℝ) • T a) = (1/2 : ℝ) • ((a - z) + (a - T a)) := by
      module
    have e2 : z - T a = (a - T a) - (a - z) := by abel
    have hp := parallelogram_law_with_norm ℝ (a - z) (a - T a)
    have h5 : ‖a - ((1/2 : ℝ) • z + (1/2 : ℝ) • T a)‖ = (1/2) * ‖(a - z) + (a - T a)‖ := by
      rw [e1, norm_smul]; norm_num
    have h6 : ‖(a - z) - (a - T a)‖ = ‖z - T a‖ := by rw [e2, norm_sub_rev]
    rw [h6] at hp
    have hz0 : ‖z - T a‖ = 0 := by
      have := norm_nonneg (z - T a)
      have := norm_nonneg (a - T a)
      have := norm_nonneg ((a - z) + (a - T a))
      have := norm_nonneg (a - z)
      have q1 : ‖a - z‖ ^ 2 ≤ ‖a - T a‖ ^ 2 := by gcongr; linarith
      have q2 : (2 * ‖a - T a‖) ^ 2 ≤ ‖(a - z) + (a - T a)‖ ^ 2 := by gcongr; linarith
      have q3 : ‖z - T a‖ ^ 2 ≤ 0 := by nlinarith
      nlinarith
    rwa [norm_eq_zero, sub_eq_zero] at hz0
  · rintro rfl
    refine ⟨⟨a, rfl⟩, ?_⟩
    rintro _ ⟨b, rfl⟩
    have := hSP a b
    rwa [norm_sub_rev, norm_sub_rev (T b)]
