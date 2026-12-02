-- Prove2me | solution 1 for UnknownLoads.Refined.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:03:37.362657+00:00
-- url     : https://prove2.me/submissions/20fa536e-26df-4d70-a60d-676a5833f0c5

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load
import Definitions.hex_8d.hex_66.Def_UnknownLoads_Refined_Construction
import Definitions.hex_58.hex_9f.Def_UnknownLoads_Refined_System
import Theorems.hex_e8.hex_f4.Thm_UnknownLoads_Refined_lemma_22
import Theorems.hex_e2.hex_3f.Thm_UnknownLoads_Refined_lemma_6
import Theorems.hex_e4.hex_0a.Thm_UnknownLoads_Coxian_relCompactLipLimits_of_asymp_lipschitz

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace UnknownLoads.Refined.P4b

open UnknownLoads.Refined

lemma tuo_shift {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (h : TendstoUniformlyOn F f atTop s) : TendstoUniformlyOn (fun k => F (k + 1)) f atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  exact (tendsto_add_atTop_nat 1).eventually (h ε hε)

lemma of_shift {T : ℝ} {x : ℕ → ℝ → ℕ → ℝ}
    (h : UnknownLoads.Coxian.RelCompactLipLimits (fun n => x (n + 1)) T) :
    IsRelCompactLip T x := by
  obtain ⟨h1, h2⟩ := h
  have hpos : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ k, 1 ≤ φ (k + 1) := by
    intro φ hφ k
    have := hφ (show 0 < k + 1 by omega)
    omega
  have hsm : ∀ φ : ℕ → ℕ, StrictMono φ → StrictMono (fun k => φ (k + 1) - 1) := by
    intro φ hφ a b hab
    have h1' := hφ (show a + 1 < b + 1 by omega)
    have := hpos φ hφ a
    simp only
    omega
  have he : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ k, φ (k + 1) - 1 + 1 = φ (k + 1) := by
    intro φ hφ k
    have := hpos φ hφ k
    omega
  refine ⟨fun φ hφ => ?_, fun φ hφ y hy => ?_⟩
  · obtain ⟨ψ, hψ, g, hg⟩ := h1 _ (hsm φ hφ)
    refine ⟨fun k => ψ k + 1, fun a b hab => Nat.succ_lt_succ (hψ hab), g, fun i => ?_⟩
    have := hg i
    simp only [he φ hφ] at this
    exact this
  · have hc : UnknownLoads.Coxian.RhoConverges
        (fun k => (fun n => x (n + 1)) ((fun k => φ (k + 1) - 1) k)) y T := by
      intro i
      simp only [he φ hφ]
      exact tuo_shift (hy i)
    exact h2 _ (hsm φ hφ) y hc

/-- Apply the generic compactness criterion to a shifted sequence. -/
lemma rc_of_bounds {T : ℝ} (hT : 0 ≤ T) {x : ℕ → ℝ → ℕ → ℝ}
    (hb : ∀ i, ∃ B : ℝ, ∀ n, 1 ≤ n → ∀ t ∈ Icc 0 T, |x n t i| ≤ B)
    (hl : ∀ i, ∃ L : ℝ, 0 ≤ L ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ n, 1 ≤ n → ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, |x n t i - x n t' i| ≤ L * |t - t'| + e n) :
    IsRelCompactLip T x := by
  apply of_shift
  apply UnknownLoads.Coxian.relCompactLipLimits_of_asymp_lipschitz
  · intro i
    obtain ⟨B, hB⟩ := hb i
    exact ⟨B, fun n t ht => hB (n + 1) (by omega) t ht⟩
  · intro i
    obtain ⟨L, hL, e, he, hle⟩ := hl i
    refine ⟨L, hL, fun ε hε => ?_⟩
    have hev := (tendsto_add_atTop_nat 1).eventually
      (he.eventually (Iic_mem_nhds hε))
    filter_upwards [hev] with n hn t ht t' ht'
    exact (hle (n + 1) (by omega) t ht t' ht').trans (by linarith [show e (n + 1) ≤ ε from hn])

end UnknownLoads.Refined.P4b

open UnknownLoads.Refined UnknownLoads.Refined.P4b in
theorem solution (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
    (sys : System D Ω P α) :
    ∀ᵐ ω ∂P,
      IsRelCompactLip D.T (fun n => sys.arr n ω) ∧
      IsRelCompactLip D.T (fun n => sys.dep n ω) ∧
      IsRelCompactLip D.T (fun n => sys.q n ω) := by
  have hcr0 : ∀ t ∈ Icc 0 D.T, 0 ≤ D.cumRate t := fun t ht =>
    intervalIntegral.integral_nonneg ht.1 (fun s hs => D.lam_nonneg s ⟨hs.1, hs.2.trans ht.2⟩)
  have hint : IntervalIntegrable D.lam volume 0 D.T := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le D.T_pos.le).2 ?_
    refine Measure.integrableOn_of_bounded (M := max D.C 0) measure_Icc_lt_top.ne
      D.lam_measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [D.lam_nonneg s hs, le_max_right D.C 0],
      (D.lam_le s hs).trans (le_max_left _ _)⟩
  have hcrT : ∀ t ∈ Icc 0 D.T, D.cumRate t ≤ D.cumRate D.T := by
    intro t ht
    unfold LoadData.cumRate
    have h1 : IntervalIntegrable D.lam volume 0 t :=
      hint.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le D.T_pos.le]; exact Icc_subset_Icc le_rfl ht.2)
    have h2 : IntervalIntegrable D.lam volume t D.T :=
      hint.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le D.T_pos.le]; exact Icc_subset_Icc ht.1 le_rfl)
    have h3 := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have : 0 ≤ ∫ s in t..D.T, D.lam s :=
      intervalIntegral.integral_nonneg ht.2 (fun s hs => D.lam_nonneg s ⟨ht.1.trans hs.1, hs.2⟩)
    linarith
  have h6c : ∀ᵐ ω ∂P, ∀ i : ℕ, ∀ γ ∈ Ico (0 : ℝ) (1 / 2), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ Icc 0 (D.mu * i * D.T),
        (n : ℝ) ^ γ * |((sys.N i).count ((n : ℝ) * t) ω : ℝ) / n - t| ≤ ε :=
    ae_all_iff.2 fun i => lemma_6 (sys.N i) (D.mu * i * D.T)
  filter_upwards [sys.init_space, sys.init_integral, sys.init_mult, sys.init_bound, sys.init_lim,
    sys.solves, lemma_6 (sys.N 0) (D.cumRate D.T), h6c]
    with ω hsp hint' hmul hbd hlim hsol h6bω h6cω
  have hinit : sys.InitAt ω :=
    fun n hn => ⟨hsp n hn, hint' n hn, hmul n hn, (hbd n hn).1, (hbd n hn).2⟩
  have h30a : ∀ i, Tendsto (fun n => sys.q n ω 0 i) atTop (𝓝 (sys.q0 i)) := by
    intro i
    refine (hlim i).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h0 := (hsol n hn).2.2.2.1 0 ⟨le_rfl, D.T_pos.le⟩ i
    have ha : sys.arrivalProc n ω (sys.q n ω) (sys.ℓ n ω) 0 i = 0 := by
      unfold Primitives.arrivalProc
      split_ifs
      · rfl
      · simp [Primitives.arrivals, LoadData.cumRate, (sys.N 0).zero]
    have hd : sys.departureProc n ω (sys.q n ω) 0 i = 0 := by
      unfold Primitives.departureProc
      split_ifs
      · rfl
      · simp [(sys.N i).zero]
    rw [h0, ha, hd]; ring
  have h0mem : (0 : ℝ) ∈ Ico (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have h30b : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 D.T,
      |(1 / (n : ℝ)) * (sys.arrivals n ω t : ℝ) - D.cumRate t| ≤ ε := by
    intro ε hε
    filter_upwards [h6bω 0 h0mem ε hε] with n hn t ht
    have := hn (D.cumRate t) ⟨hcr0 t ht, hcrT t ht⟩
    simpa [Primitives.arrivals, div_eq_inv_mul] using this
  have h30c : ∀ i : ℕ, 1 ≤ i → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ Icc 0 (D.mu * i * D.T),
        |(1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * t) ω : ℝ) - t| ≤ ε := by
    intro i _ ε hε
    filter_upwards [h6cω i 0 h0mem ε hε] with n hn t ht
    simpa [div_eq_inv_mul] using hn t ht
  have L := lemma_22 D sys ω hinit hsol h30a h30b h30c
  have hT := D.T_pos.le
  -- bounds for arr and dep from the Lipschitz property and the value 0 at t = 0
  have hAD : ∀ i, ∃ M > (0 : ℝ), ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∃ B : ℝ,
      ∀ n, 1 ≤ n → (∀ t ∈ Icc 0 D.T, |sys.arr n ω t i| ≤ B ∧ |sys.dep n ω t i| ≤ B) ∧
        ∀ t ∈ Icc 0 D.T, ∀ t' ∈ Icc 0 D.T,
          |sys.arr n ω t i - sys.arr n ω t' i| ≤ M * |t - t'| + e n ∧
          |sys.dep n ω t i - sys.dep n ω t' i| ≤ M * |t - t'| + e n := by
    intro i
    obtain ⟨M, hM, e, -, he, hL⟩ := L i
    obtain ⟨B0, hB0⟩ := he.bddAbove_range
    refine ⟨M, hM, e, he, M * D.T + B0, fun n hn => ⟨fun t ht => ?_, fun t ht t' ht' => ?_⟩⟩
    · obtain ⟨⟨-, ha0, ha⟩, ⟨-, hd0, hd⟩⟩ := hL n hn
      have h0 : (0 : ℝ) ∈ Icc 0 D.T := ⟨le_rfl, hT⟩
      have hen : e n ≤ B0 := hB0 ⟨n, rfl⟩
      have habs : M * |t - 0| ≤ M * D.T := by
        rw [sub_zero, abs_of_nonneg ht.1]; exact mul_le_mul_of_nonneg_left ht.2 hM.le
      have a1 : |sys.arr n ω t i - sys.arr n ω 0 i| ≤ M * |t - 0| + e n := ha 0 h0 t ht
      have d1 : |sys.dep n ω t i - sys.dep n ω 0 i| ≤ M * |t - 0| + e n := hd 0 h0 t ht
      have ha0' : sys.arr n ω 0 i = 0 := ha0
      have hd0' : sys.dep n ω 0 i = 0 := hd0
      rw [ha0', sub_zero] at a1
      rw [hd0', sub_zero] at d1
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨⟨-, -, ha⟩, ⟨-, -, hd⟩⟩ := hL n hn
      exact ⟨ha t' ht' t ht, hd t' ht' t ht⟩
  refine ⟨rc_of_bounds hT ?_ ?_, rc_of_bounds hT ?_ ?_, rc_of_bounds hT ?_ ?_⟩
  · intro i; obtain ⟨M, -, e, -, B, h⟩ := hAD i
    exact ⟨B, fun n hn t ht => ((h n hn).1 t ht).1⟩
  · intro i; obtain ⟨M, hM, e, he, B, h⟩ := hAD i
    exact ⟨M, hM.le, e, he, fun n hn t ht t' ht' => ((h n hn).2 t ht t' ht').1⟩
  · intro i; obtain ⟨M, -, e, -, B, h⟩ := hAD i
    exact ⟨B, fun n hn t ht => ((h n hn).1 t ht).2⟩
  · intro i; obtain ⟨M, hM, e, he, B, h⟩ := hAD i
    exact ⟨M, hM.le, e, he, fun n hn t ht t' ht' => ((h n hn).2 t ht t' ht').2⟩
  · intro i
    refine ⟨1, fun n hn t ht => ?_⟩
    have hQ := (hsol n hn).2.2.1 t ht
    rw [abs_le]; constructor <;> linarith [(hQ.2.1 i).1, (hQ.2.1 i).2]
  · intro i
    obtain ⟨M, hM, e, he, B, h⟩ := hAD i
    refine ⟨2 * M, by linarith, fun n => 2 * e n, by simpa using he.const_mul 2,
      fun n hn t ht t' ht' => ?_⟩
    have q1 := (hsol n hn).2.2.2.1 t ht i
    have q2 := (hsol n hn).2.2.2.1 t' ht' i
    obtain ⟨a, d⟩ := (h n hn).2 t ht t' ht'
    have e1 : sys.q n ω t i - sys.q n ω t' i =
        (sys.arr n ω t i - sys.arr n ω t' i) - (sys.dep n ω t i - sys.dep n ω t' i) := by
      simp only [System.arr, System.dep]; rw [q1, q2]; ring
    rw [e1]
    calc _ ≤ |sys.arr n ω t i - sys.arr n ω t' i| + |sys.dep n ω t i - sys.dep n ω t' i| :=
          abs_sub _ _
      _ ≤ 2 * M * |t - t'| + 2 * e n := by linarith
