-- Prove2me | solution 1 for PDASNewton.FunSpace.reduced_map_slant_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:50:24.178291+00:00
-- url     : https://prove2.me/submissions/b94f1837-04f3-4dec-8ea8-e868d7e11db3

import Mathlib
import Definitions.hex_56.hex_a2.Def_PDASNewton_FunSpace_Setting

open MeasureTheory Filter Topology
open scoped ENNReal
open PDASNewton.FunSpace

lemma pt_bound (δ y h : ℝ) :
    |max 0 (y + h) - max 0 y - gm δ (y + h) * h| ≤ (1 + |δ|) * |h| ∧
    (max 0 (y + h) - max 0 y - gm δ (y + h) * h ≠ 0 → 0 < |y| ∧ |y| ≤ |h|) := by
  unfold gm
  rcases lt_trichotomy (y + h) 0 with H | H | H
  · have h1 : ¬ (0 < y + h) := by linarith
    simp only [h1, if_false, H, if_true, zero_mul, sub_zero]
    rw [max_eq_left H.le]
    rcases le_or_gt y 0 with hy | hy
    · rw [max_eq_left hy]; simp; positivity
    · rw [max_eq_right hy.le]
      have hh : h < 0 := by linarith
      have e : |0 - y| = y := by rw [zero_sub, abs_neg, abs_of_pos hy]
      rw [e, abs_of_pos hy, abs_of_neg hh]
      refine ⟨?_, ?_⟩
      · nlinarith [abs_nonneg δ]
      · intro _; constructor <;> linarith
  · have h1 : ¬ (0 < y + h) := by linarith
    have h2 : ¬ (y + h < 0) := by linarith
    simp only [h1, h2, if_false]
    rw [H, max_self]
    have : h = -y := by linarith
    subst this
    rcases le_or_gt y 0 with hy | hy
    · rw [max_eq_left hy]
      refine ⟨?_, ?_⟩
      · rw [abs_neg]
        have : |δ * y| = |δ| * |y| := abs_mul _ _
        calc |0 - 0 - δ * -y| = |δ * y| := by ring_nf
          _ ≤ _ := by rw [this]; nlinarith [abs_nonneg δ, abs_nonneg y]
      · intro _; rw [abs_neg]
        refine ⟨?_, le_rfl⟩
        rcases eq_or_lt_of_le hy with h0 | h0
        · subst h0; simp at *
        · exact abs_pos.mpr h0.ne
    · rw [max_eq_right hy.le]
      refine ⟨?_, ?_⟩
      · have : |δ * y| = |δ| * |y| := abs_mul _ _
        rw [abs_neg]
        calc |0 - y - δ * -y| = |(δ - 1) * y| := by ring_nf
          _ = |δ - 1| * |y| := abs_mul _ _
          _ ≤ _ := by
            have := abs_sub δ 1
            simp at this
            nlinarith [abs_nonneg δ, abs_nonneg y]
      · intro _; rw [abs_neg]; exact ⟨abs_pos.mpr hy.ne', le_rfl⟩
  · simp only [H, if_true]
    rw [max_eq_right H.le]
    rcases le_or_gt y 0 with hy | hy
    · rw [max_eq_left hy]
      have hy' : y < 0 ∨ y = 0 := lt_or_eq_of_le hy
      rcases hy' with hy' | hy'
      · have : y + h - 0 - 1 * h = y := by ring
        rw [this]
        have hh : 0 < h := by linarith
        rw [abs_of_neg hy', abs_of_pos hh]
        refine ⟨by nlinarith [abs_nonneg δ], fun _ => ⟨by linarith, by linarith⟩⟩
      · subst hy'
        simp; positivity
    · rw [max_eq_right hy.le]
      have : y + h - y - 1 * h = 0 := by ring
      rw [this]; simp; positivity

lemma tail_small {α : Type*} [MeasurableSpace α] (μ : Measure α) (q : ℝ≥0∞) (hq : 1 ≤ q)
    (t : ℝ) (ht : 0 < t) (θ : ℝ≥0∞) (hθ : 0 < θ) :
    ∃ η : ℝ, 0 < η ∧ ∀ h : α → ℝ, AEStronglyMeasurable h μ → eLpNorm h q μ < ENNReal.ofReal η →
      μ {x | t ≤ |h x|} < θ := by
  by_cases hqt : q = ∞
  · refine ⟨t, ht, fun h hm hn => ?_⟩
    subst hqt
    have : ∀ᵐ x ∂μ, ‖h x‖ₑ ≤ eLpNorm h ⊤ μ := by
      have := enorm_ae_le_eLpNormEssSup h μ; simpa [eLpNorm_exponent_top] using this
    have h0 : μ {x | t ≤ |h x|} = 0 := by
      rw [← compl_mem_ae_iff]
      filter_upwards [this] with x hx
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]
      have : ‖h x‖ₑ < ENNReal.ofReal t := lt_of_le_of_lt hx hn
      rw [Real.enorm_eq_ofReal_abs] at this
      exact (ENNReal.ofReal_lt_ofReal_iff ht).1 this
    rw [h0]; exact hθ
  · have hq0 : q ≠ 0 := by
      intro h; rw [h] at hq; simp at hq
    have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
    set c : ℝ≥0∞ := (ENNReal.ofReal t)⁻¹ ^ q.toReal with hc
    have hcne : c ≠ ⊤ := by
      rw [hc]
      apply ENNReal.rpow_ne_top_of_nonneg hqr.le
      simpa using ht
    have h1 : Tendsto (fun η : ℝ => (ENNReal.ofReal η) ^ q.toReal) (𝓝 0) (𝓝 0) := by
      have h0 := ((ENNReal.continuous_rpow_const (y := q.toReal)).tendsto (ENNReal.ofReal 0)).comp
        (ENNReal.continuous_ofReal.tendsto 0)
      simp only [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hqr] at h0
      exact h0
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr hcne) (a := c)
    simp only [mul_zero] at h2
    have h3 := h2.eventually (gt_mem_nhds hθ)
    obtain ⟨e, he, hE⟩ := Metric.eventually_nhds_iff.1 h3
    refine ⟨e / 2, by positivity, fun h hm hn => ?_⟩
    have hlt := hE (y := e / 2) (by rw [Real.dist_eq]; rw [sub_zero, abs_of_pos (by positivity)]; linarith)
    have hsub : {x | t ≤ |h x|} = {x | ENNReal.ofReal t ≤ ‖h x‖ₑ} := by
      ext x
      simp only [Set.mem_setOf_eq, Real.enorm_eq_ofReal_abs]
      constructor
      · intro H; exact ENNReal.ofReal_le_ofReal H
      · intro H; exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 H
    rw [hsub]
    refine lt_of_le_of_lt ?_ hlt
    refine (meas_ge_le_mul_pow_eLpNorm_enorm μ hq0 hqt hm (by simpa using ht) (by simp)).trans ?_
    gcongr

theorem prop_ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p q : ℝ≥0∞) (hp : 1 ≤ p) (hpq : p < q) (δ : ℝ) :
    ∀ y : α → ℝ, MemLp y q μ → MaxSlantingAt μ p q δ y := by
  intro y hy ε hε
  have hq1 : 1 ≤ q := hp.trans hpq.le
  have hpt : p ≠ ⊤ := (hpq.trans_le le_top).ne
  have hp0 : p ≠ 0 := by intro h; rw [h] at hp; simp at hp
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  set κ : ℝ := 1 / p.toReal - 1 / q.toReal with hκdef
  have hκ : 0 < κ := by
    rw [hκdef]
    by_cases hqt : q = ⊤
    · subst hqt; simp; exact hpr
    · have : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hpt hqt).2 hpq
      have hq0 : 0 < q.toReal := hpr.trans this
      rw [sub_pos]; exact one_div_lt_one_div_of_lt hpr this
  set K : ℝ := 1 + |δ| with hK
  have hK0 : 0 < K := by positivity
  -- choose θ
  have hcont : Tendsto (fun x : ℝ≥0∞ => ENNReal.ofReal K * x ^ κ) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ≥0∞ => x ^ κ) (𝓝 0) (𝓝 0) := by
      have := (ENNReal.continuous_rpow_const (y := κ)).tendsto 0
      simpa [ENNReal.zero_rpow_of_pos hκ] using this
    have := ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal K)
    simpa using this
  have hev := hcont.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))
  obtain ⟨θ, hθ0, hθ⟩ := (ENNReal.nhds_zero_basis.mem_iff).1 hev
  have hθ2 : 0 < θ / 2 := ENNReal.half_pos hθ0.ne'
  -- choose t
  let S : ℕ → Set α := fun n => {x | 0 < |y x| ∧ |y x| < 1 / ((n : ℝ) + 1)}
  have hSmeas : ∀ n, NullMeasurableSet (S n) μ := by
    intro n
    have : S n = (fun x => |y x|) ⁻¹' Set.Ioo 0 (1 / ((n : ℝ) + 1)) := by
      ext x; simp [S]
    rw [this]
    exact (hy.1.aemeasurable.abs).nullMeasurableSet_preimage measurableSet_Ioo
  have hSanti : Antitone S := by
    intro m n hmn x hx
    refine ⟨hx.1, lt_of_lt_of_le hx.2 ?_⟩
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hSinter : (⋂ n, S n) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases h0 : 0 < |y x|
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
      exact ⟨n, fun H => absurd H.2 (not_lt.2 hn.le)⟩
    · exact ⟨0, fun H => h0 H.1⟩
  have hSt := tendsto_measure_iInter_atTop (μ := μ) hSmeas hSanti ⟨0, measure_ne_top _ _⟩
  rw [hSinter, measure_empty] at hSt
  obtain ⟨n, hn⟩ := (hSt.eventually (gt_mem_nhds hθ2)).exists
  set t : ℝ := 1 / ((n : ℝ) + 1) with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨η, hη0, hη⟩ := tail_small μ q hq1 t ht0 (θ / 2) hθ2
  refine ⟨η, hη0, fun h hh hhn => ?_⟩
  set E : Set α := S n ∪ {x | t ≤ |h x|} with hE
  have hμE : μ E < θ := by
    calc μ E ≤ μ (S n) + μ {x | t ≤ |h x|} := measure_union_le _ _
      _ < θ / 2 + θ / 2 := ENNReal.add_lt_add hn (hη h hh.1 hhn)
      _ = θ := ENNReal.add_halves θ
  have hpt_ : ∀ x, ‖max 0 (y x + h x) - max 0 (y x) - gm δ (y x + h x) * h x‖ ≤ K * ‖h x‖ := by
    intro x
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (pt_bound δ (y x) (h x)).1
  have hsupp : (fun x => max 0 (y x + h x) - max 0 (y x) - gm δ (y x + h x) * h x).support ⊆ E := by
    intro x hx
    have := (pt_bound δ (y x) (h x)).2 hx
    by_contra hxE
    simp only [hE, Set.mem_union, Set.mem_setOf_eq, not_or, not_le, S] at hxE
    exact hxE.1 ⟨this.1, lt_of_le_of_lt this.2 hxE.2⟩
  have step1 : eLpNorm (fun x => max 0 (y x + h x) - max 0 (y x) - gm δ (y x + h x) * h x) p μ
      ≤ ENNReal.ofReal K * eLpNorm h p (μ.restrict E) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
    calc _ ≤ eLpNorm (K • fun x => ‖h x‖) p (μ.restrict E) := by
            apply eLpNorm_mono_ae_real
            exact Filter.Eventually.of_forall (fun x => hpt_ x)
      _ = _ := by
            rw [eLpNorm_const_smul, eLpNorm_norm]
            simp [Real.enorm_eq_ofReal_abs, abs_of_pos hK0]
  have step2 : eLpNorm h p (μ.restrict E) ≤ eLpNorm h q μ * μ E ^ κ := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict E) hpq.le
      hh.1.restrict
    rw [Measure.restrict_apply_univ] at this
    exact this.trans (mul_le_mul_left (eLpNorm_restrict_le _ _ _ _) _)
  have step3 : ENNReal.ofReal K * μ E ^ κ ≤ ENNReal.ofReal ε := by
    have := hθ (show μ E ∈ Set.Iio θ from hμE)
    exact le_of_lt this
  calc _ ≤ ENNReal.ofReal K * (eLpNorm h q μ * μ E ^ κ) := step1.trans (by gcongr)
    _ = (ENNReal.ofReal K * μ E ^ κ) * eLpNorm h q μ := by ring
    _ ≤ _ := by gcongr


theorem solution {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 2 < q)
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (β : ℝ) (hβ : 0 < β) (C : Lp ℝ 2 μ →L[ℝ] Lp ℝ q μ)
    (hAC : ∀ y : Lp ℝ 2 μ, (A y : α → ℝ) =ᵐ[μ] fun x => C y x + β * y x)
    (f ψ : Lp ℝ 2 μ) (hf : MemLp (f : α → ℝ) q μ) (hψ : MemLp (ψ : α → ℝ) q μ)
    (y : Lp ℝ 2 μ) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ h : Lp ℝ 2 μ, ‖h‖ < η →
      eLpNorm (fun x =>
          max 0 ((C y x - f x + β * ψ x) + C h x) - max 0 (C y x - f x + β * ψ x) -
            gm 1 ((C y x - f x + β * ψ x) + C h x) * C h x) 2 μ ≤
        ENNReal.ofReal (ε * ‖h‖) := by
  intro ε hε
  have hw : MemLp (fun x => C y x - f x + β * ψ x) q μ :=
    ((Lp.memLp (C y)).sub hf).add (hψ.const_mul β)
  have hCn : 0 < ‖C‖ + 1 := by positivity
  obtain ⟨η', hη', H⟩ := prop_ μ 2 q (by norm_num) hq 1 _ hw (ε / (‖C‖ + 1)) (by positivity)
  refine ⟨η' / (‖C‖ + 1), by positivity, fun h hh => ?_⟩
  have hCh : ‖C h‖ ≤ (‖C‖ + 1) * ‖h‖ := by
    have := C.le_opNorm h
    nlinarith [norm_nonneg h, norm_nonneg C]
  have hlt : ‖C h‖ < η' := by
    have : (‖C‖ + 1) * ‖h‖ < (‖C‖ + 1) * (η' / (‖C‖ + 1)) := by gcongr
    rw [mul_div_cancel₀ _ hCn.ne'] at this
    linarith
  have hn : eLpNorm (⇑(C h)) q μ = ENNReal.ofReal ‖C h‖ := by
    rw [ofReal_norm_eq_enorm]; exact (Lp.enorm_def _).symm
  have := H (⇑(C h)) (Lp.memLp _) (by rw [hn]; exact (ENNReal.ofReal_lt_ofReal_iff hη').2 hlt)
  refine this.trans ?_
  rw [hn, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc ε / (‖C‖ + 1) * ‖C h‖ ≤ ε / (‖C‖ + 1) * ((‖C‖ + 1) * ‖h‖) := by gcongr
    _ = ε * ‖h‖ := by field_simp
