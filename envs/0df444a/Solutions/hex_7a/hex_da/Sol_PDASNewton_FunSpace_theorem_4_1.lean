-- Prove2me | solution 1 for PDASNewton.FunSpace.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:58:14.320551+00:00
-- url     : https://prove2.me/submissions/c54ac17d-8249-4a70-908c-63013e325590

import Mathlib
import Definitions.hex_56.hex_a2.Def_PDASNewton_FunSpace_Setting

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace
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

theorem red_map {α : Type*} [MeasurableSpace α] {μ : Measure α}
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

section Pm
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

noncomputable def Pm (S : Set α) (hS : MeasurableSet S) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun v => ((Lp.memLp v).indicator hS).toLp _
      map_add' := by
        intro u v
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_add u v] with x hx
        by_cases h : x ∈ S
        · simp only [Set.indicator_of_mem h, Pi.add_apply]; exact hx
        · simp [Set.indicator_of_notMem h]
      map_smul' := by
        intro c v
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_smul c v] with x hx
        by_cases h : x ∈ S
        · simp only [Set.indicator_of_mem h, Pi.smul_apply, smul_eq_mul]; exact hx
        · simp [Set.indicator_of_notMem h] }
    1 (by
      intro v
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) (eLpNorm_indicator_le _))

lemma Pm_coeFn (S : Set α) (hS : MeasurableSet S) (v : Lp ℝ 2 μ) :
    ⇑(Pm (μ := μ) S hS v) =ᵐ[μ] S.indicator v := by
  show ⇑(((Lp.memLp v).indicator hS).toLp _) =ᵐ[μ] _
  exact MemLp.coeFn_toLp _

lemma Pm_idem (S : Set α) (hS : MeasurableSet S) (v : Lp ℝ 2 μ) :
    Pm S hS (Pm S hS v) = Pm S hS v := by
  classical
  apply Lp.ext
  have h1 := Pm_coeFn S hS (Pm S hS v)
  have h2 := Pm_coeFn S hS v
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1]
  by_cases h : x ∈ S
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, hx2, Set.indicator_of_notMem h]

lemma Pm_self_adj (S : Set α) (hS : MeasurableSet S) (u v : Lp ℝ 2 μ) :
    ⟪Pm S hS u, v⟫ = ⟪u, Pm S hS v⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Pm_coeFn S hS u, Pm_coeFn S hS v] with x h1 h2
  rw [h1, h2]
  by_cases h : x ∈ S <;> simp [h]
end Pm

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma hilbert_key (A : E →L[ℝ] E) (γ β : ℝ) (hγ : 0 < γ) (hβ : 0 < β)
    (hco : ∀ v, γ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫) :
    ∃ M : ℝ, ∀ P : E →L[ℝ] E, (∀ v, P (P v) = P v) → (∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫) →
      ∀ g : E, (∃! h : E, β • (h - P h) + P (A h) = g) ∧
        ∀ h : E, β • (h - P h) + P (A h) = g → ‖h‖ ≤ M * ‖g‖ := by
  refine ⟨(1 + ‖A‖ / β) / γ + 1 / β, fun P hP2 hPs g => ?_⟩
  have F1 : ∀ v, P (v - P v) = 0 := by intro v; rw [map_sub, hP2, sub_self]
  have F3 : ∀ u v, ⟪P u, v - P v⟫ = 0 := by
    intro u v; rw [hPs, F1, inner_zero_right]
  have hnorm : ∀ v, ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖v - P v‖ ^ 2 := by
    intro v
    have := norm_add_sq_real (P v) (v - P v)
    rw [F3, add_sub_cancel] at this
    linarith
  have hQle : ∀ v, ‖v - P v‖ ≤ ‖v‖ := by
    intro v
    apply le_of_sq_le_sq _ (norm_nonneg _)
    nlinarith [hnorm v, sq_nonneg ‖P v‖]
  -- consequences of the equation
  have eqQ : ∀ g h : E, β • (h - P h) + P (A h) = g → β • (h - P h) = g - P g := by
    intro g h hh
    rw [← hh]
    simp only [map_add, map_smul, F1, hP2, smul_zero, zero_add]
    abel
  have eqP : ∀ g h : E, β • (h - P h) + P (A h) = g → P (A h) = P g := by
    intro g h hh
    rw [← hh]
    simp only [map_add, map_smul, F1, hP2, smul_zero, zero_add]
  have bound : ∀ g h : E, β • (h - P h) + P (A h) = g →
      ‖h‖ ≤ ((1 + ‖A‖ / β) / γ + 1 / β) * ‖g‖ := by
    intro g h hh
    have hq := eqQ g h hh
    have hp := eqP g h hh
    have hQn : ‖h - P h‖ ≤ ‖g‖ / β := by
      rw [le_div_iff₀ hβ]
      have : ‖β • (h - P h)‖ = β * ‖h - P h‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
      rw [mul_comm, ← this, hq]; exact hQle g
    set u := P h with hu
    have hcoer := hco u
    have hAu : ⟪A u, u⟫ = ⟪g, u⟫ - ⟪A (h - P h), u⟫ := by
      have : u = h - (h - P h) := by rw [hu]; abel
      have h1 : ⟪A u, u⟫ = ⟪A h, u⟫ - ⟪A (h - P h), u⟫ := by
        conv_lhs => rw [this, map_sub, inner_sub_left]
        rw [← this]
      rw [h1]
      congr 1
      rw [hu, ← hPs, hp, hPs]
    have hg : ⟪g, u⟫ ≤ ‖g‖ * ‖u‖ := real_inner_le_norm _ _
    have hAq : ⟪A (h - P h), u⟫ ≥ - (‖A‖ * (‖g‖ / β) * ‖u‖) := by
      have h1 : |⟪A (h - P h), u⟫| ≤ ‖A (h - P h)‖ * ‖u‖ := abs_real_inner_le_norm _ _
      have h2 : ‖A (h - P h)‖ ≤ ‖A‖ * (‖g‖ / β) :=
        (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hQn (norm_nonneg _))
      have h3 := neg_abs_le ⟪A (h - P h), u⟫
      nlinarith [norm_nonneg u, abs_nonneg ⟪A (h - P h), u⟫]
    have hu_le : ‖u‖ ≤ (1 + ‖A‖ / β) / γ * ‖g‖ := by
      by_cases h0 : ‖u‖ = 0
      · rw [h0]; positivity
      · have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have : γ * ‖u‖ ^ 2 ≤ (‖g‖ + ‖A‖ * (‖g‖ / β)) * ‖u‖ := by nlinarith
        have h4 : γ * ‖u‖ ≤ ‖g‖ + ‖A‖ * (‖g‖ / β) := by
          by_contra hc; push_neg at hc; nlinarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
        have : (1 + ‖A‖ / β) * ‖g‖ = ‖g‖ + ‖A‖ * (‖g‖ / β) := by ring
        nlinarith
    have hh' : h = u + (h - P h) := by rw [hu]; abel
    calc ‖h‖ = ‖u + (h - P h)‖ := by rw [← hh']
      _ ≤ ‖u‖ + ‖h - P h‖ := norm_add_le _ _
      _ ≤ (1 + ‖A‖ / β) / γ * ‖g‖ + ‖g‖ / β := add_le_add hu_le hQn
      _ = _ := by ring
  refine ⟨?_, fun h hh => bound g h hh⟩
  -- existence via Lax-Milgram
  have hT : IsCoercive ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp
      (P.comp (A.comp P) + β • (ContinuousLinearMap.id ℝ E - P))) := by
    refine ⟨min γ β, lt_min hγ hβ, fun v => ?_⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply]
    rw [inner_add_left, hPs, inner_smul_left]
    have h2 : ⟪v - P v, v⟫ = ‖v - P v‖ ^ 2 := by
      have : ⟪v - P v, v⟫ = ⟪v - P v, P v⟫ + ⟪v - P v, v - P v⟫ := by
        rw [← inner_add_right]; congr 1; abel
      rw [this, real_inner_comm, F3, real_inner_self_eq_norm_sq]; ring
    simp only [conj_trivial]
    rw [h2]
    have := hco (P v)
    have hn := hnorm v
    have a1 : min γ β ≤ γ := min_le_left _ _
    have a2 : min γ β ≤ β := min_le_right _ _
    nlinarith [sq_nonneg ‖P v‖, sq_nonneg ‖v - P v‖, mul_le_mul_of_nonneg_right a1 (sq_nonneg ‖P v‖),
      mul_le_mul_of_nonneg_right a2 (sq_nonneg ‖v - P v‖)]
  set L := hT.continuousLinearEquivOfBilin with hL
  have hLT : ∀ u, L u = P (A (P u)) + β • (u - P u) := by
    intro u
    apply ext_inner_right ℝ
    intro w
    rw [hL, hT.continuousLinearEquivOfBilin_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply]
  set r : E := P g - P (A (β⁻¹ • (g - P g))) with hr
  obtain ⟨u, hu⟩ : ∃ u, L u = r := ⟨L.symm r, L.apply_symm_apply r⟩
  rw [hLT] at hu
  have hPr : P r = r := by rw [hr, map_sub, hP2, hP2]
  have hQu : u - P u = 0 := by
    have h1 : β • (u - P u) = r - P r := by
      rw [← hu]
      simp only [map_add, map_smul, F1, hP2, smul_zero, zero_add]
      abel
    rw [hPr, sub_self] at h1
    rcases smul_eq_zero.1 h1 with h | h
    · exact absurd h hβ.ne'
    · exact h
  have hPu : P u = u := (sub_eq_zero.1 hQu).symm
  rw [hQu, smul_zero, add_zero, hPu] at hu
  have h0eq : β • ((u + β⁻¹ • (g - P g)) - P (u + β⁻¹ • (g - P g))) + P (A (u + β⁻¹ • (g - P g))) = g := by
    show β • _ + P (A _) = g
    have e1 : u + β⁻¹ • (g - P g) - P (u + β⁻¹ • (g - P g)) = β⁻¹ • (g - P g) := by
      simp only [map_add, map_smul, F1, hP2, hPu]
      simp
    have e2 : P (A (u + β⁻¹ • (g - P g))) = P g := by
      rw [map_add, map_add, hu, hr]
      abel
    rw [e1, e2, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
    abel
  refine ⟨u + β⁻¹ • (g - P g), h0eq, fun y hy => ?_⟩
  have := bound 0 (y - (u + β⁻¹ • (g - P g))) (by
    have : β • ((y - (u + β⁻¹ • (g - P g))) - P (y - (u + β⁻¹ • (g - P g)))) +
        P (A (y - (u + β⁻¹ • (g - P g)))) =
        (β • (y - P y) + P (A y)) - (β • ((u + β⁻¹ • (g - P g)) - P (u + β⁻¹ • (g - P g))) +
        P (A (u + β⁻¹ • (g - P g)))) := by
      simp only [map_sub, smul_sub]; abel
    rw [this, hy, h0eq, sub_self])
  rw [norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
end

theorem GF_inv {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 2 < q)
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hA_sa : ∀ u v : Lp ℝ 2 μ, inner ℝ (A u) v = inner ℝ u (A v))
    (γ : ℝ) (hγ : 0 < γ) (hH1 : ∀ y : Lp ℝ 2 μ, γ * ‖y‖ ^ 2 ≤ inner ℝ (A y) y)
    (β : ℝ) (hβ : 0 < β) (C : Lp ℝ 2 μ →L[ℝ] Lp ℝ q μ)
    (hAC : ∀ y : Lp ℝ 2 μ, (A y : α → ℝ) =ᵐ[μ] fun x => C y x + β * y x)
    (f ψ : Lp ℝ 2 μ) (hf : MemLp (f : α → ℝ) q μ) (hψ : MemLp (ψ : α → ℝ) q μ) :
    ∃ M : ℝ, ∀ z g : Lp ℝ 2 μ,
      (∃! h : Lp ℝ 2 μ,
        ∀ᵐ x ∂μ, β * h x + gm 1 (C z x - f x + β * ψ x) * C h x = g x) ∧
      ∀ h : Lp ℝ 2 μ,
        (∀ᵐ x ∂μ, β * h x + gm 1 (C z x - f x + β * ψ x) * C h x = g x) →
        ‖h‖ ≤ M * ‖g‖ := by
  obtain ⟨M, hM⟩ := hilbert_key A γ β hγ hβ (fun v => hH1 v)
  refine ⟨M, fun z g => ?_⟩
  have hwm : Measurable (fun x => (C z : α → ℝ) x - (f : α → ℝ) x + β * (ψ : α → ℝ) x) :=
    (((Lp.stronglyMeasurable _).measurable.sub (Lp.stronglyMeasurable _).measurable).add
      ((Lp.stronglyMeasurable _).measurable.const_mul β))
  set S : Set α := {x | 0 ≤ (C z : α → ℝ) x - (f : α → ℝ) x + β * (ψ : α → ℝ) x} with hSdef
  have hS : MeasurableSet S := measurableSet_le measurable_const hwm
  have key : ∀ h : Lp ℝ 2 μ,
      (∀ᵐ x ∂μ, β * h x + gm 1 (C z x - f x + β * ψ x) * C h x = g x) ↔
      (β • (h - Pm S hS h) + Pm S hS (A h) = g) := by
    intro h
    have hcoe : ⇑(β • (h - Pm S hS h) + Pm S hS (A h)) =ᵐ[μ]
        fun x => β * h x + gm 1 (C z x - f x + β * ψ x) * C h x := by
      filter_upwards [Lp.coeFn_add (β • (h - Pm S hS h)) (Pm S hS (A h)),
        Lp.coeFn_smul β (h - Pm S hS h), Lp.coeFn_sub h (Pm S hS h), Pm_coeFn S hS h,
        Pm_coeFn S hS (A h), hAC h] with x h1 h2 h3 h4 h5 h6
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, smul_eq_mul]
      by_cases hx : x ∈ S
      · have : 0 ≤ (C z : α → ℝ) x - (f : α → ℝ) x + β * (ψ : α → ℝ) x := hx
        have hg : gm 1 (C z x - f x + β * ψ x) = 1 := by
          unfold gm
          rcases this.lt_or_eq with h | h
          · simp [h]
          · rw [← h]; simp
        rw [hg, Set.indicator_of_mem hx, Set.indicator_of_mem hx, h6]; ring
      · have : (C z : α → ℝ) x - (f : α → ℝ) x + β * (ψ : α → ℝ) x < 0 := by
          simpa [hSdef] using hx
        have hg : gm 1 (C z x - f x + β * ψ x) = 0 := by
          unfold gm
          simp [this, not_lt.2 this.le]
        rw [hg, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; ring
    constructor
    · intro hh
      apply Lp.ext
      filter_upwards [hcoe, hh] with x h1 h2
      rw [h1, h2]
    · intro hh
      filter_upwards [hcoe, (Lp.ext_iff.1 hh)] with x h1 h2
      rw [← h1, h2]
  have H := hM (Pm S hS) (Pm_idem S hS) (Pm_self_adj S hS) g
  refine ⟨?_, fun h hh => H.2 h ((key h).1 hh)⟩
  obtain ⟨h, hh, hu⟩ := H.1
  exact ⟨h, (key h).2 hh, fun y hy => hu y ((key y).1 hy)⟩

lemma pw (β : ℝ) (hβ : 0 < β) (cy cs cp yk yp ys ps fx lamp lams lamk : ℝ)
    (hlamk : lamk = fx - (cy + β * yk))
    (hlams : lams = fx - (cs + β * ys))
    (hlams2 : lams - max 0 (lams + β * (ys - ps)) = 0)
    (hst : cp + β * yp + lamp = fx)
    (hb : 0 < lamk + β * (yk - ps) → yp = ps)
    (hc : lamk + β * (yk - ps) ≤ 0 → lamp = 0) :
    β * (yp - ys) + gm 1 (cy - fx + β * ps) * (cp - cs) =
      -(max 0 ((cs - fx + β * ps) + (cy - cs)) - max 0 (cs - fx + β * ps) -
        gm 1 ((cs - fx + β * ps) + (cy - cs)) * (cy - cs)) := by
  have e1 : (cs - fx + β * ps) + (cy - cs) = cy - fx + β * ps := by ring
  rw [e1]
  have e2 : lams + β * (ys - ps) = -(cs - fx + β * ps) := by rw [hlams]; ring
  rw [e2] at hlams2
  have e3 : lamk + β * (yk - ps) = -(cy - fx + β * ps) := by rw [hlamk]; ring
  rw [e3] at hb hc
  rcases lt_or_ge (cy - fx + β * ps) 0 with hk | hk
  · have hg : gm 1 (cy - fx + β * ps) = 0 := by
      unfold gm; simp [hk, not_lt.2 hk.le]
    have hyp := hb (by linarith)
    rw [hg, max_eq_left hk.le]
    rcases le_total 0 (cs - fx + β * ps) with ht | ht
    · rw [max_eq_right ht] at *
      rw [max_eq_left (by linarith : -(cs - fx + β * ps) ≤ 0)] at hlams2
      subst hyp
      nlinarith
    · rw [max_eq_left ht] at *
      rw [max_eq_right (by linarith : 0 ≤ -(cs - fx + β * ps))] at hlams2
      subst hyp
      nlinarith
  · have hg : gm 1 (cy - fx + β * ps) = 1 := by
      unfold gm
      rcases hk.lt_or_eq with h | h
      · simp [h]
      · rw [← h]; simp
    have hl := hc (by linarith)
    rw [hg, max_eq_right hk]
    rcases le_total 0 (cs - fx + β * ps) with ht | ht
    · rw [max_eq_right ht] at *
      rw [max_eq_left (by linarith : -(cs - fx + β * ps) ≤ 0)] at hlams2
      subst hl
      nlinarith
    · rw [max_eq_left ht] at *
      rw [max_eq_right (by linarith : 0 ≤ -(cs - fx + β * ps))] at hlams2
      subst hl
      nlinarith


lemma measurable_gm (δ : ℝ) : Measurable (gm δ) := by
  unfold gm
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

lemma step_lemma {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 2 < q)
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hA_sa : ∀ u v : Lp ℝ 2 μ, inner ℝ (A u) v = inner ℝ u (A v))
    (γ : ℝ) (hγ : 0 < γ) (hH1 : ∀ y : Lp ℝ 2 μ, γ * ‖y‖ ^ 2 ≤ inner ℝ (A y) y)
    (β : ℝ) (hβ : 0 < β) (C : Lp ℝ 2 μ →L[ℝ] Lp ℝ q μ)
    (hAC : ∀ y : Lp ℝ 2 μ, (A y : α → ℝ) =ᵐ[μ] fun x => C y x + β * y x)
    (f ψ : Lp ℝ 2 μ) (hf : MemLp (f : α → ℝ) q μ) (hψ : MemLp (ψ : α → ℝ) q μ)
    (ystar lamstar : Lp ℝ 2 μ) (hsol : IsSolution A f ψ β ystar lamstar)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ yk lamk yn lamn : Lp ℝ 2 μ, IsStep A f ψ β yk lamk yn lamn →
      lamk = f - A yk → ‖yk - ystar‖ < η → ‖yn - ystar‖ ≤ ε₀ * ‖yk - ystar‖ := by
  obtain ⟨M, hM⟩ := GF_inv q hq A hA_sa γ hγ hH1 β hβ C hAC f ψ hf hψ
  set M₁ : ℝ := |M| + 1 with hM₁
  have hM₁0 : 0 < M₁ := by positivity
  obtain ⟨η, hη, hR⟩ := red_map q hq A β hβ C hAC f ψ hf hψ ystar (ε₀ / M₁) (by positivity)
  refine ⟨η, hη, fun yk lamk yn lamn hstep hlk hd => ?_⟩
  set h : Lp ℝ 2 μ := yk - ystar with hh
  have hRb := hR h hd
  set Rf : α → ℝ := fun x =>
    max 0 ((C ystar x - f x + β * ψ x) + C h x) - max 0 (C ystar x - f x + β * ψ x) -
      gm 1 ((C ystar x - f x + β * ψ x) + C h x) * C h x with hRf
  have hmeas : AEStronglyMeasurable Rf μ := by
    have h1 : AEMeasurable (fun x => (C ystar : α → ℝ) x - (f : α → ℝ) x + β * (ψ : α → ℝ) x) μ :=
      ((Lp.aestronglyMeasurable _).aemeasurable.sub (Lp.aestronglyMeasurable _).aemeasurable).add
        ((Lp.aestronglyMeasurable _).aemeasurable.const_mul β)
    have h2 : AEMeasurable (fun x => (C h : α → ℝ) x) μ := (Lp.aestronglyMeasurable _).aemeasurable
    have h3 : AEMeasurable (fun x => (C ystar : α → ℝ) x - (f : α → ℝ) x + β * (ψ : α → ℝ) x +
        (C h : α → ℝ) x) μ := h1.add h2
    refine AEMeasurable.aestronglyMeasurable ?_
    exact ((aemeasurable_const.max h3).sub (aemeasurable_const.max h1)).sub
      (((measurable_gm 1).comp_aemeasurable h3).mul h2)
  have hmem : MemLp Rf 2 μ := by
    refine ⟨hmeas, ?_⟩
    refine lt_of_le_of_lt hRb ENNReal.ofReal_lt_top
  set g : Lp ℝ 2 μ := (hmem.neg).toLp (-Rf) with hg
  have hgn : ‖g‖ ≤ ε₀ / M₁ * ‖h‖ := by
    rw [hg, Lp.norm_toLp, eLpNorm_neg]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hRb
  have hgc : ⇑g =ᵐ[μ] -Rf := MemLp.coeFn_toLp _
  obtain ⟨_, hbound⟩ := hM yk g
  have hsolve : ∀ᵐ x ∂μ, β * (yn - ystar) x +
      gm 1 (C yk x - f x + β * ψ x) * C (yn - ystar) x = g x := by
    have a1 : ⇑(yn - ystar) =ᵐ[μ] ⇑yn - ⇑ystar := Lp.coeFn_sub _ _
    have a2 : ⇑(C (yn - ystar)) =ᵐ[μ] ⇑(C yn) - ⇑(C ystar) := by
      rw [map_sub]; exact Lp.coeFn_sub _ _
    have a3 : ⇑(C h) =ᵐ[μ] ⇑(C yk) - ⇑(C ystar) := by
      rw [hh, map_sub]; exact Lp.coeFn_sub _ _
    have a4 : ∀ᵐ x ∂μ, (A yn) x + lamn x = f x := by
      have := Lp.coeFn_add (A yn) lamn
      filter_upwards [this] with x hx
      calc _ = (⇑(A yn + lamn)) x := hx.symm
        _ = f x := by rw [hstep.1]
    have a5 : ∀ᵐ x ∂μ, lamk x = f x - (A yk) x := by
      filter_upwards [Lp.coeFn_sub f (A yk)] with x hx
      rw [hlk, hx]; rfl
    have a6 : ∀ᵐ x ∂μ, (A ystar) x + lamstar x = f x := by
      have := Lp.coeFn_add (A ystar) lamstar
      filter_upwards [this] with x hx
      calc _ = (⇑(A ystar + lamstar)) x := hx.symm
        _ = f x := by rw [hsol.1]
    filter_upwards [a1, a2, a3, a4, a5, a6, hAC yn, hAC yk, hAC ystar, hsol.2,
      hstep.2.1, hstep.2.2, hgc] with x b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
    rw [b1, b2, b13]
    simp only [Pi.sub_apply, Pi.neg_apply]
    have := pw β hβ (C yk x) (C ystar x) (C yn x) (yk x) (yn x) (ystar x) (ψ x) (f x)
      (lamn x) (lamstar x) (lamk x)
      (by linarith) (by linarith) b10
      (by linarith) b11 b12
    simp only [hRf, Pi.neg_apply, b3, Pi.sub_apply]
    linarith [this]
  have := hbound (yn - ystar) hsolve
  have hMn : M ≤ M₁ := by rw [hM₁]; linarith [le_abs_self M]
  calc ‖yn - ystar‖ ≤ M * ‖g‖ := this
    _ ≤ M₁ * (ε₀ / M₁ * ‖h‖) := by
        calc M * ‖g‖ ≤ M₁ * ‖g‖ := mul_le_mul_of_nonneg_right hMn (norm_nonneg _)
          _ ≤ M₁ * (ε₀ / M₁ * ‖h‖) := by gcongr
    _ = ε₀ * ‖yk - ystar‖ := by rw [hh]; field_simp

theorem solution {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 2 < q)
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hA_sa : ∀ u v : Lp ℝ 2 μ, inner ℝ (A u) v = inner ℝ u (A v))
    (γ : ℝ) (hγ : 0 < γ) (hH1 : ∀ y : Lp ℝ 2 μ, γ * ‖y‖ ^ 2 ≤ inner ℝ (A y) y)
    (β : ℝ) (hβ : 0 < β) (C : Lp ℝ 2 μ →L[ℝ] Lp ℝ q μ)
    (hAC : ∀ y : Lp ℝ 2 μ, (A y : α → ℝ) =ᵐ[μ] fun x => C y x + β * y x)
    (f ψ : Lp ℝ 2 μ) (hf : MemLp (f : α → ℝ) q μ) (hψ : MemLp (ψ : α → ℝ) q μ)
    (ystar lamstar : Lp ℝ 2 μ) (hsol : IsSolution A f ψ β ystar lamstar) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y lam : ℕ → Lp ℝ 2 μ, IsRun A f ψ β y lam →
      lam 0 = f - A (y 0) → ‖y 0 - ystar‖ < ρ →
      PDASNewton.Local.ConvergesSuperlinearly (fun k => (y k, lam k)) (ystar, lamstar) := by
  obtain ⟨η1, hη1, H1⟩ := step_lemma q hq A hA_sa γ hγ hH1 β hβ C hAC f ψ hf hψ ystar lamstar
    hsol (1 / 2) (by norm_num)
  refine ⟨η1, hη1, fun y lam hrun h0 hρ => ?_⟩
  have hlam : ∀ k, lam k = f - A (y k) := by
    intro k
    cases k with
    | zero => exact h0
    | succ k =>
      have := (hrun k).1
      rw [← this]; abel
  have hlstar : lamstar = f - A ystar := by
    have := hsol.1
    rw [← this]; abel
  have hd : ∀ k, ‖y k - ystar‖ ≤ (1 / 2) ^ k * ‖y 0 - ystar‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt : ‖y k - ystar‖ < η1 := by
        refine lt_of_le_of_lt ih (lt_of_le_of_lt ?_ hρ)
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
      have := H1 (y k) (lam k) (y (k + 1)) (lam (k + 1)) (hrun k) (hlam k) hlt
      calc ‖y (k + 1) - ystar‖ ≤ 1 / 2 * ‖y k - ystar‖ := this
        _ ≤ 1 / 2 * ((1 / 2) ^ k * ‖y 0 - ystar‖) := by gcongr
        _ = (1 / 2) ^ (k + 1) * ‖y 0 - ystar‖ := by ring
  have dtend : Tendsto (fun k => ‖y k - ystar‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => norm_nonneg _) hd ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).mul_const (‖y 0 - ystar‖)
    simpa using this
  have ytend : Tendsto y atTop (𝓝 ystar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; exact dtend
  refine ⟨?_, ?_⟩
  · refine Tendsto.prodMk_nhds ytend ?_
    have : Tendsto (fun k => f - A (y k)) atTop (𝓝 (f - A ystar)) :=
      tendsto_const_nhds.sub ((A.continuous.tendsto _).comp ytend)
    rw [hlstar]
    exact this.congr (fun k => (hlam k).symm)
  · intro η₂ hη₂
    set a : ℝ := max 1 ‖A‖ with ha
    have ha0 : 0 < a := lt_of_lt_of_le one_pos (le_max_left _ _)
    obtain ⟨η3, hη3, H3⟩ := step_lemma q hq A hA_sa γ hγ hH1 β hβ C hAC f ψ hf hψ ystar lamstar
      hsol (η₂ / a) (by positivity)
    filter_upwards [dtend.eventually (gt_mem_nhds hη3)] with k hk
    have hn1 := H3 (y k) (lam k) (y (k + 1)) (lam (k + 1)) (hrun k) (hlam k) hk
    have hl : ‖lam (k + 1) - lamstar‖ ≤ a * ‖y (k + 1) - ystar‖ := by
      have : lam (k + 1) - lamstar = -(A (y (k + 1) - ystar)) := by
        rw [hlam, hlstar, map_sub]; abel
      rw [this, norm_neg]
      exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hy1 : ‖y (k + 1) - ystar‖ ≤ a * ‖y (k + 1) - ystar‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
    have hnorm : ‖(y (k + 1), lam (k + 1)) - (ystar, lamstar)‖ =
        max ‖y (k + 1) - ystar‖ ‖lam (k + 1) - lamstar‖ := by
      rw [Prod.norm_def]; rfl
    have hnk : ‖y k - ystar‖ ≤ ‖(y k, lam k) - (ystar, lamstar)‖ := by
      rw [Prod.norm_def]; exact le_max_left _ _
    rw [hnorm]
    refine max_le ?_ ?_
    · calc ‖y (k + 1) - ystar‖ ≤ η₂ / a * ‖y k - ystar‖ := hn1
        _ ≤ η₂ * ‖y k - ystar‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            exact div_le_self hη₂.le (le_max_left _ _)
        _ ≤ _ := by gcongr
    · calc ‖lam (k + 1) - lamstar‖ ≤ a * ‖y (k + 1) - ystar‖ := hl
        _ ≤ a * (η₂ / a * ‖y k - ystar‖) := by gcongr
        _ = η₂ * ‖y k - ystar‖ := by field_simp
        _ ≤ _ := by gcongr
