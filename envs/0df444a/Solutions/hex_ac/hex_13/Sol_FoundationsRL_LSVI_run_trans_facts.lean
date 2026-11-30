-- Prove2me | solution 1 for FoundationsRL.LSVI.run_trans_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:56.211822+00:00
-- url     : https://prove2.me/submissions/ee6ebd5c-3f60-4e82-b621-e968eb60f828

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux

open MeasureTheory ProbabilityTheory Filter Topology

lemma RF_meas_comp {Ω S β : Type*} [Countable S] [mΩ : MeasurableSpace Ω] [MeasurableSpace β]
    (X : Ω → S) (F : S → Ω → β) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hF : ∀ x, Measurable (F x)) : Measurable (fun ω => F (X ω) ω) := by
  intro B hB
  have : (fun ω => F (X ω) ω) ⁻¹' B = ⋃ x, {ω | X ω = x} ∩ (F x) ⁻¹' B := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h; exact ⟨_, rfl, h⟩
    · rintro ⟨x, rfl, h⟩; exact h
  rw [this]
  exact MeasurableSet.iUnion fun x => (hX x).inter (hF x hB)

lemma RF_meas_tsum {Ω S : Type*} [Countable S] [mΩ : MeasurableSpace Ω]
    (f : S → Ω → ℝ) (hf : ∀ x, Measurable (f x)) (hs : ∀ ω, Summable (fun x => f x ω)) :
    Measurable (fun ω => ∑' x, f x ω) := by
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset S))
    (f := fun s ω => ∑ x ∈ s, f x ω) (fun s => Finset.measurable_sum s (fun x _ => hf x)) ?_
  rw [tendsto_pi_nhds]
  intro ω
  exact (hs ω).hasSum

lemma RF_bdd_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ᵐ ω ∂μ, |f ω| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (by simpa [Real.norm_eq_abs] using hC)

lemma RF_law_integral {Ω : Type*} (G : MeasurableSpace Ω) [m0 : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hG : G ≤ m0) (A : Set Ω) (hA : MeasurableSet A) (q : Ω → ℝ)
    (hlaw : μ[A.indicator (fun _ => (1 : ℝ)) | G] =ᵐ[μ] q)
    (Y : Ω → ℝ) (hY : Measurable[G] Y) (C : ℝ) (hYC : ∀ ω, |Y ω| ≤ C) :
    ∫ ω, Y ω * A.indicator (fun _ => (1 : ℝ)) ω ∂μ = ∫ ω, Y ω * q ω ∂μ := by
  have hYm : Measurable Y := hY.mono hG le_rfl
  have hind : Integrable (A.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  have hprod : Integrable (Y * A.indicator (fun _ => (1 : ℝ))) μ := by
    refine RF_bdd_integrable μ _ (hYm.mul (measurable_const.indicator hA)) C ?_
    refine Filter.Eventually.of_forall (fun ω => ?_)
    simp only [Pi.mul_apply, Set.indicator]
    split_ifs <;> simp [hYC ω, le_trans (abs_nonneg _) (hYC ω)]
  have h1 := condExp_mul_of_stronglyMeasurable_left (m := G) (μ := μ) hY.stronglyMeasurable hprod hind
  calc ∫ ω, Y ω * A.indicator (fun _ => (1 : ℝ)) ω ∂μ
      = ∫ ω, (μ[Y * A.indicator (fun _ => (1 : ℝ)) | G]) ω ∂μ := (integral_condExp hG).symm
    _ = ∫ ω, Y ω * (μ[A.indicator (fun _ => (1 : ℝ)) | G]) ω ∂μ := integral_congr_ae h1
    _ = ∫ ω, Y ω * q ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [hlaw] with ω hω
        rw [hω]

lemma RF_disc {Ω S : Type*} [Countable S] (G : MeasurableSpace Ω) [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hG : G ≤ m0)
    (X : Ω → S) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (p : S → Ω → ℝ) (hp0 : ∀ x ω, 0 ≤ p x ω) (hps : ∀ ω, Summable (fun x => p x ω))
    (hp1 : ∀ ω, ∑' x, p x ω ≤ 1) (hpm : ∀ x, Measurable (p x))
    (hlaw : ∀ x, μ[{ω | X ω = x}.indicator (fun _ => (1 : ℝ)) | G] =ᵐ[μ] p x)
    (F : S → Ω → ℝ) (hF : ∀ x, Measurable[G] (F x)) (C : ℝ) (hC : 0 ≤ C)
    (hFC : ∀ x ω, |F x ω| ≤ C) :
    ∫ ω, F (X ω) ω ∂μ = ∫ ω, ∑' x, p x ω * F x ω ∂μ := by
  have hFm : ∀ x, Measurable (F x) := fun x => (hF x).mono hG le_rfl
  have hL : (fun ω => F (X ω) ω) =
      fun ω => ∑' x, F x ω * {ω | X ω = x}.indicator (fun _ => (1:ℝ)) ω := by
    funext ω
    rw [tsum_eq_single (X ω)]
    · simp [Set.indicator]
    · intro x hx
      have : X ω ≠ x := Ne.symm hx
      simp [Set.indicator, this]
  have hmeas1 : ∀ x, Measurable (fun ω => F x ω * {ω | X ω = x}.indicator (fun _ => (1:ℝ)) ω) :=
    fun x => (hFm x).mul (measurable_const.indicator (hX x))
  have step1 : ∫ ω, F (X ω) ω ∂μ =
      ∑' x, ∫ ω, F x ω * {ω | X ω = x}.indicator (fun _ => (1:ℝ)) ω ∂μ := by
    rw [hL]
    apply integral_tsum
    · intro x; exact (hmeas1 x).aestronglyMeasurable
    · rw [← lintegral_tsum (fun x => (hmeas1 x).enorm.aemeasurable)]
      apply ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal C ∂μ)
      · simp
      · apply lintegral_mono; intro ω
        dsimp only
        rw [tsum_eq_single (X ω)]
        · simp only [Set.indicator, Set.mem_setOf_eq, if_true, mul_one]
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hFC _ _)
        · intro x hx
          have : X ω ≠ x := Ne.symm hx
          simp [Set.indicator, this]
  have step2 : ∀ x, ∫ ω, F x ω * {ω | X ω = x}.indicator (fun _ => (1:ℝ)) ω ∂μ =
      ∫ ω, p x ω * F x ω ∂μ := by
    intro x
    rw [RF_law_integral G μ hG _ (hX x) (p x) (hlaw x) (F x) (hF x) C (hFC x)]
    congr 1; funext ω; ring
  have hmeas2 : ∀ x, Measurable (fun ω => p x ω * F x ω) := fun x => (hpm x).mul (hFm x)
  have step3 : ∫ ω, ∑' x, p x ω * F x ω ∂μ = ∑' x, ∫ ω, p x ω * F x ω ∂μ := by
    apply integral_tsum
    · intro x; exact (hmeas2 x).aestronglyMeasurable
    · rw [← lintegral_tsum (fun x => (hmeas2 x).enorm.aemeasurable)]
      apply ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal C ∂μ)
      · simp
      · apply lintegral_mono; intro ω
        dsimp only
        calc ∑' x, ‖p x ω * F x ω‖ₑ ≤ ∑' x, ENNReal.ofReal C * ENNReal.ofReal (p x ω) := by
              apply ENNReal.tsum_le_tsum; intro x
              rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hC]
              apply ENNReal.ofReal_le_ofReal
              rw [abs_mul, abs_of_nonneg (hp0 x ω), mul_comm]
              exact mul_le_mul_of_nonneg_right (hFC x ω) (hp0 x ω)
          _ = ENNReal.ofReal C * ENNReal.ofReal (∑' x, p x ω) := by
              rw [ENNReal.tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (hp0 · ω) (hps ω)]
          _ ≤ ENNReal.ofReal C * 1 := by
              gcongr; exact ENNReal.ofReal_le_one.2 (hp1 ω)
          _ = ENNReal.ofReal C := mul_one _
  rw [step1, step3]
  exact tsum_congr step2

lemma RF_cond_mean {Ω S : Type*} [Countable S] (G : MeasurableSpace Ω) [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hG : G ≤ m0)
    (X : Ω → S) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (p : S → Ω → ℝ) (hp0 : ∀ x ω, 0 ≤ p x ω) (hps : ∀ ω, Summable (fun x => p x ω))
    (hp1 : ∀ ω, ∑' x, p x ω ≤ 1) (hpm : ∀ x, Measurable[G] (p x))
    (hlaw : ∀ x, μ[{ω | X ω = x}.indicator (fun _ => (1 : ℝ)) | G] =ᵐ[μ] p x)
    (V : S → Ω → ℝ) (hV : ∀ x, Measurable[G] (V x)) (hVb : ∀ x ω, |V x ω| ≤ 1)
    (Y : Ω → ℝ) (hY : Measurable[G] Y) (hYb : ∃ C, ∀ ω, |Y ω| ≤ C) :
    Measurable[G] (fun ω => ∑' y, p y ω * V y ω) ∧
    ∫ ω, Y ω * (V (X ω) ω - ∑' y, p y ω * V y ω) ∂μ = 0 := by
  obtain ⟨C, hC⟩ := hYb
  set C' := max C 0 with hC'def
  have hC' : ∀ ω, |Y ω| ≤ C' := fun ω => (hC ω).trans (le_max_left _ _)
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hYm : Measurable Y := hY.mono hG le_rfl
  have hpmm : ∀ x, Measurable (p x) := fun x => (hpm x).mono hG le_rfl
  have hVm : ∀ x, Measurable (V x) := fun x => (hV x).mono hG le_rfl
  have hpV : ∀ y ω, ‖p y ω * V y ω‖ ≤ p y ω := by
    intro y ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 y ω)]
    exact mul_le_of_le_one_right (hp0 y ω) (hVb y ω)
  have hsum : ∀ ω, Summable (fun y => p y ω * V y ω) := fun ω =>
    Summable.of_norm_bounded (hps ω) (fun y => hpV y ω)
  have hTm : Measurable[G] (fun ω => ∑' y, p y ω * V y ω) :=
    @RF_meas_tsum Ω S _ G (fun y ω => p y ω * V y ω) (fun y => (hpm y).mul (hV y)) hsum
  refine ⟨hTm, ?_⟩
  have hTb : ∀ ω, |∑' y, p y ω * V y ω| ≤ 1 := by
    intro ω
    rw [← Real.norm_eq_abs]
    exact (tsum_of_norm_bounded (hps ω).hasSum (fun y => hpV y ω)).trans (hp1 ω)
  have key := RF_disc G μ hG X hX p hp0 hps hp1 hpmm hlaw (fun y ω => Y ω * V y ω)
    (fun y => hY.mul (hV y)) C' hC'0 (fun y ω => by
      rw [abs_mul]
      calc |Y ω| * |V y ω| ≤ C' * 1 := mul_le_mul (hC' ω) (hVb y ω) (abs_nonneg _) hC'0
        _ = C' := mul_one _)
  have e : ∀ ω, ∑' y, p y ω * (Y ω * V y ω) = Y ω * ∑' y, p y ω * V y ω := by
    intro ω; rw [← tsum_mul_left]; congr 1; funext y; ring
  have hVX : Measurable (fun ω => V (X ω) ω) := RF_meas_comp X V hX hVm
  have hi1 : Integrable (fun ω => Y ω * V (X ω) ω) μ := by
    refine RF_bdd_integrable μ _ (hYm.mul hVX) C' (Filter.Eventually.of_forall fun ω => ?_)
    rw [abs_mul]
    calc |Y ω| * |V (X ω) ω| ≤ C' * 1 := mul_le_mul (hC' ω) (hVb _ ω) (abs_nonneg _) hC'0
      _ = C' := mul_one _
  have hi2 : Integrable (fun ω => Y ω * ∑' y, p y ω * V y ω) μ := by
    refine RF_bdd_integrable μ _ (hYm.mul (hTm.mono hG le_rfl)) C'
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [abs_mul]
    calc |Y ω| * |∑' y, p y ω * V y ω| ≤ C' * 1 := mul_le_mul (hC' ω) (hTb ω) (abs_nonneg _) hC'0
      _ = C' := mul_one _
  simp_rw [mul_sub]
  rw [integral_sub hi1 hi2]
  have key' : ∫ ω, Y ω * V (X ω) ω ∂μ = ∫ ω, Y ω * ∑' y, p y ω * V y ω ∂μ := by
    rw [key]; simp_rw [e]
  rw [key', sub_self]

open FoundationsRL.LSVI

theorem solution {S A : Type*} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (R ρ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (st : ℕ → ℕ → Ω → S) (rw : ℕ → ℕ → Ω → ℝ)
    (θhat : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → Ω → A)
    (hM : IsLowRank M H ϕ) (hrun : IsLSVIUCBRun M ϕ R ρ H T μ 𝓕 st rw θhat pol)
    (t h : ℕ) (ht : t ∈ Finset.Icc 1 T) (hh : h ∈ Finset.Ico 1 H) (V : S → Ω → ℝ)
    (hV : ∀ x, Measurable[𝓕 (timeIdx H t h)] (V x)) (hVb : ∀ x ω, |V x ω| ≤ 1) :
    Measurable[𝓕 (timeIdx H t h)]
      (fun ω => ∑' y, (M.P h (st t h ω) (pol t h (st t h ω) ω) y).toReal * V y ω) ∧
    Measurable[𝓕 (timeIdx H t (h + 1))] (fun ω => V (st t (h + 1) ω) ω) ∧
    (∀ Y : Ω → ℝ, Measurable[𝓕 (timeIdx H t h)] Y → (∃ C, ∀ ω, |Y ω| ≤ C) →
      ∫ ω, Y ω * (V (st t (h + 1) ω) ω -
        ∑' y, (M.P h (st t h ω) (pol t h (st t h ω) ω) y).toReal * V y ω) ∂μ = 0) := by

  have hG : 𝓕 (timeIdx H t h) ≤ ‹MeasurableSpace Ω› := 𝓕.le _
  have hh1 : h + 1 ∈ Finset.Icc 1 H := by
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hh ⊢; omega
  have hhI : h ∈ Finset.Icc 1 H := by
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hh ⊢; omega
  have h0h : 𝓕 (timeIdx H t 0) ≤ 𝓕 (timeIdx H t h) := 𝓕.mono (by unfold timeIdx; omega)
  have hhh : 𝓕 (timeIdx H t h) ≤ 𝓕 (timeIdx H t (h + 1)) := 𝓕.mono (by unfold timeIdx; omega)
  have hX : ∀ x, MeasurableSet {ω | st t (h + 1) ω = x} :=
    fun x => 𝓕.le _ _ (hrun.state_meas t ht (h + 1) hh1 x)
  have hpm : ∀ y, Measurable[𝓕 (timeIdx H t h)]
      (fun ω => (M.P h (st t h ω) (pol t h (st t h ω) ω) y).toReal) := by
    intro y
    exact RF_meas_comp (mΩ := 𝓕 (timeIdx H t h)) (st t h)
      (fun x ω => (M.P h x (pol t h x ω) y).toReal) (fun x => hrun.state_meas t ht h hhI x)
      (fun x => ((hrun.pol_meas t ht h hhI x).2.1 y).mono h0h le_rfl)
  have hps : ∀ ω, Summable (fun y => (M.P h (st t h ω) (pol t h (st t h ω) ω) y).toReal) :=
    fun ω => ENNReal.summable_toReal (PMF.tsum_coe_ne_top _)
  have hp1 : ∀ ω, ∑' y, (M.P h (st t h ω) (pol t h (st t h ω) ω) y).toReal ≤ 1 := by
    intro ω
    rw [← ENNReal.tsum_toReal_eq (fun _ => PMF.apply_ne_top _ _), PMF.tsum_coe]
    simp
  have key := fun (Y : Ω → ℝ) (hY : Measurable[𝓕 (timeIdx H t h)] Y)
      (hYb : ∃ C, ∀ ω, |Y ω| ≤ C) =>
    RF_cond_mean (𝓕 (timeIdx H t h)) μ hG (st t (h + 1)) hX
      (fun y ω => (M.P h (st t h ω) (pol t h (st t h ω) ω) y).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) hps hp1 hpm (fun x => hrun.trans_law t ht h hh x)
      V hV hVb Y hY hYb
  refine ⟨(key (fun _ => 0) measurable_const ⟨0, fun _ => by simp⟩).1, ?_, fun Y hY hYb => (key Y hY hYb).2⟩
  exact RF_meas_comp (mΩ := 𝓕 (timeIdx H t (h + 1))) (st t (h + 1)) V
    (fun x => hrun.state_meas t ht (h + 1) hh1 x) (fun x => (hV x).mono hhh le_rfl)
