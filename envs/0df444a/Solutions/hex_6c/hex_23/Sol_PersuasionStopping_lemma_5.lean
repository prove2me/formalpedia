-- Prove2me | solution 1 for PersuasionStopping.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T06:46:02.996801+00:00
-- url     : https://prove2.me/submissions/a803d5bf-5899-4e3c-ace1-34dd666a0f36

import Mathlib
import Definitions.hex_06.hex_78.Def_PersuasionStopping_Model

open MeasureTheory Set Filter Topology Real
open scoped ENNReal
open PersuasionStopping

private lemma smul_inv_sum_mem_simplex {Θ : Type} [Fintype Θ] {x : Θ → ℝ}
    (hx : ∀ θ, 0 ≤ x θ) (hne : ∑ θ, x θ ≠ 0) :
    (∑ θ, x θ)⁻¹ • x ∈ stdSimplex ℝ Θ := by
  have hpos : 0 < ∑ θ, x θ := lt_of_le_of_ne (Finset.sum_nonneg fun θ _ => hx θ) hne.symm
  refine ⟨fun θ => mul_nonneg (inv_nonneg.2 hpos.le) (hx θ), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hne

private lemma uhom_continuousOn {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    (hU : ContinuousOn (Function.uncurry M.U) M.D) :
    ContinuousOn (fun q : (Θ → ℝ) × ℝ => M.Uhom q.1 q.2)
      ({x : Θ → ℝ | ∀ θ, 0 ≤ x θ} ×ˢ M.T) := by
  intro q₀ hq₀
  rcases hM.U_bdd with ⟨C, hC⟩
  have hC0 : 0 ≤ C := by
    have h0 : (M.μ0, (0 : ℝ)) ∈ M.D := ⟨hM.prior_mem, ⟨le_rfl, hM.Tbar_pos.le⟩⟩
    exact (abs_nonneg _).trans (hC _ h0)
  by_cases hsum : ∑ θ, q₀.1 θ = 0
  · rw [ContinuousWithinAt, Model.Uhom, if_pos hsum]
    have htend : Tendsto (fun q : (Θ → ℝ) × ℝ => ∑ θ, q.1 θ)
        (𝓝[{x : Θ → ℝ | ∀ θ, 0 ≤ x θ} ×ˢ M.T] q₀) (𝓝 0) := by
      have hc : Continuous (fun q : (Θ → ℝ) × ℝ => ∑ θ, q.1 θ) :=
        continuous_finsetSum _ fun θ _ => (continuous_apply θ).comp continuous_fst
      have hcw := hc.continuousWithinAt (s := {x : Θ → ℝ | ∀ θ, 0 ≤ x θ} ×ˢ M.T) (x := q₀)
      simpa [hsum] using hcw.tendsto
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [htend.eventually (Metric.ball_mem_nhds 0 (div_pos hε (add_pos_of_nonneg_of_pos hC0 zero_lt_one))),
      self_mem_nhdsWithin] with q hq_ball hq_mem
    rw [Real.dist_eq, sub_zero] at hq_ball ⊢
    rw [Model.Uhom]
    split_ifs with hq0
    · simpa using hε
    · have hmem : ((∑ θ, q.1 θ)⁻¹ • q.1, q.2) ∈ M.D :=
        ⟨smul_inv_sum_mem_simplex hq_mem.1 hq0, hq_mem.2⟩
      have hbd := hC _ hmem
      have hsum_nn : 0 ≤ ∑ θ, q.1 θ := Finset.sum_nonneg fun θ _ => hq_mem.1 θ
      rw [abs_mul, abs_of_nonneg hsum_nn]
      rw [abs_of_nonneg hsum_nn] at hq_ball
      calc (∑ θ, q.1 θ) * |M.U ((∑ θ, q.1 θ)⁻¹ • q.1) q.2|
          ≤ (∑ θ, q.1 θ) * C := mul_le_mul_of_nonneg_left hbd hsum_nn
        _ ≤ (∑ θ, q.1 θ) * (C + 1) := by gcongr; linarith
        _ < (ε / (C + 1)) * (C + 1) := by gcongr
        _ = ε := div_mul_cancel₀ ε (by linarith)
  · set S := {x : Θ → ℝ | ∀ θ, 0 ≤ x θ} ×ˢ M.T
    set S' := S ∩ {q : (Θ → ℝ) × ℝ | ∑ θ, q.1 θ ≠ 0}
    have hS'_mem : S' ∈ 𝓝[S] q₀ := by
      have hc : Continuous (fun q : (Θ → ℝ) × ℝ => ∑ θ, q.1 θ) :=
        continuous_finsetSum _ fun θ _ => (continuous_apply θ).comp continuous_fst
      have hopen : IsOpen {q : (Θ → ℝ) × ℝ | ∑ θ, q.1 θ ≠ 0} := isOpen_ne.preimage hc
      exact inter_mem_nhdsWithin S (hopen.mem_nhds hsum)
    have hnhds : 𝓝[S'] q₀ = 𝓝[S] q₀ := by
      have hsub : S' ∩ S = S' := inter_eq_left.mpr inter_subset_left
      rw [← hsub]
      exact nhdsWithin_inter_of_mem hS'_mem
    have hmem0 : ((∑ θ, q₀.1 θ)⁻¹ • q₀.1, q₀.2) ∈ M.D :=
      ⟨smul_inv_sum_mem_simplex hq₀.1 hsum, hq₀.2⟩
    have hc_sum : ContinuousWithinAt (fun q : (Θ → ℝ) × ℝ => ∑ θ, q.1 θ) S' q₀ :=
      (continuous_finsetSum _ fun θ _ => (continuous_apply θ).comp continuous_fst).continuousWithinAt
    have hc_norm : ContinuousWithinAt (fun q : (Θ → ℝ) × ℝ => ((∑ θ, q.1 θ)⁻¹ • q.1, q.2)) S' q₀ :=
      ((hc_sum.inv₀ hsum).smul continuous_fst.continuousWithinAt).prodMk continuous_snd.continuousWithinAt
    have hc_U : ContinuousWithinAt (fun q : (Θ → ℝ) × ℝ => M.U ((∑ θ, q.1 θ)⁻¹ • q.1) q.2) S' q₀ := by
      have hU' : ContinuousWithinAt (Function.uncurry M.U) M.D ((∑ θ, q₀.1 θ)⁻¹ • q₀.1, q₀.2) :=
        hU _ hmem0
      exact ContinuousWithinAt.comp (f := fun q : (Θ → ℝ) × ℝ => ((∑ θ, q.1 θ)⁻¹ • q.1, q.2))
        (g := Function.uncurry M.U) hU' hc_norm fun q hq => ⟨smul_inv_sum_mem_simplex hq.1.1 hq.2, hq.1.2⟩
    have hc_mul : ContinuousWithinAt
        (fun q : (Θ → ℝ) × ℝ => (∑ θ, q.1 θ) * M.U ((∑ θ, q.1 θ)⁻¹ • q.1) q.2) S' q₀ :=
      hc_sum.mul hc_U
    have heq : EqOn (fun q : (Θ → ℝ) × ℝ => M.Uhom q.1 q.2)
        (fun q : (Θ → ℝ) × ℝ => (∑ θ, q.1 θ) * M.U ((∑ θ, q.1 θ)⁻¹ • q.1) q.2) S' := by
      intro q hq
      exact if_neg hq.2
    have hq₀' : q₀ ∈ S' := ⟨hq₀, hsum⟩
    have hc_uhom' : ContinuousWithinAt (fun q : (Θ → ℝ) × ℝ => M.Uhom q.1 q.2) S' q₀ :=
      hc_mul.congr heq (heq hq₀')
    rw [ContinuousWithinAt, ← hnhds]
    exact hc_uhom'.tendsto

private lemma uhom_subadditive {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    {x y : Θ → ℝ} (hx : ∀ θ, 0 ≤ x θ) (hy : ∀ θ, 0 ≤ y θ) {t : ℝ} (ht : t ∈ M.T) :
    M.Uhom (x + y) t ≤ M.Uhom x t + M.Uhom y t := by
  by_cases hx0 : ∑ θ, x θ = 0
  · have hxe : x = 0 := funext fun θ => le_antisymm
      (le_trans (Finset.single_le_sum (fun θ' _ => hx θ') (Finset.mem_univ θ)) hx0.le) (hx θ)
    simp [hxe, Model.Uhom]
  · by_cases hy0 : ∑ θ, y θ = 0
    · have hye : y = 0 := funext fun θ => le_antisymm
        (le_trans (Finset.single_le_sum (fun θ' _ => hy θ') (Finset.mem_univ θ)) hy0.le) (hy θ)
      simp [hye, Model.Uhom]
    · have hxpos : 0 < ∑ θ, x θ := lt_of_le_of_ne (Finset.sum_nonneg fun θ _ => hx θ) (Ne.symm hx0)
      have hypos : 0 < ∑ θ, y θ := lt_of_le_of_ne (Finset.sum_nonneg fun θ _ => hy θ) (Ne.symm hy0)
      have hxypos : 0 < ∑ θ, (x + y) θ := by
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        linarith
      have hxy0 : ∑ θ, (x + y) θ ≠ 0 := hxypos.ne'
      set sx := ∑ θ, x θ
      set sy := ∑ θ, y θ
      set sxy := ∑ θ, (x + y) θ
      have hsxy : sxy = sx + sy := by simp [sxy, sx, sy, Finset.sum_add_distrib]
      have hμx : sx⁻¹ • x ∈ stdSimplex ℝ Θ := smul_inv_sum_mem_simplex hx hx0
      have hμy : sy⁻¹ • y ∈ stdSimplex ℝ Θ := smul_inv_sum_mem_simplex hy hy0
      have hcomb : sxy⁻¹ • (x + y) = (sx / sxy) • (sx⁻¹ • x) + (sy / sxy) • (sy⁻¹ • y) := by
        ext θ
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        field_simp [hx0, hy0, hxy0]
      have hconv := (hM.U_convex t ht).2 hμx hμy
        (div_nonneg hxpos.le hxypos.le) (div_nonneg hypos.le hxypos.le)
        (by rw [← add_div, ← hsxy, div_self hxy0])
      rw [← hcomb] at hconv
      change (if sxy = 0 then 0 else sxy * M.U (sxy⁻¹ • (x + y)) t) ≤
        (if sx = 0 then 0 else sx * M.U (sx⁻¹ • x) t) +
        (if sy = 0 then 0 else sy * M.U (sy⁻¹ • y) t)
      rw [if_neg hxy0, if_neg hx0, if_neg hy0]
      calc sxy * M.U (sxy⁻¹ • (x + y)) t
          ≤ sxy * ((sx / sxy) * M.U (sx⁻¹ • x) t + (sy / sxy) * M.U (sy⁻¹ • y) t) :=
            mul_le_mul_of_nonneg_left hconv hxypos.le
        _ = sx * M.U (sx⁻¹ • x) t + sy * M.U (sy⁻¹ • y) t := by
            field_simp [hxy0]

private lemma uhom_integral_le {Θ α : Type} [Fintype Θ] [MeasurableSpace α]
    (M : Model Θ) (hM : M.Standing) (hU : ContinuousOn (Function.uncurry M.U) M.D)
    (ν : Measure α) [IsFiniteMeasure ν] (g : α → (Θ → ℝ))
    (hg_meas : Measurable g) (hg_mem : ∀ᵐ a ∂ν, g a ∈ stdSimplex ℝ Θ)
    {t : ℝ} (ht : t ∈ M.T) :
    M.Uhom (fun θ => ∫ a, g a θ ∂ν) t ≤ ∫ a, M.U (g a) t ∂ν := by
  by_cases hν0 : ν = 0
  · simp [hν0, Model.Uhom]
  · have hν_pos : 0 < ν.real univ := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hν0) (measure_ne_top ν univ)
    set ν₁ : Measure α := (ν univ)⁻¹ • ν
    have hprob : IsProbabilityMeasure ν₁ := by
      refine ⟨?_⟩
      simp [ν₁, Measure.smul_apply, smul_eq_mul,
        ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr hν0) (measure_ne_top ν univ)]
    have hg_mem1 : ∀ᵐ a ∂ν₁, g a ∈ stdSimplex ℝ Θ := by
      rw [ae_iff] at hg_mem ⊢
      simp [ν₁, Measure.smul_apply, hg_mem]
    have hg_bd : ∀ᵐ a ∂ν₁, ‖g a‖ ≤ 1 := by
      filter_upwards [hg_mem1] with a ha
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro θ
      rw [Real.norm_of_nonneg (ha.1 θ)]
      exact (Finset.single_le_sum (fun θ' _ => ha.1 θ') (Finset.mem_univ θ)).trans ha.2.le
    have hg_int1 : Integrable g ν₁ :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1 hg_bd
    rcases hM.U_bdd with ⟨C, hC⟩
    have hU_meas : Measurable (fun a => M.U (g a) t) :=
      hM.U_meas.comp (hg_meas.prodMk measurable_const)
    have hU_bd1 : ∀ᵐ a ∂ν₁, ‖M.U (g a) t‖ ≤ C := by
      filter_upwards [hg_mem1] with a ha
      simpa [Real.norm_eq_abs] using hC (g a, t) ⟨ha, ht⟩
    have hU_int1 : Integrable (fun a => M.U (g a) t) ν₁ :=
      Integrable.of_bound hU_meas.aestronglyMeasurable C hU_bd1
    have hU_cont : ContinuousOn (fun μ => M.U μ t) (stdSimplex ℝ Θ) := fun μ hμ =>
      ContinuousWithinAt.comp (f := fun μ' : Θ → ℝ => (μ', t)) (g := Function.uncurry M.U)
        (hU (μ, t) ⟨hμ, ht⟩) (continuous_id.prodMk continuous_const).continuousWithinAt
        fun μ' hμ' => ⟨hμ', ht⟩
    have hjensen := (hM.U_convex t ht).map_integral_le hU_cont (isClosed_stdSimplex ℝ Θ)
      hg_mem1 hg_int1 hU_int1
    have h_coord_int1 : ∀ θ, Integrable (fun a => g a θ) ν₁ := fun θ =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Θ => ℝ) θ).integrable_comp hg_int1
    have h_int_eval : ∫ a, g a ∂ν₁ = fun θ => ∫ a, g a θ ∂ν₁ := by
      ext θ
      exact eval_integral h_coord_int1 θ
    have h_smul_int : ∀ θ, ∫ a, g a θ ∂ν = ν.real univ * ∫ a, g a θ ∂ν₁ := by
      intro θ
      have h1 : ∫ a, g a θ ∂ν₁ = (ν.real univ)⁻¹ * ∫ a, g a θ ∂ν := by
        simp [ν₁, integral_smul_measure, ENNReal.toReal_inv, measureReal_def, smul_eq_mul]
      rw [h1, mul_inv_cancel_left₀ hν_pos.ne']
    have h_smul_U : ∫ a, M.U (g a) t ∂ν = ν.real univ * ∫ a, M.U (g a) t ∂ν₁ := by
      have h1 : ∫ a, M.U (g a) t ∂ν₁ = (ν.real univ)⁻¹ * ∫ a, M.U (g a) t ∂ν := by
        simp [ν₁, integral_smul_measure, ENNReal.toReal_inv, measureReal_def, smul_eq_mul]
      rw [h1, mul_inv_cancel_left₀ hν_pos.ne']
    have hsum1 : ∑ θ, ∫ a, g a θ ∂ν₁ = 1 := by
      rw [← integral_finsetSum _ fun θ _ => h_coord_int1 θ]
      calc ∫ a, ∑ θ, g a θ ∂ν₁ = ∫ _a, (1 : ℝ) ∂ν₁ :=
            integral_congr_ae (hg_mem1.mono fun a ha => ha.2)
        _ = 1 := by simp
    have hsum_ν : ∑ θ, ∫ a, g a θ ∂ν = ν.real univ := by
      simp_rw [h_smul_int, ← Finset.mul_sum, hsum1, mul_one]
    have h_norm_eq : (ν.real univ)⁻¹ • (fun θ => ∫ a, g a θ ∂ν) = ∫ a, g a ∂ν₁ := by
      rw [h_int_eval]
      ext θ
      simp only [Pi.smul_apply, smul_eq_mul, h_smul_int θ]
      rw [inv_mul_cancel_left₀ hν_pos.ne']
    rw [Model.Uhom, if_neg (hsum_ν ▸ hν_pos.ne'), hsum_ν, h_norm_eq, h_smul_U]
    exact mul_le_mul_of_nonneg_left hjensen hν_pos.le

private lemma continuousOn_setIntegral_of_no_atoms {Θ : Type} [Fintype Θ] (M : Model Θ)
    (f' : Measure ((Θ → ℝ) × ℝ)) (hf' : M.InDeltaMu0 f')
    (hno : ∀ t ∈ M.Tint, f' {p | p.2 = t} = 0)
    (F : ((Θ → ℝ) × ℝ) → ℝ) (hF_meas : AEStronglyMeasurable F f')
    (C : ℝ) (hF_bd : ∀ᵐ p ∂f', ‖F p‖ ≤ C) :
    ContinuousOn (fun t => ∫ p in (if t < M.Tbar then {p | t < p.2} else {p | M.Tbar ≤ p.2}), F p ∂f') M.T := by
  have hprob : IsProbabilityMeasure f' := hf'.1
  have hC0 : 0 ≤ C := by
    have : ∃ p, ‖F p‖ ≤ C := hF_bd.exists
    rcases this with ⟨p, hp⟩
    exact (norm_nonneg _).trans hp
  have hf'D : ∀ᵐ p ∂f', p ∈ M.D := ae_iff.2 hf'.2.1
  let S : ℝ → Set ((Θ → ℝ) × ℝ) := fun t =>
    if t < M.Tbar then {p | t < p.2} else {p | M.Tbar ≤ p.2}
  have hS_meas : ∀ t, MeasurableSet (S t) := fun t => by
    dsimp [S]
    split_ifs <;> [exact measurableSet_lt measurable_const measurable_snd;
      exact measurableSet_le measurable_const measurable_snd]
  intro t₀ ht₀
  rw [ContinuousWithinAt]
  have h_ind_meas : ∀ᶠ t in 𝓝[M.T] t₀,
      AEStronglyMeasurable (fun p => (S t).indicator F p) f' :=
    Eventually.of_forall fun t => hF_meas.indicator (hS_meas t)
  have h_bound : ∀ᶠ t in 𝓝[M.T] t₀, ∀ᵐ p ∂f', ‖(S t).indicator F p‖ ≤ C := by
    refine Eventually.of_forall fun t => hF_bd.mono fun p hp => ?_
    by_cases hpS : p ∈ S t
    · simpa [hpS] using hp
    · simp [hpS, hC0]
  have h_lim : ∀ᵐ p ∂f', Tendsto (fun t => (S t).indicator F p)
      (𝓝[M.T] t₀) (𝓝 ((S t₀).indicator F p)) := by
    by_cases ht₀_lt : t₀ < M.Tbar
    · have hne : ∀ᵐ p ∂f', p.2 ≠ t₀ := by
        rw [ae_iff]
        convert hno t₀ ⟨ht₀.1, ht₀_lt⟩ using 2
        ext p; simp
      filter_upwards [hne] with p hp
      have h_ev : ∀ᶠ t in 𝓝[M.T] t₀, t < M.Tbar ∧ (t < p.2 ↔ t₀ < p.2) := by
        have h1 : ∀ᶠ t in 𝓝 t₀, t < M.Tbar := Iio_mem_nhds ht₀_lt
        rcases lt_or_gt_of_ne hp with hlt | hgt
        · have h2 : ∀ᶠ t in 𝓝 t₀, p.2 < t := Ioi_mem_nhds hlt
          filter_upwards [nhdsWithin_le_nhds (h1.and h2)] with t ⟨ht1, ht2⟩
          exact ⟨ht1, by constructor <;> intro h <;> linarith⟩
        · have h2 : ∀ᶠ t in 𝓝 t₀, t < p.2 := Iio_mem_nhds hgt
          filter_upwards [nhdsWithin_le_nhds (h1.and h2)] with t ⟨ht1, ht2⟩
          exact ⟨ht1, by simp [ht2, hgt]⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h_ev] with t ⟨ht1, ht2⟩
      simp only [S, if_pos ht1, if_pos ht₀_lt]
      by_cases hmem : t₀ < p.2
      · have hmem' : t < p.2 := ht2.mpr hmem
        simp [hmem, hmem']
      · have hmem' : ¬ t < p.2 := fun h => hmem (ht2.mp h)
        simp [hmem, hmem']
    · have ht₀_eq : t₀ = M.Tbar := le_antisymm ht₀.2 (not_lt.1 ht₀_lt)
      filter_upwards [hf'D] with p hp
      by_cases hp_eq : p.2 = M.Tbar
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        dsimp [S]
        split_ifs with h1 <;> simp [ht₀_eq, hp_eq, h1]
      · have hp_lt : p.2 < M.Tbar := lt_of_le_of_ne hp.2.2 hp_eq
        have h_ev : ∀ᶠ t in 𝓝[M.T] t₀, p.2 < t :=
          nhdsWithin_le_nhds (Ioi_mem_nhds (ht₀_eq ▸ hp_lt))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h_ev] with t ht
        dsimp [S]
        split_ifs with h1 <;> simp [ht₀_eq, hp_lt.not_ge, ht.not_gt]
  have h_tend := tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    h_ind_meas h_bound (integrable_const C) h_lim
  simpa [integral_indicator (hS_meas _)] using h_tend

private lemma uniformContinuousOn_slack_of_no_atoms {Θ : Type} [Fintype Θ] (M : Model Θ)
    (hM : M.Standing) (hU : ContinuousOn (Function.uncurry M.U) M.D)
    (f' : Measure ((Θ → ℝ) × ℝ)) (hf' : M.InDeltaMu0 f')
    (hno : ∀ t ∈ M.Tint, f' {p | p.2 = t} = 0) :
    UniformContinuousOn (M.slack f') M.Tint := by
  have hprob : IsProbabilityMeasure f' := hf'.1
  rcases hM.U_bdd with ⟨C, hC⟩
  have hf'D : ∀ᵐ p ∂f', p ∈ M.D := ae_iff.2 hf'.2.1
  let S : ℝ → Set ((Θ → ℝ) × ℝ) := fun t =>
    if t < M.Tbar then {p | t < p.2} else {p | M.Tbar ≤ p.2}
  have hc_contVal : ContinuousOn (fun t => ∫ p in S t, M.U p.1 p.2 ∂f') M.T :=
    continuousOn_setIntegral_of_no_atoms M f' hf' hno (fun p => M.U p.1 p.2)
      (hM.U_meas.comp (measurable_fst.prodMk measurable_snd)).aestronglyMeasurable
      C (hf'D.mono fun p hp => by simpa [Real.norm_eq_abs] using hC p hp)
  have hc_contBel : ContinuousOn (fun t θ => ∫ p in S t, p.1 θ ∂f') M.T := by
    rw [continuousOn_pi]
    intro θ
    refine continuousOn_setIntegral_of_no_atoms M f' hf' hno (fun p => p.1 θ)
      ((continuous_apply θ).comp continuous_fst).measurable.aestronglyMeasurable 1
      (hf'D.mono fun p hp => ?_)
    simp only [Real.norm_of_nonneg (hp.1.1 θ)]
    exact (Finset.single_le_sum (fun θ' _ => hp.1.1 θ') (Finset.mem_univ θ)).trans hp.1.2.le
  let g : ℝ → ℝ := fun t =>
    (∫ p in S t, M.U p.1 p.2 ∂f') - M.Uhom (fun θ => ∫ p in S t, p.1 θ ∂f') t
  have hg_cont : ContinuousOn g M.T := by
    refine hc_contVal.sub ?_
    refine (uhom_continuousOn M hM hU).comp (hc_contBel.prodMk continuousOn_id) ?_
    intro t ht
    refine ⟨fun θ => ?_, ht⟩
    exact setIntegral_nonneg_of_ae (hf'D.mono fun p hp => hp.1.1 θ)
  have hg_uc : UniformContinuousOn g M.T :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont
  refine (hg_uc.mono fun t ht => ⟨ht.1, ht.2.le⟩).congr ?_
  intro t ht
  simp only [g, S, if_pos ht.2]
  rfl

theorem solution {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing) (h2 : M.Assumption2)
    (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f) (ε : ℝ) (hε : 0 < ε) :
    ∃ f' : Measure ((Θ → ℝ) × ℝ), M.InDeltaMu0 f' ∧ UniformContinuousOn (M.slack f') M.Tint ∧
      ∫ p, M.V p.1 p.2 ∂f - ε ≤ ∫ p, M.V p.1 p.2 ∂f' ∧
      ∀ t ∈ M.Tint, M.slack f t - ε ≤ M.slack f' t := by
  have hprob_f : IsProbabilityMeasure f := hf.1
  have hfD : ∀ᵐ p ∂f, p ∈ M.D := ae_iff.2 hf.2.1
  have hV_uc : ∃ δ₁ > 0, ∀ μ ∈ stdSimplex ℝ Θ, ∀ s ∈ M.T, ∀ t ∈ M.T,
      |s - t| < δ₁ → |M.V μ s - M.V μ t| ≤ ε := by
    have hcomp : CompactSpace M.T := isCompact_iff_compactSpace.mp isCompact_Icc
    have hV_eq : Equicontinuous (fun (μ : stdSimplex ℝ Θ) (t : M.T) => M.V μ t) := by
      intro t₀ U hU
      have ht₀ := h2.2.2 t₀.1 t₀.2 U hU
      rw [eventually_nhdsWithin_iff] at ht₀
      rw [eventually_nhds_iff]
      rcases eventually_nhds_iff.mp ht₀ with ⟨V, hV_sub, hV_open, ht₀V⟩
      refine ⟨Subtype.val ⁻¹' V, fun t ht μ => hV_sub t.1 ht t.2 μ,
        hV_open.preimage continuous_subtype_val, ht₀V⟩
    have hV_ueq := CompactSpace.uniformEquicontinuous_of_equicontinuous hV_eq
    rw [Metric.uniformEquicontinuous_iff] at hV_ueq
    rcases hV_ueq ε hε with ⟨δ₁, hδ₁, hV_bound⟩
    refine ⟨δ₁, hδ₁, fun μ hμ s hs t ht hst => ?_⟩
    have h1 := hV_bound ⟨s, hs⟩ ⟨t, ht⟩ (by simpa [Subtype.dist_eq, Real.dist_eq] using hst) ⟨μ, hμ⟩
    exact h1.le
  have hU_uc : ∃ δ₂ > 0, ∀ μ ∈ stdSimplex ℝ Θ, ∀ s ∈ M.T, ∀ t ∈ M.T,
      |s - t| < δ₂ → |M.U μ s - M.U μ t| ≤ ε / 2 := by
    have hKD : IsCompact M.D := (isCompact_stdSimplex ℝ Θ).prod isCompact_Icc
    have hUc := hKD.uniformContinuousOn_of_continuous h2.1
    rw [Metric.uniformContinuousOn_iff] at hUc
    rcases hUc (ε / 2) (half_pos hε) with ⟨δ₂, hδ₂, hU_bound⟩
    refine ⟨δ₂, hδ₂, fun μ hμ s hs t ht hst => ?_⟩
    have hdist : dist (μ, s) (μ, t) < δ₂ := by
      rw [Prod.dist_eq]
      simpa [Real.dist_eq] using max_lt hδ₂ hst
    have h1 := hU_bound (μ, s) ⟨hμ, hs⟩ (μ, t) ⟨hμ, ht⟩ hdist
    simpa [Real.dist_eq] using h1.le
  rcases hV_uc with ⟨δ₁, hδ₁, hV_bd⟩
  rcases hU_uc with ⟨δ₂, hδ₂, hU_bd⟩
  set δ := min (δ₁ / 2) (δ₂ / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have hδ_lt1 : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
  have hδ_lt2 : δ < δ₂ := (min_le_right _ _).trans_lt (half_lt_self hδ₂)
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  have hprob_ν : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
  let P : Measure (((Θ → ℝ) × ℝ) × ℝ) := f.prod ν
  have hprob_P : IsProbabilityMeasure P := inferInstance
  let φ : ((Θ → ℝ) × ℝ) × ℝ → (Θ → ℝ) × ℝ := fun q =>
    (q.1.1, min M.Tbar (q.1.2 + δ * q.2))
  have hφ_meas : Measurable φ :=
    measurable_fst.fst.prodMk (measurable_const.min (measurable_fst.snd.add (measurable_const.mul measurable_snd)))
  let f' : Measure ((Θ → ℝ) × ℝ) := P.map φ
  have hprob_f' : IsProbabilityMeasure f' := Measure.isProbabilityMeasure_map hφ_meas.aemeasurable
  have hMD_meas : MeasurableSet M.D := ((isClosed_stdSimplex ℝ Θ).prod isClosed_Icc).measurableSet
  have hP_ae1 : ∀ᵐ q ∂P, q.1 ∈ M.D := by
    rw [ae_iff]
    have hset : {q : ((Θ → ℝ) × ℝ) × ℝ | ¬ q.1 ∈ M.D} = M.Dᶜ ×ˢ univ := by ext q; simp
    rw [hset, Measure.prod_prod, hf.2.1, zero_mul]
  have hP_ae2 : ∀ᵐ q ∂P, q.2 ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff]
    have hset : {q : ((Θ → ℝ) × ℝ) × ℝ | ¬ q.2 ∈ Ioo (0 : ℝ) 1} = univ ×ˢ (Ioo (0 : ℝ) 1)ᶜ := by
      ext q; simp
    have hνc : ν (Ioo (0 : ℝ) 1)ᶜ = 0 := by simp [ν, Measure.restrict_apply measurableSet_Ioo.compl]
    rw [hset, Measure.prod_prod, hνc, mul_zero]
  have hP_ae : ∀ᵐ q ∂P, q.1 ∈ M.D ∧ q.2 ∈ Ioo (0 : ℝ) 1 := hP_ae1.and hP_ae2
  have hφ_mem : ∀ q, q.1 ∈ M.D → q.2 ∈ Ioo (0 : ℝ) 1 → φ q ∈ M.D := fun q hq1 hq2 =>
    ⟨hq1.1, ⟨le_min hM.Tbar_pos.le (add_nonneg hq1.2.1 (mul_nonneg hδ.le hq2.1.le)), min_le_left _ _⟩⟩
  have hf'_mem : M.InDeltaMu0 f' := by
    refine ⟨hprob_f', ?_, ?_⟩
    · rw [Measure.map_apply hφ_meas hMD_meas.compl]
      change P {q | ¬ φ q ∈ M.D} = 0
      rw [← ae_iff]
      exact hP_ae.mono fun q hq => hφ_mem q hq.1 hq.2
    · intro θ
      have h_int_eq : ∫ p, p.1 θ ∂f' = ∫ q, (φ q).1 θ ∂P :=
        integral_map hφ_meas.aemeasurable
          ((continuous_apply θ).comp continuous_fst).measurable.aestronglyMeasurable
      rw [h_int_eq]
      have h_coord_int_f : Integrable (fun p : (Θ → ℝ) × ℝ => p.1 θ) f :=
        Integrable.of_bound ((continuous_apply θ).comp continuous_fst).measurable.aestronglyMeasurable 1
          (hfD.mono fun p hp => by
            rw [Real.norm_of_nonneg (hp.1.1 θ)]
            exact (Finset.single_le_sum (fun θ' _ => hp.1.1 θ') (Finset.mem_univ θ)).trans hp.1.2.le)
      have h_prod_int : ∫ q : ((Θ → ℝ) × ℝ) × ℝ, q.1.1 θ ∂P = ∫ p, p.1 θ ∂f := by
        have hi : Integrable (fun q : ((Θ → ℝ) × ℝ) × ℝ => q.1.1 θ) P := h_coord_int_f.comp_fst ν
        have hp := integral_prod (fun q : ((Θ → ℝ) × ℝ) × ℝ => q.1.1 θ) hi
        simpa [integral_const, smul_eq_mul] using hp
      exact h_prod_int.trans (hf.2.2 θ)
  have hf'_no_atoms : ∀ t ∈ M.Tint, f' {p | p.2 = t} = 0 := by
    intro t ht
    have hset_meas : MeasurableSet ({p : (Θ → ℝ) × ℝ | p.2 = t}) :=
      measurable_snd (measurableSet_singleton t)
    rw [Measure.map_apply hφ_meas hset_meas]
    have hpre_meas : MeasurableSet (φ ⁻¹' {p : (Θ → ℝ) × ℝ | p.2 = t}) := hφ_meas hset_meas
    change (f.prod ν) (φ ⁻¹' {p : (Θ → ℝ) × ℝ | p.2 = t}) = 0
    rw [Measure.prod_apply hpre_meas]
    have hzero : ∀ p : (Θ → ℝ) × ℝ, ν {u : ℝ | (φ (p, u)).2 = t} = 0 := by
      intro p
      have hsub : {u : ℝ | (φ (p, u)).2 = t} ⊆ {(t - p.2) / δ} := by
        intro u hu
        change min M.Tbar (p.2 + δ * u) = t at hu
        have hlt : p.2 + δ * u < M.Tbar := by
          by_contra hge
          rw [min_eq_left (not_lt.1 hge)] at hu
          exact ht.2.ne hu.symm
        rw [min_eq_right hlt.le] at hu
        simp only [mem_singleton_iff]
        field_simp [hδ.ne']
        linarith
      exact measure_mono_null hsub (by simp [ν])
    simp [hzero]
  have hf'_uc : UniformContinuousOn (M.slack f') M.Tint :=
    uniformContinuousOn_slack_of_no_atoms M hM h2.1 f' hf'_mem hf'_no_atoms
  rcases hM.V_bdd with ⟨CV, hCV⟩
  have hV_int_f : Integrable (fun p : (Θ → ℝ) × ℝ => M.V p.1 p.2) f :=
    Integrable.of_bound (hM.V_meas.comp (measurable_fst.prodMk measurable_snd)).aestronglyMeasurable CV
      (hfD.mono fun p hp => by simpa [Real.norm_eq_abs] using hCV p hp)
  have hV_int_f' : Integrable (fun p : (Θ → ℝ) × ℝ => M.V p.1 p.2) f' :=
    Integrable.of_bound (hM.V_meas.comp (measurable_fst.prodMk measurable_snd)).aestronglyMeasurable CV
      ((ae_iff.2 hf'_mem.2.1).mono fun p hp => by simpa [Real.norm_eq_abs] using hCV p hp)
  have hV_ineq : ∫ p, M.V p.1 p.2 ∂f - ε ≤ ∫ p, M.V p.1 p.2 ∂f' := by
    have h1 : ∫ p, M.V p.1 p.2 ∂f' = ∫ q, M.V (φ q).1 (φ q).2 ∂P :=
      integral_map hφ_meas.aemeasurable
        (hM.V_meas.comp (measurable_fst.prodMk measurable_snd)).aestronglyMeasurable
    have hV_int_P : Integrable (fun q : ((Θ → ℝ) × ℝ) × ℝ => M.V q.1.1 q.1.2) P :=
      hV_int_f.comp_fst ν
    have h2' : ∫ p, M.V p.1 p.2 ∂f = ∫ q, M.V q.1.1 q.1.2 ∂P := by
      have hp := integral_prod (fun q : ((Θ → ℝ) × ℝ) × ℝ => M.V q.1.1 q.1.2) hV_int_P
      simpa [integral_const, smul_eq_mul] using hp.symm
    rw [h1, h2']
    have h_ae_le : ∀ᵐ q ∂P, M.V q.1.1 q.1.2 - ε ≤ M.V (φ q).1 (φ q).2 := by
      filter_upwards [hP_ae] with q hq
      have hφ_mem_q := hφ_mem q hq.1 hq.2
      have hdiff : |(φ q).2 - q.1.2| < δ₁ := by
        have hle : q.1.2 ≤ (φ q).2 := le_min hq.1.2.2 (by linarith [mul_nonneg hδ.le hq.2.1.le])
        have hle2 : (φ q).2 ≤ q.1.2 + δ * q.2 := min_le_right _ _
        rw [abs_of_nonneg (sub_nonneg.2 hle)]
        calc (φ q).2 - q.1.2 ≤ δ * q.2 := by linarith
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hq.2.2.le hδ.le
          _ < δ₁ := by linarith [hδ_lt1]
      have hbd := hV_bd q.1.1 hq.1.1 (φ q).2 hφ_mem_q.2 q.1.2 hq.1.2 hdiff
      linarith [abs_le.mp hbd]
    calc ∫ q, M.V q.1.1 q.1.2 ∂P - ε
        = ∫ q, (M.V q.1.1 q.1.2 - ε) ∂P := by
          rw [integral_sub hV_int_P (integrable_const ε), integral_const, smul_eq_mul]
          simp
      _ ≤ ∫ q, M.V (φ q).1 (φ q).2 ∂P :=
        integral_mono_ae (hV_int_P.sub (integrable_const ε))
          (hV_int_f'.comp_measurable hφ_meas) h_ae_le
  -- Integrability of U under f and f'
  rcases hM.U_bdd with ⟨CU, hCU⟩
  have hU_meas_q : Measurable (fun q : ((Θ → ℝ) × ℝ) × ℝ => M.U q.1.1 q.1.2) :=
    hM.U_meas.comp (measurable_fst.fst.prodMk measurable_fst.snd)
  have hU_meas_phi : Measurable (fun q : ((Θ → ℝ) × ℝ) × ℝ => M.U (φ q).1 (φ q).2) :=
    hM.U_meas.comp ((measurable_fst.comp hφ_meas).prodMk (measurable_snd.comp hφ_meas))
  have hU_int_P : Integrable (fun q : ((Θ → ℝ) × ℝ) × ℝ => M.U q.1.1 q.1.2) P :=
    Integrable.of_bound hU_meas_q.aestronglyMeasurable CU
      (hP_ae.mono fun q hq => by simpa [Real.norm_eq_abs] using hCU q.1 hq.1)
  have hU_int_phi : Integrable (fun q : ((Θ → ℝ) × ℝ) × ℝ => M.U (φ q).1 (φ q).2) P :=
    Integrable.of_bound hU_meas_phi.aestronglyMeasurable CU
      (hP_ae.mono fun q hq => by simpa [Real.norm_eq_abs] using hCU (φ q) (hφ_mem q hq.1 hq.2))
  have h_coord_int_P : ∀ θ, Integrable (fun q : ((Θ → ℝ) × ℝ) × ℝ => q.1.1 θ) P := fun θ =>
    Integrable.of_bound ((continuous_apply θ).comp continuous_fst.fst).measurable.aestronglyMeasurable 1
      (hP_ae.mono fun q hq => by
        rw [Real.norm_of_nonneg (hq.1.1.1 θ)]
        exact (Finset.single_le_sum (fun θ' _ => hq.1.1.1 θ') (Finset.mem_univ θ)).trans hq.1.1.2.le)
  have hslack_ineq : ∀ t ∈ M.Tint, M.slack f t - ε ≤ M.slack f' t := by
    intro t ht
    have htT : t ∈ M.T := ⟨ht.1, ht.2.le⟩
    set S' : Set (((Θ → ℝ) × ℝ) × ℝ) := φ ⁻¹' {p : (Θ → ℝ) × ℝ | t < p.2}
    set A : Set (((Θ → ℝ) × ℝ) × ℝ) := {q | t < q.1.2 ∧ q.2 ∈ Ioo (0 : ℝ) 1}
    set B : Set (((Θ → ℝ) × ℝ) × ℝ) := {q | q.1.2 ≤ t ∧ t < (φ q).2 ∧ q.2 ∈ Ioo (0 : ℝ) 1}
    have hS'_meas : MeasurableSet S' := hφ_meas (measurableSet_lt measurable_const measurable_snd)
    have hA_meas : MeasurableSet A :=
      (measurableSet_lt measurable_const measurable_fst.snd).inter
        (measurableSet_Ioo.preimage measurable_snd)
    have hB_meas : MeasurableSet B :=
      (measurableSet_le measurable_fst.snd measurable_const).inter
        ((measurableSet_lt measurable_const (measurable_snd.comp hφ_meas)).inter
          (measurableSet_Ioo.preimage measurable_snd))
    have hAB_disj : Disjoint A B := Set.disjoint_left.2 fun q hqA hqB => not_lt.2 hqB.1 hqA.1
    have hS'_ae : S' =ᵐ[P] (A ∪ B : Set _) := by
      filter_upwards [hP_ae] with q hq
      simp only [S', A, B, mem_preimage, mem_setOf_eq, mem_union, eq_iff_iff]
      constructor
      · intro hlt
        by_cases h1 : t < q.1.2
        · exact Or.inl ⟨h1, hq.2⟩
        · exact Or.inr ⟨not_lt.1 h1, hlt, hq.2⟩
      · rintro (⟨h1, h2⟩ | ⟨_, h2, _⟩)
        · show t < min M.Tbar (q.1.2 + δ * q.2)
          exact lt_min ht.2 (by linarith [mul_nonneg hδ.le h2.1.le])
        · exact h2
    have hA_ae : A =ᵐ[P] ({q : ((Θ → ℝ) × ℝ) × ℝ | t < q.1.2} : Set _) := by
      filter_upwards [hP_ae] with q hq
      simp only [A, mem_setOf_eq, eq_iff_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, hq.2⟩⟩
    have h_cv_f' : M.contValue f' t =
        (∫ q in A, M.U (φ q).1 (φ q).2 ∂P) + ∫ q in B, M.U (φ q).1 (φ q).2 ∂P := by
      have h1 : M.contValue f' t = ∫ q in S', M.U (φ q).1 (φ q).2 ∂P := by
        rw [Model.contValue, ← integral_indicator (measurableSet_lt measurable_const measurable_snd)]
        have him := integral_map (μ := P) (φ := φ)
          (f := fun p : (Θ → ℝ) × ℝ => {a : (Θ → ℝ) × ℝ | t < a.2}.indicator (fun p => M.U p.1 p.2) p)
          hφ_meas.aemeasurable
          ((hM.U_meas.comp (measurable_fst.prodMk measurable_snd)).indicator
            (measurableSet_lt measurable_const measurable_snd)).aestronglyMeasurable
        change ∫ x, {a | t < a.2}.indicator (fun p => M.U p.1 p.2) x ∂P.map φ = _
        rw [him, ← integral_indicator hS'_meas]
        rfl
      rw [h1, setIntegral_congr_set hS'_ae, setIntegral_union hAB_disj hB_meas
        hU_int_phi.integrableOn hU_int_phi.integrableOn]
    have h_cv_f : M.contValue f t = ∫ q in A, M.U q.1.1 q.1.2 ∂P := by
      have h_ind : Integrable (fun q : ((Θ → ℝ) × ℝ) × ℝ => ({q : ((Θ → ℝ) × ℝ) × ℝ | t < q.1.2}).indicator
          (fun q => M.U q.1.1 q.1.2) q) P :=
        hU_int_P.indicator (measurableSet_lt measurable_const measurable_fst.snd)
      have h_prod := integral_prod _ h_ind
      have h_lhs : ∫ p : (Θ → ℝ) × ℝ, ∫ _u : ℝ, ({q : ((Θ → ℝ) × ℝ) × ℝ | t < q.1.2}).indicator
          (fun q => M.U q.1.1 q.1.2) (p, _u) ∂ν ∂f =
          ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, M.U p.1 p.2 ∂f := by
        rw [← integral_indicator (measurableSet_lt measurable_const measurable_snd)]
        congr 1; ext p
        by_cases hp : t < p.2 <;> simp [hp]
      rw [Model.contValue, ← h_lhs]
      have h_eq1 : ∫ q in A, M.U q.1.1 q.1.2 ∂P =
          ∫ q in {q : ((Θ → ℝ) × ℝ) × ℝ | t < q.1.2}, M.U q.1.1 q.1.2 ∂P :=
        setIntegral_congr_set hA_ae
      rw [h_eq1, ← integral_indicator (measurableSet_lt measurable_const measurable_fst.snd)]
      exact h_prod.symm
    have h_cb_f' : contBelief f' t = (fun θ => ∫ q in A, q.1.1 θ ∂P) + (fun θ => ∫ q in B, q.1.1 θ ∂P) := by
      ext θ
      have h1 : contBelief f' t θ = ∫ q in S', (φ q).1 θ ∂P := by
        rw [contBelief, ← integral_indicator (measurableSet_lt measurable_const measurable_snd)]
        have him := integral_map (μ := P) (φ := φ)
          (f := fun p : (Θ → ℝ) × ℝ => {a : (Θ → ℝ) × ℝ | t < a.2}.indicator (fun p => p.1 θ) p)
          hφ_meas.aemeasurable
          (((continuous_apply θ).comp continuous_fst).measurable.indicator
            (measurableSet_lt measurable_const measurable_snd)).aestronglyMeasurable
        change ∫ x, {a | t < a.2}.indicator (fun p => p.1 θ) x ∂P.map φ = _
        rw [him, ← integral_indicator hS'_meas]
        rfl
      rw [h1, setIntegral_congr_set hS'_ae, setIntegral_union hAB_disj hB_meas
        (h_coord_int_P θ).integrableOn (h_coord_int_P θ).integrableOn]
      rfl
    have h_cb_f : contBelief f t = fun θ => ∫ q in A, q.1.1 θ ∂P := by
      ext θ
      have h_ind : Integrable (fun q : ((Θ → ℝ) × ℝ) × ℝ => ({q : ((Θ → ℝ) × ℝ) × ℝ | t < q.1.2}).indicator
          (fun q => q.1.1 θ) q) P :=
        (h_coord_int_P θ).indicator (measurableSet_lt measurable_const measurable_fst.snd)
      have h_prod := integral_prod _ h_ind
      have h_lhs : ∫ p : (Θ → ℝ) × ℝ, ∫ _u : ℝ, ({q : ((Θ → ℝ) × ℝ) × ℝ | t < q.1.2}).indicator
          (fun q => q.1.1 θ) (p, _u) ∂ν ∂f =
          ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, p.1 θ ∂f := by
        rw [← integral_indicator (measurableSet_lt measurable_const measurable_snd)]
        congr 1; ext p
        by_cases hp : t < p.2 <;> simp [hp]
      rw [contBelief, ← h_lhs]
      have h_eq1 : ∫ q in A, q.1.1 θ ∂P =
          ∫ q in {q : ((Θ → ℝ) × ℝ) × ℝ | t < q.1.2}, q.1.1 θ ∂P :=
        setIntegral_congr_set hA_ae
      rw [h_eq1, ← integral_indicator (measurableSet_lt measurable_const measurable_fst.snd)]
      exact h_prod.symm
    -- Bound on A: ∫_A U(φ q) ≥ ∫_A U(q.1) - (ε/2) * P.real A
    have hA_bound : (∫ q in A, M.U q.1.1 q.1.2 ∂P) - (ε / 2) * P.real A ≤
        ∫ q in A, M.U (φ q).1 (φ q).2 ∂P := by
      have h_ae_A : ∀ᵐ q ∂(P.restrict A), M.U q.1.1 q.1.2 - ε / 2 ≤ M.U (φ q).1 (φ q).2 := by
        filter_upwards [ae_restrict_of_ae hP_ae] with q hq
        have hφ_mem_q := hφ_mem q hq.1 hq.2
        have hdiff : |(φ q).2 - q.1.2| < δ₂ := by
          have hle : q.1.2 ≤ (φ q).2 := le_min hq.1.2.2 (by linarith [mul_nonneg hδ.le hq.2.1.le])
          have hle2 : (φ q).2 ≤ q.1.2 + δ * q.2 := min_le_right _ _
          rw [abs_of_nonneg (sub_nonneg.2 hle)]
          calc (φ q).2 - q.1.2 ≤ δ * q.2 := by linarith
            _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hq.2.2.le hδ.le
            _ < δ₂ := by linarith [hδ_lt2]
        have hbd := hU_bd q.1.1 hq.1.1 (φ q).2 hφ_mem_q.2 q.1.2 hq.1.2 hdiff
        linarith [abs_le.mp hbd]
      have hsub : (∫ q in A, M.U q.1.1 q.1.2 ∂P) - (ε / 2) * P.real A =
          ∫ q in A, (M.U q.1.1 q.1.2 - ε / 2) ∂P := by
        rw [integral_sub hU_int_P.integrableOn integrableOn_const, setIntegral_const, smul_eq_mul, mul_comm]
      rw [hsub]
      exact integral_mono_ae (hU_int_P.integrableOn.sub integrableOn_const) hU_int_phi.integrableOn h_ae_A
    -- Bound on B: ∫_B U(φ q) ≥ Uhom (∫_B μ) t - (ε/2) * P.real B
    have hB_bound : M.Uhom (fun θ => ∫ q in B, q.1.1 θ ∂P) t - (ε / 2) * P.real B ≤
        ∫ q in B, M.U (φ q).1 (φ q).2 ∂P := by
      have h_ae_B : ∀ᵐ q ∂(P.restrict B), M.U q.1.1 t - ε / 2 ≤ M.U (φ q).1 (φ q).2 := by
        filter_upwards [ae_restrict_mem hB_meas, ae_restrict_of_ae hP_ae] with q hqB hq
        have hφ_mem_q := hφ_mem q hq.1 hq.2
        have hdiff : |(φ q).2 - t| < δ₂ := by
          have hle : t ≤ (φ q).2 := hqB.2.1.le
          have hle2 : (φ q).2 ≤ q.1.2 + δ * q.2 := min_le_right _ _
          rw [abs_of_nonneg (sub_nonneg.2 hle)]
          calc (φ q).2 - t ≤ q.1.2 + δ * q.2 - t := by linarith
            _ ≤ δ * q.2 := by linarith [hqB.1]
            _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hq.2.2.le hδ.le
            _ < δ₂ := by linarith [hδ_lt2]
        have hbd := hU_bd q.1.1 hq.1.1 (φ q).2 hφ_mem_q.2 t htT hdiff
        linarith [abs_le.mp hbd]
      have hUt_int : Integrable (fun q : ((Θ → ℝ) × ℝ) × ℝ => M.U q.1.1 t) (P.restrict B) :=
        Integrable.of_bound (hM.U_meas.comp (measurable_fst.fst.prodMk measurable_const)).aestronglyMeasurable
          CU (ae_restrict_of_ae (hP_ae.mono fun q hq => by simpa [Real.norm_eq_abs] using hCU (q.1.1, t) ⟨hq.1.1, htT⟩))
      have hjensen_B := uhom_integral_le M hM h2.1 (P.restrict B) (fun q => q.1.1)
        measurable_fst.fst (ae_restrict_of_ae (hP_ae.mono fun q hq => hq.1.1)) htT
      have hmono_B : (∫ q in B, M.U q.1.1 t ∂P) - (ε / 2) * P.real B ≤
          ∫ q in B, M.U (φ q).1 (φ q).2 ∂P := by
        have hsub : (∫ q in B, M.U q.1.1 t ∂P) - (ε / 2) * P.real B =
            ∫ q in B, (M.U q.1.1 t - ε / 2) ∂P := by
          rw [integral_sub hUt_int integrableOn_const, setIntegral_const, smul_eq_mul, mul_comm]
        rw [hsub]
        exact integral_mono_ae (hUt_int.sub integrableOn_const) hU_int_phi.integrableOn h_ae_B
      linarith
    -- Subadditivity of Uhom
    have h_subadd : M.Uhom (contBelief f' t) t ≤
        M.Uhom (contBelief f t) t + M.Uhom (fun θ => ∫ q in B, q.1.1 θ ∂P) t := by
      rw [h_cb_f', ← h_cb_f]
      refine uhom_subadditive M hM (fun θ => ?_) (fun θ => ?_) htT
      · rw [h_cb_f]
        exact setIntegral_nonneg_of_ae (hP_ae.mono fun q hq => hq.1.1.1 θ)
      · exact setIntegral_nonneg_of_ae (hP_ae.mono fun q hq => hq.1.1.1 θ)
    -- P.real A + P.real B ≤ 1
    have h_mass : P.real A + P.real B ≤ 1 := by
      have h1 : P.real (A ∪ B) = P.real A + P.real B :=
        measureReal_union hAB_disj hB_meas
      rw [← h1]
      exact measureReal_le_one
    rw [Model.slack, Model.slack, h_cv_f', h_cv_f]
    nlinarith [half_pos hε]
  exact ⟨f', hf'_mem, hf'_uc, hV_ineq, hslack_ineq⟩
