-- Prove2me | solution 1 for PersuasionStopping.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T08:46:07.72435+00:00
-- url     : https://prove2.me/submissions/126693cb-db66-4606-a9c9-ffe9faf52b0f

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

private lemma lemma_5_aux {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing) (h2 : M.Assumption2)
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


/-! ## Section 1: Basic Measure, Slack, Convexity, and Weak Duality Lemmas -/

private lemma uhom_measurable {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing) :
    Measurable (Function.uncurry (M.Uhom : (Θ → ℝ) → ℝ → ℝ)) := by
  have hsum : Measurable (fun q : (Θ → ℝ) × ℝ => ∑ θ, q.1 θ) :=
    Finset.measurable_sum _ fun θ _ => ((continuous_apply θ).comp continuous_fst).measurable
  have hzero : MeasurableSet {q : (Θ → ℝ) × ℝ | ∑ θ, q.1 θ = 0} :=
    hsum (measurableSet_singleton 0)
  have hnorm : Measurable (fun q : (Θ → ℝ) × ℝ => ((∑ θ, q.1 θ)⁻¹ • q.1, q.2)) :=
    (hsum.inv.smul measurable_fst).prodMk measurable_snd
  have hbranch : Measurable (fun q : (Θ → ℝ) × ℝ =>
      (∑ θ, q.1 θ) * M.U ((∑ θ, q.1 θ)⁻¹ • q.1) q.2) :=
    hsum.mul (hM.U_meas.comp hnorm)
  exact Measurable.ite hzero measurable_const hbranch

private lemma inDeltaMu0_integrable_V {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) :
    Integrable (fun p : (Θ → ℝ) × ℝ => M.V p.1 p.2) f := by
  haveI := hf.1
  rcases hM.V_bdd with ⟨CV, hCV⟩
  exact Integrable.of_bound (hM.V_meas.comp (measurable_fst.prodMk measurable_snd)).aestronglyMeasurable CV
    ((ae_iff.2 hf.2.1).mono fun p hp => by simpa [Real.norm_eq_abs] using hCV p hp)

private lemma inDeltaMu0_integrable_U {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) :
    Integrable (fun p : (Θ → ℝ) × ℝ => M.U p.1 p.2) f := by
  haveI := hf.1
  rcases hM.U_bdd with ⟨CU, hCU⟩
  exact Integrable.of_bound (hM.U_meas.comp (measurable_fst.prodMk measurable_snd)).aestronglyMeasurable CU
    ((ae_iff.2 hf.2.1).mono fun p hp => by simpa [Real.norm_eq_abs] using hCU p hp)

private lemma inDeltaMu0_integrable_coord {Θ : Type} [Fintype Θ] (M : Model Θ)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) (θ : Θ) :
    Integrable (fun p : (Θ → ℝ) × ℝ => p.1 θ) f := by
  haveI := hf.1
  exact Integrable.of_bound ((continuous_apply θ).comp continuous_fst).measurable.aestronglyMeasurable 1
    ((ae_iff.2 hf.2.1).mono fun p hp => by
      rw [Real.norm_of_nonneg (hp.1.1 θ)]
      exact (Finset.single_le_sum (fun θ' _ => hp.1.1 θ') (Finset.mem_univ θ)).trans hp.1.2.le)

private lemma contBelief_nonneg {Θ : Type} [Fintype Θ] (M : Model Θ)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) (t : ℝ) (θ : Θ) :
    0 ≤ contBelief f t θ :=
  setIntegral_nonneg_of_ae ((ae_iff.2 hf.2.1).mono fun p hp => hp.1.1 θ)

private lemma contBelief_le_one {Θ : Type} [Fintype Θ] (M : Model Θ)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) (t : ℝ) (θ : Θ) :
    contBelief f t θ ≤ 1 := by
  haveI := hf.1
  have h1 : contBelief f t θ ≤ ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, (1 : ℝ) ∂f := by
    refine setIntegral_mono_ae (inDeltaMu0_integrable_coord M hf θ).integrableOn
      (integrable_const (1 : ℝ)).integrableOn
      ((ae_iff.2 hf.2.1).mono fun p hp => ?_)
    exact (Finset.single_le_sum (fun θ' _ => hp.1.1 θ') (Finset.mem_univ θ)).trans hp.1.2.le
  refine h1.trans ?_
  simp only [setIntegral_const, smul_eq_mul, mul_one]
  exact measureReal_le_one

private lemma contBelief_measurable {Θ : Type} [Fintype Θ] (M : Model Θ)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) :
    Measurable (fun t => contBelief f t) := by
  haveI := hf.1
  refine measurable_pi_iff.2 fun θ => ?_
  refine Antitone.measurable fun s t hst => ?_
  have hint : Integrable (fun p : (Θ → ℝ) × ℝ => p.1 θ) f := inDeltaMu0_integrable_coord M hf θ
  have hsub : {p : (Θ → ℝ) × ℝ | t < p.2} ⊆ {p : (Θ → ℝ) × ℝ | s < p.2} :=
    fun p hp => lt_of_le_of_lt hst hp
  exact setIntegral_mono_set hint.integrableOn
    (ae_restrict_of_ae ((ae_iff.2 hf.2.1).mono fun p hp => hp.1.1 θ)) hsub.eventuallyLE

private lemma slack_measurable {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) :
    Measurable (M.slack f) := by
  haveI := hf.1
  rcases hM.U_bdd with ⟨CU, hCU⟩
  have hCU0 : 0 ≤ CU :=
    (abs_nonneg _).trans (hCU (M.μ0, 0) ⟨hM.prior_mem, ⟨le_rfl, hM.Tbar_pos.le⟩⟩)
  have hfD : ∀ᵐ p ∂f, p ∈ M.D := ae_iff.2 hf.2.1
  have hU_int : Integrable (fun p : (Θ → ℝ) × ℝ => M.U p.1 p.2 + CU) f :=
    (inDeltaMu0_integrable_U M hM hf).add (integrable_const CU)
  have h_pos_meas : Measurable (fun t => ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, (M.U p.1 p.2 + CU) ∂f) := by
    refine Antitone.measurable fun s t hst => ?_
    have hsub : {p : (Θ → ℝ) × ℝ | t < p.2} ⊆ {p : (Θ → ℝ) × ℝ | s < p.2} :=
      fun p hp => lt_of_le_of_lt hst hp
    exact setIntegral_mono_set hU_int.integrableOn
      (ae_restrict_of_ae (hfD.mono fun p hp =>
        show 0 ≤ M.U p.1 p.2 + CU by have := (abs_le.mp (hCU p hp)).1; linarith))
      hsub.eventuallyLE
  have h_mass_meas : Measurable (fun t => f.real {p : (Θ → ℝ) × ℝ | t < p.2}) := by
    refine Antitone.measurable fun s t hst => ?_
    exact measureReal_mono fun p hp => lt_of_le_of_lt hst hp
  have h_cv_eq : M.contValue f = fun t =>
      (∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, (M.U p.1 p.2 + CU) ∂f) -
        CU * f.real {p : (Θ → ℝ) × ℝ | t < p.2} := by
    ext t
    have hS : MeasurableSet {p : (Θ → ℝ) × ℝ | t < p.2} :=
      measurableSet_lt measurable_const measurable_snd
    rw [Model.contValue, integral_add (inDeltaMu0_integrable_U M hM hf).integrableOn integrableOn_const,
      setIntegral_const, smul_eq_mul, mul_comm]
    ring
  have h_cv_meas : Measurable (M.contValue f) := by
    rw [h_cv_eq]
    exact h_pos_meas.sub (measurable_const.mul h_mass_meas)
  have h_uhom_meas : Measurable (fun t => M.Uhom (contBelief f t) t) :=
    (uhom_measurable M hM).comp ((contBelief_measurable M hf).prodMk measurable_id)
  exact h_cv_meas.sub h_uhom_meas

private lemma slack_abs_le {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    (hU : ContinuousOn (Function.uncurry M.U) M.D)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) {CU : ℝ}
    (hCU : ∀ p ∈ M.D, |M.U p.1 p.2| ≤ CU) {t : ℝ} (ht : t ∈ M.T) :
    |M.slack f t| ≤ 2 * CU := by
  haveI := hf.1
  have hfD : ∀ᵐ p ∂f, p ∈ M.D := ae_iff.2 hf.2.1
  have hU_int := inDeltaMu0_integrable_U M hM hf
  have hcv : |M.contValue f t| ≤ CU := by
    rw [Model.contValue, ← Real.norm_eq_abs]
    calc ‖∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, M.U p.1 p.2 ∂f‖
        ≤ ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, ‖M.U p.1 p.2‖ ∂f := norm_integral_le_integral_norm _
      _ ≤ ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, CU ∂f :=
          integral_mono_ae hU_int.integrableOn.norm integrableOn_const
            (ae_restrict_of_ae (hfD.mono fun p hp => by simpa [Real.norm_eq_abs] using hCU p hp))
      _ = CU * f.real {p : (Θ → ℝ) × ℝ | t < p.2} := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ CU * 1 := by
          have hCU0 : 0 ≤ CU :=
            (abs_nonneg _).trans (hCU (M.μ0, 0) ⟨hM.prior_mem, ⟨le_rfl, hM.Tbar_pos.le⟩⟩)
          exact mul_le_mul_of_nonneg_left measureReal_le_one hCU0
      _ = CU := mul_one CU
  have huh : |M.Uhom (contBelief f t) t| ≤ CU := by
    rw [Model.Uhom]
    split_ifs with h0
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hCU (M.μ0, 0) ⟨hM.prior_mem, ⟨le_rfl, hM.Tbar_pos.le⟩⟩)
    · have hmem : ((∑ θ, contBelief f t θ)⁻¹ • contBelief f t, t) ∈ M.D :=
        ⟨smul_inv_sum_mem_simplex (contBelief_nonneg M hf t) h0, ht⟩
      have hsum_nn : 0 ≤ ∑ θ, contBelief f t θ :=
        Finset.sum_nonneg fun θ _ => contBelief_nonneg M hf t θ
      have hsum_le1 : ∑ θ, contBelief f t θ ≤ 1 := by
        have h_coord := inDeltaMu0_integrable_coord M hf
        calc ∑ θ, contBelief f t θ
            = ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, ∑ θ, p.1 θ ∂f := by
                simp_rw [contBelief]
                rw [← integral_finsetSum _ fun θ _ => (h_coord θ).integrableOn]
          _ = ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, (1 : ℝ) ∂f :=
                setIntegral_congr_ae (measurableSet_lt measurable_const measurable_snd)
                  (hfD.mono fun p hp _ => hp.1.2)
          _ = f.real {p : (Θ → ℝ) × ℝ | t < p.2} := by simp
          _ ≤ 1 := measureReal_le_one
      rw [abs_mul, abs_of_nonneg hsum_nn]
      calc (∑ θ, contBelief f t θ) * |M.U ((∑ θ, contBelief f t θ)⁻¹ • contBelief f t) t|
          ≤ 1 * CU := mul_le_mul hsum_le1 (hCU _ hmem) (abs_nonneg _) zero_le_one
        _ = CU := one_mul CU
  rw [Model.slack]
  exact (abs_sub _ _).trans (by linarith)

private lemma integrable_slack {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    (hU : ContinuousOn (Function.uncurry M.U) M.D)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f)
    {Λ : Measure ℝ} [IsFiniteMeasure Λ] (hΛ : Λ M.Tᶜ = 0) :
    Integrable (M.slack f) Λ := by
  rcases hM.U_bdd with ⟨CU, hCU⟩
  refine Integrable.of_bound (slack_measurable M hM hf).aestronglyMeasurable (2 * CU) ?_
  filter_upwards [ae_iff.2 hΛ] with t ht
  simpa [Real.norm_eq_abs] using slack_abs_le M hM hU hf hCU ht

private lemma slack_right_continuous {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    (hU : ContinuousOn (Function.uncurry M.U) M.D)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) {t₀ : ℝ} (ht₀ : t₀ ∈ M.Tint) :
    Tendsto (M.slack f) (𝓝[>] t₀) (𝓝 (M.slack f t₀)) := by
  haveI := hf.1
  have hfD : ∀ᵐ p ∂f, p ∈ M.D := ae_iff.2 hf.2.1
  have htend_set : ∀ (F : ((Θ → ℝ) × ℝ) → ℝ) (hF_meas : AEStronglyMeasurable F f)
      (C : ℝ) (hF_bd : ∀ᵐ p ∂f, ‖F p‖ ≤ C),
      Tendsto (fun t => ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, F p ∂f) (𝓝[>] t₀)
        (𝓝 (∫ p in {p : (Θ → ℝ) × ℝ | t₀ < p.2}, F p ∂f)) := by
    intro F hF_meas C hF_bd
    have hC0 : 0 ≤ C := by
      rcases hF_bd.exists with ⟨p, hp⟩
      exact (norm_nonneg _).trans hp
    let S : ℝ → Set ((Θ → ℝ) × ℝ) := fun t => {p | t < p.2}
    have hS_meas : ∀ t, MeasurableSet (S t) := fun t =>
      measurableSet_lt measurable_const measurable_snd
    have h_ind_meas : ∀ᶠ t in 𝓝[>] t₀, AEStronglyMeasurable (fun p => (S t).indicator F p) f :=
      Eventually.of_forall fun t => hF_meas.indicator (hS_meas t)
    have h_bound : ∀ᶠ t in 𝓝[>] t₀, ∀ᵐ p ∂f, ‖(S t).indicator F p‖ ≤ C :=
      Eventually.of_forall fun t => hF_bd.mono fun p hp => by
        by_cases hpS : p ∈ S t
        · simpa [hpS] using hp
        · simp [hpS, hC0]
    have h_lim : ∀ᵐ p ∂f, Tendsto (fun t => (S t).indicator F p) (𝓝[>] t₀) (𝓝 ((S t₀).indicator F p)) :=
      Eventually.of_forall fun p => by
        by_cases hlt : t₀ < p.2
        · have hev : ∀ᶠ t in 𝓝[>] t₀, t < p.2 := nhdsWithin_le_nhds (Iio_mem_nhds hlt)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with t ht
          simp [S, hlt, ht]
        · have hev : ∀ᶠ t in 𝓝[>] t₀, ¬ t < p.2 := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            exact not_lt.2 ((not_lt.1 hlt).trans ht.le)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with t ht
          simp [S, hlt, ht]
    have h_tend := tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      h_ind_meas h_bound (integrable_const C) h_lim
    simpa [integral_indicator (hS_meas _)] using h_tend
  rcases hM.U_bdd with ⟨CU, hCU⟩
  have ht_cv : Tendsto (M.contValue f) (𝓝[>] t₀) (𝓝 (M.contValue f t₀)) :=
    htend_set (fun p => M.U p.1 p.2)
      (hM.U_meas.comp (measurable_fst.prodMk measurable_snd)).aestronglyMeasurable
      CU (hfD.mono fun p hp => by simpa [Real.norm_eq_abs] using hCU p hp)
  have ht_cb : Tendsto (contBelief f) (𝓝[>] t₀) (𝓝 (contBelief f t₀)) := by
    rw [tendsto_pi_nhds]
    intro θ
    exact htend_set (fun p => p.1 θ)
      ((continuous_apply θ).comp continuous_fst).measurable.aestronglyMeasurable
      1 (hfD.mono fun p hp => by
        rw [Real.norm_of_nonneg (hp.1.1 θ)]
        exact (Finset.single_le_sum (fun θ' _ => hp.1.1 θ') (Finset.mem_univ θ)).trans hp.1.2.le)
  have ht_uhom : Tendsto (fun t => M.Uhom (contBelief f t) t) (𝓝[>] t₀)
      (𝓝 (M.Uhom (contBelief f t₀) t₀)) := by
    have hcont := uhom_continuousOn M hM hU (contBelief f t₀, t₀)
      ⟨contBelief_nonneg M hf t₀, ⟨ht₀.1, ht₀.2.le⟩⟩
    rw [ContinuousWithinAt] at hcont
    have h_ev : ∀ᶠ t in 𝓝[>] t₀, (contBelief f t, t) ∈ {x : Θ → ℝ | ∀ θ, 0 ≤ x θ} ×ˢ M.T := by
      have h1 : ∀ᶠ t in 𝓝[>] t₀, t < M.Tbar := nhdsWithin_le_nhds (Iio_mem_nhds ht₀.2)
      filter_upwards [self_mem_nhdsWithin, h1] with t ht1 ht2
      exact ⟨contBelief_nonneg M hf t, ⟨ht₀.1.trans ht1.le, ht2.le⟩⟩
    have h_pair : Tendsto (fun t => (contBelief f t, t)) (𝓝[>] t₀)
        (𝓝[{x : Θ → ℝ | ∀ θ, 0 ≤ x θ} ×ˢ M.T] (contBelief f t₀, t₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa [nhds_prod_eq] using ht_cb.prodMk nhdsWithin_le_nhds, h_ev⟩
    exact hcont.comp h_pair
  exact ht_cv.sub ht_uhom

private noncomputable def mixMeas {Θ : Type} (f₁ f₂ : Measure ((Θ → ℝ) × ℝ)) (α : ℝ) :
    Measure ((Θ → ℝ) × ℝ) :=
  ENNReal.ofReal α • f₁ + ENNReal.ofReal (1 - α) • f₂

private lemma inDeltaMu0_mix {Θ : Type} [Fintype Θ] (M : Model Θ)
    {f₁ f₂ : Measure ((Θ → ℝ) × ℝ)} (hf₁ : M.InDeltaMu0 f₁) (hf₂ : M.InDeltaMu0 f₂)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    M.InDeltaMu0 (mixMeas f₁ f₂ α) := by
  haveI := hf₁.1
  haveI := hf₂.1
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα1
  have hprob : IsProbabilityMeasure (mixMeas f₁ f₂ α) := by
    refine ⟨?_⟩
    simp only [mixMeas, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hα0 h1α]
    simp
  refine ⟨hprob, ?_, ?_⟩
  · simp [mixMeas, hf₁.2.1, hf₂.2.1]
  · intro θ
    have h1 := inDeltaMu0_integrable_coord M hf₁ θ
    have h2 := inDeltaMu0_integrable_coord M hf₂ θ
    simp only [mixMeas]
    rw [integral_add_measure (h1.smul_measure ENNReal.ofReal_lt_top.ne)
      (h2.smul_measure ENNReal.ofReal_lt_top.ne),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal hα0, ENNReal.toReal_ofReal h1α, hf₁.2.2 θ, hf₂.2.2 θ]
    ring

private lemma integral_V_mix {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    {f₁ f₂ : Measure ((Θ → ℝ) × ℝ)} (hf₁ : M.InDeltaMu0 f₁) (hf₂ : M.InDeltaMu0 f₂)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∫ p, M.V p.1 p.2 ∂(mixMeas f₁ f₂ α) =
      α * ∫ p, M.V p.1 p.2 ∂f₁ + (1 - α) * ∫ p, M.V p.1 p.2 ∂f₂ := by
  have h1 := inDeltaMu0_integrable_V M hM hf₁
  have h2 := inDeltaMu0_integrable_V M hM hf₂
  simp only [mixMeas]
  rw [integral_add_measure (h1.smul_measure ENNReal.ofReal_lt_top.ne)
    (h2.smul_measure ENNReal.ofReal_lt_top.ne),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hα0, ENNReal.toReal_ofReal (sub_nonneg.2 hα1)]

private lemma uhom_smul {Θ : Type} [Fintype Θ] (M : Model Θ)
    {c : ℝ} (hc : 0 ≤ c) (x : Θ → ℝ) (t : ℝ) :
    M.Uhom (c • x) t = c * M.Uhom x t := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [Model.Uhom]
  · simp only [Model.Uhom, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    by_cases hx : ∑ θ, x θ = 0
    · simp [hx]
    · have hcx : c * ∑ θ, x θ ≠ 0 := mul_ne_zero hcpos.ne' hx
      rw [if_neg hcx, if_neg hx]
      have hvec : (c * ∑ θ, x θ)⁻¹ • (c • x) = (∑ θ, x θ)⁻¹ • x := by
        ext θ
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp [hcpos.ne', hx]
      rw [hvec]
      ring

private lemma slack_concave {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    {f₁ f₂ : Measure ((Θ → ℝ) × ℝ)} (hf₁ : M.InDeltaMu0 f₁) (hf₂ : M.InDeltaMu0 f₂)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {t : ℝ} (ht : t ∈ M.T) :
    α * M.slack f₁ t + (1 - α) * M.slack f₂ t ≤ M.slack (mixMeas f₁ f₂ α) t := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα1
  have hU1 := (inDeltaMu0_integrable_U M hM hf₁).integrableOn (s := {p : (Θ → ℝ) × ℝ | t < p.2})
  have hU2 := (inDeltaMu0_integrable_U M hM hf₂).integrableOn (s := {p : (Θ → ℝ) × ℝ | t < p.2})
  have hcv : M.contValue (mixMeas f₁ f₂ α) t =
      α * M.contValue f₁ t + (1 - α) * M.contValue f₂ t := by
    simp only [Model.contValue, mixMeas, Measure.restrict_add, Measure.restrict_smul]
    rw [integral_add_measure (hU1.smul_measure ENNReal.ofReal_lt_top.ne)
      (hU2.smul_measure ENNReal.ofReal_lt_top.ne),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal hα0, ENNReal.toReal_ofReal h1α]
  have hcb : contBelief (mixMeas f₁ f₂ α) t =
      α • contBelief f₁ t + (1 - α) • contBelief f₂ t := by
    ext θ
    have hc1 := (inDeltaMu0_integrable_coord M hf₁ θ).integrableOn (s := {p : (Θ → ℝ) × ℝ | t < p.2})
    have hc2 := (inDeltaMu0_integrable_coord M hf₂ θ).integrableOn (s := {p : (Θ → ℝ) × ℝ | t < p.2})
    simp only [contBelief, mixMeas, Measure.restrict_add, Measure.restrict_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add_measure (hc1.smul_measure ENNReal.ofReal_lt_top.ne)
      (hc2.smul_measure ENNReal.ofReal_lt_top.ne),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal hα0, ENNReal.toReal_ofReal h1α]
  have huh : M.Uhom (contBelief (mixMeas f₁ f₂ α) t) t ≤
      α * M.Uhom (contBelief f₁ t) t + (1 - α) * M.Uhom (contBelief f₂ t) t := by
    rw [hcb]
    calc M.Uhom (α • contBelief f₁ t + (1 - α) • contBelief f₂ t) t
        ≤ M.Uhom (α • contBelief f₁ t) t + M.Uhom ((1 - α) • contBelief f₂ t) t :=
          uhom_subadditive M hM
            (fun θ => mul_nonneg hα0 (contBelief_nonneg M hf₁ t θ))
            (fun θ => mul_nonneg h1α (contBelief_nonneg M hf₂ t θ)) ht
      _ = α * M.Uhom (contBelief f₁ t) t + (1 - α) * M.Uhom (contBelief f₂ t) t := by
          rw [uhom_smul M hα0, uhom_smul M h1α]
  rw [Model.slack, Model.slack, Model.slack, hcv]
  linarith

private lemma weak_duality_aux {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    (hU : ContinuousOn (Function.uncurry M.U) M.D)
    {f : Measure ((Θ → ℝ) × ℝ)} {Λ : Measure ℝ}
    (hf : M.FeasibleR f) (hΛ : M.IsMultiplier Λ) :
    ((∫ p, M.V p.1 p.2 ∂f : ℝ) : EReal) ≤ M.outerSup Λ := by
  haveI := hΛ.1
  have hΛT : Λ M.Tᶜ = 0 :=
    measure_mono_null (fun t (ht : t ∉ M.T) (hTint : t ∈ M.Tint) => ht ⟨hTint.1, hTint.2.le⟩) hΛ.2
  have hint : Integrable (M.slack f) Λ := integrable_slack M hM hU hf.1 hΛT
  have hnn : 0 ≤ ∫ t, M.slack f t ∂Λ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_iff.2 hΛ.2] with t ht
    exact hf.2 t ht
  have hle : ∫ p, M.V p.1 p.2 ∂f ≤ M.lagrangian f Λ := by
    rw [Model.lagrangian]
    linarith
  exact (EReal.coe_le_coe_iff.2 hle).trans (le_iSup₂ (f := fun f _ => ((M.lagrangian f Λ : ℝ) : EReal)) f hf.1)

private lemma innerInf_of_feasibleR {Θ : Type} [Fintype Θ] (M : Model Θ)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.FeasibleR f) :
    M.innerInf f = ((∫ p, M.V p.1 p.2 ∂f : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · have h0 : M.IsMultiplier (0 : Measure ℝ) := ⟨by infer_instance, by simp⟩
    have hL0 : M.lagrangian f 0 = ∫ p, M.V p.1 p.2 ∂f := by simp [Model.lagrangian]
    calc M.innerInf f ≤ ((M.lagrangian f 0 : ℝ) : EReal) :=
          iInf₂_le (f := fun Λ _ => ((M.lagrangian f Λ : ℝ) : EReal)) 0 h0
      _ = ((∫ p, M.V p.1 p.2 ∂f : ℝ) : EReal) := by rw [hL0]
  · refine le_iInf₂ fun Λ hΛ => ?_
    haveI := hΛ.1
    have hnn : 0 ≤ ∫ t, M.slack f t ∂Λ := by
      by_cases hint : Integrable (M.slack f) Λ
      · refine integral_nonneg_of_ae ?_
        filter_upwards [ae_iff.2 hΛ.2] with t ht
        exact hf.2 t ht
      · rw [integral_undef hint]
    exact EReal.coe_le_coe_iff.2 (by rw [Model.lagrangian]; linarith)

private lemma innerInf_of_not_OCC {Θ : Type} [Fintype Θ] (M : Model Θ)
    {f : Measure ((Θ → ℝ) × ℝ)} (hOCC : ¬ M.OCC f) :
    M.innerInf f = ⊥ := by
  simp only [Model.OCC, not_forall, not_le] at hOCC
  rcases hOCC with ⟨t₀, ht₀, hneg⟩
  rw [Model.innerInf, iInf₂_eq_bot]
  intro b hb
  by_cases htop : b = ⊤
  · subst htop
    refine ⟨0, ⟨by infer_instance, by simp⟩, by simp⟩
  · have hbot : b ≠ ⊥ := hb.ne'
    set r : ℝ := b.toReal
    have hbr : (r : EReal) = b := EReal.coe_toReal htop hbot
    have hpos : 0 < -M.slack f t₀ := neg_pos.2 hneg
    set c : ℝ := max 0 ((∫ p, M.V p.1 p.2 ∂f - r + 1) / (-M.slack f t₀))
    have hc0 : 0 ≤ c := le_max_left _ _
    set Λ : Measure ℝ := ENNReal.ofReal c • Measure.dirac t₀
    have hΛ : M.IsMultiplier Λ :=
      ⟨⟨by simp [Λ]⟩, by simp [Λ, ht₀]⟩
    have hL : M.lagrangian f Λ < r := by
      rw [Model.lagrangian]
      have hint : ∫ t, M.slack f t ∂Λ = c * M.slack f t₀ := by
        simp only [Λ, integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal hc0]
      rw [hint]
      have hdiv : (∫ p, M.V p.1 p.2 ∂f - r + 1) / (-M.slack f t₀) ≤ c := le_max_right _ _
      have hmul : ∫ p, M.V p.1 p.2 ∂f - r + 1 ≤ c * (-M.slack f t₀) := by
        calc ∫ p, M.V p.1 p.2 ∂f - r + 1
            = ((∫ p, M.V p.1 p.2 ∂f - r + 1) / (-M.slack f t₀)) * (-M.slack f t₀) :=
              (div_mul_cancel₀ _ hpos.ne').symm
          _ ≤ c * (-M.slack f t₀) := mul_le_mul_of_nonneg_right hdiv hpos.le
      linarith
    refine ⟨Λ, hΛ, ?_⟩
    rw [← hbr]
    exact EReal.coe_lt_coe_iff.2 hL

private lemma feasibleR_nonempty {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing) :
    ∃ f : Measure ((Θ → ℝ) × ℝ), M.FeasibleR f := by
  let f : Measure ((Θ → ℝ) × ℝ) := Measure.dirac (M.μ0, (0 : ℝ))
  have hprob : IsProbabilityMeasure f := by infer_instance
  have hD : (M.μ0, (0 : ℝ)) ∈ M.D := ⟨hM.prior_mem, ⟨le_rfl, hM.Tbar_pos.le⟩⟩
  have hf : M.InDeltaMu0 f := by
    refine ⟨hprob, ?_, ?_⟩
    · simp [f, hD]
    · intro θ; simp [f]
  have hOCC : M.OCC f := by
    intro t ht
    have h_empty : f {p : (Θ → ℝ) × ℝ | t < p.2} = 0 := by
      simp [f, not_lt.2 ht.1]
    have hcv : M.contValue f t = 0 := by
      rw [Model.contValue, Measure.restrict_eq_zero.2 h_empty]
      simp
    have hcb : contBelief f t = 0 := by
      ext θ
      rw [contBelief, Measure.restrict_eq_zero.2 h_empty]
      simp
    simp [Model.slack, hcv, hcb, Model.Uhom]
  exact ⟨f, hf, hOCC⟩

private lemma primalValueD_eq_vR {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    (vR : ℝ) (hvR : vR = sSup {r : ℝ | ∃ f, M.FeasibleR f ∧ r = ∫ p, M.V p.1 p.2 ∂f}) :
    M.primalValueD = (vR : EReal) := by
  rcases hM.V_bdd with ⟨CV, hCV⟩
  let S : Set ℝ := {r : ℝ | ∃ f, M.FeasibleR f ∧ r = ∫ p, M.V p.1 p.2 ∂f}
  have hS_ne : S.Nonempty := by
    rcases feasibleR_nonempty M hM with ⟨f, hf⟩
    exact ⟨_, f, hf, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨CV, ?_⟩
    rintro r ⟨f, hf, rfl⟩
    haveI := hf.1.1
    calc ∫ p, M.V p.1 p.2 ∂f ≤ ‖∫ p, M.V p.1 p.2 ∂f‖ := le_abs_self _
      _ ≤ ∫ p, ‖M.V p.1 p.2‖ ∂f := norm_integral_le_integral_norm _
      _ ≤ ∫ _p, CV ∂f := integral_mono_ae (inDeltaMu0_integrable_V M hM hf.1).norm
          (integrable_const CV) ((ae_iff.2 hf.1.2.1).mono fun p hp => by
            simpa [Real.norm_eq_abs] using hCV p hp)
      _ = CV := by simp
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun f hf => ?_
    by_cases hOCC : M.OCC f
    · rw [innerInf_of_feasibleR M ⟨hf, hOCC⟩, hvR]
      exact EReal.coe_le_coe_iff.2 (le_csSup hS_bdd ⟨f, ⟨hf, hOCC⟩, rfl⟩)
    · rw [innerInf_of_not_OCC M hOCC]
      exact bot_le
  · rw [hvR]
    by_contra hlt
    push_neg at hlt
    have hbot : M.primalValueD ≠ ⊥ := by
      rcases feasibleR_nonempty M hM with ⟨f0, hf0⟩
      have h1 : ((∫ p, M.V p.1 p.2 ∂f0 : ℝ) : EReal) ≤ M.primalValueD := by
        rw [← innerInf_of_feasibleR M hf0]
        exact le_iSup₂ (f := fun f _ => M.innerInf f) f0 hf0.1
      exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) h1)
    have htop : M.primalValueD ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hlt (EReal.coe_lt_top _).le)
    have hlt_real : M.primalValueD.toReal < sSup S := by
      rw [← EReal.coe_toReal htop hbot] at hlt
      exact EReal.coe_lt_coe_iff.1 hlt
    rcases (lt_csSup_iff hS_bdd hS_ne).1 hlt_real with ⟨r, ⟨f, hf, rfl⟩, hr⟩
    have hle : ((∫ p, M.V p.1 p.2 ∂f : ℝ) : EReal) ≤ M.primalValueD := by
      rw [← innerInf_of_feasibleR M hf]
      exact le_iSup₂ (f := fun f _ => M.innerInf f) f hf.1
    rw [← EReal.coe_toReal htop hbot] at hle
    exact (EReal.coe_le_coe_iff.1 hle).not_gt hr

/-! ## Section 2: Uniform Slater Point -/

private lemma geom_weights_sum (N : ℕ) (hN : 0 < N) (r : ℝ) :
    (∑ k : Fin N, if k.1 + 1 < N then (1 - r) * r ^ k.1 else r ^ (N - 1)) = 1 := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · simp
    · rw [Fin.sum_univ_succ]
      have h0 : (if (0 : Fin (m + 1)).1 + 1 < m + 1 then (1 - r) * r ^ (0 : Fin (m + 1)).1 else r ^ (m + 1 - 1)) =
          1 - r := by
        simp [hm]
      have htail : (∑ j : Fin m, if j.succ.1 + 1 < m + 1 then (1 - r) * r ^ j.succ.1 else r ^ (m + 1 - 1)) =
          r * ∑ j : Fin m, if j.1 + 1 < m then (1 - r) * r ^ j.1 else r ^ (m - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_succ, Nat.add_sub_cancel]
        by_cases hj : j.1 + 1 < m
        · rw [if_pos (by omega), if_pos hj, pow_succ']; ring
        · have hjm : j.1 + 1 = m := by have := j.isLt; omega
          rw [if_neg (by omega), if_neg hj, ← hjm, Nat.add_sub_cancel, pow_succ']
      rw [h0, htail, ih hm]
      ring

private lemma exists_slater_point {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ)
    (hM : M.Standing) (h1 : M.Assumption1) (h2 : M.Assumption2) :
    ∃ f₀ : Measure ((Θ → ℝ) × ℝ), M.InDeltaMu0 f₀ ∧
      ∃ c₀ > 0, ∀ t ∈ M.Tint, c₀ ≤ M.slack f₀ t := by
  let Δ : ℝ → ℝ := fun t => (∑ θ, M.μ0 θ * M.U (Pi.single θ 1) t) - M.U M.μ0 t
  have hsingle_mem : ∀ θ : Θ, (Pi.single θ (1 : ℝ) : Θ → ℝ) ∈ stdSimplex ℝ Θ := by
    intro θ
    refine ⟨fun θ' => ?_, ?_⟩
    · simp only [Pi.single_apply]; split_ifs <;> norm_num
    · simp
  have hΔ_cont : ContinuousOn Δ M.T := by
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_finset_sum _ fun θ _ => continuousOn_const.mul ?_
      exact h2.1.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hsingle_mem θ, ht⟩
    · exact h2.1.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hM.prior_mem, ht⟩
  have hT_ne : M.T.Nonempty := ⟨0, le_rfl, hM.Tbar_pos.le⟩
  rcases isCompact_Icc.exists_isMinOn hT_ne hΔ_cont with ⟨t_min, ht_min_mem, ht_min⟩
  have hΔ_pos : 0 < Δ t_min := sub_pos.2 (h1 t_min ht_min_mem)
  set η : ℝ := Δ t_min / 2
  have hη : 0 < η := half_pos hΔ_pos
  have hΔ_lb : ∀ t ∈ M.T, 2 * η ≤ Δ t := fun t ht => by
    have := ht_min ht
    dsimp [Δ, η] at *
    linarith
  have hU_uc : UniformContinuousOn (Function.uncurry M.U) M.D :=
    (isCompact_stdSimplex ℝ Θ |>.prod isCompact_Icc).uniformContinuousOn_of_continuous h2.1
  rw [Metric.uniformContinuousOn_iff] at hU_uc
  rcases hU_uc η hη with ⟨δ, hδ, hδ_prop⟩
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (M.Tbar / δ)
  have hN : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0] at hN_gt
    have := div_pos hM.Tbar_pos hδ
    linarith
  have hstep : M.Tbar / (N : ℝ) < δ := (div_lt_iff₀ (Nat.cast_pos.2 hN)).2
    (by rw [mul_comm]; exact (div_lt_iff₀ hδ).1 hN_gt)
  rcases hM.U_bdd with ⟨CU, hCU⟩
  have hCU0 : 0 ≤ CU :=
    (abs_nonneg _).trans (hCU (M.μ0, 0) ⟨hM.prior_mem, ⟨le_rfl, hM.Tbar_pos.le⟩⟩)
  set r : ℝ := η / (2 * (η + 2 * CU + 1))
  have hr0 : 0 < r := div_pos hη (by positivity)
  have hr1 : r < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  let t_k : Fin N → ℝ := fun k => ((k.1 : ℝ) + 1) * (M.Tbar / N)
  have ht_k_mem : ∀ k : Fin N, t_k k ∈ M.T := fun k => by
    refine ⟨mul_nonneg (by positivity) (div_nonneg hM.Tbar_pos.le (Nat.cast_nonneg N)), ?_⟩
    have hk1 : (k.1 : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
    calc ((k.1 : ℝ) + 1) * (M.Tbar / N) ≤ N * (M.Tbar / N) :=
          mul_le_mul_of_nonneg_right hk1 (div_nonneg hM.Tbar_pos.le (Nat.cast_nonneg N))
      _ = M.Tbar := mul_div_cancel₀ _ (Nat.cast_pos.2 hN).ne'
  have ht_k_last : t_k ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = M.Tbar := by
    simp only [t_k]
    have : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel hN
    rw [this, mul_div_cancel₀ _ (Nat.cast_pos.2 hN).ne']
  let w : Fin N → ℝ := fun k => if k.1 + 1 < N then (1 - r) * r ^ k.1 else r ^ (N - 1)
  have hw_pos : ∀ k : Fin N, 0 < w k := fun k => by
    dsimp [w]
    split_ifs
    · exact mul_pos (sub_pos.2 hr1) (pow_pos hr0 _)
    · exact pow_pos hr0 _
  have hw_sum : ∑ k : Fin N, w k = 1 := geom_weights_sum N hN r
  let pts : Fin N × Θ → (Θ → ℝ) × ℝ := fun p => (Pi.single p.2 1, t_k p.1)
  let wt : Fin N × Θ → ℝ := fun p => w p.1 * M.μ0 p.2
  have hwt_nn : ∀ p : Fin N × Θ, 0 ≤ wt p := fun p =>
    mul_nonneg (hw_pos p.1).le (hM.prior_mem.1 p.2)
  have hwt_sum : ∑ p : Fin N × Θ, wt p = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [wt, ← Finset.mul_sum, hM.prior_mem.2, mul_one, hw_sum]
  let f₀ : Measure ((Θ → ℝ) × ℝ) :=
    Measure.sum (fun p : Fin N × Θ => ENNReal.ofReal (wt p) • Measure.dirac (pts p))
  have hf₀_eq : f₀ = ∑ p : Fin N × Θ, ENNReal.ofReal (wt p) • Measure.dirac (pts p) := by
    dsimp [f₀]
    rw [Measure.sum_fintype]
  have hf₀_prob : IsProbabilityMeasure f₀ := by
    refine ⟨?_⟩
    rw [hf₀_eq]
    simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    have : ∀ p ∈ (Finset.univ : Finset (Fin N × Θ)), ENNReal.ofReal (wt p) = ENNReal.ofReal (wt p) :=
      fun _ _ => rfl
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => hwt_nn p), hwt_sum, ENNReal.ofReal_one]
  have hf₀_D : f₀ M.Dᶜ = 0 := by
    rw [hf₀_eq]
    simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hpD : pts p ∈ M.D := ⟨hsingle_mem p.2, ht_k_mem p.1⟩
    simp [hpD]
  have hf₀_bary : ∀ θ : Θ, ∫ q, q.1 θ ∂f₀ = M.μ0 θ := by
    intro θ
    rw [hf₀_eq, integral_finsetSum_measure (fun p _ => Integrable.smul_measure
      (integrable_dirac (by norm_num)) ENNReal.ofReal_lt_top.ne)]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hwt_nn _)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ k : Fin N, ∑ θ' : Θ, wt (k, θ') * (pts (k, θ')).1 θ = w k * M.μ0 θ := by
      intro k
      calc ∑ θ' : Θ, wt (k, θ') * (pts (k, θ')).1 θ
          = ∑ θ' : Θ, (if θ = θ' then w k * M.μ0 θ' else 0) := by
            refine Finset.sum_congr rfl fun θ' _ => ?_
            dsimp [wt, pts]
            simp [Pi.single_apply]
        _ = w k * M.μ0 θ := by simp
    simp_rw [hinner, ← Finset.sum_mul, hw_sum, one_mul]
  have hf₀ : M.InDeltaMu0 f₀ := ⟨hf₀_prob, hf₀_D, hf₀_bary⟩
  set c₀ : ℝ := r ^ (N - 1) * (η / 2)
  have hc₀ : 0 < c₀ := mul_pos (pow_pos hr0 _) (half_pos hη)
  refine ⟨f₀, hf₀, c₀, hc₀, ?_⟩
  intro t ht
  have hcv : M.contValue f₀ t =
      ∑ k : Fin N, if t < t_k k then w k * ∑ θ : Θ, M.μ0 θ * M.U (Pi.single θ 1) (t_k k) else 0 := by
    rw [Model.contValue, ← integral_indicator (measurableSet_lt measurable_const measurable_snd), hf₀_eq,
      integral_finsetSum_measure (fun p _ => Integrable.smul_measure
        (integrable_dirac (by norm_num)) ENNReal.ofReal_lt_top.ne)]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hwt_nn _)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases htk : t < t_k k
    · rw [if_pos htk]
      have : ∀ θ : Θ, ({q : (Θ → ℝ) × ℝ | t < q.2}.indicator (fun q => M.U q.1 q.2) (pts (k, θ))) =
          M.U (Pi.single θ 1) (t_k k) := fun θ =>
        Set.indicator_of_mem (show pts (k, θ) ∈ {q : (Θ → ℝ) × ℝ | t < q.2} from htk) _
      simp_rw [this, wt, mul_assoc, ← Finset.mul_sum]
    · rw [if_neg htk]
      have : ∀ θ : Θ, ({q : (Θ → ℝ) × ℝ | t < q.2}.indicator (fun q => M.U q.1 q.2) (pts (k, θ))) = 0 :=
        fun θ => Set.indicator_of_notMem (show pts (k, θ) ∉ {q : (Θ → ℝ) × ℝ | t < q.2} from htk) _
      simp [this]
  have hcb : contBelief f₀ t = (∑ k : Fin N, if t < t_k k then w k else 0) • M.μ0 := by
    ext θ
    rw [Pi.smul_apply, smul_eq_mul, contBelief,
      ← integral_indicator (measurableSet_lt measurable_const measurable_snd), hf₀_eq,
      integral_finsetSum_measure (fun p _ => Integrable.smul_measure
        (integrable_dirac (by norm_num)) ENNReal.ofReal_lt_top.ne)]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hwt_nn _)]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases htk : t < t_k k
    · rw [if_pos htk]
      have : ∀ θ' : Θ, ({q : (Θ → ℝ) × ℝ | t < q.2}.indicator (fun q => q.1 θ) (pts (k, θ'))) =
          (Pi.single θ' (1 : ℝ) : Θ → ℝ) θ := fun θ' =>
        Set.indicator_of_mem (show pts (k, θ') ∈ {q : (Θ → ℝ) × ℝ | t < q.2} from htk)
          (fun q : (Θ → ℝ) × ℝ => q.1 θ)
      simp_rw [this, wt, mul_assoc]
      simp [Pi.single_apply, Finset.mul_sum]
    · rw [if_neg htk, zero_mul]
      have : ∀ θ' : Θ, ({q : (Θ → ℝ) × ℝ | t < q.2}.indicator (fun q => q.1 θ) (pts (k, θ'))) = 0 :=
        fun θ' => Set.indicator_of_notMem (show pts (k, θ') ∉ {q : (Θ → ℝ) × ℝ | t < q.2} from htk) _
      simp [this]
  set S_t : ℝ := ∑ k : Fin N, if t < t_k k then w k else 0
  have hS_pos : 0 < S_t := by
    let k_last : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    have hlt_last : t < t_k k_last := by rw [ht_k_last]; exact ht.2
    have hle : w k_last ≤ S_t := by
      have := Finset.single_le_sum (f := fun k : Fin N => if t < t_k k then w k else 0)
        (fun k _ => by split_ifs <;> [exact (hw_pos k).le; exact le_rfl]) (Finset.mem_univ k_last)
      rwa [if_pos hlt_last] at this
    exact lt_of_lt_of_le (hw_pos k_last) hle
  have hμ_ne : ∑ θ, M.μ0 θ ≠ 0 := by rw [hM.prior_mem.2]; norm_num
  have huh : M.Uhom (contBelief f₀ t) t = S_t * M.U M.μ0 t := by
    rw [hcb, uhom_smul M hS_pos.le, Model.Uhom, if_neg hμ_ne]
    simp [hM.prior_mem.2]
  have hslack_eq : M.slack f₀ t = ∑ k : Fin N, if t < t_k k then w k *
      ((∑ θ : Θ, M.μ0 θ * M.U (Pi.single θ 1) (t_k k)) - M.U M.μ0 t) else 0 := by
    rw [Model.slack, hcv, huh, show S_t * M.U M.μ0 t =
      ∑ k : Fin N, if t < t_k k then w k * M.U M.μ0 t else 0 by
      simp_rw [S_t, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  -- Find smallest k₀ with t < t_k k₀
  have h_ex : ∃ k : ℕ, ∃ hk : k < N, t < t_k ⟨k, hk⟩ :=
    ⟨N - 1, Nat.sub_lt hN zero_lt_one, by rw [ht_k_last]; exact ht.2⟩
  let k₀ : Fin N := ⟨Nat.find h_ex, (Nat.find_spec h_ex).1⟩
  have hk₀_lt : t < t_k k₀ := (Nat.find_spec h_ex).2
  have hk₀_min : ∀ j : Fin N, t < t_k j → k₀.1 ≤ j.1 := fun j htj =>
    Nat.find_min' h_ex ⟨j.isLt, htj⟩
  have ht_k_mono : ∀ {a b : Fin N}, a.1 ≤ b.1 → t_k a ≤ t_k b := fun hab =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hab 1)
      (div_nonneg hM.Tbar_pos.le (Nat.cast_nonneg N))
  have hdiff_k₀ : |t_k k₀ - t| < δ := by
    rw [abs_of_nonneg (sub_nonneg.2 hk₀_lt.le)]
    by_cases hk0 : k₀.1 = 0
    · have ht0 : t_k k₀ = M.Tbar / N := by simp [t_k, hk0]
      linarith [ht.1]
    · have hj_lt : k₀.1 - 1 < N := by omega
      let j : Fin N := ⟨k₀.1 - 1, hj_lt⟩
      have hj_le : t_k j ≤ t := by
        by_contra hgt
        push_neg at hgt
        have := hk₀_min j hgt
        dsimp [j] at this
        omega
      have hsucc : t_k k₀ = t_k j + M.Tbar / N := by
        dsimp [t_k, j]
        have : (k₀.1 : ℝ) = ((k₀.1 - 1 : ℕ) : ℝ) + 1 := by
          have := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
          exact_mod_cast this.symm
        rw [this]; ring
      linarith
  have hterm_k₀ : η ≤ (∑ θ : Θ, M.μ0 θ * M.U (Pi.single θ 1) (t_k k₀)) - M.U M.μ0 t := by
    have h1 := hΔ_lb t ⟨ht.1, ht.2.le⟩
    have hbd_θ : ∀ θ : Θ, |M.U (Pi.single θ 1) (t_k k₀) - M.U (Pi.single θ 1) t| < η := by
      intro θ
      refine hδ_prop (Pi.single θ 1, t_k k₀) ⟨hsingle_mem θ, ht_k_mem k₀⟩
        (Pi.single θ 1, t) ⟨hsingle_mem θ, ht.1, ht.2.le⟩ ?_
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using hδ, by simpa [Real.dist_eq] using hdiff_k₀⟩
    have hsum_diff : |∑ θ : Θ, M.μ0 θ * M.U (Pi.single θ 1) (t_k k₀) -
        ∑ θ : Θ, M.μ0 θ * M.U (Pi.single θ 1) t| ≤ η := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ θ : Θ, (M.μ0 θ * M.U (Pi.single θ 1) (t_k k₀) - M.μ0 θ * M.U (Pi.single θ 1) t)|
          ≤ ∑ θ : Θ, |M.μ0 θ * (M.U (Pi.single θ 1) (t_k k₀) - M.U (Pi.single θ 1) t)| := by
            simp_rw [← mul_sub]; exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ θ : Θ, M.μ0 θ * |M.U (Pi.single θ 1) (t_k k₀) - M.U (Pi.single θ 1) t| := by
            refine Finset.sum_congr rfl fun θ _ => by rw [abs_mul, abs_of_nonneg (hM.prior_mem.1 θ)]
        _ ≤ ∑ θ : Θ, M.μ0 θ * η :=
            Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hbd_θ θ).le (hM.prior_mem.1 θ)
        _ = η := by rw [← Finset.sum_mul, hM.prior_mem.2, one_mul]
    linarith [abs_le.mp hsum_diff]
  have hterm_any : ∀ k : Fin N, - (2 * CU) ≤
      (∑ θ : Θ, M.μ0 θ * M.U (Pi.single θ 1) (t_k k)) - M.U M.μ0 t := fun k => by
    have h1 : |∑ θ : Θ, M.μ0 θ * M.U (Pi.single θ 1) (t_k k)| ≤ CU := by
      calc |∑ θ : Θ, M.μ0 θ * M.U (Pi.single θ 1) (t_k k)|
          ≤ ∑ θ : Θ, |M.μ0 θ * M.U (Pi.single θ 1) (t_k k)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ θ : Θ, M.μ0 θ * |M.U (Pi.single θ 1) (t_k k)| :=
            Finset.sum_congr rfl fun θ _ => by rw [abs_mul, abs_of_nonneg (hM.prior_mem.1 θ)]
        _ ≤ ∑ θ : Θ, M.μ0 θ * CU :=
            Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left
              (hCU (Pi.single θ 1, t_k k) ⟨hsingle_mem θ, ht_k_mem k⟩) (hM.prior_mem.1 θ)
        _ = CU := by rw [← Finset.sum_mul, hM.prior_mem.2, one_mul]
    have h2 := hCU (M.μ0, t) ⟨hM.prior_mem, ht.1, ht.2.le⟩
    linarith [abs_le.mp h1, abs_le.mp h2]
  rw [hslack_eq]
  have hsplit : ∑ k : Fin N, (if t < t_k k then w k *
      ((∑ θ : Θ, M.μ0 θ * M.U (Pi.single θ 1) (t_k k)) - M.U M.μ0 t) else 0) =
      w k₀ * ((∑ θ : Θ, M.μ0 θ * M.U (Pi.single θ 1) (t_k k₀)) - M.U M.μ0 t) +
      ∑ k ∈ Finset.univ.erase k₀, (if t < t_k k then w k *
        ((∑ θ : Θ, M.μ0 θ * M.U (Pi.single θ 1) (t_k k)) - M.U M.μ0 t) else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), if_pos hk₀_lt]
  rw [hsplit]
  have h_rest_lb : -(2 * CU) * (∑ k ∈ Finset.univ.erase k₀, if k₀.1 < k.1 then w k else 0) ≤
      ∑ k ∈ Finset.univ.erase k₀, (if t < t_k k then w k *
        ((∑ θ : Θ, M.μ0 θ * M.U (Pi.single θ 1) (t_k k)) - M.U M.μ0 t) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hne : k ≠ k₀ := (Finset.mem_erase.1 hk).1
    by_cases htk : t < t_k k
    · have hgt : k₀.1 < k.1 := lt_of_le_of_ne (hk₀_min k htk) (fun heq => hne (Fin.ext heq.symm))
      rw [if_pos htk, if_pos hgt]
      calc -(2 * CU) * w k = w k * -(2 * CU) := by ring
        _ ≤ w k * _ := mul_le_mul_of_nonneg_left (hterm_any k) (hw_pos k).le
    · have hngt : ¬ k₀.1 < k.1 := fun hlt => htk (lt_of_lt_of_le hk₀_lt (ht_k_mono hlt.le))
      rw [if_neg htk, if_neg hngt, mul_zero]
  have h_k0_lb : w k₀ * η ≤ w k₀ * ((∑ θ : Θ, M.μ0 θ * M.U (Pi.single θ 1) (t_k k₀)) - M.U M.μ0 t) :=
    mul_le_mul_of_nonneg_left hterm_k₀ (hw_pos k₀).le
  by_cases hlast : k₀.1 + 1 < N
  · have h_tail_sum : (∑ k ∈ Finset.univ.erase k₀, if k₀.1 < k.1 then w k else 0) = r ^ (k₀.1 + 1) := by
      have h_eq : ∀ m : ℕ, m < N →
          (∑ k : Fin N, if m ≤ k.1 then w k else 0) = r ^ m := by
        intro m hm
        have h_rec : ∀ d : ℕ, m + d = N →
            (∑ k : Fin N, if m ≤ k.1 then w k else 0) = r ^ m := by
          intro d
          revert m
          induction d with
          | zero => intro m hm hmd; omega
          | succ d' ih =>
            intro m hm hmd
            by_cases hd0 : d' = 0
            · have hm1 : m = N - 1 := by omega
              have honly : (∑ k : Fin N, if m ≤ k.1 then w k else 0) = w ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
                trans (if m ≤ (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).1 then w ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ else 0)
                · refine Finset.sum_eq_single (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N) ?_ (fun h => False.elim (h (Finset.mem_univ _)))
                  intro k _ hne
                  rw [if_neg]
                  intro hle
                  apply hne; ext; dsimp; exact le_antisymm (Nat.le_sub_one_of_lt k.isLt) (hm1 ▸ hle)
                · exact if_pos (by dsimp; omega)
              rw [honly]
              dsimp [w]
              rw [if_neg (by omega), hm1]
            · have hm_lt : m + 1 < N := by omega
              have hsplit_m : (∑ k : Fin N, if m ≤ k.1 then w k else 0) =
                  w ⟨m, hm⟩ + ∑ k : Fin N, if m + 1 ≤ k.1 then w k else 0 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, hm⟩ : Fin N)), if_pos le_rfl]
                congr 1
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, hm⟩ : Fin N)),
                  if_neg (by simp)]
                simp only [zero_add]
                refine Finset.sum_congr rfl fun k hk => ?_
                have hne : k.1 ≠ m := fun heq => (Finset.mem_erase.1 hk).1 (Fin.ext heq)
                by_cases hmk : m ≤ k.1
                · rw [if_pos hmk, if_pos (by omega)]
                · rw [if_neg hmk, if_neg (by omega)]
              rw [hsplit_m, ih (m + 1) hm_lt (by omega)]
              simp only [w, if_pos hm_lt]
              rw [pow_succ']
              ring
        exact h_rec (N - m) (by omega)
      have hsub : (∑ k ∈ Finset.univ.erase k₀, if k₀.1 < k.1 then w k else 0) =
          ∑ k : Fin N, if k₀.1 + 1 ≤ k.1 then w k else 0 := by
        rw [← Finset.add_sum_erase (a := k₀) (s := Finset.univ) (f := fun k => if k₀.1 + 1 ≤ k.1 then w k else 0)
          (Finset.mem_univ k₀), if_neg (by omega), zero_add]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Nat.succ_le_iff]
      rw [hsub, h_eq (k₀.1 + 1) hlast]
    have hw_k0 : w k₀ = (1 - r) * r ^ k₀.1 := if_pos hlast
    have hkey : c₀ ≤ (1 - r) * r ^ k₀.1 * η - (2 * CU) * r ^ (k₀.1 + 1) := by
      have hpow : r ^ (N - 1) ≤ r ^ k₀.1 :=
        pow_le_pow_of_le_one hr0.le hr1.le (by omega)
      have hr_bd : η / 2 ≤ (1 - r) * η - 2 * CU * r := by
        have h1 : r * (η + 2 * CU) ≤ η / 2 := by
          dsimp [r]
          have hden : 0 < η + 2 * CU + 1 := by positivity
          calc (η / (2 * (η + 2 * CU + 1))) * (η + 2 * CU)
              = (η / 2) * ((η + 2 * CU) / (η + 2 * CU + 1)) := by field_simp
            _ ≤ (η / 2) * 1 := mul_le_mul_of_nonneg_left
                ((div_le_one hden).2 (by linarith)) (half_pos hη).le
            _ = η / 2 := mul_one _
        linarith
      calc c₀ = r ^ (N - 1) * (η / 2) := rfl
        _ ≤ r ^ k₀.1 * (η / 2) := mul_le_mul_of_nonneg_right hpow (half_pos hη).le
        _ ≤ r ^ k₀.1 * ((1 - r) * η - 2 * CU * r) := mul_le_mul_of_nonneg_left hr_bd (pow_nonneg hr0.le _)
        _ = (1 - r) * r ^ k₀.1 * η - 2 * CU * r ^ (k₀.1 + 1) := by rw [pow_succ]; ring
    rw [h_tail_sum] at h_rest_lb
    rw [hw_k0] at h_k0_lb ⊢
    linarith
  · have hk₀_eq : k₀.1 = N - 1 := by have := k₀.isLt; omega
    have hw_k0 : w k₀ = r ^ (N - 1) := by dsimp [w]; rw [if_neg (by omega)]
    have h_tail_zero : (∑ k ∈ Finset.univ.erase k₀, if k₀.1 < k.1 then w k else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg]; have := k.isLt; omega
    rw [h_tail_zero, mul_zero] at h_rest_lb
    rw [hw_k0] at h_k0_lb ⊢
    have hc₀_le : c₀ ≤ r ^ (N - 1) * η :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr0.le _)
    linarith

/-! ## Section 3: Finite-Grid Separation -/

private noncomputable def gridPt {Θ : Type} [Fintype Θ] (M : Model Θ) (N : ℕ) (k : Fin (2 ^ N)) : ℝ :=
  (k.1 : ℝ) / (2 ^ N : ℝ) * M.Tbar

private lemma gridPt_mem_Tint {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    (N : ℕ) (k : Fin (2 ^ N)) :
    gridPt M N k ∈ M.Tint := by
  refine ⟨mul_nonneg (by positivity) hM.Tbar_pos.le, ?_⟩
  have hk : (k.1 : ℝ) < (2 ^ N : ℝ) := by exact_mod_cast k.isLt
  have hpos : (0 : ℝ) < 2 ^ N := by positivity
  calc (k.1 : ℝ) / (2 ^ N : ℝ) * M.Tbar < 1 * M.Tbar :=
        mul_lt_mul_of_pos_right ((div_lt_one hpos).2 hk) hM.Tbar_pos
    _ = M.Tbar := one_mul _

private def FeasibleGrid {Θ : Type} [Fintype Θ] (M : Model Θ) (N : ℕ)
    (f : Measure ((Θ → ℝ) × ℝ)) : Prop :=
  M.InDeltaMu0 f ∧ ∀ k : Fin (2 ^ N), 0 ≤ M.slack f (gridPt M N k)

private noncomputable def vGrid {Θ : Type} [Fintype Θ] (M : Model Θ) (N : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ f, FeasibleGrid M N f ∧ r = ∫ p, M.V p.1 p.2 ∂f}

private lemma feasibleGrid_of_feasibleR {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    (N : ℕ) {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.FeasibleR f) :
    FeasibleGrid M N f :=
  ⟨hf.1, fun k => hf.2 _ (gridPt_mem_Tint M hM N k)⟩

private lemma feasibleGrid_antitone {Θ : Type} [Fintype Θ] (M : Model Θ)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {f : Measure ((Θ → ℝ) × ℝ)} (hf : FeasibleGrid M N₂ f) :
    FeasibleGrid M N₁ f := by
  refine ⟨hf.1, fun k => ?_⟩
  have hlt : k.1 * 2 ^ (N₂ - N₁) < 2 ^ N₂ := by
    calc k.1 * 2 ^ (N₂ - N₁) < 2 ^ N₁ * 2 ^ (N₂ - N₁) :=
          mul_lt_mul_of_pos_right k.isLt (pow_pos (by decide) _)
      _ = 2 ^ (N₁ + (N₂ - N₁)) := (pow_add 2 N₁ (N₂ - N₁)).symm
      _ = 2 ^ N₂ := by congr 1; omega
  have hpt : gridPt M N₂ ⟨k.1 * 2 ^ (N₂ - N₁), hlt⟩ = gridPt M N₁ k := by
    simp only [gridPt, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ N₂ = (2 : ℝ) ^ N₁ * (2 : ℝ) ^ (N₂ - N₁) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    field_simp
  rw [← hpt]
  exact hf.2 _

private lemma vGrid_bounds {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    {CV : ℝ} (hCV : ∀ p ∈ M.D, |M.V p.1 p.2| ≤ CV) (N : ℕ) :
    -CV ≤ vGrid M N ∧ vGrid M N ≤ CV := by
  let S := {r : ℝ | ∃ f, FeasibleGrid M N f ∧ r = ∫ p, M.V p.1 p.2 ∂f}
  rcases feasibleR_nonempty M hM with ⟨f_triv, hf_triv⟩
  have hf_g : FeasibleGrid M N f_triv := feasibleGrid_of_feasibleR M hM N hf_triv
  have hS_ne : S.Nonempty := ⟨_, f_triv, hf_g, rfl⟩
  have h_le : ∀ r ∈ S, -CV ≤ r ∧ r ≤ CV := by
    rintro r ⟨f, hf, rfl⟩
    haveI := hf.1.1
    rw [← abs_le, ← Real.norm_eq_abs]
    calc ‖∫ p, M.V p.1 p.2 ∂f‖ ≤ ∫ p, ‖M.V p.1 p.2‖ ∂f := norm_integral_le_integral_norm _
      _ ≤ ∫ _p, CV ∂f := integral_mono_ae (inDeltaMu0_integrable_V M hM hf.1).norm
          (integrable_const CV) ((ae_iff.2 hf.1.2.1).mono fun p hp => by
            simpa [Real.norm_eq_abs] using hCV p hp)
      _ = CV := by simp
  have hS_bdd : BddAbove S := ⟨CV, fun r hr => (h_le r hr).2⟩
  refine ⟨?_, csSup_le hS_ne fun r hr => (h_le r hr).2⟩
  exact le_trans (h_le _ ⟨f_triv, hf_g, rfl⟩).1 (le_csSup hS_bdd ⟨f_triv, hf_g, rfl⟩)

private lemma vGrid_antitone {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing) :
    Antitone (vGrid M) := by
  intro N₁ N₂ hN
  rcases hM.V_bdd with ⟨CV, hCV⟩
  rcases feasibleR_nonempty M hM with ⟨f_triv, hf_triv⟩
  have hS2_ne : {r : ℝ | ∃ f, FeasibleGrid M N₂ f ∧ r = ∫ p, M.V p.1 p.2 ∂f}.Nonempty :=
    ⟨_, f_triv, feasibleGrid_of_feasibleR M hM N₂ hf_triv, rfl⟩
  have hS1_bdd : BddAbove {r : ℝ | ∃ f, FeasibleGrid M N₁ f ∧ r = ∫ p, M.V p.1 p.2 ∂f} := by
    refine ⟨CV, ?_⟩
    rintro r ⟨f, hf, rfl⟩
    haveI := hf.1.1
    calc ∫ p, M.V p.1 p.2 ∂f ≤ ‖∫ p, M.V p.1 p.2 ∂f‖ := le_abs_self _
      _ ≤ ∫ p, ‖M.V p.1 p.2‖ ∂f := norm_integral_le_integral_norm _
      _ ≤ ∫ _p, CV ∂f := integral_mono_ae (inDeltaMu0_integrable_V M hM hf.1).norm
          (integrable_const CV) ((ae_iff.2 hf.1.2.1).mono fun p hp => by
            simpa [Real.norm_eq_abs] using hCV p hp)
      _ = CV := by simp
  refine csSup_le hS2_ne ?_
  rintro r ⟨f, hf, rfl⟩
  exact le_csSup hS1_bdd ⟨f, feasibleGrid_antitone M hN hf, rfl⟩

private lemma grid_separation {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    (f₀ : Measure ((Θ → ℝ) × ℝ)) (hf₀ : M.InDeltaMu0 f₀) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hf₀_slater : ∀ t ∈ M.Tint, c₀ ≤ M.slack f₀ t)
    {CV : ℝ} (hCV : ∀ p ∈ M.D, |M.V p.1 p.2| ≤ CV)
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Λ : Measure ℝ, M.IsMultiplier Λ ∧ Λ.real univ ≤ (2 * CV + 1) / c₀ ∧
      ∀ f : Measure ((Θ → ℝ) × ℝ), M.InDeltaMu0 f → M.lagrangian f Λ ≤ vGrid M N + ε := by
  have hCV0 : 0 ≤ CV :=
    (abs_nonneg _).trans (hCV (M.μ0, 0) ⟨hM.prior_mem, ⟨le_rfl, hM.Tbar_pos.le⟩⟩)
  let E := (Fin (2 ^ N) → ℝ) × ℝ
  let A : Set E := {p : E | ∃ f : Measure ((Θ → ℝ) × ℝ), M.InDeltaMu0 f ∧
    (∀ k : Fin (2 ^ N), p.1 k ≤ M.slack f (gridPt M N k)) ∧ p.2 ≤ ∫ q, M.V q.1 q.2 ∂f}
  have hA_conv : Convex ℝ A := by
    rintro ⟨z₁, r₁⟩ ⟨f₁, hf₁, hz₁, hr₁⟩ ⟨z₂, r₂⟩ ⟨f₂, hf₂, hz₂, hr₂⟩ a b ha hb hab
    have ha1 : a ≤ 1 := by linarith
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    refine ⟨mixMeas f₁ f₂ a, inDeltaMu0_mix M hf₁ hf₂ ha ha1, ?_, ?_⟩
    · intro k
      have hk_T : gridPt M N k ∈ M.T :=
        let ht := gridPt_mem_Tint M hM N k; ⟨ht.1, ht.2.le⟩
      have hconc := slack_concave M hM hf₁ hf₂ ha ha1 hk_T
      change a * z₁ k + (1 - a) * z₂ k ≤ M.slack (mixMeas f₁ f₂ a) (gridPt M N k)
      nlinarith [hz₁ k, hz₂ k]
    · rw [integral_V_mix M hM hf₁ hf₂ ha ha1]
      change a * r₁ + (1 - a) * r₂ ≤ a * ∫ p, M.V p.1 p.2 ∂f₁ + (1 - a) * ∫ p, M.V p.1 p.2 ∂f₂
      nlinarith
  let target : E := (0, vGrid M N + ε)
  have htarget_nmem : target ∉ closure A := by
    intro hmem
    have hCV_neg : -CV ≤ ∫ q, M.V q.1 q.2 ∂f₀ := by
      haveI := hf₀.1
      have hbd : |∫ q, M.V q.1 q.2 ∂f₀| ≤ CV := by
        rw [← Real.norm_eq_abs]
        calc ‖∫ q, M.V q.1 q.2 ∂f₀‖ ≤ ∫ q, ‖M.V q.1 q.2‖ ∂f₀ := norm_integral_le_integral_norm _
          _ ≤ ∫ _q, CV ∂f₀ := integral_mono_ae (inDeltaMu0_integrable_V M hM hf₀).norm
              (integrable_const CV) ((ae_iff.2 hf₀.2.1).mono fun q hq => by
                simpa [Real.norm_eq_abs] using hCV q hq)
          _ = CV := by simp
      linarith [abs_le.mp hbd]
    have hvN_le : vGrid M N ≤ CV := (vGrid_bounds M hM hCV N).2
    set α : ℝ := min (1 / 2) ((ε / 4) / (2 * CV + ε + 1))
    have hα_pos : 0 < α := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have hα_le_half : α ≤ 1 / 2 := min_le_left _ _
    have hα_lt1 : α < 1 := by linarith
    have hα_ineq : vGrid M N < (1 - α) * (vGrid M N + ε / 2) - α * CV := by
      have h1 : α ≤ (ε / 4) / (2 * CV + ε + 1) := min_le_right _ _
      have h2 : α * (2 * CV + ε + 1) ≤ ε / 4 :=
        (le_div_iff₀ (by linarith)).1 h1
      have hv_ub : vGrid M N + ε / 2 + CV ≤ 2 * CV + ε + 1 := by linarith
      have h3 : α * (vGrid M N + ε / 2 + CV) ≤ ε / 4 :=
        (mul_le_mul_of_nonneg_left hv_ub hα_pos.le).trans h2
      linarith
    set δ_ball : ℝ := min (α * c₀) (ε / 2)
    have hδ_pos : 0 < δ_ball := lt_min (mul_pos hα_pos hc₀) (half_pos hε)
    rw [Metric.mem_closure_iff] at hmem
    rcases hmem δ_ball hδ_pos with ⟨⟨z, r⟩, ⟨f, hf, hz, hr⟩, hdist⟩
    rw [dist_comm, Prod.dist_eq, max_lt_iff] at hdist
    dsimp only [target] at hdist
    have hz_lb : ∀ k : Fin (2 ^ N), -(α * c₀) ≤ z k := fun k => by
      have hk : |z k| < α * c₀ := by
        calc |z k| = ‖(z - 0) k‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖z - 0‖ := norm_le_pi_norm (z - 0) k
          _ = dist z 0 := (dist_eq_norm z 0).symm
          _ < δ_ball := hdist.1
          _ ≤ α * c₀ := min_le_left _ _
      linarith [abs_le.mp hk.le]
    have hr_lb : vGrid M N + ε / 2 < r := by
      have hdist2 : |r - (vGrid M N + ε)| < ε / 2 := by
        simpa [Real.dist_eq] using lt_of_lt_of_le hdist.2 (min_le_right _ _)
      linarith [(abs_lt.mp hdist2).1]
    let f_mix := mixMeas f₀ f α
    have hf_mix : M.InDeltaMu0 f_mix := inDeltaMu0_mix M hf₀ hf hα_pos.le hα_lt1.le
    have hf_mix_grid : FeasibleGrid M N f_mix := by
      refine ⟨hf_mix, fun k => ?_⟩
      have hk_T : gridPt M N k ∈ M.T :=
        let ht := gridPt_mem_Tint M hM N k; ⟨ht.1, ht.2.le⟩
      have hconc := slack_concave M hM hf₀ hf hα_pos.le hα_lt1.le hk_T
      have h0 : c₀ ≤ M.slack f₀ (gridPt M N k) := hf₀_slater _ (gridPt_mem_Tint M hM N k)
      have h1 : -(α * c₀) ≤ M.slack f (gridPt M N k) := (hz_lb k).trans (hz k)
      have hpos_val : 0 ≤ α * c₀ + (1 - α) * (-(α * c₀)) := by
        nlinarith [sq_nonneg α]
      nlinarith
    have hS_bdd : BddAbove {s : ℝ | ∃ g, FeasibleGrid M N g ∧ s = ∫ q, M.V q.1 q.2 ∂g} := by
      refine ⟨CV, ?_⟩
      rintro s ⟨g, hg, rfl⟩
      haveI := hg.1.1
      calc ∫ q, M.V q.1 q.2 ∂g ≤ ‖∫ q, M.V q.1 q.2 ∂g‖ := le_abs_self _
        _ ≤ ∫ q, ‖M.V q.1 q.2‖ ∂g := norm_integral_le_integral_norm _
        _ ≤ ∫ _q, CV ∂g := integral_mono_ae (inDeltaMu0_integrable_V M hM hg.1).norm
            (integrable_const CV) ((ae_iff.2 hg.1.2.1).mono fun q hq => by
              simpa [Real.norm_eq_abs] using hCV q hq)
        _ = CV := by simp
    have hle_vN : ∫ q, M.V q.1 q.2 ∂f_mix ≤ vGrid M N :=
      le_csSup hS_bdd ⟨f_mix, hf_mix_grid, rfl⟩
    have hgt_vN : vGrid M N < ∫ q, M.V q.1 q.2 ∂f_mix := by
      rw [integral_V_mix M hM hf₀ hf hα_pos.le hα_lt1.le]
      nlinarith
    linarith
  obtain ⟨F, c, hFA, hcF⟩ := geometric_hahn_banach_closed_point hA_conv.closure isClosed_closure htarget_nmem
  let lam : Fin (2 ^ N) → ℝ := fun k => F (Pi.single k 1, 0)
  let beta : ℝ := F (0, 1)
  have hF_eval : ∀ p : E, F p = (∑ k : Fin (2 ^ N), lam k * p.1 k) + beta * p.2 := by
    intro p
    have hp_eq : p = (∑ k : Fin (2 ^ N), p.1 k • (Pi.single k (1 : ℝ), (0 : ℝ))) + p.2 • ((0 : Fin (2 ^ N) → ℝ), (1 : ℝ)) := by
      have hsum_fst : (∑ k : Fin (2 ^ N), p.1 k • (Pi.single k (1 : ℝ), (0 : ℝ))) = (p.1, 0) := by
        have hp1 : ∀ (s : Finset (Fin (2 ^ N))) (g : Fin (2 ^ N) → Fin (2 ^ N) → ℝ),
            (∑ k ∈ s, ((g k, (0 : ℝ)) : E)) = (∑ k ∈ s, g k, 0) := by
          intro s g; induction s using Finset.induction_on with
          | empty => rfl
          | @insert k s hk ih => simp [hk, ih, Prod.mk_add_mk]
        have he1 : (∑ k : Fin (2 ^ N), p.1 k • Pi.single k (1 : ℝ)) = p.1 := by
          ext k; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_boole]
        simp_rw [Prod.smul_mk, smul_zero]
        rw [hp1, he1]
      rw [hsum_fst]
      ext <;> simp [Prod.fst_add, Prod.snd_add]
    conv_lhs => rw [hp_eq]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, lam, beta]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => mul_comm _ _) (mul_comm _ _)
  have hf₀_mem : ((fun _ => c₀), ∫ q, M.V q.1 q.2 ∂f₀) ∈ A :=
    ⟨f₀, hf₀, fun k => hf₀_slater _ (gridPt_mem_Tint M hM N k), le_rfl⟩
  have hlam_nn : ∀ k : Fin (2 ^ N), 0 ≤ lam k := by
    intro k
    by_contra hneg
    push_neg at hneg
    let R : ℝ := (c - F ((fun _ => c₀), ∫ q, M.V q.1 q.2 ∂f₀) + 1) / (-lam k)
    have hR0 : 0 ≤ R := div_nonneg (by
      linarith [hFA _ (subset_closure hf₀_mem)]) (neg_pos.2 hneg).le
    have hp_mem : ((fun i => if i = k then c₀ - R else c₀), ∫ q, M.V q.1 q.2 ∂f₀) ∈ A := by
      refine ⟨f₀, hf₀, fun i => ?_, le_rfl⟩
      dsimp only
      split_ifs <;> linarith [hf₀_slater _ (gridPt_mem_Tint M hM N i)]
    have hlt := hFA _ (subset_closure hp_mem)
    have hdiff : F ((fun i => if i = k then c₀ - R else c₀), ∫ q, M.V q.1 q.2 ∂f₀) -
        F ((fun _ => c₀), ∫ q, M.V q.1 q.2 ∂f₀) = R * (-lam k) := by
      rw [hF_eval, hF_eval]
      have : (∑ i : Fin (2 ^ N), lam i * (if i = k then c₀ - R else c₀)) -
          ∑ i : Fin (2 ^ N), lam i * c₀ = R * (-lam k) := by
        rw [← Finset.sum_sub_distrib]
        have hsing : ∀ i : Fin (2 ^ N), lam i * (if i = k then c₀ - R else c₀) - lam i * c₀ =
            if k = i then R * (-lam k) else 0 := by
          intro i
          by_cases hik : i = k
          · subst hik; simp; ring
          · simp [hik, Ne.symm hik]
        rw [Finset.sum_congr rfl fun i _ => hsing i, Finset.sum_ite_eq]
        simp
      linarith
    have hval : R * (-lam k) = c - F ((fun _ => c₀), ∫ q, M.V q.1 q.2 ∂f₀) + 1 := by
      dsimp [R]; exact div_mul_cancel₀ _ (neg_pos.2 hneg).ne'
    linarith
  have hbeta_nn : 0 ≤ beta := by
    by_contra hneg
    push_neg at hneg
    let R : ℝ := (c - F ((fun _ => c₀), ∫ q, M.V q.1 q.2 ∂f₀) + 1) / (-beta)
    have hR0 : 0 ≤ R := div_nonneg (by linarith [hFA _ (subset_closure hf₀_mem)]) (neg_pos.2 hneg).le
    have hp_mem : ((fun _ => c₀), (∫ q, M.V q.1 q.2 ∂f₀) - R) ∈ A :=
      ⟨f₀, hf₀, fun k => hf₀_slater _ (gridPt_mem_Tint M hM N k), by linarith⟩
    have hlt := hFA _ (subset_closure hp_mem)
    rw [hF_eval] at hlt
    have hval : R * (-beta) = c - F ((fun _ => c₀), ∫ q, M.V q.1 q.2 ∂f₀) + 1 := by
      dsimp [R]; exact div_mul_cancel₀ _ (neg_pos.2 hneg).ne'
    rw [hF_eval] at hval
    dsimp only at hlt
    linarith
  have hbeta_pos : 0 < beta := by
    rcases eq_or_lt_of_le hbeta_nn with h0 | hpos
    · exfalso
      have htarget_0 : F target = 0 := by
        rw [hF_eval]; simp [target, ← h0]
      have h0_eval := hFA _ (subset_closure hf₀_mem)
      rw [hF_eval, ← h0, zero_mul, add_zero] at h0_eval
      have hsum_nn : 0 ≤ ∑ k : Fin (2 ^ N), lam k * c₀ :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hlam_nn k) hc₀.le
      linarith
    · exact hpos
  let w : Fin (2 ^ N) → ℝ := fun k => lam k / beta
  have hw_nn : ∀ k : Fin (2 ^ N), 0 ≤ w k := fun k => div_nonneg (hlam_nn k) hbeta_pos.le
  let Λ : Measure ℝ := ∑ k : Fin (2 ^ N), ENNReal.ofReal (w k) • Measure.dirac (gridPt M N k)
  have hΛ : M.IsMultiplier Λ := by
    refine ⟨⟨by simp [Λ]⟩, ?_⟩
    simp only [Λ, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun k _ => by simp [gridPt_mem_Tint M hM N k]
  have hL_ub : ∀ f : Measure ((Θ → ℝ) × ℝ), M.InDeltaMu0 f → M.lagrangian f Λ ≤ vGrid M N + ε := by
    intro f hf
    have hp_mem : (fun k => M.slack f (gridPt M N k), ∫ q, M.V q.1 q.2 ∂f) ∈ A :=
      ⟨f, hf, fun _ => le_rfl, le_rfl⟩
    have hlt := (hFA _ (subset_closure hp_mem)).trans hcF
    rw [hF_eval, hF_eval] at hlt
    simp only [target, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hlt
    have h_int : ∫ t, M.slack f t ∂Λ = ∑ k : Fin (2 ^ N), w k * M.slack f (gridPt M N k) := by
      rw [integral_finsetSum_measure (fun k _ => Integrable.smul_measure
        (integrable_dirac (by norm_num)) ENNReal.ofReal_lt_top.ne)]
      simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw_nn _)]
    rw [Model.lagrangian, h_int]
    have h_div : (∑ k : Fin (2 ^ N), lam k * M.slack f (gridPt M N k) + beta * ∫ q, M.V q.1 q.2 ∂f) / beta <
        (beta * (vGrid M N + ε)) / beta := div_lt_div_of_pos_right hlt hbeta_pos
    have hlhs : (∑ k : Fin (2 ^ N), lam k * M.slack f (gridPt M N k) + beta * ∫ q, M.V q.1 q.2 ∂f) / beta =
        ∑ k : Fin (2 ^ N), w k * M.slack f (gridPt M N k) + ∫ q, M.V q.1 q.2 ∂f := by
      rw [add_div, Finset.sum_div, mul_div_cancel_left₀ _ hbeta_pos.ne']
      congr 1
      refine Finset.sum_congr rfl fun k _ => by dsimp [w]; ring
    have hrhs : (beta * (vGrid M N + ε)) / beta = vGrid M N + ε :=
      mul_div_cancel_left₀ _ hbeta_pos.ne'
    linarith
  have hΛ_mass : Λ.real univ ≤ (2 * CV + 1) / c₀ := by
    have h0_ub := hL_ub f₀ hf₀
    have hV0 : -CV ≤ ∫ q, M.V q.1 q.2 ∂f₀ := by
      haveI := hf₀.1
      have hbd : |∫ q, M.V q.1 q.2 ∂f₀| ≤ CV := by
        rw [← Real.norm_eq_abs]
        calc ‖∫ q, M.V q.1 q.2 ∂f₀‖ ≤ ∫ q, ‖M.V q.1 q.2‖ ∂f₀ := norm_integral_le_integral_norm _
          _ ≤ ∫ _q, CV ∂f₀ := integral_mono_ae (inDeltaMu0_integrable_V M hM hf₀).norm
              (integrable_const CV) ((ae_iff.2 hf₀.2.1).mono fun q hq => by
                simpa [Real.norm_eq_abs] using hCV q hq)
          _ = CV := by simp
      linarith [abs_le.mp hbd]
    have h_int : c₀ * Λ.real univ ≤ ∫ t, M.slack f₀ t ∂Λ := by
      have h_eq : ∫ t, M.slack f₀ t ∂Λ = ∑ k : Fin (2 ^ N), w k * M.slack f₀ (gridPt M N k) := by
        rw [integral_finsetSum_measure (fun k _ => Integrable.smul_measure
          (integrable_dirac (by norm_num)) ENNReal.ofReal_lt_top.ne)]
        simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw_nn _)]
      have h_mass : Λ.real univ = ∑ k : Fin (2 ^ N), w k := by
        simp only [Λ, measureReal_def, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
          smul_eq_mul, measure_univ, mul_one]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hw_nn k),
          ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => hw_nn k)]
      rw [h_eq, h_mass, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mul_comm c₀ (w k)]
      exact mul_le_mul_of_nonneg_left (hf₀_slater _ (gridPt_mem_Tint M hM N k)) (hw_nn k)
    have hvN_ub : vGrid M N ≤ CV := (vGrid_bounds M hM hCV N).2
    rw [Model.lagrangian] at h0_ub
    have hmul : c₀ * Λ.real univ ≤ 2 * CV + 1 := by linarith
    exact (le_div_iff₀ hc₀).2 (by linarith)
  exact ⟨Λ, hΛ, hΛ_mass, hL_ub⟩


/-! ## Section 4: Primal Limit via Compactness and Sup-Convolution -/

private noncomputable def retSimplex {Θ : Type} [Fintype Θ] (M : Model Θ) (x : Θ → ℝ) : Θ → ℝ :=
  let pos : Θ → ℝ := fun θ => max 0 (x θ)
  let S : ℝ := ∑ θ, pos θ
  (max 1 S)⁻¹ • pos + (1 - min 1 S) • M.μ0

private lemma retSimplex_continuous {Θ : Type} [Fintype Θ] (M : Model Θ) :
    Continuous (retSimplex M) := by
  have hpos : Continuous (fun (x : Θ → ℝ) (θ : Θ) => max 0 (x θ)) :=
    continuous_pi fun θ => continuous_const.max (continuous_apply θ)
  have hS : Continuous (fun x : Θ → ℝ => ∑ θ, max 0 (x θ)) :=
    continuous_finsetSum _ fun θ _ => continuous_const.max (continuous_apply θ)
  have hden : Continuous (fun x : Θ → ℝ => (max 1 (∑ θ, max 0 (x θ)))⁻¹) :=
    (continuous_const.max hS).inv₀ fun x => by
      have : 0 ≤ ∑ θ, max 0 (x θ) := Finset.sum_nonneg fun θ _ => le_max_left 0 _
      linarith [le_max_left (1 : ℝ) (∑ θ, max 0 (x θ))]
  have hcoef : Continuous (fun x : Θ → ℝ => 1 - min 1 (∑ θ, max 0 (x θ))) :=
    continuous_const.sub (continuous_const.min hS)
  exact (hden.smul hpos).add (hcoef.smul continuous_const)

private lemma retSimplex_mem {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing) (x : Θ → ℝ) :
    retSimplex M x ∈ stdSimplex ℝ Θ := by
  set pos : Θ → ℝ := fun θ => max 0 (x θ)
  set S : ℝ := ∑ θ, pos θ
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun θ _ => le_max_left 0 _
  have h1S : 0 ≤ 1 - min 1 S := sub_nonneg.2 (min_le_left 1 S)
  refine ⟨fun θ => ?_, ?_⟩
  · dsimp [retSimplex]
    exact add_nonneg (mul_nonneg (inv_nonneg.2 (by positivity)) (le_max_left 0 _))
      (mul_nonneg h1S (hM.prior_mem.1 θ))
  · dsimp [retSimplex]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hM.prior_mem.2, mul_one]
    change (max 1 S)⁻¹ * S + (1 - min 1 S) = 1
    rcases le_total S 1 with hle | hge
    · rw [max_eq_left hle, min_eq_right hle]; ring
    · rw [max_eq_right hge, min_eq_left hge, inv_mul_cancel₀ (by linarith)]; ring

private lemma retSimplex_eq_self {Θ : Type} [Fintype Θ] (M : Model Θ) {x : Θ → ℝ}
    (hx : x ∈ stdSimplex ℝ Θ) :
    retSimplex M x = x := by
  have hpos : (fun θ => max 0 (x θ)) = x := funext fun θ => max_eq_right (hx.1 θ)
  dsimp [retSimplex]
  rw [hpos, hx.2, max_self, min_self, inv_one, one_smul, sub_self, zero_smul, add_zero]

private noncomputable def retD {Θ : Type} [Fintype Θ] (M : Model Θ) (p : (Θ → ℝ) × ℝ) :
    (Θ → ℝ) × ℝ :=
  (retSimplex M p.1, max 0 (min M.Tbar p.2))

private lemma retD_continuous {Θ : Type} [Fintype Θ] (M : Model Θ) : Continuous (retD M) :=
  (retSimplex_continuous M).comp continuous_fst |>.prodMk
    (continuous_const.max (continuous_const.min continuous_snd))

private lemma retD_mem {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing) (p : (Θ → ℝ) × ℝ) :
    retD M p ∈ M.D := by
  refine ⟨retSimplex_mem M hM p.1, le_max_left 0 _, ?_⟩
  exact max_le hM.Tbar_pos.le (min_le_left _ _)

private lemma retD_eq_self {Θ : Type} [Fintype Θ] (M : Model Θ) {p : (Θ → ℝ) × ℝ} (hp : p ∈ M.D) :
    retD M p = p := by
  ext
  · exact congrFun (retSimplex_eq_self M hp.1) _
  · dsimp [retD]
    rw [min_eq_right hp.2.2, max_eq_right hp.2.1]

private noncomputable def supConvV {Θ : Type} [Fintype Θ] (M : Model Θ) (CV : ℝ) (m : ℕ)
    (p : (Θ → ℝ) × ℝ) : ℝ :=
  max (-CV) (min CV (sSup {r : ℝ | ∃ q ∈ M.D, r = M.V q.1 q.2 - (m : ℝ) * dist p q}))

private lemma supConvV_lipschitz {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    {CV : ℝ} (hCV : ∀ p ∈ M.D, |M.V p.1 p.2| ≤ CV) (m : ℕ) (p₁ p₂ : (Θ → ℝ) × ℝ) :
    |supConvV M CV m p₁ - supConvV M CV m p₂| ≤ (m : ℝ) * dist p₁ p₂ := by
  let S : (Θ → ℝ) × ℝ → Set ℝ := fun p =>
    {r : ℝ | ∃ q ∈ M.D, r = M.V q.1 q.2 - (m : ℝ) * dist p q}
  have hp0 : (M.μ0, (0 : ℝ)) ∈ M.D := ⟨hM.prior_mem, ⟨le_rfl, hM.Tbar_pos.le⟩⟩
  have hS_ne : ∀ p, (S p).Nonempty := fun p => ⟨_, (M.μ0, 0), hp0, rfl⟩
  have hS_bdd : ∀ p, BddAbove (S p) := fun p => by
    refine ⟨CV, ?_⟩
    rintro r ⟨q, hq, rfl⟩
    have h1 : M.V q.1 q.2 ≤ CV := (abs_le.mp (hCV q hq)).2
    have h2 : 0 ≤ (m : ℝ) * dist p q := mul_nonneg (Nat.cast_nonneg m) dist_nonneg
    linarith
  have h_half : ∀ a b, sSup (S a) - sSup (S b) ≤ (m : ℝ) * dist a b := fun a b => by
    have hle : sSup (S a) ≤ sSup (S b) + (m : ℝ) * dist a b := by
      refine csSup_le (hS_ne a) ?_
      rintro r ⟨q, hq, rfl⟩
      have hmem : M.V q.1 q.2 - (m : ℝ) * dist b q ≤ sSup (S b) :=
        le_csSup (hS_bdd b) ⟨q, hq, rfl⟩
      have htri : dist b q ≤ dist b a + dist a q := dist_triangle b a q
      have hsym : dist b a = dist a b := dist_comm b a
      nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    linarith
  have hsSup : |sSup (S p₁) - sSup (S p₂)| ≤ (m : ℝ) * dist p₁ p₂ := by
    rw [abs_le]
    refine ⟨?_, h_half p₁ p₂⟩
    have := h_half p₂ p₁
    rw [dist_comm] at this
    linarith
  have hmin : |min CV (sSup (S p₁)) - min CV (sSup (S p₂))| ≤ |sSup (S p₁) - sSup (S p₂)| := by
    rcases le_total CV (sSup (S p₁)) with h1 | h1 <;>
      rcases le_total CV (sSup (S p₂)) with h2 | h2
    · simp [min_eq_left h1, min_eq_left h2]
    · simp only [min_eq_left h1, min_eq_right h2]
      rw [abs_of_nonneg (sub_nonneg.2 h2), abs_of_nonneg (by linarith)]
      linarith
    · simp only [min_eq_right h1, min_eq_left h2]
      rw [abs_of_nonpos (sub_nonpos.2 h1), abs_of_nonpos (by linarith)]
      linarith
    · simp [min_eq_right h1, min_eq_right h2]
  have hmax : ∀ x y : ℝ, |max (-CV) x - max (-CV) y| ≤ |x - y| := fun x y => by
    rcases le_total (-CV) x with h1 | h1 <;> rcases le_total (-CV) y with h2 | h2
    · simp [max_eq_right h1, max_eq_right h2]
    · simp only [max_eq_right h1, max_eq_left h2]
      rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (by linarith)]
      linarith
    · simp only [max_eq_left h1, max_eq_right h2]
      rw [abs_of_nonpos (sub_nonpos.2 h2), abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left h1, max_eq_left h2]
  exact ((hmax _ _).trans hmin).trans hsSup

private lemma supConvV_abs_le {Θ : Type} [Fintype Θ] (M : Model Θ) {CV : ℝ} (hCV0 : 0 ≤ CV)
    (m : ℕ) (p : (Θ → ℝ) × ℝ) :
    |supConvV M CV m p| ≤ CV := by
  dsimp [supConvV]
  rw [abs_le]
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private noncomputable def supConvV_bcf {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    {CV : ℝ} (hCV : ∀ p ∈ M.D, |M.V p.1 p.2| ≤ CV) (hCV0 : 0 ≤ CV) (m : ℕ) :
    BoundedContinuousFunction ((Θ → ℝ) × ℝ) ℝ :=
  BoundedContinuousFunction.mk
    ⟨supConvV M CV m, continuous_iff_continuousAt.2 fun p => by
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / ((m : ℝ) + 1), div_pos hε (by positivity), fun q hq => ?_⟩
      rw [Real.dist_eq]
      calc |supConvV M CV m q - supConvV M CV m p|
          ≤ (m : ℝ) * dist q p := supConvV_lipschitz M hM hCV m q p
        _ ≤ (m : ℝ) * (ε / ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hq.le (Nat.cast_nonneg m)
        _ < ((m : ℝ) + 1) * (ε / ((m : ℝ) + 1)) := by
            gcongr; linarith
        _ = ε := mul_div_cancel₀ _ (by positivity)⟩
    ⟨2 * CV, fun x y => by
      rw [Real.dist_eq]
      have hx := abs_le.mp (supConvV_abs_le M hCV0 m x)
      have hy := abs_le.mp (supConvV_abs_le M hCV0 m y)
      rw [abs_le]
      constructor <;> linarith⟩

private lemma le_supConvV {Θ : Type} [Fintype Θ] (M : Model Θ)
    {CV : ℝ} (hCV : ∀ p ∈ M.D, |M.V p.1 p.2| ≤ CV) (m : ℕ) {p : (Θ → ℝ) × ℝ} (hp : p ∈ M.D) :
    M.V p.1 p.2 ≤ supConvV M CV m p := by
  let S : Set ℝ := {r : ℝ | ∃ q ∈ M.D, r = M.V q.1 q.2 - (m : ℝ) * dist p q}
  have hS_bdd : BddAbove S := ⟨CV, fun r ⟨q, hq, hr⟩ => by
    have h1 := (abs_le.mp (hCV q hq)).2
    have h2 : 0 ≤ (m : ℝ) * dist p q := mul_nonneg (Nat.cast_nonneg m) dist_nonneg
    linarith⟩
  have hmem : M.V p.1 p.2 ∈ S := ⟨p, hp, by simp⟩
  have hle_sup : M.V p.1 p.2 ≤ sSup S := le_csSup hS_bdd hmem
  have hbd := abs_le.mp (hCV p hp)
  dsimp [supConvV]
  exact le_trans (le_min hbd.2 hle_sup) (le_max_right _ _)

private lemma tendsto_supConvV {Θ : Type} [Fintype Θ] (M : Model Θ) (h2 : M.Assumption2)
    {CV : ℝ} (hCV : ∀ p ∈ M.D, |M.V p.1 p.2| ≤ CV) {p : (Θ → ℝ) × ℝ} (hp : p ∈ M.D) :
    Tendsto (fun m => supConvV M CV m p) atTop (𝓝 (M.V p.1 p.2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have husc : UpperSemicontinuousWithinAt (Function.uncurry M.V) M.D p := h2.2.1 p hp
  have hev : ∀ᶠ q in 𝓝[M.D] p, M.V q.1 q.2 < M.V p.1 p.2 + ε / 2 :=
    husc (M.V p.1 p.2 + ε / 2) (lt_add_of_pos_right _ (half_pos hε))
  rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev
  rcases hev with ⟨r, hr, hr_prop⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((2 * CV + 1) / r)
  refine ⟨m₀, fun m hm => ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (le_supConvV M hCV m hp))]
  have hm_ge : (2 * CV + 1) / r < (m : ℝ) := lt_of_lt_of_le hm₀ (by exact_mod_cast hm)
  have hmr : 2 * CV + 1 ≤ (m : ℝ) * r := (div_lt_iff₀ hr).1 hm_ge |>.le
  let S : Set ℝ := {s : ℝ | ∃ q ∈ M.D, s = M.V q.1 q.2 - (m : ℝ) * dist p q}
  have hS_ne : S.Nonempty := ⟨M.V p.1 p.2, p, hp, by simp⟩
  have hS_ub : sSup S ≤ M.V p.1 p.2 + ε / 2 := by
    refine csSup_le hS_ne ?_
    rintro s ⟨q, hq, rfl⟩
    by_cases hd : dist q p < r
    · have hlt := hr_prop ⟨hd, hq⟩
      have h0 : 0 ≤ (m : ℝ) * dist p q := mul_nonneg (Nat.cast_nonneg m) dist_nonneg
      change M.V q.1 q.2 < M.V p.1 p.2 + ε / 2 at hlt
      linarith
    · push_neg at hd
      have hdist : r ≤ dist p q := by rw [dist_comm]; exact hd
      have h1 : M.V q.1 q.2 ≤ CV := (abs_le.mp (hCV q hq)).2
      have h2 : -CV ≤ M.V p.1 p.2 := (abs_le.mp (hCV p hp)).1
      have h3 : (m : ℝ) * r ≤ (m : ℝ) * dist p q := mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg m)
      linarith
  have hsup_ub : supConvV M CV m p ≤ M.V p.1 p.2 + ε / 2 := by
    dsimp [supConvV]
    refine max_le ?_ (min_le_right _ _ |>.trans hS_ub)
    have h2 : -CV ≤ M.V p.1 p.2 := (abs_le.mp (hCV p hp)).1
    linarith
  linarith

private lemma usc_lim_le_integral {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    (h2 : M.Assumption2) {CV : ℝ} (hCV : ∀ p ∈ M.D, |M.V p.1 p.2| ≤ CV) (hCV0 : 0 ≤ CV)
    {u : Ultrafilter ℕ} {f_N : ℕ → Measure ((Θ → ℝ) × ℝ)}
    {F_N : ℕ → FiniteMeasure ((Θ → ℝ) × ℝ)} {Fstar : FiniteMeasure ((Θ → ℝ) × ℝ)}
    (hF_eq : ∀ N, (F_N N : Measure ((Θ → ℝ) × ℝ)) = f_N N)
    (hF_tend : Tendsto F_N u (𝓝 Fstar))
    (hfN_in : ∀ N, M.InDeltaMu0 (f_N N)) (hf_star : M.InDeltaMu0 (Fstar : Measure ((Θ → ℝ) × ℝ)))
    {l : ℝ} (hl : ∀ᶠ N in u, l ≤ ∫ p, M.V p.1 p.2 ∂(f_N N)) :
    l ≤ ∫ p, M.V p.1 p.2 ∂(Fstar : Measure ((Θ → ℝ) × ℝ)) := by
  have hm_ub : ∀ m : ℕ, l ≤ ∫ p, supConvV_bcf M hM hCV hCV0 m p ∂(Fstar : Measure ((Θ → ℝ) × ℝ)) := by
    intro m
    have h_ev : ∀ᶠ N in u, l ≤ ∫ p, supConvV_bcf M hM hCV hCV0 m p ∂(f_N N) := by
      filter_upwards [hl] with N hNl
      haveI := (hfN_in N).1
      have h_le_int : ∫ p, M.V p.1 p.2 ∂(f_N N) ≤ ∫ p, supConvV_bcf M hM hCV hCV0 m p ∂(f_N N) := by
        refine integral_mono_ae (inDeltaMu0_integrable_V M hM (hfN_in N))
          ((supConvV_bcf M hM hCV hCV0 m).integrable (f_N N)) ?_
        filter_upwards [ae_iff.2 (hfN_in N).2.1] with p hp
        exact le_supConvV M hCV m hp
      exact hNl.trans h_le_int
    have h_tend := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hF_tend)
      (supConvV_bcf M hM hCV hCV0 m)
    simp_rw [hF_eq] at h_tend
    exact ge_of_tendsto h_tend h_ev
  haveI := hf_star.1
  have h_tend_m : Tendsto (fun m => ∫ p, supConvV_bcf M hM hCV hCV0 m p ∂(Fstar : Measure ((Θ → ℝ) × ℝ)))
      atTop (𝓝 (∫ p, M.V p.1 p.2 ∂(Fstar : Measure ((Θ → ℝ) × ℝ)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => CV)
      (fun m => (supConvV_bcf M hM hCV hCV0 m).continuous.measurable.aestronglyMeasurable)
      (integrable_const CV) (fun m => ae_of_all _ fun p => by
        dsimp [supConvV_bcf]
        simpa [Real.norm_eq_abs] using supConvV_abs_le M hCV0 m p) ?_
    filter_upwards [ae_iff.2 hf_star.2.1] with p hp
    exact tendsto_supConvV M h2 hCV hp
  exact ge_of_tendsto h_tend_m (Eventually.of_forall hm_ub)

private noncomputable def ramp (a b x : ℝ) : ℝ :=
  max 0 (min 1 ((x - a) / (b - a)))

private lemma ramp_continuous {a b : ℝ} : Continuous (ramp a b) :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))

private lemma ramp_nonneg {a b x : ℝ} : 0 ≤ ramp a b x := le_max_left 0 _

private lemma ramp_le_one {a b x : ℝ} : ramp a b x ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma ramp_eq_zero {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : ramp a b x = 0 := by
  dsimp [ramp]
  have hle : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_pos.2 hab).le
  rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]

private lemma ramp_eq_one {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : ramp a b x = 1 := by
  dsimp [ramp]
  have hge : 1 ≤ (x - a) / (b - a) := (one_le_div (sub_pos.2 hab)).2 (by linarith)
  rw [min_eq_left hge, max_eq_right zero_le_one]

private lemma countable_atoms_snd {Θ : Type} (f : Measure ((Θ → ℝ) × ℝ)) [IsFiniteMeasure f] :
    Set.Countable {s : ℝ | f {p : (Θ → ℝ) × ℝ | p.2 = s} ≠ 0} := by
  let ν : Measure ℝ := f.map Prod.snd
  haveI : IsFiniteMeasure ν :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ]; exact measure_lt_top f Set.univ⟩
  have h_eq : {s : ℝ | f {p : (Θ → ℝ) × ℝ | p.2 = s} ≠ 0} = {s : ℝ | ν {s} ≠ 0} := by
    ext s
    simp only [Set.mem_setOf_eq, ne_eq, ν]
    rw [Measure.map_apply measurable_snd (measurableSet_singleton s)]
    rfl
  rw [h_eq]
  rw [show {s : ℝ | ν {s} ≠ 0} = ⋃ n : ℕ, {s : ℝ | ((n : ENNReal) + 1)⁻¹ ≤ ν {s}} by
    ext s; simp only [Set.mem_setOf_eq, Set.mem_iUnion, ne_eq]
    constructor
    · intro h
      have hpos : 0 < ν {s} := pos_iff_ne_zero.2 h
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
      refine ⟨n, le_trans ?_ hn.le⟩
      exact ENNReal.inv_le_inv.2 (le_add_of_nonneg_right zero_le_one)
    · rintro ⟨n, hn⟩ h0
      rw [h0] at hn
      have hlt : (0 : ENNReal) < ((n : ENNReal) + 1)⁻¹ :=
        ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
      exact absurd hn (not_le_of_gt hlt)]
  refine Set.countable_iUnion fun n => Set.Finite.countable ?_
  by_contra hinf
  have htop : ν Set.univ ≠ ⊤ := measure_ne_top ν Set.univ
  obtain ⟨k, hk⟩ := exists_nat_gt ((ν Set.univ).toReal * ((n : ℝ) + 1))
  obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq (Set.not_finite.1 hinf) (max k 1)
  have hdisj : (s : Set ℝ).PairwiseDisjoint (fun x => ({x} : Set ℝ)) :=
    fun x _ y _ hxy => by simp [hxy]
  have hsum_le : ∑ x ∈ s, ν {x} ≤ ν Set.univ := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun x _ => measurableSet_singleton x)]
    exact measure_mono (Set.subset_univ _)
  have hsum_ge : ((max k 1 : ℕ) : ENNReal) * ((n : ENNReal) + 1)⁻¹ ≤ ∑ x ∈ s, ν {x} := by
    calc ((max k 1 : ℕ) : ENNReal) * ((n : ENNReal) + 1)⁻¹
        = ∑ _x ∈ s, ((n : ENNReal) + 1)⁻¹ := by simp [hs_card]
      _ ≤ ∑ x ∈ s, ν {x} := Finset.sum_le_sum fun x hx => hs_sub hx
  have hle_top : ((max k 1 : ℕ) : ENNReal) * ((n : ENNReal) + 1)⁻¹ ≤ ν Set.univ :=
    hsum_ge.trans hsum_le
  have hreal := ENNReal.toReal_mono htop hle_top
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_add
    (ENNReal.natCast_ne_top n) ENNReal.one_ne_top, ENNReal.toReal_natCast, ENNReal.toReal_one] at hreal
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hnpos] at hreal
  have h_k : (k : ℝ) ≤ ((max k 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left k 1
  linarith

private lemma exists_primal_opt {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    (h2 : M.Assumption2) :
    ∃ fstar : Measure ((Θ → ℝ) × ℝ), M.FeasibleR fstar ∧
      (∀ N, ∫ p, M.V p.1 p.2 ∂fstar ≤ vGrid M N) ∧
      (⨅ N : ℕ, vGrid M N) = ∫ p, M.V p.1 p.2 ∂fstar ∧
      Tendsto (vGrid M) atTop (𝓝 (∫ p, M.V p.1 p.2 ∂fstar)) := by
  rcases hM.V_bdd with ⟨CV, hCV⟩
  rcases hM.U_bdd with ⟨CU, hCU⟩
  have hCV0 : 0 ≤ CV :=
    (abs_nonneg _).trans (hCV (M.μ0, 0) ⟨hM.prior_mem, ⟨le_rfl, hM.Tbar_pos.le⟩⟩)
  have hCU0 : 0 ≤ CU :=
    (abs_nonneg _).trans (hCU (M.μ0, 0) ⟨hM.prior_mem, ⟨le_rfl, hM.Tbar_pos.le⟩⟩)
  have hvGrid_bdd_above : ∀ N : ℕ, BddAbove {r : ℝ | ∃ f, FeasibleGrid M N f ∧ r = ∫ p, M.V p.1 p.2 ∂f} :=
    fun N => ⟨CV, fun r ⟨f, hf, hr⟩ => by
      haveI := hf.1.1
      rw [hr]
      calc ∫ p, M.V p.1 p.2 ∂f ≤ ‖∫ p, M.V p.1 p.2 ∂f‖ := le_abs_self _
        _ ≤ ∫ p, ‖M.V p.1 p.2‖ ∂f := norm_integral_le_integral_norm _
        _ ≤ ∫ _p, CV ∂f := integral_mono_ae (inDeltaMu0_integrable_V M hM hf.1).norm
            (integrable_const CV) ((ae_iff.2 hf.1.2.1).mono fun p hp => by
              simpa [Real.norm_eq_abs] using hCV p hp)
        _ = CV := by simp⟩
  have hvGrid_ne : ∀ N : ℕ, {r : ℝ | ∃ f, FeasibleGrid M N f ∧ r = ∫ p, M.V p.1 p.2 ∂f}.Nonempty :=
    fun N => let ⟨f, hf⟩ := feasibleR_nonempty M hM; ⟨_, f, feasibleGrid_of_feasibleR M hM N hf, rfl⟩
  have hchoose : ∀ N : ℕ, ∃ f : Measure ((Θ → ℝ) × ℝ), FeasibleGrid M N f ∧
      vGrid M N - 1 / ((N : ℝ) + 1) < ∫ p, M.V p.1 p.2 ∂f := by
    intro N
    have hlt := (lt_csSup_iff (hvGrid_bdd_above N) (hvGrid_ne N)).1
      (sub_lt_self (vGrid M N) (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1)))
    rcases hlt with ⟨r, ⟨f, hf, rfl⟩, hrf⟩
    exact ⟨f, hf, hrf⟩
  choose f_N hfN_grid hfN_val using hchoose
  haveI : ∀ N, IsFiniteMeasure (f_N N) := fun N => by haveI := (hfN_grid N).1.1; exact inferInstance
  let F_N : ℕ → FiniteMeasure ((Θ → ℝ) × ℝ) := fun N => ⟨f_N N, inferInstance⟩
  have hF_eq : ∀ N, (F_N N : Measure ((Θ → ℝ) × ℝ)) = f_N N := fun _ => rfl
  let K : Set (FiniteMeasure ((Θ → ℝ) × ℝ)) := {μ | μ.mass ≤ 1 ∧ μ M.Dᶜ = 0}
  have hD_comp : IsCompact M.D := (isCompact_stdSimplex ℝ Θ).prod isCompact_Icc
  have hK_comp : IsCompact K := isCompact_setOfPred_finiteMeasure_le_of_isCompact 1 hD_comp
  obtain ⟨u, hu_le⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hu_mem : K ∈ u.map F_N := by
    rw [Ultrafilter.mem_map]
    refine Filter.mem_of_superset univ_mem fun N _ => ?_
    refine ⟨?_, ?_⟩
    · change (f_N N Set.univ).toReal ≤ 1
      haveI := (hfN_grid N).1.1
      simp
    · rw [← ENNReal.coe_eq_zero, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact (hfN_grid N).1.2.1
  obtain ⟨Fstar, hFstar_mem, hFstar_tend⟩ := hK_comp.ultrafilter_le_nhds' (u.map F_N) hu_mem
  have hF_tend : Tendsto F_N u (𝓝 Fstar) := hFstar_tend
  let fstar : Measure ((Θ → ℝ) × ℝ) := (Fstar : Measure ((Θ → ℝ) × ℝ))
  have hmass_1 : Fstar.mass = 1 := by
    have hcont : Tendsto (fun N => (F_N N).mass) u (𝓝 Fstar.mass) :=
      FiniteMeasure.continuous_mass.continuousAt.tendsto.comp hF_tend
    have hconst : (fun N => (F_N N).mass) = fun _ => 1 := funext fun N => by
      ext1; dsimp [F_N]; haveI := (hfN_grid N).1.1; simp [FiniteMeasure.mass]
    rw [hconst] at hcont
    exact (tendsto_const_nhds_iff.1 hcont).symm
  have hfstar_prob : IsProbabilityMeasure fstar := by
    refine ⟨?_⟩
    have hm : Fstar.mass = 1 := hmass_1
    change (Fstar : Measure ((Θ → ℝ) × ℝ)) Set.univ = 1
    have := congrArg NNReal.toReal hm
    change (Fstar : Measure ((Θ → ℝ) × ℝ)).real Set.univ = (1 : NNReal).toReal at this
    rw [measureReal_def, NNReal.coe_one] at this
    have hne : (Fstar : Measure ((Θ → ℝ) × ℝ)) Set.univ ≠ ⊤ := measure_ne_top _ _
    exact (ENNReal.toReal_eq_one_iff _).1 this
  have hfstar_D : fstar M.Dᶜ = 0 := by
    change (Fstar : Measure ((Θ → ℝ) × ℝ)) M.Dᶜ = 0
    rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hFstar_mem.2, ENNReal.coe_zero]
  let hret_bcf : Θ → BoundedContinuousFunction ((Θ → ℝ) × ℝ) ℝ := fun θ =>
    BoundedContinuousFunction.mk
      ⟨fun p => (retD M p).1 θ, (continuous_apply θ).comp ((retSimplex_continuous M).comp continuous_fst)⟩
      ⟨1, fun x y => by
        rw [Real.dist_eq]
        have hx := (retSimplex_mem M hM x.1).1 θ
        have hx1 : (retD M x).1 θ ≤ 1 := by
          have := Finset.single_le_sum (fun θ' _ => (retSimplex_mem M hM x.1).1 θ') (Finset.mem_univ θ)
          change retSimplex M x.1 θ ≤ 1
          linarith [(retSimplex_mem M hM x.1).2]
        have hy := (retSimplex_mem M hM y.1).1 θ
        have hy1 : (retD M y).1 θ ≤ 1 := by
          have := Finset.single_le_sum (fun θ' _ => (retSimplex_mem M hM y.1).1 θ') (Finset.mem_univ θ)
          change retSimplex M y.1 θ ≤ 1
          linarith [(retSimplex_mem M hM y.1).2]
        change |(retD M x).1 θ - (retD M y).1 θ| ≤ 1
        have hx0 : 0 ≤ (retD M x).1 θ := hx
        have hy0 : 0 ≤ (retD M y).1 θ := hy
        rw [abs_le]; constructor <;> linarith⟩
  have hfstar_bary : ∀ θ : Θ, ∫ p, p.1 θ ∂fstar = M.μ0 θ := by
    intro θ
    have h_tend_θ := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hF_tend) (hret_bcf θ)
    have hconst : (fun N => ∫ p, hret_bcf θ p ∂(F_N N : Measure ((Θ → ℝ) × ℝ))) = fun _ => M.μ0 θ := by
      ext1 N
      rw [hF_eq]
      have h_ae : ∫ p, hret_bcf θ p ∂(f_N N) = ∫ p, p.1 θ ∂(f_N N) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_iff.2 (hfN_grid N).1.2.1] with p hp
        dsimp [hret_bcf]
        rw [retD_eq_self M hp]
      rw [h_ae]
      exact (hfN_grid N).1.2.2 θ
    rw [hconst] at h_tend_θ
    have heq_μ0 : ∫ p, hret_bcf θ p ∂fstar = M.μ0 θ := tendsto_const_nhds_iff.1 h_tend_θ |>.symm
    have h_ae_star : ∫ p, hret_bcf θ p ∂fstar = ∫ p, p.1 θ ∂fstar := by
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.2 hfstar_D] with p hp
      dsimp [hret_bcf]
      rw [retD_eq_self M hp]
    rw [← h_ae_star, heq_μ0]
  have hfstar_in : M.InDeltaMu0 fstar := ⟨hfstar_prob, hfstar_D, hfstar_bary⟩
  have hfstar_occ : M.OCC fstar := by
    have h_nonatom : ∀ t ∈ M.Tint, fstar {p : (Θ → ℝ) × ℝ | p.2 = t} = 0 → 0 ≤ M.slack fstar t := by
      intro t ht hzero
      have h_ae_eps : ∀ η : ℝ, 0 < η → -3 * η ≤ M.slack fstar t := by
        intro η hη
        let K_box : Set ((Θ → ℝ) × ℝ) := Set.univ.pi (fun _ => Icc (0 : ℝ) 1) ×ˢ M.T
        have hK_box_comp : IsCompact K_box :=
          (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
        have hUhom_cont : ContinuousOn (fun q : (Θ → ℝ) × ℝ => M.Uhom q.1 q.2) K_box :=
          (uhom_continuousOn M hM h2.1).mono fun q hq =>
            ⟨fun θ => (hq.1 θ (Set.mem_univ θ)).1, hq.2⟩
        have hUhom_uc := hK_box_comp.uniformContinuousOn_of_continuous hUhom_cont
        rw [Metric.uniformContinuousOn_iff] at hUhom_uc
        rcases hUhom_uc η hη with ⟨δ_U, hδ_U, hδ_U_prop⟩
        let B_n : ℕ → Set ((Θ → ℝ) × ℝ) := fun n => {p | |p.2 - t| ≤ 1 / ((n : ℝ) + 1)}
        have hB_inter : (⋂ n : ℕ, B_n n) = {p : (Θ → ℝ) × ℝ | p.2 = t} := by
          ext p
          simp only [Set.mem_iInter, B_n, Set.mem_setOf_eq]
          constructor
          · intro h
            by_contra hne
            have hpos : 0 < |p.2 - t| := abs_pos.2 (sub_ne_zero.2 hne)
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
            linarith [h n]
          · intro heq n; rw [heq, sub_self, abs_zero]; positivity
        have hB_tend : Tendsto (fun n => fstar (B_n n)) atTop (𝓝 0) := by
          rw [← hzero, ← hB_inter]
          refine tendsto_measure_iInter_atTop (fun n => ?_) (fun n m hnm p hp => ?_) ⟨0, measure_ne_top _ _⟩
          · exact (continuous_abs.comp (continuous_snd.sub continuous_const)).measurable
              (isClosed_Iic.measurableSet) |>.nullMeasurableSet
          · have hinv : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
            exact le_trans hp hinv
        let η' : ℝ := min (η / (2 * (CU + 1))) (δ_U / 4)
        have hη' : 0 < η' := lt_min (div_pos hη (by positivity)) (by linarith)
        have hB_small : ∀ᶠ n in atTop, fstar (B_n n) < ENNReal.ofReal η' :=
          hB_tend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hη'))
        rw [eventually_atTop] at hB_small
        rcases hB_small with ⟨n₀, hn₀⟩
        obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (lt_min hδ_U (sub_pos.2 ht.2))
        set n : ℕ := max n₀ n₁
        set δ : ℝ := 1 / ((n : ℝ) + 1)
        have hδ_pos : 0 < δ := by positivity
        have hδ_le_n1 : δ ≤ 1 / ((n₁ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_right n₀ n₁) 1)
        have hδ_lt_U : δ < δ_U := lt_of_le_of_lt hδ_le_n1 (hn₁.trans_le (min_le_left _ _))
        have hδ_lt_Tbar : δ < M.Tbar - t := lt_of_le_of_lt hδ_le_n1 (hn₁.trans_le (min_le_right _ _))
        have hB_meas : fstar.real {p : (Θ → ℝ) × ℝ | |p.2 - t| ≤ δ} < η' := by
          have hlt := hn₀ n (le_max_left n₀ n₁)
          rw [measureReal_def]
          exact (ENNReal.toReal_strict_mono ENNReal.ofReal_lt_top.ne hlt).trans_eq
            (ENNReal.toReal_ofReal hη'.le)
        let χp : ℝ → ℝ := ramp (t - δ) (t - δ / 2)
        let χm : ℝ → ℝ := ramp (t + δ / 2) (t + δ)
        have hχp_mem : ∀ y, 0 ≤ χp y ∧ χp y ≤ 1 := fun y => ⟨ramp_nonneg, ramp_le_one⟩
        have hχm_mem : ∀ y, 0 ≤ χm y ∧ χm y ≤ 1 := fun y => ⟨ramp_nonneg, ramp_le_one⟩
        have hχm_le_χp : ∀ y, χm y ≤ χp y := fun y => by
          dsimp [χm, χp]
          by_cases hy : y ≤ t
          · have h0 : ramp (t + δ / 2) (t + δ) y = 0 := ramp_eq_zero (by linarith) (by linarith)
            rw [h0]
            exact (hχp_mem y).1
          · push Not at hy
            have h1 : ramp (t - δ) (t - δ / 2) y = 1 := ramp_eq_one (by linarith) (by linarith)
            rw [h1]
            exact (hχm_mem y).2
        have h_diff_le : ∀ y, χp y - χm y ≤ if |y - t| ≤ δ then 1 else 0 := fun y => by
          by_cases hy : |y - t| ≤ δ
          · rw [if_pos hy]
            linarith [(hχp_mem y).2, (hχm_mem y).1]
          · rw [if_neg hy]
            push Not at hy
            dsimp [χp, χm]
            rcases lt_trichotomy y t with hlt | rfl | hgt
            · have hy1 : y ≤ t - δ := by linarith [abs_of_neg (sub_neg.2 hlt)]
              rw [ramp_eq_zero (by linarith) hy1, ramp_eq_zero (by linarith) (by linarith), sub_zero]
            · exfalso; rw [sub_self, abs_zero] at hy; exact hδ_pos.not_ge hy.le
            · have hy2 : t + δ ≤ y := by linarith [abs_of_pos (sub_pos.2 hgt)]
              rw [ramp_eq_one (by linarith) (by linarith), ramp_eq_one (by linarith) hy2, sub_self]
        let ψ_diff : BoundedContinuousFunction ((Θ → ℝ) × ℝ) ℝ := BoundedContinuousFunction.mk
          ⟨fun p => χp p.2 - χm p.2,
            (ramp_continuous.comp continuous_snd).sub (ramp_continuous.comp continuous_snd)⟩
          ⟨1, fun x y => by
            rw [Real.dist_eq, abs_le]
            have hx0 : 0 ≤ χp x.2 - χm x.2 := sub_nonneg.2 (hχm_le_χp x.2)
            have hx1 : χp x.2 - χm x.2 ≤ 1 := by linarith [(hχp_mem x.2).2, (hχm_mem x.2).1]
            have hy0 : 0 ≤ χp y.2 - χm y.2 := sub_nonneg.2 (hχm_le_χp y.2)
            have hy1 : χp y.2 - χm y.2 ≤ 1 := by linarith [(hχp_mem y.2).2, (hχm_mem y.2).1]
            constructor <;> linarith⟩
        let ψ_U : BoundedContinuousFunction ((Θ → ℝ) × ℝ) ℝ := BoundedContinuousFunction.mk
          ⟨fun p => χp p.2 * M.U (retD M p).1 (retD M p).2,
            (ramp_continuous.comp continuous_snd).mul
              (h2.1.comp_continuous (retD_continuous M) (retD_mem M hM))⟩
          ⟨2 * CU, fun x y => by
            rw [Real.dist_eq]
            have hbx : |χp x.2 * M.U (retD M x).1 (retD M x).2| ≤ CU := by
              rw [abs_mul, abs_of_nonneg (hχp_mem x.2).1]
              calc χp x.2 * |M.U (retD M x).1 (retD M x).2|
                  ≤ 1 * CU := mul_le_mul (hχp_mem x.2).2 (hCU _ (retD_mem M hM x))
                      (abs_nonneg _) zero_le_one
                _ = CU := one_mul _
            have hby : |χp y.2 * M.U (retD M y).1 (retD M y).2| ≤ CU := by
              rw [abs_mul, abs_of_nonneg (hχp_mem y.2).1]
              calc χp y.2 * |M.U (retD M y).1 (retD M y).2|
                  ≤ 1 * CU := mul_le_mul (hχp_mem y.2).2 (hCU _ (retD_mem M hM y))
                      (abs_nonneg _) zero_le_one
                _ = CU := one_mul _
            rw [abs_le]; constructor <;> linarith [abs_le.mp hbx, abs_le.mp hby]⟩
        let ψ_θ : Θ → BoundedContinuousFunction ((Θ → ℝ) × ℝ) ℝ := fun θ => BoundedContinuousFunction.mk
          ⟨fun p => χp p.2 * (retD M p).1 θ,
            (ramp_continuous.comp continuous_snd).mul
              ((continuous_apply θ).comp ((retSimplex_continuous M).comp continuous_fst))⟩
          ⟨1, fun x y => by
            rw [Real.dist_eq]
            have hx0 : 0 ≤ χp x.2 * (retD M x).1 θ :=
              mul_nonneg (hχp_mem x.2).1 ((retSimplex_mem M hM x.1).1 θ)
            have hx1 : χp x.2 * (retD M x).1 θ ≤ 1 := by
              have hle1 : (retD M x).1 θ ≤ 1 := by
                have := Finset.single_le_sum (fun θ' _ => (retSimplex_mem M hM x.1).1 θ') (Finset.mem_univ θ)
                change retSimplex M x.1 θ ≤ 1
                linarith [(retSimplex_mem M hM x.1).2]
              exact mul_le_one₀ (hχp_mem x.2).2 ((retSimplex_mem M hM x.1).1 θ) hle1
            have hy0 : 0 ≤ χp y.2 * (retD M y).1 θ :=
              mul_nonneg (hχp_mem y.2).1 ((retSimplex_mem M hM y.1).1 θ)
            have hy1 : χp y.2 * (retD M y).1 θ ≤ 1 := by
              have hle1 : (retD M y).1 θ ≤ 1 := by
                have := Finset.single_le_sum (fun θ' _ => (retSimplex_mem M hM y.1).1 θ') (Finset.mem_univ θ)
                change retSimplex M y.1 θ ≤ 1
                linarith [(retSimplex_mem M hM y.1).2]
              exact mul_le_one₀ (hχp_mem y.2).2 ((retSimplex_mem M hM y.1).1 θ) hle1
            rw [abs_le]; constructor <;> linarith⟩
        have h_diff_star : ∫ p, ψ_diff p ∂fstar < η' := by
          have hB_mset : MeasurableSet {p : (Θ → ℝ) × ℝ | |p.2 - t| ≤ δ} :=
            (continuous_abs.comp (continuous_snd.sub continuous_const)).measurable isClosed_Iic.measurableSet
          have h_ind_le : ∫ p, ψ_diff p ∂fstar ≤ fstar.real {p : (Θ → ℝ) × ℝ | |p.2 - t| ≤ δ} := by
            calc ∫ p, ψ_diff p ∂fstar
                ≤ ∫ p, {p : (Θ → ℝ) × ℝ | |p.2 - t| ≤ δ}.indicator (fun _ => (1 : ℝ)) p ∂fstar := by
                  refine integral_mono (ψ_diff.integrable fstar)
                    ((integrable_const (1 : ℝ)).indicator hB_mset) fun p => ?_
                  dsimp [ψ_diff]
                  simpa [Set.indicator_apply] using h_diff_le p.2
              _ = fstar.real {p : (Θ → ℝ) × ℝ | |p.2 - t| ≤ δ} := by
                  rw [integral_indicator hB_mset, setIntegral_const, smul_eq_mul, mul_one]
          exact h_ind_le.trans_lt hB_meas
        have h_ev_diff : ∀ᶠ N in u, ∫ p, ψ_diff p ∂(f_N N) < η' := by
          have htend := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hF_tend) ψ_diff
          simp_rw [hF_eq] at htend
          exact htend.eventually (Iio_mem_nhds h_diff_star)
        have h_ev_U : ∀ᶠ N in u, |∫ p, ψ_U p ∂(f_N N) - ∫ p, ψ_U p ∂fstar| < η := by
          have htend := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hF_tend) ψ_U
          simp_rw [hF_eq] at htend
          exact htend.eventually (Metric.ball_mem_nhds _ hη)
        have h_ev_θ : ∀ θ : Θ, ∀ᶠ N in u, |∫ p, ψ_θ θ p ∂(f_N N) - ∫ p, ψ_θ θ p ∂fstar| < η' := by
          intro θ
          have htend := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hF_tend) (ψ_θ θ)
          simp_rw [hF_eq] at htend
          exact htend.eventually (Metric.ball_mem_nhds _ hη')
        have h_ev_all_θ : ∀ᶠ N in u, ∀ θ : Θ, |∫ p, ψ_θ θ p ∂(f_N N) - ∫ p, ψ_θ θ p ∂fstar| < η' :=
          eventually_all.2 h_ev_θ
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (M.Tbar / (δ / 2))
        have h_pow_gt : ∀ N : ℕ, (N : ℝ) < (2 ^ N : ℝ) := fun N => by
          exact_mod_cast Nat.lt_two_pow_self
        have h_ev_N : ∀ᶠ N in u, N₀ ≤ N := hu_le (eventually_ge_atTop N₀)
        have h_ev_comb := h_ev_diff.and (h_ev_U.and (h_ev_all_θ.and h_ev_N))
        rcases h_ev_comb.exists with ⟨N, hN_diff, hN_U, hN_θ, hN_ge⟩
        have hstep : M.Tbar / (2 ^ N : ℝ) < δ / 2 := by
          have hpow : (M.Tbar / (δ / 2)) < (2 ^ N : ℝ) :=
            lt_of_lt_of_le (lt_of_lt_of_le hN₀ (by exact_mod_cast hN_ge)) (h_pow_gt N).le
          exact (div_lt_iff₀ (by positivity)).2 (by rw [mul_comm]; exact (div_lt_iff₀ (half_pos hδ_pos)).1 hpow)
        have hk_lt : Nat.floor ((2 : ℝ) ^ N * t / M.Tbar) < 2 ^ N := by
          have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
          rw [Nat.floor_lt (div_nonneg (mul_nonneg h2N_pos.le ht.1) hM.Tbar_pos.le)]
          rw [div_lt_iff₀ hM.Tbar_pos]
          exact_mod_cast mul_lt_mul_of_pos_left ht.2 h2N_pos
        let k_N : Fin (2 ^ N) := ⟨Nat.floor ((2 : ℝ) ^ N * t / M.Tbar), hk_lt⟩
        let t_N : ℝ := gridPt M N k_N
        have htN_Tint : t_N ∈ M.Tint := gridPt_mem_Tint M hM N k_N
        have htN_T : t_N ∈ M.T := ⟨htN_Tint.1, htN_Tint.2.le⟩
        have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        have hTbar_ne : M.Tbar ≠ 0 := hM.Tbar_pos.ne'
        have htN_le_t : t_N ≤ t := by
          dsimp [t_N, gridPt, k_N]
          have hfl := Nat.floor_le (div_nonneg (mul_nonneg h2N_pos.le ht.1) hM.Tbar_pos.le)
          calc ((Nat.floor ((2 : ℝ) ^ N * t / M.Tbar) : ℕ) : ℝ) / (2 : ℝ) ^ N * M.Tbar
              ≤ ((2 : ℝ) ^ N * t / M.Tbar) / (2 : ℝ) ^ N * M.Tbar :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfl h2N_pos.le) hM.Tbar_pos.le
            _ = t := by field_simp
        have ht_sub_lt : t - δ / 2 < t_N := by
          have hlt_fl := Nat.lt_floor_add_one ((2 : ℝ) ^ N * t / M.Tbar)
          have h1 : t < t_N + M.Tbar / (2 : ℝ) ^ N := by
            dsimp [t_N, gridPt, k_N]
            have := mul_lt_mul_of_pos_right hlt_fl (div_pos hM.Tbar_pos h2N_pos)
            calc t = ((2 : ℝ) ^ N * t / M.Tbar) * (M.Tbar / (2 : ℝ) ^ N) := by field_simp
              _ < (((Nat.floor ((2 : ℝ) ^ N * t / M.Tbar) : ℕ) : ℝ) + 1) * (M.Tbar / (2 : ℝ) ^ N) := this
              _ = ((Nat.floor ((2 : ℝ) ^ N * t / M.Tbar) : ℕ) : ℝ) / (2 : ℝ) ^ N * M.Tbar +
                  M.Tbar / (2 : ℝ) ^ N := by ring
          linarith [show M.Tbar / (2 : ℝ) ^ N = M.Tbar / (2 ^ N : ℝ) by norm_cast]
        have h_approx_cv : ∀ (g : Measure ((Θ → ℝ) × ℝ)) (hg : M.InDeltaMu0 g) (s : ℝ),
            t - δ / 2 < s → s ≤ t →
            |M.contValue g s - ∫ p, ψ_U p ∂g| ≤ CU * ∫ p, ψ_diff p ∂g := by
          intro g hg s hs1 hs2
          haveI := hg.1
          let S_s : Set ((Θ → ℝ) × ℝ) := {p | s < p.2}
          have hS_mset : MeasurableSet S_s := measurableSet_lt measurable_const measurable_snd
          have h_eq1 : M.contValue g s = ∫ p, S_s.indicator (fun p => M.U p.1 p.2) p ∂g := by
            rw [Model.contValue, integral_indicator hS_mset]
          rw [h_eq1, ← integral_sub ((inDeltaMu0_integrable_U M hM hg).indicator hS_mset) (ψ_U.integrable g)]
          rw [← Real.norm_eq_abs]
          calc ‖∫ p, (S_s.indicator (fun p => M.U p.1 p.2) p - ψ_U p) ∂g‖
              ≤ ∫ p, ‖S_s.indicator (fun p => M.U p.1 p.2) p - ψ_U p‖ ∂g := norm_integral_le_integral_norm _
            _ ≤ ∫ p, CU * ψ_diff p ∂g := by
                refine integral_mono_ae
                  (((inDeltaMu0_integrable_U M hM hg).indicator hS_mset).sub (ψ_U.integrable g)).norm
                  ((ψ_diff.integrable g).const_mul CU) ?_
                filter_upwards [ae_iff.2 hg.2.1] with p hp
                dsimp [ψ_U, ψ_diff]
                rw [retD_eq_self M hp]
                have h_ind_eq : S_s.indicator (fun p => M.U p.1 p.2) p =
                    (if s < p.2 then 1 else 0) * M.U p.1 p.2 := by
                  simp [Set.indicator_apply, S_s]
                rw [h_ind_eq, ← sub_mul, abs_mul]
                have h_between : χm p.2 ≤ (if s < p.2 then (1 : ℝ) else 0) ∧
                    (if s < p.2 then (1 : ℝ) else 0) ≤ χp p.2 := by
                  split_ifs with hsp
                  · exact ⟨(hχm_mem p.2).2, (ramp_eq_one (by linarith) (by linarith)).ge⟩
                  · push_neg at hsp
                    exact ⟨(ramp_eq_zero (by linarith) (by linarith)).le, (hχp_mem p.2).1⟩
                have h_abs : |(if s < p.2 then (1 : ℝ) else 0) - χp p.2| ≤ χp p.2 - χm p.2 := by
                  rw [abs_of_nonpos (sub_nonpos.2 h_between.2)]
                  linarith
                calc |(if s < p.2 then (1 : ℝ) else 0) - χp p.2| * |M.U p.1 p.2|
                    ≤ (χp p.2 - χm p.2) * CU :=
                      mul_le_mul h_abs (hCU p hp) (abs_nonneg _) (sub_nonneg.2 (hχm_le_χp p.2))
                  _ = CU * (χp p.2 - χm p.2) := mul_comm _ _
            _ = CU * ∫ p, ψ_diff p ∂g := integral_const_mul _ _
        have h_approx_cb : ∀ (g : Measure ((Θ → ℝ) × ℝ)) (hg : M.InDeltaMu0 g) (s : ℝ) (θ : Θ),
            t - δ / 2 < s → s ≤ t →
            |contBelief g s θ - ∫ p, ψ_θ θ p ∂g| ≤ ∫ p, ψ_diff p ∂g := by
          intro g hg s θ hs1 hs2
          haveI := hg.1
          let S_s : Set ((Θ → ℝ) × ℝ) := {p | s < p.2}
          have hS_mset : MeasurableSet S_s := measurableSet_lt measurable_const measurable_snd
          have h_eq1 : contBelief g s θ = ∫ p, S_s.indicator (fun p => p.1 θ) p ∂g := by
            rw [contBelief, integral_indicator hS_mset]
          rw [h_eq1, ← integral_sub ((inDeltaMu0_integrable_coord M hg θ).indicator hS_mset)
            ((ψ_θ θ).integrable g), ← Real.norm_eq_abs]
          calc ‖∫ p, (S_s.indicator (fun p => p.1 θ) p - ψ_θ θ p) ∂g‖
              ≤ ∫ p, ‖S_s.indicator (fun p => p.1 θ) p - ψ_θ θ p‖ ∂g := norm_integral_le_integral_norm _
            _ ≤ ∫ p, ψ_diff p ∂g := by
                refine integral_mono_ae
                  (((inDeltaMu0_integrable_coord M hg θ).indicator hS_mset).sub
                    ((ψ_θ θ).integrable g)).norm (ψ_diff.integrable g) ?_
                filter_upwards [ae_iff.2 hg.2.1] with p hp
                dsimp [ψ_θ, ψ_diff]
                rw [retD_eq_self M hp]
                have h_ind_eq : S_s.indicator (fun p => p.1 θ) p =
                    (if s < p.2 then 1 else 0) * p.1 θ := by
                  simp [Set.indicator_apply, S_s]
                rw [h_ind_eq, ← sub_mul, abs_mul]
                have h_between : χm p.2 ≤ (if s < p.2 then (1 : ℝ) else 0) ∧
                    (if s < p.2 then (1 : ℝ) else 0) ≤ χp p.2 := by
                  split_ifs with hsp
                  · exact ⟨(hχm_mem p.2).2, (ramp_eq_one (by linarith) (by linarith)).ge⟩
                  · push_neg at hsp
                    exact ⟨(ramp_eq_zero (by linarith) (by linarith)).le, (hχp_mem p.2).1⟩
                have h_abs : |(if s < p.2 then (1 : ℝ) else 0) - χp p.2| ≤ χp p.2 - χm p.2 := by
                  rw [abs_of_nonpos (sub_nonpos.2 h_between.2)]
                  linarith
                have hpθ1 : |p.1 θ| ≤ 1 := by
                  rw [abs_of_nonneg (hp.1.1 θ)]
                  have := Finset.single_le_sum (fun θ' _ => hp.1.1 θ') (Finset.mem_univ θ)
                  linarith [hp.1.2]
                calc |(if s < p.2 then (1 : ℝ) else 0) - χp p.2| * |p.1 θ|
                    ≤ (χp p.2 - χm p.2) * 1 :=
                      mul_le_mul h_abs hpθ1 (abs_nonneg _) (sub_nonneg.2 (hχm_le_χp p.2))
                  _ = χp p.2 - χm p.2 := mul_one _
        have hcv_cmp : M.contValue (f_N N) t_N ≤ M.contValue fstar t + 2 * η := by
          have h1 := h_approx_cv (f_N N) (hfN_grid N).1 t_N ht_sub_lt htN_le_t
          have h2' := h_approx_cv fstar hfstar_in t (by linarith) le_rfl
          have hcuN : CU * ∫ p, ψ_diff p ∂(f_N N) ≤ η / 2 := by
            have hle1 : ∫ p, ψ_diff p ∂(f_N N) ≤ η / (2 * (CU + 1)) :=
              hN_diff.le.trans (min_le_left _ _)
            calc CU * ∫ p, ψ_diff p ∂(f_N N) ≤ CU * (η / (2 * (CU + 1))) :=
                  mul_le_mul_of_nonneg_left hle1 hCU0
              _ ≤ (CU + 1) * (η / (2 * (CU + 1))) :=
                  mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hη.le (by positivity))
              _ = η / 2 := by field_simp
          have hcuS : CU * ∫ p, ψ_diff p ∂fstar ≤ η / 2 := by
            have hle1 : ∫ p, ψ_diff p ∂fstar ≤ η / (2 * (CU + 1)) :=
              h_diff_star.le.trans (min_le_left _ _)
            calc CU * ∫ p, ψ_diff p ∂fstar ≤ CU * (η / (2 * (CU + 1))) :=
                  mul_le_mul_of_nonneg_left hle1 hCU0
              _ ≤ (CU + 1) * (η / (2 * (CU + 1))) :=
                  mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hη.le (by positivity))
              _ = η / 2 := by field_simp
          linarith [abs_le.mp h1, abs_le.mp h2', abs_le.mp hN_U.le]
        have hcb_in_K : ∀ (g : Measure ((Θ → ℝ) × ℝ)) (hg : M.InDeltaMu0 g) (s : ℝ) (hs : s ∈ M.T),
            (contBelief g s, s) ∈ K_box := by
          intro g hg s hs
          refine ⟨fun θ _ => ⟨contBelief_nonneg M hg s θ, contBelief_le_one M hg s θ⟩, hs⟩
        have hcb_dist : dist (contBelief (f_N N) t_N, t_N) (contBelief fstar t, t) < δ_U := by
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨?_, ?_⟩
          · rw [dist_pi_lt_iff hδ_U]
            intro θ
            rw [Real.dist_eq]
            have h1 := h_approx_cb (f_N N) (hfN_grid N).1 t_N θ ht_sub_lt htN_le_t
            have h2' := h_approx_cb fstar hfstar_in t θ (by linarith) le_rfl
            have hdN : ∫ p, ψ_diff p ∂(f_N N) < δ_U / 4 := hN_diff.trans_le (min_le_right _ _)
            have hdS : ∫ p, ψ_diff p ∂fstar < δ_U / 4 := h_diff_star.trans_le (min_le_right _ _)
            have hθ_d : |∫ p, ψ_θ θ p ∂(f_N N) - ∫ p, ψ_θ θ p ∂fstar| < δ_U / 4 :=
              (hN_θ θ).trans_le (min_le_right _ _)
            have hsum_bd : |contBelief (f_N N) t_N θ - contBelief fstar t θ| ≤
                |contBelief (f_N N) t_N θ - ∫ p, ψ_θ θ p ∂(f_N N)| +
                |∫ p, ψ_θ θ p ∂(f_N N) - ∫ p, ψ_θ θ p ∂fstar| +
                |∫ p, ψ_θ θ p ∂fstar - contBelief fstar t θ| := by
              have htri1 := abs_sub_le (contBelief (f_N N) t_N θ) (∫ p, ψ_θ θ p ∂(f_N N)) (contBelief fstar t θ)
              have htri2 := abs_sub_le (∫ p, ψ_θ θ p ∂(f_N N)) (∫ p, ψ_θ θ p ∂fstar) (contBelief fstar t θ)
              linarith
            have hdN_le : |contBelief (f_N N) t_N θ - ∫ p, ψ_θ θ p ∂(f_N N)| < δ_U / 4 := h1.trans_lt hdN
            have hdS_le : |∫ p, ψ_θ θ p ∂fstar - contBelief fstar t θ| < δ_U / 4 := by
              rw [abs_sub_comm]; exact h2'.trans_lt hdS
            linarith
          · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 htN_le_t)]
            linarith
        have huh_cmp : |M.Uhom (contBelief (f_N N) t_N) t_N - M.Uhom (contBelief fstar t) t| < η := by
          simpa [Real.dist_eq] using hδ_U_prop _ (hcb_in_K _ (hfN_grid N).1 t_N htN_T)
            _ (hcb_in_K _ hfstar_in t ⟨ht.1, ht.2.le⟩) hcb_dist
        have hslack_N : 0 ≤ M.slack (f_N N) t_N := (hfN_grid N).2 k_N
        rw [Model.slack] at hslack_N ⊢
        linarith [abs_le.mp huh_cmp.le]
      by_contra hneg
      push Not at hneg
      have := h_ae_eps (-M.slack fstar t / 4) (by linarith)
      linarith
    have h_all : M.OCC fstar := by
      intro t ht
      by_cases hzero : fstar {p : (Θ → ℝ) × ℝ | p.2 = t} = 0
      · exact h_nonatom t ht hzero
      · have hcnt := countable_atoms_snd fstar
        have h_ex : ∀ m : ℕ, ∃ s ∈ Ioo t (min M.Tbar (t + 1 / ((m : ℝ) + 1))),
            fstar {p : (Θ → ℝ) × ℝ | p.2 = s} = 0 := by
          intro m
          have hlt : t < min M.Tbar (t + 1 / ((m : ℝ) + 1)) := lt_min ht.2 (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
          have hvol_pos : 0 < MeasureTheory.volume (Ioo t (min M.Tbar (t + 1 / ((m : ℝ) + 1)))) := by
            rw [Real.volume_Ioo]
            exact ENNReal.ofReal_pos.2 (sub_pos.2 hlt)
          by_contra hall
          push Not at hall
          have hsub : Ioo t (min M.Tbar (t + 1 / ((m : ℝ) + 1))) ⊆ {s : ℝ | fstar {p : (Θ → ℝ) × ℝ | p.2 = s} ≠ 0} :=
            fun s hs => hall s hs
          have hvol0 : MeasureTheory.volume (Ioo t (min M.Tbar (t + 1 / ((m : ℝ) + 1)))) = 0 :=
            measure_mono_null hsub (hcnt.measure_zero MeasureTheory.volume)
          exact (ne_of_gt hvol_pos) hvol0
        choose s_m hs_mem hs_zero using h_ex
        have hs_Tint : ∀ m : ℕ, s_m m ∈ M.Tint := fun m =>
          ⟨lt_of_le_of_lt ht.1 (hs_mem m).1 |>.le, lt_of_lt_of_le (hs_mem m).2 (min_le_left _ _)⟩
        have hs_tend : Tendsto s_m atTop (𝓝[>] t) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun m => (hs_mem m).1⟩
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hε
          refine ⟨m₀, fun m hm => ?_⟩
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 (hs_mem m).1)]
          have hle1 : s_m m < t + 1 / ((m : ℝ) + 1) := lt_of_lt_of_le (hs_mem m).2 (min_le_right _ _)
          have hle2 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((m₀ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
          linarith
        have hrc := (slack_right_continuous M hM h2.1 hfstar_in ht).comp hs_tend
        exact ge_of_tendsto hrc (Eventually.of_forall fun m => h_nonatom (s_m m) (hs_Tint m) (hs_zero m))
    exact h_all
  have hfstar_feas : M.FeasibleR fstar := ⟨hfstar_in, hfstar_occ⟩
  have hle_grid : ∀ N, ∫ p, M.V p.1 p.2 ∂fstar ≤ vGrid M N := fun N =>
    le_csSup (hvGrid_bdd_above N) ⟨fstar, feasibleGrid_of_feasibleR M hM N hfstar_feas, rfl⟩
  have h_ev_bound : ∀ ε > 0, (⨅ N : ℕ, vGrid M N) - ε ≤ ∫ p, M.V p.1 p.2 ∂fstar := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    have hl : ∀ᶠ N in u, (⨅ k : ℕ, vGrid M k) - ε ≤ ∫ p, M.V p.1 p.2 ∂(f_N N) := by
      refine hu_le (eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩)
      have h1 : (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hN 1)
      have h2' : (⨅ k : ℕ, vGrid M k) ≤ vGrid M N :=
        ciInf_le ⟨-CV, fun r ⟨k, hk⟩ => hk ▸ (vGrid_bounds M hM hCV k).1⟩ N
      linarith [hfN_val N]
    exact usc_lim_le_integral M hM h2 hCV hCV0 hF_eq hF_tend (fun N => (hfN_grid N).1) hfstar_in hl
  have h_inf_le : (⨅ N : ℕ, vGrid M N) ≤ ∫ p, M.V p.1 p.2 ∂fstar := by
    by_contra hneg
    push Not at hneg
    have := h_ev_bound (((⨅ N : ℕ, vGrid M N) - ∫ p, M.V p.1 p.2 ∂fstar) / 2) (by linarith)
    linarith
  have h_le_inf : ∫ p, M.V p.1 p.2 ∂fstar ≤ ⨅ N : ℕ, vGrid M N :=
    le_ciInf hle_grid
  have h_eq_inf : (⨅ N : ℕ, vGrid M N) = ∫ p, M.V p.1 p.2 ∂fstar := le_antisymm h_inf_le h_le_inf
  have htend_v : Tendsto (vGrid M) atTop (𝓝 (∫ p, M.V p.1 p.2 ∂fstar)) := by
    rw [← h_eq_inf]
    exact tendsto_atTop_ciInf (vGrid_antitone M hM)
      ⟨-CV, fun r ⟨k, hk⟩ => hk ▸ (vGrid_bounds M hM hCV k).1⟩
  exact ⟨fstar, hfstar_feas, hle_grid, h_eq_inf, htend_v⟩


/-! ## Section 5: Dual Limit -/

private lemma dual_ext {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing) (h2 : M.Assumption2)
    (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (huc : UniformContinuousOn (M.slack f) M.Tint) :
    ∃ (G_ext : BoundedContinuousFunction ℝ ℝ) (L_Tbar : ℝ),
      0 ≤ L_Tbar ∧ (∀ t ∈ M.Tint, G_ext t = M.slack f t) ∧ G_ext M.Tbar = L_Tbar := by
  haveI := hf.1
  rcases hM.U_bdd with ⟨CU, hCU⟩
  have hCU0 : 0 ≤ CU :=
    (abs_nonneg _).trans (hCU (M.μ0, 0) ⟨hM.prior_mem, ⟨le_rfl, hM.Tbar_pos.le⟩⟩)
  let S_top : Set ((Θ → ℝ) × ℝ) := {p | p.2 = M.Tbar}
  have hS_top_mset : MeasurableSet S_top := measurable_snd (measurableSet_singleton M.Tbar)
  let L_Tbar : ℝ :=
    (∫ p in S_top, M.U p.1 p.2 ∂f) - M.Uhom (fun θ => ∫ p in S_top, p.1 θ ∂f) M.Tbar
  have hL_nonneg : 0 ≤ L_Tbar := by
    have h_ae_top : ∀ᵐ p ∂(f.restrict S_top), p.1 ∈ stdSimplex ℝ Θ ∧ p.2 = M.Tbar := by
      rw [ae_restrict_iff' hS_top_mset]
      filter_upwards [ae_iff.2 hf.2.1] with p hpD hpS
      exact ⟨hpD.1, hpS⟩
    have h_uh_le := uhom_integral_le M hM h2.1 (f.restrict S_top) Prod.fst measurable_fst
      (h_ae_top.mono fun p hp => hp.1) ⟨hM.Tbar_pos.le, le_rfl⟩
    have h_int_eq : ∫ p, M.U p.1 M.Tbar ∂(f.restrict S_top) = ∫ p in S_top, M.U p.1 p.2 ∂f := by
      refine integral_congr_ae ?_
      filter_upwards [h_ae_top] with p hp
      rw [hp.2]
    rw [h_int_eq] at h_uh_le
    dsimp [L_Tbar]
    linarith
  have h_tend_left : Tendsto (M.slack f) (𝓝[<] M.Tbar) (𝓝 L_Tbar) := by
    let F_U : ℝ → ((Θ → ℝ) × ℝ) → ℝ := fun t p => if t < p.2 then M.U p.1 p.2 else 0
    have h_cv_tend : Tendsto (M.contValue f) (𝓝[<] M.Tbar) (𝓝 (∫ p in S_top, M.U p.1 p.2 ∂f)) := by
      have h_eq : ∀ t, M.contValue f t = ∫ p, F_U t p ∂f := fun t => by
        rw [Model.contValue, ← integral_indicator (measurableSet_lt measurable_const measurable_snd)]
        refine integral_congr_ae (ae_of_all _ fun p => by simp [F_U, Set.indicator_apply])
      rw [show M.contValue f = fun t => ∫ p, F_U t p ∂f from funext h_eq]
      rw [← integral_indicator hS_top_mset]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => CU) ?_ ?_ (integrable_const CU) ?_
      · filter_upwards with t
        exact (Measurable.ite (measurableSet_lt measurable_const measurable_snd) hM.U_meas
          measurable_const).aestronglyMeasurable
      · filter_upwards with t
        filter_upwards [ae_iff.2 hf.2.1] with p hp
        dsimp [F_U]
        split_ifs
        · simpa [Real.norm_eq_abs] using hCU p hp
        · simpa [Real.norm_eq_abs] using hCU0
      · filter_upwards [ae_iff.2 hf.2.1] with p hp
        by_cases htop : p.2 = M.Tbar
        · have h_ev : ∀ᶠ t in 𝓝[<] M.Tbar, F_U t p = S_top.indicator (fun q => M.U q.1 q.2) p := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have hlt : t < p.2 := by rw [htop]; exact ht
            have hmem : p ∈ S_top := htop
            simp [F_U, hlt, Set.indicator_of_mem hmem]
          exact tendsto_const_nhds.congr' (h_ev.mono fun _ h => h.symm)
        · have hlt : p.2 < M.Tbar := lt_of_le_of_ne hp.2.2 htop
          have h_ev : ∀ᶠ t in 𝓝[<] M.Tbar, F_U t p = S_top.indicator (fun q => M.U q.1 q.2) p := by
            filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
            have hnlt : ¬ t < p.2 := not_lt.2 ht.1.le
            have hnmem : p ∉ S_top := htop
            simp [F_U, hnlt, Set.indicator_of_notMem hnmem]
          exact tendsto_const_nhds.congr' (h_ev.mono fun _ h => h.symm)
    have h_cb_tend : ∀ θ : Θ,
        Tendsto (fun t => contBelief f t θ) (𝓝[<] M.Tbar) (𝓝 (∫ p in S_top, p.1 θ ∂f)) := by
      intro θ
      let F_θ : ℝ → ((Θ → ℝ) × ℝ) → ℝ := fun t p => if t < p.2 then p.1 θ else 0
      have h_eq : ∀ t, contBelief f t θ = ∫ p, F_θ t p ∂f := fun t => by
        rw [contBelief, ← integral_indicator (measurableSet_lt measurable_const measurable_snd)]
        refine integral_congr_ae (ae_of_all _ fun p => by simp [F_θ, Set.indicator_apply])
      rw [show (fun t => contBelief f t θ) = fun t => ∫ p, F_θ t p ∂f from funext h_eq]
      rw [← integral_indicator hS_top_mset]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
      · filter_upwards with t
        exact (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
          ((continuous_apply θ).comp continuous_fst).measurable measurable_const).aestronglyMeasurable
      · filter_upwards with t
        filter_upwards [ae_iff.2 hf.2.1] with p hp
        dsimp [F_θ]
        split_ifs
        · rw [abs_of_nonneg (hp.1.1 θ)]
          exact (Finset.single_le_sum (fun θ' _ => hp.1.1 θ') (Finset.mem_univ θ)).trans hp.1.2.le
        · simp
      · filter_upwards [ae_iff.2 hf.2.1] with p hp
        by_cases htop : p.2 = M.Tbar
        · have h_ev : ∀ᶠ t in 𝓝[<] M.Tbar, F_θ t p = S_top.indicator (fun q => q.1 θ) p := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have hlt : t < p.2 := by rw [htop]; exact ht
            have hmem : p ∈ S_top := htop
            simp [F_θ, hlt, Set.indicator_of_mem hmem]
          exact tendsto_const_nhds.congr' (h_ev.mono fun _ h => h.symm)
        · have hlt : p.2 < M.Tbar := lt_of_le_of_ne hp.2.2 htop
          have h_ev : ∀ᶠ t in 𝓝[<] M.Tbar, F_θ t p = S_top.indicator (fun q => q.1 θ) p := by
            filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
            have hnlt : ¬ t < p.2 := not_lt.2 ht.1.le
            have hnmem : p ∉ S_top := htop
            simp [F_θ, hnlt, Set.indicator_of_notMem hnmem]
          exact tendsto_const_nhds.congr' (h_ev.mono fun _ h => h.symm)
    have h_pair_tend : Tendsto (fun t => (contBelief f t, t)) (𝓝[<] M.Tbar)
        (𝓝[{x : Θ → ℝ | ∀ θ, 0 ≤ x θ} ×ˢ M.T] (fun θ => ∫ p in S_top, p.1 θ ∂f, M.Tbar)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(tendsto_pi_nhds.2 h_cb_tend).prodMk_nhds (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id), ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hM.Tbar_pos] with t ht
      exact ⟨fun θ => contBelief_nonneg M hf t θ, ⟨ht.1.le, ht.2.le⟩⟩
    have h_top_mem : (fun θ => ∫ p in S_top, p.1 θ ∂f, M.Tbar) ∈ {x : Θ → ℝ | ∀ θ, 0 ≤ x θ} ×ˢ M.T := by
      refine ⟨fun θ => ?_, ⟨hM.Tbar_pos.le, le_rfl⟩⟩
      exact integral_nonneg_of_ae (ae_restrict_of_ae ((ae_iff.2 hf.2.1).mono fun p hp => hp.1.1 θ))
    have h_uh_tend := ((uhom_continuousOn M hM h2.1 _ h_top_mem).tendsto).comp h_pair_tend
    exact h_cv_tend.sub h_uh_tend
  let G : ℝ → ℝ := fun t => if t ≤ 0 then M.slack f 0 else if t < M.Tbar then M.slack f t else L_Tbar
  have hL_abs : |L_Tbar| ≤ 2 * CU := by
    have h_abs_tend : Tendsto (fun t => |M.slack f t|) (𝓝[<] M.Tbar) (𝓝 |L_Tbar|) :=
      continuous_abs.continuousAt.tendsto.comp h_tend_left
    have h_ev_bd : ∀ᶠ t in 𝓝[<] M.Tbar, |M.slack f t| ≤ 2 * CU := by
      filter_upwards [Ioo_mem_nhdsLT hM.Tbar_pos] with t ht
      exact slack_abs_le M hM h2.1 hf hCU ⟨ht.1.le, ht.2.le⟩
    exact le_of_tendsto h_abs_tend h_ev_bd
  have hG_abs : ∀ t : ℝ, |G t| ≤ 2 * CU := fun t => by
    dsimp [G]
    split_ifs with h0 hT
    · exact slack_abs_le M hM h2.1 hf hCU ⟨le_rfl, hM.Tbar_pos.le⟩
    · exact slack_abs_le M hM h2.1 hf hCU ⟨(not_le.1 h0).le, hT.le⟩
    · exact hL_abs
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · have hev : G =ᶠ[𝓝 t] fun _ => M.slack f 0 := by
        filter_upwards [Iio_mem_nhds ht0] with s hs
        dsimp [G]; rw [if_pos hs.le]
      exact continuousAt_const.congr hev.symm
    · rw [continuousAt_iff_continuous_left'_right']
      refine ⟨?_, ?_⟩
      · have hev : G =ᶠ[𝓝[<] 0] fun _ => M.slack f 0 := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          dsimp [G]; rw [if_pos hs.le]
        have h0 : G 0 = M.slack f 0 := by dsimp [G]; rw [if_pos le_rfl]
        rw [ContinuousWithinAt, h0]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      · have hev : G =ᶠ[𝓝[>] 0] M.slack f := by
          filter_upwards [Ioo_mem_nhdsGT hM.Tbar_pos] with s hs
          dsimp [G]; rw [if_neg (not_le.2 hs.1), if_pos hs.2]
        have h0 : G 0 = M.slack f 0 := by dsimp [G]; rw [if_pos le_rfl]
        rw [ContinuousWithinAt, h0]
        exact (slack_right_continuous M hM h2.1 hf ⟨le_rfl, hM.Tbar_pos⟩).congr'
          (hev.mono fun _ h => h.symm)
    · rcases lt_trichotomy t M.Tbar with htT | rfl | htT
      · have hev : G =ᶠ[𝓝 t] M.slack f := by
          filter_upwards [Ioo_mem_nhds ht0 htT] with s hs
          dsimp [G]; rw [if_neg (not_le.2 hs.1), if_pos hs.2]
        have hca : ContinuousAt (M.slack f) t :=
          (huc.continuousOn.continuousWithinAt ⟨ht0.le, htT⟩).continuousAt
            (Filter.mem_of_superset (Ioo_mem_nhds ht0 htT) fun _ hs => ⟨hs.1.le, hs.2⟩)
        exact hca.congr hev.symm
      · rw [continuousAt_iff_continuous_left'_right']
        refine ⟨?_, ?_⟩
        · have hev : G =ᶠ[𝓝[<] M.Tbar] M.slack f := by
            filter_upwards [Ioo_mem_nhdsLT hM.Tbar_pos] with s hs
            dsimp [G]; rw [if_neg (not_le.2 hs.1), if_pos hs.2]
          have hT : G M.Tbar = L_Tbar := by
            dsimp [G]; rw [if_neg (not_le.2 hM.Tbar_pos), if_neg (lt_irrefl _)]
          rw [ContinuousWithinAt, hT]
          exact h_tend_left.congr' (hev.mono fun _ h => h.symm)
        · have hev : G =ᶠ[𝓝[>] M.Tbar] fun _ => L_Tbar := by
            filter_upwards [self_mem_nhdsWithin] with s hs
            dsimp [G]; rw [if_neg (not_le.2 (hM.Tbar_pos.trans hs)), if_neg (not_lt.2 hs.le)]
          have hT : G M.Tbar = L_Tbar := by
            dsimp [G]; rw [if_neg (not_le.2 hM.Tbar_pos), if_neg (lt_irrefl _)]
          rw [ContinuousWithinAt, hT]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      · have hev : G =ᶠ[𝓝 t] fun _ => L_Tbar := by
          filter_upwards [Ioi_mem_nhds htT] with s hs
          dsimp [G]; rw [if_neg (not_le.2 (hM.Tbar_pos.trans hs)), if_neg (not_lt.2 hs.le)]
        exact continuousAt_const.congr hev.symm
  let G_ext : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mk
    ⟨G, hG_cont⟩
    ⟨4 * CU, fun x y => by
      rw [Real.dist_eq, abs_le]
      have hx := abs_le.mp (hG_abs x)
      have hy := abs_le.mp (hG_abs y)
      constructor <;> linarith⟩
  refine ⟨G_ext, L_Tbar, hL_nonneg, fun t ht => ?_, ?_⟩
  · dsimp [G_ext, G]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [if_pos le_rfl]
    · rw [if_neg (not_le.2 ht0), if_pos ht.2]
  · dsimp [G_ext, G]
    rw [if_neg (not_le.2 hM.Tbar_pos), if_neg (lt_irrefl _)]

private lemma exists_dual_opt {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ)
    (hM : M.Standing) (h1 : M.Assumption1) (h2 : M.Assumption2)
    (vR : ℝ) (hvR_tend : Tendsto (vGrid M) atTop (𝓝 vR)) :
    ∃ Λstar : Measure ℝ, M.IsMultiplier Λstar ∧
      ∀ f : Measure ((Θ → ℝ) × ℝ), M.InDeltaMu0 f → M.lagrangian f Λstar ≤ vR := by
  rcases hM.V_bdd with ⟨CV, hCV⟩
  have hCV0 : 0 ≤ CV :=
    (abs_nonneg _).trans (hCV (M.μ0, 0) ⟨hM.prior_mem, ⟨le_rfl, hM.Tbar_pos.le⟩⟩)
  rcases exists_slater_point M hM h1 h2 with ⟨f₀, hf₀, c₀, hc₀, hf₀_slater⟩
  set M0 : ℝ := (2 * CV + 1) / c₀
  have hM0_nn : 0 ≤ M0 := div_nonneg (by positivity) hc₀.le
  let M0_nn : NNReal := ⟨M0, hM0_nn⟩
  have h_sep : ∀ N : ℕ, ∃ Λ : Measure ℝ, M.IsMultiplier Λ ∧
      Λ.real Set.univ ≤ M0 ∧
      ∀ f : Measure ((Θ → ℝ) × ℝ), M.InDeltaMu0 f → M.lagrangian f Λ ≤ vGrid M N + 1 / ((N : ℝ) + 2) := by
    intro N
    have hε : (0 : ℝ) < 1 / ((N : ℝ) + 2) := by positivity
    have hε1 : (1 : ℝ) / ((N : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact grid_separation M hM f₀ hf₀ c₀ hc₀ hf₀_slater hCV N _ hε hε1
  choose Λ_N hΛN_mult hΛN_mass hΛN_ub using h_sep
  haveI : ∀ N, IsFiniteMeasure (Λ_N N) := fun N => (hΛN_mult N).1
  let L_N : ℕ → FiniteMeasure ℝ := fun N => ⟨Λ_N N, inferInstance⟩
  have hL_eq : ∀ N, (L_N N : Measure ℝ) = Λ_N N := fun _ => rfl
  let K_Λ : Set (FiniteMeasure ℝ) := {μ | μ.mass ≤ M0_nn ∧ μ M.Tᶜ = 0}
  have hK_comp : IsCompact K_Λ := isCompact_setOfPred_finiteMeasure_le_of_isCompact M0_nn isCompact_Icc
  obtain ⟨u, hu_le⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hu_mem : K_Λ ∈ u.map L_N := by
    rw [Ultrafilter.mem_map]
    refine Filter.mem_of_superset univ_mem fun N _ => ?_
    refine ⟨?_, ?_⟩
    · change ((Λ_N N Set.univ).toNNReal : NNReal) ≤ M0_nn
      rw [← NNReal.coe_le_coe]
      change (Λ_N N).real Set.univ ≤ M0
      exact hΛN_mass N
    · rw [← ENNReal.coe_eq_zero, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact measure_mono_null (Set.compl_subset_compl.2 fun _ ht => ⟨ht.1, ht.2.le⟩) (hΛN_mult N).2
  obtain ⟨Λ_tilde, hΛtilde_mem, hΛtilde_tend⟩ := hK_comp.ultrafilter_le_nhds' (u.map L_N) hu_mem
  have hL_tend : Tendsto L_N u (𝓝 Λ_tilde) := hΛtilde_tend
  haveI : IsFiniteMeasure (Λ_tilde : Measure ℝ) := Λ_tilde.2
  have hΛtilde_T : (Λ_tilde : Measure ℝ) M.Tᶜ = 0 := by
    rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hΛtilde_mem.2, ENNReal.coe_zero]
  let Λstar : Measure ℝ := (Λ_tilde : Measure ℝ).restrict M.Tint
  have hΛstar_mult : M.IsMultiplier Λstar := by
    refine ⟨inferInstance, ?_⟩
    simp [Λstar, Model.Tint]
  have h_eps_tend : Tendsto (fun N : ℕ => vGrid M N + 1 / ((N : ℝ) + 2)) atTop (𝓝 vR) := by
    have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 2)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
      refine ⟨N₀, fun N hN => ?_⟩
      have hpos : (0 : ℝ) < (1 : ℝ) / ((N : ℝ) + 2) := by positivity
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
      have h1 : (1 : ℝ) / ((N : ℝ) + 2) ≤ 1 / ((N₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : N₀ + 1 ≤ N + 2))
      linarith
    simpa using hvR_tend.add h0
  have h_uc_ub : ∀ f : Measure ((Θ → ℝ) × ℝ), M.InDeltaMu0 f →
      UniformContinuousOn (M.slack f) M.Tint → M.lagrangian f Λstar ≤ vR := by
    intro f hf huc
    rcases dual_ext M hM h2 f hf huc with ⟨G_ext, L_Tbar, hL_nonneg, hG_Tint, hG_Tbar⟩
    have h_int_star_le : ∫ t, M.slack f t ∂Λstar ≤ ∫ t, G_ext t ∂(Λ_tilde : Measure ℝ) := by
      have h_eq_T : ∫ t, G_ext t ∂(Λ_tilde : Measure ℝ) = ∫ t in M.T, G_ext t ∂(Λ_tilde : Measure ℝ) := by
        have hr := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hΛtilde_T)
        conv_lhs => rw [← hr]
      have hT_eq : M.T = M.Tint ∪ {M.Tbar} := by
        ext t
        simp only [Model.T, Model.Tint, Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h0, hT⟩
          rcases eq_or_lt_of_le hT with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl ⟨h0, hlt⟩
        · rintro (⟨h0, hlt⟩ | rfl)
          · exact ⟨h0, hlt.le⟩
          · exact ⟨hM.Tbar_pos.le, le_rfl⟩
      have hdisj : Disjoint M.Tint {M.Tbar} := Set.disjoint_singleton_right.2 (fun h => lt_irrefl _ h.2)
      have h_int_split : ∫ t in M.T, G_ext t ∂(Λ_tilde : Measure ℝ) =
          (∫ t in M.Tint, G_ext t ∂(Λ_tilde : Measure ℝ)) + (∫ t in {M.Tbar}, G_ext t ∂(Λ_tilde : Measure ℝ)) := by
        rw [hT_eq]
        exact setIntegral_union hdisj (measurableSet_singleton M.Tbar)
          (G_ext.integrable _).integrableOn (G_ext.integrable _).integrableOn
      have h_tint_eq : ∫ t in M.Tint, G_ext t ∂(Λ_tilde : Measure ℝ) = ∫ t, M.slack f t ∂Λstar := by
        refine setIntegral_congr_fun measurableSet_Ico fun t ht => hG_Tint t ht
      have h_top_nonneg : 0 ≤ ∫ t in {M.Tbar}, G_ext t ∂(Λ_tilde : Measure ℝ) :=
        setIntegral_nonneg (measurableSet_singleton M.Tbar) fun t ht => by
          rw [Set.mem_singleton_iff.1 ht, hG_Tbar]; exact hL_nonneg
      linarith
    have h_int_N_eq : ∀ N : ℕ, ∫ t, G_ext t ∂(Λ_N N) = ∫ t, M.slack f t ∂(Λ_N N) := fun N => by
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.2 (hΛN_mult N).2] with t ht
      exact hG_Tint t ht
    have h_tend_G := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hL_tend) G_ext
    simp_rw [hL_eq, h_int_N_eq] at h_tend_G
    have h_tend_L : Tendsto (fun N => M.lagrangian f (Λ_N N)) u
        (𝓝 (∫ p, M.V p.1 p.2 ∂f + ∫ t, G_ext t ∂(Λ_tilde : Measure ℝ))) :=
      tendsto_const_nhds.add h_tend_G
    have h_lim_le : ∫ p, M.V p.1 p.2 ∂f + ∫ t, G_ext t ∂(Λ_tilde : Measure ℝ) ≤ vR :=
      le_of_tendsto_of_tendsto h_tend_L (h_eps_tend.mono_left hu_le)
        (Eventually.of_forall fun N => hΛN_ub N f hf)
    rw [Model.lagrangian]
    linarith
  refine ⟨Λstar, hΛstar_mult, fun f hf => ?_⟩
  by_contra hneg
  push Not at hneg
  set ε : ℝ := M.lagrangian f Λstar - vR
  have hε : 0 < ε := sub_pos.2 hneg
  let δ : ℝ := ε / (2 * (1 + Λstar.real Set.univ))
  have hδ : 0 < δ := div_pos hε (by positivity)
  rcases lemma_5_aux M hM h2 f hf δ hδ with ⟨f', hf', huc', hV_ge, hG_ge⟩
  have hL_diff : M.lagrangian f Λstar - M.lagrangian f' Λstar ≤ ε / 2 := by
    rw [Model.lagrangian, Model.lagrangian]
    have h_int_slack : ∫ t, M.slack f t ∂Λstar - ∫ t, M.slack f' t ∂Λstar ≤ δ * Λstar.real Set.univ := by
      haveI := hΛstar_mult.1
      have hi1 := integrable_slack M hM h2.1 hf
        (measure_mono_null (Set.compl_subset_compl.2 fun _ ht => ⟨ht.1, ht.2.le⟩) hΛstar_mult.2)
      have hi2 := integrable_slack M hM h2.1 hf'
        (measure_mono_null (Set.compl_subset_compl.2 fun _ ht => ⟨ht.1, ht.2.le⟩) hΛstar_mult.2)
      rw [← integral_sub hi1 hi2]
      calc ∫ t, (M.slack f t - M.slack f' t) ∂Λstar
          ≤ ∫ _t, δ ∂Λstar := by
            refine integral_mono_ae (hi1.sub hi2) (integrable_const δ) ?_
            filter_upwards [ae_iff.2 hΛstar_mult.2] with t ht
            linarith [hG_ge t ht]
        _ = δ * Λstar.real Set.univ := by simp [mul_comm]
    have h_sum_le : (∫ p, M.V p.1 p.2 ∂f - ∫ p, M.V p.1 p.2 ∂f') +
        (∫ t, M.slack f t ∂Λstar - ∫ t, M.slack f' t ∂Λstar) ≤ δ * (1 + Λstar.real Set.univ) := by
      linarith
    have h_half : δ * (1 + Λstar.real Set.univ) = ε / 2 := by
      dsimp [δ]; field_simp
    linarith
  have hf'_ub := h_uc_ub f' hf' huc'
  linarith

/-! ## Section 6: Main Theorem (`lemma_1`) -/

theorem solution {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ) (hM : M.Standing)
    (h1 : M.Assumption1) (h2 : M.Assumption2) :
    M.primalValueD = M.dualValueD ∧ (∃ Λ : Measure ℝ, M.DualOptD Λ) ∧
      ∃ f : Measure ((Θ → ℝ) × ℝ), M.PrimalOptD f := by
  rcases exists_primal_opt M hM h2 with ⟨fstar, hfstar_feas, _hf_grid, _h_inf_eq, hv_tend⟩
  set vR : ℝ := ∫ p, M.V p.1 p.2 ∂fstar
  have hfstar_solves : M.SolvesR fstar := by
    refine ⟨hfstar_feas, fun f' hf' => ?_⟩
    have h_le_all : ∀ N : ℕ, ∫ p, M.V p.1 p.2 ∂f' ≤ vGrid M N := fun N => by
      rcases hM.V_bdd with ⟨CV, hCV⟩
      have hbdd : BddAbove {r : ℝ | ∃ g, FeasibleGrid M N g ∧ r = ∫ p, M.V p.1 p.2 ∂g} :=
        ⟨CV, fun r ⟨g, hg, hr⟩ => by
          haveI := hg.1.1
          rw [hr]
          calc ∫ p, M.V p.1 p.2 ∂g ≤ ‖∫ p, M.V p.1 p.2 ∂g‖ := le_abs_self _
            _ ≤ ∫ p, ‖M.V p.1 p.2‖ ∂g := norm_integral_le_integral_norm _
            _ ≤ ∫ _p, CV ∂g := integral_mono_ae (inDeltaMu0_integrable_V M hM hg.1).norm
                (integrable_const CV) ((ae_iff.2 hg.1.2.1).mono fun p hp => by
                  simpa [Real.norm_eq_abs] using hCV p hp)
            _ = CV := by simp⟩
      exact le_csSup hbdd ⟨f', feasibleGrid_of_feasibleR M hM N hf', rfl⟩
    exact ge_of_tendsto hv_tend (Eventually.of_forall h_le_all)
  have h_primal_eq : M.primalValueD = (vR : EReal) := by
    refine primalValueD_eq_vR M hM vR ?_
    let S : Set ℝ := {r : ℝ | ∃ f, M.FeasibleR f ∧ r = ∫ p, M.V p.1 p.2 ∂f}
    have hS_bdd : BddAbove S := ⟨vR, fun r ⟨f', hf', hr⟩ => hr ▸ hfstar_solves.2 f' hf'⟩
    exact le_antisymm (le_csSup hS_bdd ⟨fstar, hfstar_feas, rfl⟩)
      (csSup_le ⟨vR, fstar, hfstar_feas, rfl⟩ fun r ⟨f', hf', hr⟩ => hr ▸ hfstar_solves.2 f' hf')
  rcases exists_dual_opt M hM h1 h2 vR hv_tend with ⟨Λstar, hΛstar_mult, hΛstar_ub⟩
  have h_outer_le : M.outerSup Λstar ≤ (vR : EReal) := by
    refine iSup₂_le fun f hf => ?_
    exact EReal.coe_le_coe_iff.2 (hΛstar_ub f hf)
  have h_weak : M.primalValueD ≤ M.dualValueD := by
    refine iSup₂_le fun f hf => le_iInf₂ fun Λ hΛ => ?_
    exact (iInf₂_le (f := fun Λ _ => (M.lagrangian f Λ : EReal)) Λ hΛ).trans
      (le_iSup₂ (f := fun f _ => (M.lagrangian f Λ : EReal)) f hf)
  have h_dual_le : M.dualValueD ≤ M.outerSup Λstar := iInf₂_le Λstar hΛstar_mult
  have h_eq : M.primalValueD = M.dualValueD :=
    le_antisymm h_weak (h_dual_le.trans (h_outer_le.trans h_primal_eq.symm.le))
  have h_dual_opt : M.DualOptD Λstar :=
    ⟨hΛstar_mult, le_antisymm (h_outer_le.trans (h_primal_eq.symm.le.trans h_eq.le)) h_dual_le⟩
  have h_primal_opt : M.PrimalOptD fstar := by
    refine ⟨hfstar_feas.1, ?_⟩
    rw [innerInf_of_feasibleR M hfstar_feas, h_primal_eq]
  exact ⟨h_eq, ⟨Λstar, h_dual_opt⟩, ⟨fstar, h_primal_opt⟩⟩

