-- Prove2me | solution 1 for StratMisrep.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T06:46:42.273703+00:00
-- url     : https://prove2.me/submissions/8fa53cab-cbcb-4abd-9315-990eb1999def

import Mathlib
import Definitions.hex_23.hex_04.Def_StratMisrep_Qn
import Definitions.hex_5f.hex_d5.Def_StratMisrep_Assumption1

open StratMisrep
open MeasureTheory

private lemma cdf_eq_intervalIntegral_9 (D : CHMSPricing.SpmMatroid.ValueDist)
    {θ : ℝ} (hθ : θ ∈ Set.Icc D.lo D.hi) :
    D.cdf θ = ∫ x in D.lo..θ, D.f x := by
  have hle : D.lo ≤ θ := hθ.1
  have hhi : θ ≤ D.hi := hθ.2
  have hlaw : D.law (Set.Iic θ) =
      ∫⁻ x in Set.Icc D.lo θ, ENNReal.ofReal (D.f x) := by
    rw [CHMSPricing.SpmMatroid.ValueDist.law, withDensity_apply _ measurableSet_Iic]
    rw [Measure.restrict_restrict measurableSet_Iic]
    have hinter : Set.Iic θ ∩ Set.Icc D.lo D.hi = Set.Icc D.lo θ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨hx1, hx2, _⟩ => ⟨hx2, hx1⟩, fun ⟨hx1, hx2⟩ => ⟨hx2, hx1, hx2.trans hhi⟩⟩
    rw [hinter]
  have hint_icc : IntegrableOn D.f (Set.Icc D.lo θ) volume := by
    have hI : IntegrableOn D.f (Set.Ioc D.lo θ) volume :=
      (D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hle, hhi⟩)))).1
    exact hI.congr_set_ae Ioc_ae_eq_Icc.symm
  have hnn : ∀ᵐ x ∂(volume.restrict (Set.Icc D.lo θ)), 0 ≤ D.f x := by
    refine ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => ?_)
    exact (D.f_pos x ⟨hx.1, hx.2.trans hhi⟩).le
  have htoReal : (∫⁻ x in Set.Icc D.lo θ, ENNReal.ofReal (D.f x)).toReal =
      ∫ x in Set.Icc D.lo θ, D.f x :=
    (integral_eq_lintegral_of_nonneg_ae hnn hint_icc.aestronglyMeasurable).symm
  rw [CHMSPricing.SpmMatroid.ValueDist.cdf, hlaw, htoReal]
  rw [intervalIntegral.integral_of_le hle]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

private lemma law_props_9 (D : CHMSPricing.SpmMatroid.ValueDist) :
    IsProbabilityMeasure D.law ∧
    D.law (Set.Icc D.lo D.hi)ᶜ = 0 ∧
    Monotone D.cdf ∧ (∀ x, 0 ≤ D.cdf x ∧ D.cdf x ≤ 1) ∧ D.cdf D.hi = 1 := by
  have hlaw_univ : D.law Set.univ = 1 := by
    rw [CHMSPricing.SpmMatroid.ValueDist.law, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    have hI : IntegrableOn D.f (Set.Icc D.lo D.hi) volume :=
      D.f_intervalIntegrable.1.congr_set_ae Ioc_ae_eq_Icc.symm
    have hnn : ∀ᵐ x ∂(volume.restrict (Set.Icc D.lo D.hi)), 0 ≤ D.f x :=
      ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => (D.f_pos x hx).le)
    have hlint : ∫⁻ x in Set.Icc D.lo D.hi, ENNReal.ofReal (D.f x) =
        ENNReal.ofReal (∫ x in Set.Icc D.lo D.hi, D.f x) :=
      (ofReal_integral_eq_lintegral_ofReal hI hnn).symm
    have hint_eq : ∫ x in Set.Icc D.lo D.hi, D.f x = 1 := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le D.lo_lt_hi.le]
      exact D.f_integral
    rw [hlint, hint_eq, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure D.law := ⟨hlaw_univ⟩
  have hcompl : D.law (Set.Icc D.lo D.hi)ᶜ = 0 := by
    rw [CHMSPricing.SpmMatroid.ValueDist.law, withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  refine ⟨hprob, hcompl, fun a b hab => ?_, fun x => ⟨ENNReal.toReal_nonneg, ?_⟩, ?_⟩
  · exact ENNReal.toReal_mono (measure_ne_top D.law _) (measure_mono (Set.Iic_subset_Iic.mpr hab))
  · exact (ENNReal.toReal_mono (by simp) (measure_mono (Set.subset_univ _))).trans_eq (by simp [hlaw_univ])
  · rw [cdf_eq_intervalIntegral_9 D (Set.right_mem_Icc.mpr D.lo_lt_hi.le), D.f_integral]

theorem solution (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (hη : 0 < η) (b1lo b1hi b2 : ℝ)
    (hA : Assumption1 D b1lo b1hi b2) :
    ∀ ε > 0, ∃ N1 : ℕ, ∀ n ≥ N1, ∀ θhat ∈ Set.Icc D.lo D.hi,
      ∫ θ, Qn D η n θhat θ ∂D.law = 1 / (n : ℝ) →
        D.hi - ε ≤ (n : ℝ) * ∫ θ, θ * Qn D η n θhat θ ∂D.law := by
  rcases hA with ⟨hb1lo, _, _, hfA⟩
  rcases law_props_9 D with ⟨hprob, hlaw_compl, hcdf_mono, hcdf_b, hcdf_hi⟩
  haveI := hprob
  intro ε hε
  let δ : ℝ := min (ε / 2) ((D.hi - D.lo) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr D.lo_lt_hi))
  have hδ_eps : δ ≤ ε / 2 := min_le_left _ _
  have hδ_len : 2 * δ ≤ D.hi - D.lo := by linarith [min_le_right (ε / 2) ((D.hi - D.lo) / 2)]
  -- 1) Choose N_cut so that 1 / n < η * (δ / 2)^2 * b1lo
  let c0 : ℝ := η * (δ / 2) * ((δ / 2) * b1lo)
  have hc0_pos : 0 < c0 := by positivity
  let N_cut : ℕ := Nat.ceil (1 / c0) + 1
  -- 2) Choose N_dec so that n * (D.hi - D.lo) * r^(n-1) ≤ ε / 2
  let r : ℝ := max 0 (1 - b1lo * δ)
  have hr_nn : 0 ≤ r := le_max_left _ _
  have hr_lt1 : r < 1 := max_lt zero_lt_one (by linarith [mul_pos hb1lo hδ_pos])
  have htend : Filter.Tendsto (fun m : ℕ => (m : ℝ) * r ^ (m - 1)) Filter.atTop (nhds 0) := by
    by_cases hr0 : r = 0
    · refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with m hm
      have hm1 : m - 1 ≠ 0 := by omega
      simp [hr0, zero_pow hm1]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
      have h1 : Filter.Tendsto (fun m : ℕ => ((m : ℝ) * r ^ m) / r) Filter.atTop (nhds (0 / r)) :=
        (tendsto_self_mul_const_pow_of_lt_one hr_nn hr_lt1).div_const r
      rw [zero_div] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have : r ^ m = r ^ (m - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hm]
      rw [this]
      field_simp
  have hlen_pos : 0 < D.hi - D.lo := sub_pos.mpr D.lo_lt_hi
  have hev : ∀ᶠ (m : ℕ) in Filter.atTop, (m : ℝ) * r ^ (m - 1) < (ε / 2) / (D.hi - D.lo) :=
    htend.eventually (gt_mem_nhds (div_pos (half_pos hε) hlen_pos))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N_dec, hN_dec⟩ := hev
  refine ⟨max 2 (max N_cut N_dec), fun n hn θhat hθhat hint_eq => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_cut : N_cut ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_dec : N_dec ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  -- Properties of Qn
  have hQn_nn : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ Qn D η n θhat θ := by
    intro θ _
    simp only [Qn]
    split_ifs with h
    · simp only [QE, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
        pow_zero, mul_one, Nat.sub_zero, one_mul]
      exact pow_nonneg (hcdf_b θ).1 _
    · push_neg at h
      have hQE_nn : 0 ≤ QE D n 1 θhat := by
        simp only [QE, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
          pow_zero, mul_one, Nat.sub_zero, one_mul]
        exact pow_nonneg (hcdf_b θhat).1 _
      linarith [mul_nonneg hη.le (sub_nonneg.mpr h.le)]
  have hQn_int : Integrable (Qn D η n θhat) D.law := by
    have hQE_meas : Measurable (QE D n 1) := by
      have : QE D n 1 = fun θ => D.cdf θ ^ (n - 1) := by ext θ; simp [QE]
      rw [this]
      have hmono : Monotone (fun θ => D.cdf θ ^ (n - 1)) := fun a b hab =>
        pow_le_pow_left₀ (hcdf_b a).1 (hcdf_mono hab) _
      exact hmono.measurable
    have hQn_meas : Measurable (Qn D η n θhat) :=
      Measurable.ite measurableSet_Iic hQE_meas (by fun_prop)
    refine Integrable.of_bound hQn_meas.aestronglyMeasurable (1 + η * (D.hi - D.lo) + 1) ?_
    filter_upwards [ae_iff.mpr hlaw_compl] with θ hθ
    rw [Real.norm_of_nonneg (hQn_nn θ hθ)]
    simp only [Qn]
    split_ifs with h
    · simp only [QE, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
        pow_zero, mul_one, Nat.sub_zero, one_mul]
      have hpow1 : D.cdf θ ^ (n - 1) ≤ 1 := pow_le_one₀ (hcdf_b θ).1 (hcdf_b θ).2
      linarith [hpow1, mul_nonneg hη.le (sub_nonneg.mpr D.lo_lt_hi.le)]
    · have hQE_le : QE D n 1 θhat ≤ 1 := by
        simp only [QE, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
          pow_zero, mul_one, Nat.sub_zero, one_mul]
        exact pow_le_one₀ (hcdf_b θhat).1 (hcdf_b θhat).2
      have : θ - θhat ≤ D.hi - D.lo := by linarith [hθ.2, hθhat.1]
      nlinarith
  have hθQn_int : Integrable (fun θ => θ * Qn D η n θhat θ) D.law := by
    have hmeas : AEStronglyMeasurable (fun θ => θ * Qn D η n θhat θ) D.law :=
      aestronglyMeasurable_id.mul hQn_int.aestronglyMeasurable
    refine Integrable.of_bound hmeas (max |D.lo| |D.hi| * (1 + η * (D.hi - D.lo) + 1)) ?_
    filter_upwards [ae_iff.mpr hlaw_compl] with θ hθ
    rw [norm_mul]
    have hθ_abs : |θ| ≤ max |D.lo| |D.hi| := by
      rcases le_total θ 0 with hle | hge
      · rw [abs_of_nonpos hle]
        exact (neg_le_neg hθ.1).trans (le_trans (neg_le_abs _) (le_max_left _ _))
      · rw [abs_of_nonneg hge]
        exact hθ.2.trans (le_trans (le_abs_self _) (le_max_right _ _))
    have hQ_abs : |Qn D η n θhat θ| ≤ 1 + η * (D.hi - D.lo) + 1 := by
      rw [abs_of_nonneg (hQn_nn θ hθ)]
      simp only [Qn]
      split_ifs with h
      · simp only [QE, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
          pow_zero, mul_one, Nat.sub_zero, one_mul]
        have hpow1 : D.cdf θ ^ (n - 1) ≤ 1 := pow_le_one₀ (hcdf_b θ).1 (hcdf_b θ).2
        linarith [hpow1, mul_nonneg hη.le (sub_nonneg.mpr D.lo_lt_hi.le)]
      · have hQE_le : QE D n 1 θhat ≤ 1 := by
          simp only [QE, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
            pow_zero, mul_one, Nat.sub_zero, one_mul]
          exact pow_le_one₀ (hcdf_b θhat).1 (hcdf_b θhat).2
        have : θ - θhat ≤ D.hi - D.lo := by linarith [hθ.2, hθhat.1]
        nlinarith
    exact mul_le_mul hθ_abs hQ_abs (abs_nonneg _) (by positivity)
  -- Show D.hi - δ ≤ θhat
  have hθhat_ge : D.hi - δ ≤ θhat := by
    by_contra hlt
    push_neg at hlt
    let s := Set.Icc (D.hi - δ / 2) D.hi
    have hs_meas : MeasurableSet s := measurableSet_Icc
    have hs_sub : s ⊆ Set.Icc D.lo D.hi := fun x hx => ⟨by linarith [hx.1], hx.2⟩
    have hQn_lb : ∀ θ ∈ s, η * (δ / 2) ≤ Qn D η n θhat θ := by
      intro θ hθ
      have hgt : θhat < θ := by linarith [hθ.1]
      simp only [Qn, not_le.mpr hgt, ↓reduceIte]
      have hQE_nn : 0 ≤ QE D n 1 θhat := by
        simp only [QE, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
          pow_zero, mul_one, Nat.sub_zero, one_mul]
        exact pow_nonneg (hcdf_b θhat).1 _
      have hdiff : δ / 2 ≤ θ - θhat := by linarith [hθ.1]
      have hmul : η * (δ / 2) ≤ η * (θ - θhat) := mul_le_mul_of_nonneg_left hdiff hη.le
      linarith
    have hlaw_s : (δ / 2) * b1lo ≤ D.law.real s := by
      rw [measureReal_def, CHMSPricing.SpmMatroid.ValueDist.law, withDensity_apply _ hs_meas,
        Measure.restrict_restrict hs_meas, Set.inter_eq_left.mpr hs_sub]
      have hI : IntegrableOn D.f s volume := by
        have hIoc : IntegrableOn D.f (Set.Ioc (D.hi - δ / 2) D.hi) volume :=
          (D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc
            (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)) Set.right_mem_uIcc)).1
        exact hIoc.congr_set_ae Ioc_ae_eq_Icc.symm
      have hnn : ∀ᵐ x ∂(volume.restrict s), 0 ≤ D.f x :=
        ae_restrict_of_forall_mem hs_meas (fun x hx => (D.f_pos x (hs_sub hx)).le)
      rw [← ofReal_integral_eq_lintegral_ofReal hI hnn, ENNReal.toReal_ofReal]
      · rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith)]
        have hconst : ∫ _ in (D.hi - δ / 2)..D.hi, b1lo = (δ / 2) * b1lo := by
          simp [intervalIntegral.integral_const, smul_eq_mul]
        rw [← hconst]
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ?_ ?_
        · exact D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc
            (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)) Set.right_mem_uIcc)
        · intro x hx
          exact (hfA x ⟨by linarith [hx.1], hx.2⟩).1
      · exact setIntegral_nonneg hs_meas (fun x hx => (D.f_pos x (hs_sub hx)).le)
    have hint_lb : c0 ≤ ∫ θ, Qn D η n θhat θ ∂D.law := by
      have h1 : ∫ θ in s, (η * (δ / 2)) ∂D.law ≤ ∫ θ in s, Qn D η n θhat θ ∂D.law := by
        refine setIntegral_mono_on (integrable_const _)
          hQn_int.integrableOn hs_meas hQn_lb
      have h2 : ∫ θ in s, Qn D η n θhat θ ∂D.law ≤ ∫ θ, Qn D η n θhat θ ∂D.law := by
        refine setIntegral_le_integral hQn_int ?_
        filter_upwards [ae_iff.mpr hlaw_compl] with θ hθ
        exact hQn_nn θ hθ
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      have h3 : c0 ≤ η * (δ / 2) * D.law.real s := by
        change η * (δ / 2) * ((δ / 2) * b1lo) ≤ η * (δ / 2) * D.law.real s
        gcongr
      linarith
    have hlt_c0 : 1 / (n : ℝ) < c0 := by
      have hceil : 1 / c0 < (n : ℝ) := by
        have : 1 / c0 ≤ (Nat.ceil (1 / c0) : ℝ) := Nat.le_ceil _
        have : ((Nat.ceil (1 / c0) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_cut
        push_cast at this
        linarith
      rw [div_lt_iff₀ hn_pos]
      rw [div_lt_iff₀ hc0_pos] at hceil
      linarith
    linarith
  -- Split integral of (D.hi - θ) * Qn θ over Iic (D.hi - δ) and (Iic (D.hi - δ))ᶜ
  have hdiff_int : Integrable (fun θ => (D.hi - θ) * Qn D η n θhat θ) D.law := by
    have : (fun θ => (D.hi - θ) * Qn D η n θhat θ) =
        fun θ => D.hi * Qn D η n θhat θ - θ * Qn D η n θhat θ := by
      ext θ; ring
    rw [this]
    exact (hQn_int.const_mul D.hi).sub hθQn_int
  have hsplit := (integral_add_compl (measurableSet_Iic : MeasurableSet (Set.Iic (D.hi - δ))) hdiff_int).symm
  -- Piece 1: on Iic (D.hi - δ)
  have hcdf_r : D.cdf (D.hi - δ) ≤ r := by
    have hsub : D.cdf D.hi - D.cdf (D.hi - δ) = ∫ x in (D.hi - δ)..D.hi, D.f x := by
      have hmem : D.hi - δ ∈ Set.Icc D.lo D.hi := ⟨by linarith, by linarith⟩
      rw [cdf_eq_intervalIntegral_9 D (Set.right_mem_Icc.mpr D.lo_lt_hi.le),
        cdf_eq_intervalIntegral_9 D hmem]
      have h1 : IntervalIntegrable D.f volume D.lo (D.hi - δ) :=
        D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (Set.mem_uIcc.mpr (Or.inl hmem)))
      have h2 : IntervalIntegrable D.f volume (D.hi - δ) D.hi :=
        D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl hmem)) Set.right_mem_uIcc)
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hlb : δ * b1lo ≤ ∫ x in (D.hi - δ)..D.hi, D.f x := by
      have hconst : ∫ _ in (D.hi - δ)..D.hi, b1lo = δ * b1lo := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ?_ ?_
      · exact D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)) Set.right_mem_uIcc)
      · intro x hx
        exact (hfA x ⟨by linarith [hx.1], hx.2⟩).1
    rw [hcdf_hi] at hsub
    have : D.cdf (D.hi - δ) ≤ 1 - b1lo * δ := by linarith
    exact this.trans (le_max_right _ _)
  have hpiece1 : (n : ℝ) * ∫ θ in Set.Iic (D.hi - δ), (D.hi - θ) * Qn D η n θhat θ ∂D.law ≤ ε / 2 := by
    have hconst_int : Integrable (fun _ => (D.hi - D.lo) * r ^ (n - 1))
        (D.law.restrict (Set.Iic (D.hi - δ))) := integrable_const _
    have hle1 : ∫ θ in Set.Iic (D.hi - δ), (D.hi - θ) * Qn D η n θhat θ ∂D.law ≤
        ∫ _ in Set.Iic (D.hi - δ), ((D.hi - D.lo) * r ^ (n - 1)) ∂D.law := by
      refine setIntegral_mono_ae_restrict hdiff_int.integrableOn hconst_int ?_
      have hae : ∀ᵐ θ ∂D.law, θ ∈ Set.Icc D.lo D.hi := ae_iff.mpr hlaw_compl
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Iic] with θ hθ_icc hθ_iic
      have hle_θhat : θ ≤ θhat := le_trans hθ_iic hθhat_ge
      have hQn_eq : Qn D η n θhat θ = D.cdf θ ^ (n - 1) := by
        simp [Qn, hle_θhat, QE]
      rw [hQn_eq]
      have hpow_le : D.cdf θ ^ (n - 1) ≤ r ^ (n - 1) :=
        pow_le_pow_left₀ (hcdf_b θ).1 ((hcdf_mono hθ_iic).trans hcdf_r) _
      have hdiff_le : D.hi - θ ≤ D.hi - D.lo := by linarith [hθ_icc.1]
      exact mul_le_mul hdiff_le hpow_le (pow_nonneg (hcdf_b θ).1 _) (by linarith)
    have hmeas_le : D.law.real (Set.Iic (D.hi - δ)) ≤ 1 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono (by simp) (measure_mono (Set.subset_univ _))).trans_eq (by simp)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hle1
    have hprod_le : (n : ℝ) * ((D.hi - D.lo) * r ^ (n - 1) * D.law.real (Set.Iic (D.hi - δ))) ≤
        (n : ℝ) * ((D.hi - D.lo) * r ^ (n - 1)) := by
      have : 0 ≤ (D.hi - D.lo) * r ^ (n - 1) := mul_nonneg hlen_pos.le (pow_nonneg hr_nn _)
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right this hmeas_le) hn_pos.le
    have hdec_le : (n : ℝ) * ((D.hi - D.lo) * r ^ (n - 1)) ≤ ε / 2 := by
      have h1 := (hN_dec n hn_dec).le
      rw [le_div_iff₀ hlen_pos] at h1
      linarith
    have hmul_le : (n : ℝ) * ∫ θ in Set.Iic (D.hi - δ), (D.hi - θ) * Qn D η n θhat θ ∂D.law ≤
        (n : ℝ) * ((D.hi - D.lo) * r ^ (n - 1) * D.law.real (Set.Iic (D.hi - δ))) :=
      mul_le_mul_of_nonneg_left hle1 hn_pos.le
    linarith
  -- Piece 2: on (Iic (D.hi - δ))ᶜ
  have hpiece2 : (n : ℝ) * ∫ θ in (Set.Iic (D.hi - δ))ᶜ, (D.hi - θ) * Qn D η n θhat θ ∂D.law ≤ ε / 2 := by
    have hle2 : ∫ θ in (Set.Iic (D.hi - δ))ᶜ, (D.hi - θ) * Qn D η n θhat θ ∂D.law ≤
        ∫ θ in (Set.Iic (D.hi - δ))ᶜ, (δ * Qn D η n θhat θ) ∂D.law := by
      refine setIntegral_mono_ae_restrict hdiff_int.integrableOn
        (hQn_int.const_mul δ).integrableOn ?_
      have hae : ∀ᵐ θ ∂D.law, θ ∈ Set.Icc D.lo D.hi := ae_iff.mpr hlaw_compl
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Iic.compl] with θ hθ_icc hθ_gt
      simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hθ_gt
      have h1 : D.hi - θ ≤ δ := by linarith
      exact mul_le_mul_of_nonneg_right h1 (hQn_nn θ hθ_icc)
    have hle_tot : ∫ θ in (Set.Iic (D.hi - δ))ᶜ, Qn D η n θhat θ ∂D.law ≤
        ∫ θ, Qn D η n θhat θ ∂D.law := by
      refine setIntegral_le_integral hQn_int ?_
      filter_upwards [ae_iff.mpr hlaw_compl] with θ hθ
      exact hQn_nn θ hθ
    rw [integral_const_mul] at hle2
    have h3 : ∫ θ in (Set.Iic (D.hi - δ))ᶜ, (D.hi - θ) * Qn D η n θhat θ ∂D.law ≤ δ * (1 / (n : ℝ)) := by
      calc ∫ θ in (Set.Iic (D.hi - δ))ᶜ, (D.hi - θ) * Qn D η n θhat θ ∂D.law
          ≤ δ * ∫ θ in (Set.Iic (D.hi - δ))ᶜ, Qn D η n θhat θ ∂D.law := hle2
        _ ≤ δ * ∫ θ, Qn D η n θhat θ ∂D.law := mul_le_mul_of_nonneg_left hle_tot hδ_pos.le
        _ = δ * (1 / (n : ℝ)) := by rw [hint_eq]
    have h4 : (n : ℝ) * (δ * (1 / (n : ℝ))) = δ := by field_simp
    have h5 := mul_le_mul_of_nonneg_left h3 hn_pos.le
    linarith
  -- Combine!
  have hdiff_eq : ∫ θ, (D.hi - θ) * Qn D η n θhat θ ∂D.law =
      D.hi * (1 / (n : ℝ)) - ∫ θ, θ * Qn D η n θhat θ ∂D.law := by
    have hfun : (fun θ => (D.hi - θ) * Qn D η n θhat θ) =
        fun θ => D.hi * Qn D η n θhat θ - θ * Qn D η n θhat θ := by ext θ; ring
    rw [hfun, integral_sub (hQn_int.const_mul D.hi) hθQn_int, integral_const_mul, hint_eq]
  have htot : (n : ℝ) * ∫ θ, (D.hi - θ) * Qn D η n θhat θ ∂D.law ≤ ε := by
    rw [hsplit, mul_add]
    linarith
  rw [hdiff_eq] at htot
  have hprod : (n : ℝ) * (D.hi * (1 / (n : ℝ)) - ∫ θ, θ * Qn D η n θhat θ ∂D.law) =
      D.hi - (n : ℝ) * ∫ θ, θ * Qn D η n θhat θ ∂D.law := by
    field_simp
  linarith
