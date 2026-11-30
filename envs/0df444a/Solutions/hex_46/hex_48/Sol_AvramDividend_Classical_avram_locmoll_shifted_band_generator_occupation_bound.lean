-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_shifted_band_generator_occupation_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:21:55.871381+00:00
-- url     : https://prove2.me/submissions/9ad5d351-5f97-4e2b-8c97-fc1b538bad8e

import Mathlib
import Theorems.hex_d8.hex_a9.Thm_AvramDividend_Classical_avram_wave7_17_original_finite_clock_predictable_left_reserve_jointly_measurable
import Theorems.hex_21.hex_59.Thm_AvramDividend_Classical_avram_p3_g2_original_prepayment_riskProcess_joint_measurable
import Theorems.hex_b4.hex_40.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_no_fixed_positive_time_jump_ae
import Theorems.hex_06.hex_dc.Thm_AvramDividend_Classical_avram_wave3_04_postPaymentReserve_exact_leftLim_identity
import Theorems.hex_6c.hex_b1.Thm_AvramDividend_Classical_avram_locmoll_band_generator_residual_continuous
import Theorems.hex_ff.hex_d7.Thm_AvramDividend_Classical_avram_locmoll_band_left_limit_cap
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Compare the signed residual with original book-reserve occupation. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (Y : SpectrallyNegativeLevy P 𝓕.rightCont) (hYX : Y.X = X.X)
    (x e q : ℝ) (hq : 0 ≤ q)
    (D E : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (hE : IsAdmissibleLe Y (x+e) ⊤ E)
    (n : ℕ) (θ : Ω → ℝ≥0) (hθ : ∀ ω, θ ω ≤ (n : ℝ≥0))
    (hEq : ∀ ω t, t ≤ θ ω → E t ω = D t ω)
    (δ R : ℝ) (hδ : 0 < δ) (hδR : δ < R)
    (hprefix : ∀ ω t, t < θ ω →
      x+e+Y.X t ω-rightLimit E t ω ∈ Icc δ R)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (hZero : ∀ y ≤ 0, g y = 0)
    (b K : ℝ) (hK : 0 ≤ K)
    (hGen : ∀ y ≥ δ, Y.generator g y-q*g y ≤ if y ≤ b then 0 else K) :
    let G : Ω → ℝ := fun ω => ∫ t in Ioc (0:ℝ) (θ ω : ℝ),
      Real.exp (-(q*t)) *
        (Y.generator g (Function.leftLim
          (fun s : ℝ≥0 => x+e+Y.X s ω-rightLimit E s ω) t.toNNReal) -
          q*g (Function.leftLim
          (fun s : ℝ≥0 => x+e+Y.X s ω-rightLimit E s ω) t.toNNReal))
    Integrable G P →
      (∫ ω, G ω ∂P) ≤ K*(∫ ω, ∫ t in Ioo (0:ℝ) (n:ℝ),
        if b-e < riskProcess X x D t.toNNReal ω then (1:ℝ) else 0 ∂volume ∂P) := by
  intro G hGI
  letI : IsProbabilityMeasure P := X.isProbability
  let μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) (n:ℝ))
  haveI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  let U : Ω × ℝ → ℝ := fun p =>
    if p.2.toNNReal ≤ (n:ℝ≥0) then
      Function.leftLim (fun s : ℝ≥0 => x+e+Y.X s p.1-rightLimit E s p.1) p.2.toNNReal
    else 0
  have hU : Measurable U :=
    (avram_wave7_17_original_finite_clock_predictable_left_reserve_jointly_measurable
      Y (x+e) E hE.1.1 (n:ℝ≥0)).comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  let Z : Ω × ℝ → ℝ := fun p => riskProcess Y (x+e) E p.2.toNNReal p.1
  have hZ : Measurable Z :=
    (avram_p3_g2_original_prepayment_riskProcess_joint_measurable Y (x+e) E hE.1.1).comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hSlices : ∀ᵐ t ∂μ, ∀ᵐ ω ∂P, U (ω,t) = Z (ω,t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t.toNNReal ≤ (n:ℝ≥0) := by
      exact_mod_cast (show (t.toNNReal:ℝ) ≤ (n:ℝ) by rw [Real.coe_toNNReal _ ht0.le]; exact ht.2)
    filter_upwards [avram_wave5_01_actual_source_no_fixed_positive_time_jump_ae Y
      t.toNNReal (Real.toNNReal_pos.mpr ht0)] with ω hω
    have hleft : Function.leftLim (fun s : ℝ≥0 => Y.X s ω) t.toNNReal = Y.X t.toNNReal ω := by linarith
    dsimp [U,Z]
    rw [if_pos ht1, avram_wave3_04_postPaymentReserve_exact_leftLim_identity
      Y (x+e) E hE.1.1 ω t.toNNReal (Real.toNNReal_pos.mpr ht0),hleft]
    rfl
  have hM : MeasurableSet {p : ℝ × Ω | U (p.2,p.1) = Z (p.2,p.1)} :=
    measurableSet_eq_fun (hU.comp (measurable_snd.prodMk measurable_fst))
      (hZ.comp (measurable_snd.prodMk measurable_fst))
  have hAE : ∀ᵐ ω ∂P, ∀ᵐ t ∂μ, U (ω,t) = Z (ω,t) :=
    (Measure.ae_ae_comm hM).mp hSlices
  let B : Ω × ℝ → ℝ := fun p => if b-e < riskProcess X x D p.2.toNNReal p.1 then 1 else 0
  have hB : Measurable B :=
    Measurable.ite (measurableSet_lt measurable_const
      ((avram_p3_g2_original_prepayment_riskProcess_joint_measurable X x D hD).comp
        ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)))
      measurable_const measurable_const
  have hBI : Integrable B (P.prod μ) := by
    apply Integrable.of_bound hB.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (fun p => by simp only [B]; split_ifs <;> norm_num)
  have hBpath (ω : Ω) : Integrable (fun t => B (ω,t)) μ := by
    apply Integrable.of_bound (hB.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (fun t => by change ‖B (ω,t)‖ ≤ 1; simp only [B]; split_ifs <;> norm_num)
  let F : ℝ → ℝ := fun y => Y.generator g y-q*g y
  let clip : ℝ → ℝ := fun y => max δ (min R y)
  have hc (y : ℝ) : clip y ∈ Icc δ R :=
    ⟨le_max_left _ _,max_le hδR.le (min_le_left _ _)⟩
  have hfc : ContinuousOn F (Icc δ R) :=
    avram_locmoll_band_generator_residual_continuous Y g hg hZero δ R hδ hδR q
  have hfc' : Continuous (F ∘ clip) :=
    hfc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hc
  obtain ⟨L,hL⟩ := (isCompact_Icc.image_of_continuousOn hfc.norm).bddAbove
  have hbound : ∀ᵐ ω ∂P, G ω ≤ K*(∫ t, B (ω,t) ∂μ) := by
    filter_upwards [hAE] with ω hω
    have hθn : (θ ω:ℝ) ≤ (n:ℝ) := by exact_mod_cast hθ ω
    let S := Ioc (0:ℝ) (θ ω:ℝ)
    have hS : S ⊆ Ioc (0:ℝ) (n:ℝ) := fun t ht => ⟨ht.1,ht.2.trans hθn⟩
    have hSmeas : MeasurableSet S := measurableSet_Ioc
    letI : IsFiniteMeasure (volume.restrict S) := by dsimp [S]; infer_instance
    have hUs (t : ℝ) (ht : t ∈ S) :
        U (ω,t) = Function.leftLim
          (fun s : ℝ≥0 => x+e+Y.X s ω-rightLimit E s ω) t.toNNReal := by
      have htn : t.toNNReal ≤ (n:ℝ≥0) := by
        exact_mod_cast (show (t.toNNReal:ℝ) ≤ (n:ℝ) by
          rw [Real.coe_toNNReal _ ht.1.le]; exact ht.2.trans hθn)
      exact if_pos htn
    have hband (t : ℝ) (ht : t ∈ S) : U (ω,t) ∈ Icc δ R := by
      rw [hUs t ht]
      have htt : t.toNNReal ≤ θ ω := by
        exact_mod_cast (show (t.toNNReal:ℝ) ≤ (θ ω:ℝ) by
          rw [Real.coe_toNNReal _ ht.1.le]; exact ht.2)
      exact (avram_locmoll_band_left_limit_cap Y (x+e) ⊤ E hE δ R θ hprefix ω
        t.toNNReal (Real.toNNReal_pos.mpr ht.1) htt).1
    have hclip (t : ℝ) (ht : t ∈ S) : clip (U (ω,t)) = U (ω,t) :=
      max_eq_right ((hband t ht).1.trans_eq (min_eq_right (hband t ht).2).symm) |>.trans
        (min_eq_right (hband t ht).2)
    let f : ℝ → ℝ := fun t => Real.exp (-(q*t))*F (clip (U (ω,t)))
    have hf : Integrable f (volume.restrict S) := by
      apply Integrable.of_bound
        ((Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul
          (hfc'.measurable.comp (hU.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
        (max L 0)
      filter_upwards [ae_restrict_mem hSmeas] with t ht
      change ‖Real.exp (-(q*t))*F (clip (U (ω,t)))‖ ≤ max L 0
      rw [norm_mul,
        Real.norm_eq_abs (Real.exp _),abs_of_pos (Real.exp_pos _)]
      have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq ht.1.le))
      exact (mul_le_mul he ((hL ⟨_,hc _,rfl⟩).trans (le_max_left L 0))
        (norm_nonneg _) (by norm_num)).trans (by simp)
    have hGE : G ω = ∫ t in S, f t := by
      apply setIntegral_congr_fun hSmeas
      intro t ht
      dsimp [G,f,F]
      rw [hclip t ht,hUs t ht]
    rw [hGE]
    have hBs : Integrable (fun t => K*B (ω,t)) (volume.restrict S) :=
      ((hBpath ω).const_mul K).mono_measure (Measure.restrict_mono hS le_rfl)
    have hmono : ∀ᵐ t ∂volume.restrict S, f t ≤ K*B (ω,t) := by
      filter_upwards [ae_restrict_mem hSmeas, ae_restrict_of_ae_restrict_of_subset hS hω]
        with t ht heq
      have htt : t.toNNReal ≤ θ ω := by
        exact_mod_cast (show (t.toNNReal:ℝ) ≤ (θ ω:ℝ) by
          rw [Real.coe_toNNReal _ ht.1.le]; exact ht.2)
      have hshift : U (ω,t) = riskProcess X x D t.toNNReal ω+e := by
        rw [heq]
        dsimp [Z,riskProcess]
        rw [hYX,hEq ω _ htt]
        ring
      have hG := hGen (U (ω,t)) (hband t ht).1
      have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq ht.1.le))
      dsimp [f,F,B]
      rw [hclip t ht]
      by_cases hb : b < U (ω,t)
      · rw [if_neg (not_le_of_gt hb)] at hG
        have hB' : b-e < riskProcess X x D t.toNNReal ω := by linarith
        rw [if_pos hB',mul_one]
        exact (mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le).trans (by nlinarith)
      · rw [if_pos (le_of_not_gt hb)] at hG
        have hB' : ¬ b-e < riskProcess X x D t.toNNReal ω := by
          intro hh
          exact hb (by linarith)
        rw [if_neg hB',mul_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hG
    calc
      _ ≤ ∫ t in S, K*B (ω,t) := integral_mono_ae hf hBs hmono
      _ ≤ ∫ t, K*B (ω,t) ∂μ :=
        setIntegral_mono_set ((hBpath ω).const_mul K)
          (Filter.Eventually.of_forall (fun t => mul_nonneg hK (by
            simp only [B]; split_ifs <;> norm_num)))
          (Filter.Eventually.of_forall hS)
      _ = _ := integral_const_mul K _
  have hI := hBI.integral_prod_left.const_mul K
  have h := integral_mono_ae hGI hI hbound
  rw [integral_const_mul] at h
  refine h.trans_eq ?_
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ω => by
    change (∫ t in Ioc (0:ℝ) (n:ℝ), B (ω,t)) =
      (∫ t in Ioo (0:ℝ) (n:ℝ), if b-e < riskProcess X x D t.toNNReal ω then (1:ℝ) else 0)
    rw [integral_Ioc_eq_integral_Ioo])
