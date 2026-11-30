-- Prove2me | solution 1 for ConsumerMenuComplexity.Independent.supply_item_one_density
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:53:25.494045+00:00
-- url     : https://prove2.me/submissions/a3501514-a2ab-488a-851d-80d5e343c030

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ConsumerMenuComplexity.Independent
namespace S1Aux

/-- Points of `(0,∞)` off the breakpoint set are interior. -/
lemma mem_nhds_off {K : Set ℝ} (hK : ∀ a b : ℝ, 0 < a → (K ∩ Icc a b).Finite)
    {x : ℝ} (hx : x ∈ Ioi (0:ℝ) \ K) : Ioi (0:ℝ) \ K ∈ 𝓝 x := by
  have hx0 : (0:ℝ) < x := hx.1
  have hF := (hK (x/2) (2*x) (by linarith)).isClosed
  have hxF : x ∉ K ∩ Icc (x/2) (2*x) := fun h => hx.2 h.1
  have h1 : Ioo (x/2) (2*x) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have h2 : (K ∩ Icc (x/2) (2*x))ᶜ ∈ 𝓝 x := hF.isOpen_compl.mem_nhds hxF
  filter_upwards [h1, h2] with y hy hy2
  refine ⟨show (0:ℝ) < y by linarith [hy.1], fun hyK => hy2 ⟨hyK, hy.1.le, hy.2.le⟩⟩

lemma countable_K {K : Set ℝ} (hK : ∀ a b : ℝ, 0 < a → (K ∩ Icc a b).Finite) :
    (K ∩ Ioi 0).Countable := by
  have : K ∩ Ioi 0 ⊆ ⋃ n : ℕ, K ∩ Icc (1 / ((n:ℝ) + 1)) ((n:ℝ) + 1) := by
    rintro t ⟨htK, ht⟩
    simp only [mem_Ioi] at ht
    obtain ⟨n, hn⟩ := exists_nat_gt (max t (1/t))
    refine mem_iUnion.2 ⟨n, htK, ?_, ?_⟩
    · have h1 : 1/t < n + 1 := by linarith [le_max_right t (1/t)]
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ ht] at h1; linarith
    · linarith [le_max_left t (1/t)]
  refine Countable.mono this (countable_iUnion fun n => (hK _ _ (by positivity)).countable)

variable {f : ℝ → ℝ} (hf : IsDensity f) (hF1 : F1 f) (hF2 : F2 f)
include hf hF1 hF2

lemma deriv_facts : ∃ K : Set ℝ, (K ∩ Ioi 0).Countable ∧ (∀ a b : ℝ, 0 < a → (K ∩ Icc a b).Finite) ∧
    ∀ t ∈ Ioi (0:ℝ) \ K, HasDerivAt f (deriv f t) t ∧ deriv f t ≤ - f t := by
  obtain ⟨K, hK, hcd⟩ := hF1.2.1
  refine ⟨K, countable_K hK, hK, fun t ht => ?_⟩
  have hd : DifferentiableAt ℝ f t :=
    (hcd.differentiableOn (by norm_num)).differentiableAt (mem_nhds_off hK ht)
  refine ⟨hd.hasDerivAt, ?_⟩
  have := hF2 t ht.1 hd
  linarith

lemma antitone_aux (K : Set ℝ)
    (hd : ∀ t ∈ Ioi (0:ℝ) \ K, HasDerivAt f (deriv f t) t ∧ deriv f t ≤ - f t) :
    ∀ n : ℕ, ∀ x y : ℝ, 0 < x → x ≤ y → ∀ F : Finset ℝ, F.card ≤ n → K ∩ Ioo x y ⊆ ↑F →
      f y ≤ f x := by
  intro n
  induction n with
  | zero =>
    intro x y hx hxy F hF hsub
    have hFe : F = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hF)
    subst hFe
    have hcont : ContinuousOn f (Icc x y) :=
      hF1.1.mono (fun z hz => show (0:ℝ) < z from lt_of_lt_of_le hx hz.1)
    have hint : ∀ z ∈ interior (Icc x y), z ∈ Ioi (0:ℝ) \ K := by
      intro z hz
      rw [interior_Icc] at hz
      refine ⟨show (0:ℝ) < z by linarith [hz.1], fun hzK => ?_⟩
      have := hsub ⟨hzK, hz⟩
      simp at this
    have := antitoneOn_of_deriv_nonpos (convex_Icc x y) hcont
      (fun z hz => (hd z (hint z hz)).1.differentiableAt.differentiableWithinAt)
      (fun z hz => by
        have h := (hd z (hint z hz)).2
        have := hf.2.1 z; linarith)
    exact this ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  | succ m ih =>
    intro x y hx hxy F hF hsub
    by_cases hk : ∃ k, k ∈ K ∩ Ioo x y
    · obtain ⟨k, hkK, hk1, hk2⟩ := hk
      have hkF : k ∈ F := hsub ⟨hkK, hk1, hk2⟩
      have hcard : (F.erase k).card ≤ m := by
        rw [Finset.card_erase_of_mem hkF]; omega
      have h1 : f k ≤ f x := ih x k hx hk1.le (F.erase k) hcard (by
        rintro z ⟨hzK, hz1, hz2⟩
        simp only [Finset.coe_erase, Set.mem_sdiff, mem_singleton_iff]
        exact ⟨hsub ⟨hzK, hz1, hz2.trans hk2⟩, hz2.ne⟩)
      have h2 : f y ≤ f k := ih k y (hx.trans hk1) hk2.le (F.erase k) hcard (by
        rintro z ⟨hzK, hz1, hz2⟩
        simp only [Finset.coe_erase, Set.mem_sdiff, mem_singleton_iff]
        exact ⟨hsub ⟨hzK, hk1.trans hz1, hz2⟩, hz1.ne'⟩)
      linarith
    · push Not at hk
      exact ih x y hx hxy ∅ (by simp) (fun z hz => absurd hz (hk z))

lemma antitone_f : AntitoneOn f (Ioi 0) := by
  obtain ⟨K, -, hK, hd⟩ := deriv_facts hf hF1 hF2
  intro x hx y hy hxy
  have hfin := (hK x y hx).subset (inter_subset_inter_right K Ioo_subset_Icc_self)
  exact antitone_aux hf hF1 hF2 K hd _ x y hx hxy hfin.toFinset le_rfl (by simp)

lemma ftc_interval {s T : ℝ} (hs : 0 < s) (hsT : s ≤ T) :
    IntervalIntegrable (deriv f) volume s T ∧ ∫ x in s..T, deriv f x = f T - f s := by
  obtain ⟨K, -, hK, hd⟩ := deriv_facts hf hF1 hF2
  have hanti := antitone_f hf hF1 hF2
  have hmono : MonotoneOn (fun x => -f x) (uIcc s T) := by
    rw [uIcc_of_le hsT]
    intro x hx y hy hxy
    have := hanti (show (0:ℝ) < x from lt_of_lt_of_le hs hx.1)
      (show (0:ℝ) < y from lt_of_lt_of_le hs hy.1) hxy
    simp only; linarith
  have hII : IntervalIntegrable (deriv f) volume s T := by
    have := hmono.intervalIntegrable_deriv
    have e : deriv (fun x => -f x) = fun x => -deriv f x := by
      funext x; exact deriv.neg
    rw [e] at this
    have h2 := this.neg
    have e2 : (-fun x => -deriv f x) = deriv f := by funext x; simp
    rwa [e2] at h2
  refine ⟨hII, ?_⟩
  apply integral_eq_of_hasDerivAt_off_countable_of_le f (deriv f) hsT
    ((hK s T hs).countable)
  · exact hF1.1.mono (fun z hz => show (0:ℝ) < z from lt_of_lt_of_le hs hz.1)
  · intro x hx
    refine (hd x ⟨show (0:ℝ) < x from lt_trans hs hx.1.1, fun hxK => hx.2 ⟨hxK, hx.1.1.le, hx.1.2.le⟩⟩).1
  · exact hII

omit hF2 in
lemma f_tendsto : Tendsto f atTop (𝓝 0) := by
  have h := hF1.2.2.2.1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall (fun v => hf.2.1 v)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with v hv
    have := hf.2.1 v
    nlinarith

lemma g_nonneg_ae : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), 0 ≤ -deriv f x := by
  obtain ⟨K, hKc, -, hd⟩ := deriv_facts hf hF1 hF2
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hKc.ae_notMem volume] with x hx hx0
  have hxK : x ∉ K := fun h => hx ⟨h, hx0⟩
  have := (hd x ⟨hx0, hxK⟩).2
  have := hf.2.1 x
  linarith

lemma tail_integral {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x => -deriv f x) (Ioi s) ∧ ∫ x in Ioi s, -deriv f x = f s := by
  have hnn : ∀ᵐ x ∂(volume.restrict (Ioi s)), 0 ≤ -deriv f x :=
    ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hs.le) (g_nonneg_ae hf hF1 hF2)
  have hval : ∀ T, s ≤ T → ∫ x in s..T, -deriv f x = f s - f T := by
    intro T hT
    rw [intervalIntegral.integral_neg, (ftc_interval hf hF1 hF2 hs hT).2]; ring
  have hint : IntegrableOn (fun x => -deriv f x) (Ioi s) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (f s) s (b := id) (l := atTop)
      (fun i => ?_) tendsto_id ?_
    · rcases le_or_gt i s with h | h
      · simp only [id]; rw [Ioc_eq_empty (not_lt.2 h)]; exact integrableOn_empty
      · simp only [id]; exact ((ftc_interval hf hF1 hF2 hs h.le).1.neg).1
    · filter_upwards [eventually_ge_atTop s] with T hT
      have e : ∫ x in s..id T, ‖-deriv f x‖ = ∫ x in s..T, -deriv f x := by
        apply intervalIntegral.integral_congr_ae
        rw [ae_restrict_iff' measurableSet_Ioi] at hnn
        filter_upwards [hnn] with x hx hxI
        simp only [id] at hxI
        rw [uIoc_of_le hT] at hxI
        have h0 := hx hxI.1
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
      rw [e, hval T hT]
      have := hf.2.1 T; linarith
  refine ⟨hint, ?_⟩
  have h1 := intervalIntegral_tendsto_integral_Ioi s hint tendsto_id
  have h2 : Tendsto (fun T => ∫ x in s..id T, -deriv f x) atTop (𝓝 (f s - 0)) := by
    have : Tendsto (fun T => f s - f T) atTop (𝓝 (f s - 0)) :=
      tendsto_const_nhds.sub (f_tendsto hf hF1)
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop s] with T hT
    exact (hval T hT).symm
  rw [sub_zero] at h2
  exact tendsto_nhds_unique h1 h2

lemma line_identity {M : Mechanism} (hM : Admissible M) (b : ℝ≥0) :
    IntegrableOn (fun s : ℝ => -deriv f s *
      (utility M (typeAt s.toNNReal b) - utility M (typeAt 0 b))) (Ioi 0) ∧
    ∫ t in Ioi (0:ℝ), f t * M.q (typeAt t.toNNReal b) 0 =
      ∫ s in Ioi (0:ℝ), -deriv f s * (utility M (typeAt s.toNNReal b) - utility M (typeAt 0 b)) := by
  set q : ℝ → ℝ := fun t => M.q (typeAt t.toNNReal b) 0 with hqdef
  set U : ℝ → ℝ := fun s => utility M (typeAt s.toNNReal b) - utility M (typeAt 0 b) with hUdef
  set g : ℝ → ℝ := fun s => -deriv f s with hgdef
  have hmT : Measurable (fun t : ℝ => typeAt t.toNNReal b) :=
    Basics.measurable_typeAt.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hq_meas : Measurable q := (Basics.measurable_q hM 0).comp hmT
  have hU_meas : Measurable U := ((Basics.measurable_utility hM).comp hmT).sub_const _
  have hg_meas : Measurable g := (measurable_deriv f).neg
  have hq0 : ∀ t, 0 ≤ q t := fun t => Basics.q_nonneg hM _ _
  have hq1 : ∀ t, q t ≤ 1 := fun t => Basics.q_le_one hM _ _
  have hU0 : ∀ s, 0 ≤ U s := fun s => by
    have := Basics.utility_mono0 hM b (show (0:ℝ≥0) ≤ s.toNNReal from bot_le); simp only [U]; linarith
  have hUint : ∀ s, 0 ≤ s → ∫⁻ t in Ioo 0 s, ENNReal.ofReal (q t) = ENNReal.ofReal (U s) := by
    intro s hs
    obtain ⟨hii, hval⟩ := Basics.line0_integral hM b (le_refl (0:ℝ)) hs
    rw [Real.toNNReal_zero] at hval
    have hio : IntegrableOn q (Ioo 0 s) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).1 hii).mono_set Ioo_subset_Ioc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hio (Eventually.of_forall (fun t => hq0 t))]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs]
    exact hval
  have hftail : ∀ t, 0 < t → ENNReal.ofReal (f t) = ∫⁻ s in Ioi t, ENNReal.ofReal (g s) := by
    intro t ht
    obtain ⟨hint, hval⟩ := tail_integral hf hF1 hF2 ht
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi ht.le) (g_nonneg_ae hf hF1 hF2))]
  set μ := volume.restrict (Ioi (0:ℝ))
  set F : ℝ → ℝ → ℝ≥0∞ := fun t s =>
    ({p : ℝ × ℝ | p.1 < p.2}).indicator (fun p => ENNReal.ofReal (q p.1) * ENNReal.ofReal (g p.2)) (t, s)
  have hF_meas : Measurable (Function.uncurry F) := by
    have : Function.uncurry F = ({p : ℝ × ℝ | p.1 < p.2}).indicator
        (fun p => ENNReal.ofReal (q p.1) * ENNReal.ofReal (g p.2)) := by
      funext p; rfl
    rw [this]
    refine Measurable.indicator ?_ (measurableSet_lt measurable_fst measurable_snd)
    exact (hq_meas.comp measurable_fst).ennreal_ofReal.mul (hg_meas.comp measurable_snd).ennreal_ofReal
  have inner1 : ∀ t ∈ Ioi (0:ℝ), ∫⁻ s, F t s ∂μ = ENNReal.ofReal (f t * q t) := by
    intro t ht
    have e : (fun s => F t s) = fun s => ENNReal.ofReal (q t) *
        (Ioi t).indicator (fun s => ENNReal.ofReal (g s)) s := by
      funext s; simp only [F, indicator, mem_ofPred_eq, mem_Ioi]; split_ifs <;> simp
    rw [e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi (le_of_lt ht)),
      ← hftail t ht, ENNReal.ofReal_mul (hf.2.1 t), mul_comm]
  have inner2 : ∀ s ∈ Ioi (0:ℝ), ∫⁻ t, F t s ∂μ = ENNReal.ofReal (g s * U s) := by
    intro s hs
    have e : (fun t => F t s) = fun t => ENNReal.ofReal (g s) *
        (Iio s).indicator (fun t => ENNReal.ofReal (q t)) t := by
      funext t; simp only [F, indicator, mem_ofPred_eq, mem_Iio]; split_ifs <;> simp [mul_comm]
    rw [e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi, hUint s (le_of_lt hs),
      ENNReal.ofReal_mul' (hU0 s)]
  have hL : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (f t * q t) =
      ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (g s * U s) := by
    rw [← setLIntegral_congr_fun measurableSet_Ioi inner1,
      ← setLIntegral_congr_fun measurableSet_Ioi inner2]
    exact lintegral_lintegral_swap hF_meas.aemeasurable
  have hL1 : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (f t * q t) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ t, ENNReal.ofReal (f t)) (by rw [hf.2.2.2]; simp) ?_
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun t => ?_)
    apply ENNReal.ofReal_le_ofReal
    have := hf.2.1 t; have := hq0 t; have := hq1 t; nlinarith
  have hnn2 : 0 ≤ᵐ[μ] fun s => g s * U s := by
    filter_upwards [g_nonneg_ae hf hF1 hF2] with s hs
    exact mul_nonneg hs (hU0 s)
  have hint2 : Integrable (fun s => g s * U s) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hg_meas.mul hU_meas).aestronglyMeasurable hnn2).1
      (hL ▸ hL1)
  refine ⟨hint2, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (fun t => mul_nonneg (hf.2.1 t) (hq0 t)))
      (hf.1.mul hq_meas).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnn2 (hg_meas.mul hU_meas).aestronglyMeasurable, hL]

end S1Aux
end ConsumerMenuComplexity.Independent

open ConsumerMenuComplexity.Independent ConsumerMenuComplexity.Independent.Basics
  ConsumerMenuComplexity.Independent.S1Aux

theorem solution (f : ℝ → ℝ) (hf : IsDensity f) (hF1 : F1 f) (hF2 : F2 f)
    (D₂ : Measure ℝ≥0) [IsProbabilityMeasure D₂] (M : Mechanism) (hM : Admissible M) :
    Integrable (fun p : ℝ × ℝ≥0 => -deriv f p.1 *
        (utility M (typeAt p.1.toNNReal p.2) - utility M (typeAt 0 p.2)))
      ((volume.restrict (Set.Ioi (0:ℝ))).prod D₂) ∧
    supply (productLaw (densityLaw f) D₂) M 0 =
      ∫ p, -deriv f p.1 * (utility M (typeAt p.1.toNNReal p.2) - utility M (typeAt 0 p.2))
        ∂((volume.restrict (Set.Ioi (0:ℝ))).prod D₂) := by
  have := densityLaw_isProb f hf
  set G : ℝ × ℝ≥0 → ℝ := fun p => -deriv f p.1 *
    (utility M (typeAt p.1.toNNReal p.2) - utility M (typeAt 0 p.2)) with hGdef
  have hG_meas : Measurable G := by
    have h1 : Measurable (fun p : ℝ × ℝ≥0 => typeAt p.1.toNNReal p.2) :=
      measurable_typeAt.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)
    have h2 : Measurable (fun p : ℝ × ℝ≥0 => typeAt 0 p.2) :=
      measurable_typeAt.comp (measurable_const.prodMk measurable_snd)
    exact ((measurable_deriv f).comp measurable_fst).neg.mul
      (((measurable_utility hM).comp h1).sub ((measurable_utility hM).comp h2))
  have hq2 : Measurable (fun p : ℝ≥0 × ℝ≥0 => M.q (typeAt p.1 p.2) 0) :=
    (measurable_q hM 0).comp measurable_typeAt
  have hH : ∀ b : ℝ≥0, ∫ s in Set.Ioi (0:ℝ), G (s, b) = ∫ a, M.q (typeAt a b) 0 ∂(densityLaw f) := by
    intro b
    rw [integral_densityLaw f hf (fun a => M.q (typeAt a b) 0)
      (hq2.comp (measurable_id.prodMk measurable_const))]
    exact ((line_identity hf hF1 hF2 hM b).2).symm
  have hnorm : ∀ b : ℝ≥0, ∫ s in Set.Ioi (0:ℝ), ‖G (s, b)‖ = ∫ s in Set.Ioi (0:ℝ), G (s, b) := by
    intro b
    apply integral_congr_ae
    filter_upwards [g_nonneg_ae hf hF1 hF2] with s hs
    have : 0 ≤ utility M (typeAt s.toNNReal b) - utility M (typeAt 0 b) := by
      have := utility_mono0 hM b (show (0:ℝ≥0) ≤ s.toNNReal from bot_le); linarith
    simp only [G, Real.norm_eq_abs]
    exact abs_of_nonneg (mul_nonneg hs this)
  have hQint : Integrable (fun b : ℝ≥0 => ∫ a, M.q (typeAt a b) 0 ∂(densityLaw f)) D₂ := by
    refine (integrable_const (1:ℝ)).mono' ?_ (Eventually.of_forall fun b => ?_)
    · exact (hq2.stronglyMeasurable.integral_prod_left (μ := densityLaw f)).aestronglyMeasurable
    · have := norm_integral_le_of_norm_le_const (μ := densityLaw f) (C := 1)
        (f := fun a => M.q (typeAt a b) 0) (Eventually.of_forall fun a => by
          rw [Real.norm_eq_abs, abs_of_nonneg (q_nonneg hM _ _)]; exact q_le_one hM _ _)
      simpa using this
  have hGint : Integrable G ((volume.restrict (Set.Ioi (0:ℝ))).prod D₂) := by
    rw [integrable_prod_iff' hG_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun b => (line_identity hf hF1 hF2 hM b).1, ?_⟩
    refine hQint.congr (Eventually.of_forall fun b => ?_)
    simp only
    rw [hnorm b, hH b]
  refine ⟨hGint, ?_⟩
  have hqint : Integrable (fun p : ℝ≥0 × ℝ≥0 => M.q (typeAt p.1 p.2) 0) ((densityLaw f).prod D₂) := by
    refine (integrable_const (1:ℝ)).mono' hq2.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (q_nonneg hM _ _)]; exact q_le_one hM _ _
  unfold supply
  rw [integral_productLaw _ _ _ (measurable_q hM 0).aestronglyMeasurable,
    integral_prod_symm _ hqint, integral_prod_symm _ hGint]
  exact integral_congr_ae (Eventually.of_forall fun b => (hH b).symm)
