-- Prove2me | solution 1 for PlaceboDiscontinuity.lemma_F_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:53:00.044077+00:00
-- url     : https://prove2.me/submissions/3bcbc06b-5494-45a2-b2a5-7a9aecccb6ca

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology Set Matrix PlaceboDiscontinuity

noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {O : Design q} {P : Measure Ω}
    {X : ℕ → Ω → Obs q} {K : ℝ → ℝ} {ε c : ℝ}

private theorem lawD_prob (O : Design q) : IsProbabilityMeasure O.lawD := by
  constructor
  rw [Design.lawD, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact O.fD_total

private theorem probLaw (O : Design q) : IsProbabilityMeasure O.law := by
  let := lawD_prob O
  unfold Design.law
  infer_instance

private theorem bandwidth (hc : 0 < c) :
    Tendsto (bwSeq c) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [mul_zero, Function.comp_def] using!
      ((tendsto_rpow_neg_atTop (show 0 < (1 / 5 : ℝ) by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul c
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change 0 < c * (n : ℝ) ^ (-(1/5 : ℝ))
    positivity

private def weight (K : ℝ → ℝ) (d₀ h : ℝ) (k : ℕ) (d : ℝ) : ℝ :=
  h⁻¹ * (if d₀ ≤ d then 1 else 0) * K (|d - d₀| / h) * ((d - d₀) / h) ^ k

private theorem wt_meas (hk : Assumption8 K) (d₀ h : ℝ) (k : ℕ) :
    Measurable (weight K d₀ h k) := by
  have hK := hk.2.2.2.2.2
  unfold weight
  have hs : Measurable (fun d : ℝ => if d₀ ≤ d then (1 : ℝ) else 0) :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  exact ((measurable_const.mul hs).mul (hK.comp (by fun_prop))).mul (by fun_prop)

private theorem wt_bound (hk : Assumption8 K) (k : ℕ) :
    ∃ B : ℝ, ∀ d₀ h d : ℝ, 0 < h → |weight K d₀ h k d| ≤ B / h := by
  obtain ⟨C,hC⟩ := hk.2.2.1
  obtain ⟨R,hR⟩ := hk.2.2.2.2.1
  have hC0 := (hk.1 0).trans (hC 0)
  refine ⟨C * |R| ^ k, fun d₀ h d hh => ?_⟩
  by_cases hd : d₀ ≤ d
  · rw [weight, if_pos hd, mul_one, abs_mul, abs_mul, abs_of_nonneg (hk.1 _),
        abs_inv, abs_of_pos hh, abs_pow, abs_div, abs_of_pos hh, div_eq_inv_mul (C * _),
        mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hr : R < |d - d₀| / h
    · rw [hR (|d - d₀| / h) (hr.trans_le (le_abs_self _)), zero_mul]; positivity
    · exact mul_le_mul (hC _) (pow_le_pow_left₀ (by positivity)
        ((le_of_not_gt hr).trans (le_abs_self _)) _) (by positivity) hC0
  · simp only [weight, if_neg hd, mul_zero, zero_mul, abs_zero]; positivity

private theorem rescale (O : Design q) {h : ℝ} (hh : 0 < h) (k : ℕ) (A : ℝ → ℝ) :
    (∫ d, weight K O.dstar h k d * A d ∂O.lawD) =
      ∫ u in Ioi (0 : ℝ), u^k * K u * (O.fD (O.dstar + h*u) * A (O.dstar + h*u)) := by
  rw [Design.lawD, integral_withDensity_eq_integral_toReal_smul O.fD_measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (O.fD_nonneg _), smul_eq_mul]
  rw [← integral_add_left_eq_self _ O.dstar]
  let F := fun t : ℝ => O.fD (O.dstar+t) * (weight K O.dstar h k (O.dstar+t) * A (O.dstar+t))
  have scale : (∫ t, F t) = ∫ u, h * F (h*u) := by
    rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
        abs_of_pos (inv_pos.mpr hh), ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
  rw [scale, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with u hu
  rcases lt_or_gt_of_ne hu with hu | hu
  · have hneg := mul_neg_of_pos_of_neg hh hu
    rw [Set.indicator_of_notMem (show u ∉ Ioi 0 from hu.not_gt)]
    simp [F, weight, hneg.not_ge]
  · have hp := mul_pos hh hu
    rw [Set.indicator_of_mem (mem_Ioi.mpr hu)]
    simp only [F, weight, if_pos (show O.dstar ≤ O.dstar + h*u by linarith),
      add_sub_cancel_left, abs_of_pos hp, mul_div_cancel_left₀ _ hh.ne']
    field_simp

private theorem moment (hk : Assumption8 K) (hc : 0 < c) (he : 0 < ε)
    (hf : O.Assumption7c ε) (hl : HasSideLim Side.plus (fun t => O.fD (O.dstar + t)))
    (k : ℕ) (A : ℕ → ℝ → ℝ) (hA : ∀ n, Measurable (A n))
    (hb : ∃ N : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Dplus O.dstar ε, |A n d| ≤ N)
    (L : ℝ) (ht : ∀ u > 0, Tendsto (fun n => A n (O.dstar + bwSeq c n * u)) atTop (𝓝 L)) :
    Tendsto (fun n => ∫ d, weight K O.dstar (bwSeq c n) k d * A n d ∂O.lawD)
      atTop (𝓝 (O.fSide Side.plus * kgam K Side.plus k 1 * L)) := by
  obtain ⟨C,hC⟩ := hk.2.2.1
  obtain ⟨R,hR⟩ := hk.2.2.2.2.1
  obtain ⟨D,hD⟩ := hf.1
  obtain ⟨N,hN⟩ := hb
  have hK := hk.2.2.2.2.2
  have hd := O.fD_measurable
  have hh := bandwidth hc
  have hp : ∀ᶠ n in atTop, 0 < bwSeq c n := hh.eventually self_mem_nhdsWithin
  let F := fun n (u : ℝ) => u ^ k * K u *
    (O.fD (O.dstar + bwSeq c n * u) * A n (O.dstar + bwSeq c n * u))
  let B := (Icc 0 |R|).indicator (fun _ : ℝ => |R| ^ k * |C| * (|D| * |N|))
  have hi : Integrable B volume := by
    unfold B
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (measure_Icc_lt_top.ne)
  have hres : (fun n => ∫ u in Ioi (0:ℝ), F n u) =ᶠ[atTop]
      (fun n => ∫ d, weight K O.dstar (bwSeq c n) k d * A n d ∂O.lawD) := by
    filter_upwards [hp] with n hn using (rescale O hn k (A n)).symm
  apply Tendsto.congr' hres
  have heq : O.fSide Side.plus * kgam K Side.plus k 1 * L =
      ∫ u in Ioi (0:ℝ), u^k * K u * (O.fSide Side.plus * L) := by
    rw [integral_mul_const, kgam, halfLine]; simp only [pow_one]; ring
  rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hi.integrableOn ?_
  · exact Eventually.of_forall fun n => (show Measurable (F n) by unfold F; fun_prop).aestronglyMeasurable
  · have hsmall := (show Tendsto (fun n => bwSeq c n * |R|) atTop (𝓝 0) by
      simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const |R|).eventually (gt_mem_nhds he)
    filter_upwards [hsmall,hp,hN] with n hn hpos hN'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change 0 < u at hu
    by_cases hur : u ≤ |R|
    · have hmem : O.dstar + bwSeq c n * u ∈ Dplus O.dstar ε :=
        ⟨lt_add_of_pos_right _ (mul_pos hpos hu), add_lt_add_right
          (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hur hpos.le) hn) _⟩
      rw [show B u = _ from Set.indicator_of_mem (s := Icc 0 |R|) ⟨hu.le, hur⟩ _]
      simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hu]
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ hu.le hur k)
        ((abs_of_nonneg (hk.1 u)).le.trans ((hC _).trans (le_abs_self _)))
        (by positivity) (by positivity)) (mul_le_mul
        ((hD _ (Or.inr hmem)).trans (le_abs_self _)) ((hN' _ hmem).trans (le_abs_self _))
        (by positivity) (by positivity)) (by positivity) (by positivity)
    · simp [F, B, hR u (by rw [abs_of_pos hu]; exact (le_abs_self _).trans_lt (lt_of_not_ge hur)), hur]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have htu : Tendsto (fun n => bwSeq c n * u) atTop (𝓝[>] (0:ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const u, ?_⟩
      filter_upwards [hp] with n hn using mul_pos hn hu
    have hfd : Tendsto (fun t => O.fD (O.dstar + t)) (𝓝[>] 0) (𝓝 (O.fSide Side.plus)) := by
      obtain ⟨l,htl⟩ := hl
      change Tendsto _ (𝓝[>] 0) _ at htl
      simpa only [Design.fSide, sideLim, sideFilter, htl.limUnder_eq] using htl
    exact ((hfd.comp htu).mul (ht u hu)).const_mul _

private theorem iid_concentrate (hX : IsIIDSample P X O) (f : ℕ → Obs q → ℝ)
    (hf : ∀ n, Measurable (f n)) (B : ℕ → ℝ)
    (hb : ∀ᶠ n in atTop, ∀ o, |f n o| ≤ B n)
    (hB : Tendsto (fun n => (B n)^2 / n) atTop (𝓝 0))
    (L : ℝ) (ht : Tendsto (fun n => ∫ o, f n o ∂O.law) atTop (𝓝 L)) :
    ConvInProb P (fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f n (X i ω)) L := by
  let := hX.1
  intro δ hδ
  have hd : 0 < δ / 2 := by positivity
  have hlim : Tendsto (fun n => ENNReal.ofReal (B n ^ 2 / n / (δ/2)^2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hB.div_const ((δ/2)^2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hb, eventually_gt_atTop 0, (Metric.tendsto_nhds.mp ht) _ hd] with n hbn hn hmean
  rw [Real.dist_eq] at hmean
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let Y := fun i => f n ∘ X i
  have hY : ∀ i, MemLp (Y i) 2 P := fun i => MemLp.of_bound
      ((hf n).comp (hX.2.1 i)).aestronglyMeasurable (B n)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hbn _)
  have hsum := memLp_finsetSum' (Finset.range n) (f := Y) (fun i _ => hY i)
  let S := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i
  have hm : (∫ ω, S ω ∂P) = ∫ o, f n o ∂O.law := by
    have hy : ∀ i, (∫ ω, Y i ω ∂P) = ∫ o, f n o ∂O.law := by
      intro i
      rw [← hX.2.2.1 i, integral_map (hX.2.1 i).aemeasurable (hf n).aestronglyMeasurable]; rfl
    simp only [S, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hY i).integrable (by norm_num))]
    simp [hy, hn'.ne']
  have hv : variance S P ≤ B n ^ 2 / n := by
    have hv' : ∀ i, variance (Y i) P ≤ B n ^ 2 := by
      intro i
      apply (variance_le_expectation_sq (hY i).1).trans
      simpa using (integral_mono (hY i).integrable_sq (integrable_const (B n ^ 2))
        (fun ω => by simpa [Y] using pow_le_pow_left₀ (abs_nonneg _) (hbn (X i ω)) 2))
    have hi : Set.Pairwise (↑(Finset.range n) : Set ℕ) (fun i j => IndepFun (Y i) (Y j) P) := by
      intro i _ j _ hij
      exact (hX.2.2.2.indepFun hij).comp (hf n) (hf n)
    rw [show S = _ from rfl, variance_smul, IndepFun.variance_sum (fun i _ => hY i) hi]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.range n)
      (fun i _ => hv' i)) (sq_nonneg _)).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    apply le_of_eq; field_simp
  refine (measure_mono ?_).trans ((meas_ge_le_variance_div_sq (X := S)
    (hsum.const_smul (n:ℝ)⁻¹) hd).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hv (sq_nonneg _))))
  intro ω hω
  change δ ≤ |(n:ℝ)⁻¹ * (∑ i ∈ Finset.range n, f n (X i ω)) - L| at hω
  change δ/2 ≤ |S ω - ∫ a, S a ∂P|
  rw [hm]
  have ht' := abs_sub_le (S ω) (∫ o, f n o ∂O.law) L
  simp only [S, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Y, Function.comp_apply] at ht' ⊢
  linarith

private theorem scalar (hX : IsIIDSample P X O) (hk : Assumption8 K) (hc : 0 < c)
    (he : 0 < ε) (hf : O.Assumption7c ε) (hl : O.MeanLimits) (k : ℕ) :
    ConvInProb P (fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      weight K O.dstar (bwSeq c n) k (X i ω).D) (O.fSide Side.plus * kgam K Side.plus k 1) := by
  let := lawD_prob O
  let := probLaw O
  obtain ⟨B,hB⟩ := wt_bound hk k
  have hp : ∀ᶠ n in atTop, 0 < bwSeq c n := (bandwidth hc).eventually self_mem_nhdsWithin
  refine iid_concentrate hX (fun n o => weight K O.dstar (bwSeq c n) k o.D)
    (fun n => (wt_meas hk _ _ _).comp measurable_fst) (fun n => B / bwSeq c n) ?_ ?_ _ ?_
  · filter_upwards [hp] with n hn using fun o => hB _ _ _ hn
  · have lim := ((tendsto_rpow_neg_atTop (show 0 < (3/5 : ℝ) by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((B/c)^2)
    rw [mul_zero] at lim
    refine lim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    simp only [Function.comp_apply, bwSeq, Real.rpow_neg hn'.le]
    rw [show (3/5 : ℝ) = 1 - (1/5 : ℝ)*(↑(2:ℕ):ℝ) by norm_num, Real.rpow_sub hn',
      Real.rpow_one, Real.rpow_mul_natCast hn'.le (1/5 : ℝ) 2]
    field_simp
  · have lim := moment hk hc he hf (hl _).1 k (fun _ _ => 1) (fun _ => measurable_const)
      ⟨1, Eventually.of_forall fun _ _ _ => by simp⟩ 1 (fun _ _ => tendsto_const_nhds)
    rw [mul_one] at lim
    refine lim.congr' ?_
    filter_upwards [hp] with n hn
    have hi : Integrable (fun o : Obs q => weight K O.dstar (bwSeq c n) k o.D) O.law := by
      exact (integrable_const (B / bwSeq c n)).mono'
        ((wt_meas hk _ _ _).comp measurable_fst).aestronglyMeasurable
        (Eventually.of_forall fun o => by rw [Real.norm_eq_abs]; exact hB _ _ _ hn)
    rw [Design.law, Measure.integral_compProd hi]
    simp [Obs.D]

theorem solution {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) :
    ConvInProbVec P (fun n ω => (tuningAt K O.dstar ch cb n).LambdaHat Side.plus (path X ω) n) (O.Lambda K Side.plus) := by
  intro i
  have ht := scalar hc.sample hc.a8 hc.ch_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits (2+i.val)
  have r (T : Tuning) (o : Obs q) (a : Fin 2) : T.R1 o a = ((o.D - T.dstar) / T.h) ^ a.val := by
    fin_cases a <;> simp [Tuning.R1]
  have l : O.Lambda K Side.plus i = O.fSide Side.plus * kgam K Side.plus (2+i.val) 1 := by
    fin_cases i <;> rfl
  simpa only [Tuning.LambdaHat, Tuning.avg, Pi.smul_apply, Finset.sum_apply, l,
    smul_eq_mul, r, Tuning.wt, Tuning.sideInd, tuningAt, path, weight, mul_assoc, pow_add] using! ht
