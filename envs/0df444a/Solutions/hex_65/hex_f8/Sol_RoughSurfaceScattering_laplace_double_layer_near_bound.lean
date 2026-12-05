-- Prove2me | solution 1 for RoughSurfaceScattering.laplace_double_layer_near_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T05:59:38.49073+00:00
-- url     : https://prove2.me/submissions/a11b1690-b764-44e9-8db8-1a89078a2510

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_04.hex_6c.Thm_RoughSurfaceScattering_frontier_hausdorff_finite

open MeasureTheory Metric
open RoughSurfaceScattering

namespace LDN0

/-- The outward unit normal at a boundary point is unique. -/
lemma isOutwardNormal_unique (D : Set R2) (y ν ν' : R2) (h : IsOutwardNormal D y ν)
    (h' : IsOutwardNormal D y ν') : ν = ν' := by
  by_contra hne
  obtain ⟨hn, hc⟩ := h
  obtain ⟨hn', hc'⟩ := h'
  set e := ν' - ν with he
  have he0 : e ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hepos : 0 < ‖e‖ := norm_pos_iff.mpr he0
  set c := @inner ℝ R2 _ ν ν' with hcdef
  have hnn : @inner ℝ R2 _ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hnn' : @inner ℝ R2 _ ν' ν' = 1 := by rw [real_inner_self_eq_norm_sq, hn']; norm_num
  have hsym : @inner ℝ R2 _ ν' ν = c := real_inner_comm _ _
  have hesq : ‖e‖ ^ 2 = 2 - 2 * c := by
    rw [← real_inner_self_eq_norm_sq, he, inner_sub_left, inner_sub_right, inner_sub_right,
      hnn, hnn', hsym]; ring
  have hc1 : c < 1 := by nlinarith
  have hen : @inner ℝ R2 _ e ν = c - 1 := by rw [he, inner_sub_left, hsym, hnn]
  have hen' : @inner ℝ R2 _ e ν' = 1 - c := by rw [he, inner_sub_left, hnn', hcdef]
  set ε := (1 - c) / ‖e‖ with hε
  have hεpos : 0 < ε := div_pos (by linarith) hepos
  have hεe : ε * ‖e‖ = 1 - c := div_mul_cancel₀ _ hepos.ne'
  obtain ⟨r1, hr1, h1⟩ := hc ε hεpos
  obtain ⟨r2, hr2, h2⟩ := hc' ε hεpos
  set τ := min r1 r2 / (2 * ‖e‖) with hτ
  have hτpos : 0 < τ := by positivity
  have hτe : τ * ‖e‖ < min r1 r2 := by
    have hm := lt_min hr1 hr2
    rw [hτ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  set z := y + τ • e
  have hzy : z - y = τ • e := by simp [z]
  have hnz : ‖z - y‖ = τ * ‖e‖ := by rw [hzy, norm_smul, Real.norm_of_nonneg hτpos.le]
  have hzne : z ≠ y := by
    intro h; rw [h, sub_self, norm_zero] at hnz
    have := mul_pos hτpos hepos; linarith
  have hz1 : z ∈ ball y r1 := by
    rw [mem_ball, dist_eq_norm, hnz]; exact lt_of_lt_of_le hτe (min_le_left _ _)
  have hz2 : z ∈ ball y r2 := by
    rw [mem_ball, dist_eq_norm, hnz]; exact lt_of_lt_of_le hτe (min_le_right _ _)
  have hin1 : @inner ℝ R2 _ (z - y) ν ≤ -ε * ‖z - y‖ := by
    rw [hnz, hzy, real_inner_smul_left, hen]
    nlinarith
  have hin2 : ε * ‖z - y‖ ≤ @inner ℝ R2 _ (z - y) ν' := by
    rw [hnz, hzy, real_inner_smul_left, hen']
    nlinarith
  exact (h2 z hz2 hzne).2 hin2 ((h1 z hz1 hzne).1 hin1)

lemma abs_coord_le_norm (v : R2) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  have h := EuclideanSpace.norm_sq_eq v
  rw [Fin.sum_univ_two] at h
  have h0 : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [h, sq_abs]
    fin_cases i
    · simp only [Fin.zero_eta, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (v 1)]
    · simp only [Fin.mk_one, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (v 0)]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp h0

/-- The outward normal in a boundary chart `D ∩ B = {(Q(x-p))₂ < g((Q(x-p))₁)}`. -/
noncomputable def chartNormal (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (g : ℝ → ℝ) (y : R2) : R2 :=
  Q.symm ((Real.sqrt (1 + deriv g ((Q (y - p)) 0) ^ 2))⁻¹ • pt (-deriv g ((Q (y - p)) 0)) 1)

lemma continuous_coord (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (i : Fin 2) :
    Continuous fun x : R2 => (Q (x - p)) i :=
  (PiLp.continuous_apply 2 _ i).comp (Q.continuous.comp (continuous_id.sub continuous_const))

lemma continuous_pt1 : Continuous fun a : ℝ => pt (-a) 1 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

lemma continuous_chartNormal (lam : ℝ) (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (g : ℝ → ℝ)
    (hg : IsC2Lambda lam g) : Continuous (chartNormal Q p g) := by
  have hd : Continuous (deriv g) := hg.1.continuous_deriv (by norm_num)
  have ht : Continuous fun y : R2 => deriv g ((Q (y - p)) 0) := hd.comp (continuous_coord Q p 0)
  have hs : Continuous fun y : R2 => (Real.sqrt (1 + deriv g ((Q (y - p)) 0) ^ 2))⁻¹ :=
    ((ht.pow 2).const_add 1).sqrt.inv₀ fun y =>
      (Real.sqrt_pos.mpr (by simp only [Pi.pow_apply]; positivity)).ne'
  exact Q.symm.continuous.comp (hs.smul (continuous_pt1.comp ht))

lemma norm_pt1 (a : ℝ) : ‖pt (-a) 1‖ = Real.sqrt (1 + a ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [pt, Fin.sum_univ_two]
  ring_nf

/-- A boundary point inside a chart lies on the graph. -/
lemma chart_on_graph (D : Set R2) (hDo : IsOpen D) (p : R2) (Q : R2 ≃ₗᵢ[ℝ] R2) (r : ℝ)
    (g : ℝ → ℝ) (hgc : Continuous g)
    (hch : ∀ x ∈ ball p r, (x ∈ D ↔ (Q (x - p)) 1 < g ((Q (x - p)) 0)))
    (y : R2) (hy : y ∈ frontier D) (hyb : y ∈ ball p r) :
    (Q (y - p)) 1 = g ((Q (y - p)) 0) := by
  have hyD : y ∉ D := by rw [hDo.frontier_eq] at hy; exact hy.2
  have h1 : g ((Q (y - p)) 0) ≤ (Q (y - p)) 1 :=
    not_lt.mp fun h => hyD ((hch y hyb).mpr h)
  refine le_antisymm ?_ h1
  by_contra hlt
  push Not at hlt
  set U := ball p r ∩ {x : R2 | g ((Q (x - p)) 0) < (Q (x - p)) 1}
  have hU : IsOpen U := isOpen_ball.inter
    (isOpen_lt (hgc.comp (continuous_coord Q p 0)) (continuous_coord Q p 1))
  obtain ⟨x, hxU, hxD⟩ := mem_closure_iff.mp (frontier_subset_closure hy) U hU ⟨hyb, hlt⟩
  exact lt_asymm hxU.2 ((hch x hxU.1).mp hxD)

/-- The chart normal is an outward unit normal. -/
lemma chart_isOutwardNormal (lam : ℝ) (D : Set R2) (hDo : IsOpen D) (p : R2)
    (Q : R2 ≃ₗᵢ[ℝ] R2) (r : ℝ) (g : ℝ → ℝ) (hg : IsC2Lambda lam g)
    (hch : ∀ x ∈ ball p r, (x ∈ D ↔ (Q (x - p)) 1 < g ((Q (x - p)) 0)))
    (y : R2) (hy : y ∈ frontier D) (hyb : y ∈ ball p r) :
    IsOutwardNormal D y (chartNormal Q p g y) := by
  have hgc : Continuous g := hg.1.continuous
  set t := (Q (y - p)) 0 with ht
  set a := deriv g t with ha
  set s := Real.sqrt (1 + a ^ 2) with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  set w : R2 := s⁻¹ • pt (-a) 1 with hw
  have hN : chartNormal Q p g y = Q.symm w := rfl
  have hgt := chart_on_graph D hDo p Q r g hgc hch y hy hyb
  rw [hN]
  refine ⟨?_, fun ε hε => ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hw, norm_smul, norm_pt1, ← hs, norm_inv,
      Real.norm_of_nonneg hspos.le, inv_mul_cancel₀ hspos.ne']
  -- Taylor's bound with tolerance `εs/2`
  have hdiff : DifferentiableAt ℝ g t := hg.1.differentiable (by norm_num) t
  obtain ⟨ρ, hρ, hT⟩ := Metric.eventually_nhds_iff.mp
    (hdiff.hasDerivAt.isLittleO.def (c := ε * s / 2) (by positivity))
  have hyp : dist y p < r := hyb
  refine ⟨min ρ (r - dist y p), lt_min hρ (by linarith), fun z hz hzy => ?_⟩
  have hz' : dist z y < min ρ (r - dist y p) := hz
  have hzr : z ∈ ball p r := by
    have := dist_triangle z y p
    rw [mem_ball]; linarith [min_le_right ρ (r - dist y p)]
  set V := Q (z - y) with hV
  have hVsplit : Q (z - p) = Q (y - p) + V := by
    rw [hV, ← map_add]; congr 1; abel
  have hnV : ‖V‖ = ‖z - y‖ := Q.norm_map _
  have hzpos : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
  have hdu : |V 0| ≤ ‖z - y‖ := hnV ▸ abs_coord_le_norm V 0
  have hinner : @inner ℝ R2 _ (z - y) (Q.symm w) = s⁻¹ * (-a * V 0 + V 1) := by
    rw [← Q.inner_map_eq_flip, ← hV, hw, real_inner_smul_right]
    simp [pt, PiLp.inner_apply, Fin.sum_univ_two]
    try ring
  have hmem : z ∈ D ↔ g t + V 1 < g (t + V 0) := by
    rw [hch z hzr, hVsplit]
    simp only [PiLp.add_apply, ← ht, hgt]
  have hdist : dist (t + V 0) t < ρ := by
    rw [Real.dist_eq, add_sub_cancel_left]
    have := min_le_left ρ (r - dist y p)
    rw [dist_eq_norm] at hz'
    linarith
  have hTay := hT hdist
  simp only [add_sub_cancel_left, Real.norm_eq_abs, smul_eq_mul] at hTay
  have hTl := (abs_le.mp hTay).1
  have hTu := (abs_le.mp hTay).2
  have hsd : ε * s / 2 * |V 0| ≤ ε * s / 2 * ‖z - y‖ :=
    mul_le_mul_of_nonneg_left hdu (by positivity)
  have hεs : 0 < ε * s * ‖z - y‖ := by positivity
  constructor
  · intro h
    rw [hinner] at h
    have h' : V 1 - a * V 0 ≤ -(ε * s * ‖z - y‖) := by
      have := mul_le_mul_of_nonneg_left h hspos.le
      rw [← mul_assoc, mul_inv_cancel₀ hspos.ne', one_mul] at this
      nlinarith
    rw [hmem]
    nlinarith
  · intro h
    rw [hinner] at h
    have h' : ε * s * ‖z - y‖ ≤ V 1 - a * V 0 := by
      have := mul_le_mul_of_nonneg_left h hspos.le
      rw [mul_left_comm, ← mul_assoc s s⁻¹, mul_inv_cancel₀ hspos.ne', one_mul] at this
      nlinarith
    rw [hmem]
    nlinarith

end LDN0

open MeasureTheory Set

namespace LDN

lemma scal (a h b n M L : ℝ) (hb : |b| ≤ L * |a|) (hn : |n - h| ≤ M * a ^ 2) (hM : 0 ≤ M)
    (hL : 0 ≤ L) :
    |n| / (a ^ 2 + (h + b) ^ 2) ≤ (2 + 2 * L ^ 2) * (|h| / (a ^ 2 + h ^ 2) + M) := by
  have hb2 : b ^ 2 ≤ L ^ 2 * a ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg b) hb
    rw [← sq_abs b, ← sq_abs a]; nlinarith [abs_nonneg a]
  have hS0 : 0 ≤ |h| / (a ^ 2 + h ^ 2) := by positivity
  by_cases hd : a ^ 2 + (h + b) ^ 2 = 0
  · rw [hd, div_zero]; positivity
  have hden : 0 < a ^ 2 + (h + b) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hd)
  have key : a ^ 2 + h ^ 2 ≤ (2 + 2 * L ^ 2) * (a ^ 2 + (h + b) ^ 2) := by
    nlinarith [sq_nonneg (h + 2 * b), sq_nonneg a, sq_nonneg L]
  have hS : 0 < a ^ 2 + h ^ 2 := by
    rcases (eq_or_lt_of_le (by positivity : (0:ℝ) ≤ a ^ 2 + h ^ 2)) with h0 | h0
    · exfalso; have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg h]
      have hh : h = 0 := by nlinarith [sq_nonneg a, sq_nonneg h]
      have : b = 0 := by subst ha; simpa using hb
      apply hd; rw [ha, hh, this]; ring
    · exact h0
  set u := |h| / (a ^ 2 + h ^ 2) with hu
  have huS : u * (a ^ 2 + h ^ 2) = |h| := by rw [hu]; field_simp
  have hn' : |n| ≤ |h| + M * a ^ 2 := by
    have := abs_sub_abs_le_abs_sub n h; linarith
  rw [div_le_iff₀ hden]
  have hK : 0 ≤ (2 + 2 * L ^ 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left key hS0, mul_le_mul_of_nonneg_left key hM,
    sq_nonneg h, mul_nonneg hM (sq_nonneg h)]

lemma atan_int (X0 h r : ℝ) (hr : 0 < r) :
    ∫⁻ t in Icc (-r) r, ENNReal.ofReal (|h| / ((X0 - t) ^ 2 + h ^ 2)) ≤ ENNReal.ofReal Real.pi := by
  by_cases h0 : h = 0
  · simp [h0]
  have hc : 0 < |h| := abs_pos.2 h0
  have hden : ∀ t : ℝ, 0 < (X0 - t) ^ 2 + h ^ 2 := fun t => by positivity
  have hcont : Continuous fun t : ℝ => |h| / ((X0 - t) ^ 2 + h ^ 2) :=
    continuous_const.div (by fun_prop) fun t => (hden t).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc)
    (Filter.Eventually.of_forall fun t => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hd : ∀ t ∈ uIcc (-r) r, HasDerivAt (fun t => Real.arctan ((t - X0) / |h|))
      (|h| / ((X0 - t) ^ 2 + h ^ 2)) t := by
    intro t _
    have h1 := ((hasDerivAt_id t).sub_const X0).div_const |h|
    have h2 := (Real.hasDerivAt_arctan ((t - X0) / |h|)).comp t h1
    refine h2.congr_deriv ?_
    have : h ^ 2 = |h| ^ 2 := (sq_abs h).symm
    rw [this]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  linarith [Real.arctan_lt_pi_div_two ((r - X0) / |h|), Real.neg_pi_div_two_lt_arctan ((-r - X0) / |h|)]

end LDN

open MeasureTheory Set RoughSurfaceScattering

namespace LDN

lemma phi0_eq' (x : R2) : (fun y' => Phi 0 x y') =
    fun y' => (((-(1 / (4 * Real.pi))) * Real.log (‖x - y'‖ ^ 2) : ℝ) : ℂ) := by
  funext y'; simp only [Phi, if_pos rfl, Real.log_pow, one_div, Real.log_inv]; push_cast; ring

lemma kern (x y v : R2) (hxy : x ≠ y) :
    ‖fderiv ℝ (fun y' => Phi 0 x y') y v‖ ≤
      1 / (2 * Real.pi) * |@inner ℝ R2 _ (x - y) v| / ‖x - y‖ ^ 2 := by
  have hne : ‖x - y‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hxy))
  have hN : HasFDerivAt (fun y' : R2 => ‖x - y'‖ ^ 2)
      (2 • (innerSL ℝ) (x - y) ∘SL (-ContinuousLinearMap.id ℝ R2)) y :=
    ((hasFDerivAt_id y).const_sub x).norm_sq
  have hL := (hN.log hne).const_mul (-(1 / (4 * Real.pi)))
  have hC := Complex.ofRealCLM.hasFDerivAt.comp y hL
  rw [phi0_eq']
  have : (fun y' : R2 => (((-(1 / (4 * Real.pi))) * Real.log (‖x - y'‖ ^ 2) : ℝ) : ℂ)) =
      Complex.ofRealCLM ∘ (fun y' => (-(1 / (4 * Real.pi))) * Real.log (‖x - y'‖ ^ 2)) := rfl
  rw [this, hC.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs, innerSL_apply_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply, inner_neg_right, id]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, abs_neg, abs_mul, abs_inv]
  rw [abs_of_pos (by positivity : (0:ℝ) < 1 / (4 * Real.pi)),
    abs_of_pos (by positivity : (0:ℝ) < ‖x - y‖ ^ 2), abs_two]
  have hp : (0:ℝ) < ‖x - y‖ ^ 2 := by positivity
  have hn0 : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxy)
  apply le_of_eq; field_simp; ring

lemma pt0 (a b : ℝ) : pt a b 0 = a := by simp [pt]
lemma pt1 (a b : ℝ) : pt a b 1 = b := by simp [pt]

lemma inner2 (u w : R2) : @inner ℝ R2 _ u w = u 0 * w 0 + u 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma nsq2 (u : R2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]; simp

lemma chart_calc (Q : R2 ≃ₗᵢ[ℝ] R2) (p x : R2) (g : ℝ → ℝ) (t : ℝ) :
    let y := p + Q.symm (pt t (g t))
    @inner ℝ R2 _ (x - y) (LDN0.chartNormal Q p g y) =
      (Real.sqrt (1 + deriv g t ^ 2))⁻¹ * ((Q (x - p) 1 - g t) - deriv g t * (Q (x - p) 0 - t)) ∧
    ‖x - y‖ ^ 2 = (Q (x - p) 0 - t) ^ 2 + (Q (x - p) 1 - g t) ^ 2 := by
  intro y
  have hy : Q (y - p) = pt t (g t) := by simp [y]
  have hxy : x - y = Q.symm (Q (x - p) - pt t (g t)) := by
    simp [y, map_sub]; abel
  constructor
  · unfold LDN0.chartNormal
    rw [hy, pt0, hxy, LinearIsometryEquiv.inner_map_map, inner_smul_right, inner2]
    simp only [PiLp.sub_apply, pt0, pt1]; ring
  · rw [hxy, LinearIsometryEquiv.norm_map, nsq2]; simp only [PiLp.sub_apply, pt0, pt1]

end LDN

open MeasureTheory Set RoughSurfaceScattering Metric

namespace LDN

lemma dom (S : Set R2) (φ : ℝ → R2) (hφ : Continuous φ) (s : Set ℝ) (K : NNReal)
    (hL : LipschitzOnWith K φ s) (hS : S ⊆ φ '' s) :
    (Measure.hausdorffMeasure 1 : Measure R2).restrict S ≤
      Measure.map φ ((K : ENNReal) • volume.restrict s) := by
  rw [Measure.le_iff]; intro A hA
  rw [Measure.restrict_apply hA, Measure.map_apply hφ.measurable hA, Measure.smul_apply,
    Measure.restrict_apply (hφ.measurable hA), smul_eq_mul]
  calc (Measure.hausdorffMeasure 1 : Measure R2) (A ∩ S)
      ≤ (Measure.hausdorffMeasure 1 : Measure R2) (φ '' (φ ⁻¹' A ∩ s)) := by
        apply measure_mono
        rintro y ⟨hyA, hyS⟩
        obtain ⟨t, ht, rfl⟩ := hS hyS
        exact ⟨t, ⟨hyA, ht⟩, rfl⟩
    _ ≤ (K : ENNReal) ^ (1 : ℝ) * (Measure.hausdorffMeasure 1 : Measure ℝ) (φ ⁻¹' A ∩ s) :=
        (hL.mono inter_subset_right).hausdorffMeasure_image_le zero_le_one
    _ = _ := by rw [hausdorffMeasure_real, ENNReal.rpow_one]

lemma tay (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (r M : ℝ) (hM : ∀ s ∈ Icc (-r) r, |deriv (deriv g) s| ≤ M)
    (t u : ℝ) (ht : t ∈ Icc (-r) r) (hu : u ∈ Icc (-r) r) :
    |g u - g t - deriv g t * (u - t)| ≤ M * (u - t) ^ 2 := by
  have hg1 : ContDiff ℝ 1 (deriv g) := hg.deriv' 
  have hd1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv g) := hg1.differentiable (by norm_num)
  have hsub : uIcc t u ⊆ Icc (-r) r := Set.uIcc_subset_Icc ht hu
  have hgd : ∀ s ∈ uIcc t u, |deriv g s - deriv g t| ≤ M * |u - t| := by
    intro s hs
    have := (convex_Icc (-r) r).norm_image_sub_le_of_norm_deriv_le (f := deriv g)
      (fun x _ => hd2 x) (fun x hx => by rw [Real.norm_eq_abs]; exact hM x hx) ht (hsub hs)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans (hM t ht)))
    rcases le_total t u with h | h
    · rw [uIcc_of_le h] at hs; rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith)]; linarith [hs.2]
    · rw [uIcc_of_ge h] at hs; rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith)]; linarith [hs.1]
  have := (convex_uIcc t u).norm_image_sub_le_of_norm_deriv_le (f := fun s => g s - deriv g t * s)
    (fun x _ => (hd1 x).sub ((differentiableAt_id).const_mul _))
    (fun x hx => by
      have hD : HasDerivAt (fun s => g s - deriv g t * s) (deriv g x - deriv g t) x :=
        ((hd1 x).hasDerivAt.sub ((hasDerivAt_id x).const_mul (deriv g t))).congr_deriv (by simp)
      rw [hD.deriv, Real.norm_eq_abs]; exact hgd x hx)
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  calc |g u - g t - deriv g t * (u - t)| = |g u - deriv g t * u - (g t - deriv g t * t)| := by ring_nf
    _ ≤ M * |u - t| * |u - t| := this
    _ = M * (u - t) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

lemma nrm_le (D : Set R2) (y : R2) : ‖outwardNormal D y‖ ≤ 1 := by
  unfold outwardNormal; split_ifs with h
  · exact h.choose_spec.1.le
  · simp

lemma normal_eq (lam : ℝ) (D : Set R2) (hDo : IsOpen D) (p : R2) (Q : R2 ≃ₗᵢ[ℝ] R2) (r : ℝ)
    (g : ℝ → ℝ) (hg : IsC2Lambda lam g)
    (hch : ∀ x ∈ ball p r, (x ∈ D ↔ (Q (x - p)) 1 < g ((Q (x - p)) 0)))
    (y : R2) (hy : y ∈ frontier D) (hyb : y ∈ ball p r) :
    outwardNormal D y = LDN0.chartNormal Q p g y := by
  have hN := LDN0.chart_isOutwardNormal lam D hDo p Q r g hg hch y hy hyb
  have hex : ∃ ν, IsOutwardNormal D y ν := ⟨_, hN⟩
  unfold outwardNormal; rw [dif_pos hex]
  exact LDN0.isOutwardNormal_unique D y _ _ hex.choose_spec hN

lemma pt_eq (a b : ℝ) : pt a b = a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [pt]

lemma pt_coords (q : R2) : pt (q 0) (q 1) = q := by
  ext i; fin_cases i <;> simp [pt]

lemma phi_lip (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (g : ℝ → ℝ) (r L : ℝ) (hL0 : 0 ≤ L)
    (hgL : ∀ a ∈ Icc (-r) r, ∀ b ∈ Icc (-r) r, |g a - g b| ≤ L * |a - b|) :
    LipschitzOnWith (Real.toNNReal (1 + L)) (fun t => p + Q.symm (pt t (g t))) (Icc (-r) r) := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  rw [Real.coe_toNNReal _ (by linarith), dist_eq_norm, Real.dist_eq]
  have e : p + Q.symm (pt a (g a)) - (p + Q.symm (pt b (g b))) =
      Q.symm (pt a (g a) - pt b (g b)) := by rw [map_sub]; abel
  rw [e, LinearIsometryEquiv.norm_map]
  have h2 : ‖pt a (g a) - pt b (g b)‖ ^ 2 ≤ ((1 + L) * |a - b|) ^ 2 := by
    rw [nsq2]; simp only [PiLp.sub_apply, pt0, pt1]
    have h3 : (g a - g b) ^ 2 ≤ (L * |a - b|) ^ 2 := by
      rw [← sq_abs (g a - g b)]; exact pow_le_pow_left₀ (abs_nonneg _) (hgL a ha b hb) 2
    nlinarith [sq_abs (a - b), abs_nonneg (a - b), mul_nonneg hL0 (sq_nonneg |a - b|)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

lemma chart_bound (lam : ℝ) (D : Set R2) (hDo : IsOpen D) (p : R2) (Q : R2 ≃ₗᵢ[ℝ] R2) (r : ℝ)
    (hr : 0 < r) (g : ℝ → ℝ) (hg : IsC2Lambda lam g)
    (hch : ∀ x ∈ ball p r, (x ∈ D ↔ (Q (x - p)) 1 < g ((Q (x - p)) 0)))
    (hfin : (Measure.hausdorffMeasure 1 : Measure R2) (frontier D) ≠ ⊤) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ D, x ∈ ball p (r / 2) →
      ∫⁻ y in frontier D, ENNReal.ofReal ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D y)‖
        ∂(Measure.hausdorffMeasure 1 : Measure R2) ≤ ENNReal.ofReal K := by
  have hd1 : Continuous (deriv g) := hg.1.continuous_deriv (by norm_num)
  have hg1 : ContDiff ℝ 1 (deriv g) := hg.1.deriv'
  have hd2 : Continuous (deriv (deriv g)) := hg1.continuous_deriv (by norm_num)
  obtain ⟨L0, hL0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-r) r) hd1.continuousOn
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-r) r) hd2.continuousOn
  set L := max L0 0 with hLdef
  set M := max M0 0 with hMdef
  have hL : 0 ≤ L := le_max_right _ _
  have hM : 0 ≤ M := le_max_right _ _
  have hMb : ∀ s ∈ Icc (-r) r, |deriv (deriv g) s| ≤ M := fun s hs =>
    (Real.norm_eq_abs _ ▸ hM0 s hs).trans (le_max_left _ _)
  have hgL : ∀ a ∈ Icc (-r) r, ∀ b ∈ Icc (-r) r, |g a - g b| ≤ L * |a - b| := by
    intro a ha b hb
    have := (convex_Icc (-r) r).norm_image_sub_le_of_norm_deriv_le (f := g) (C := L)
      (fun x _ => hg.1.differentiable (by norm_num) x)
      (fun x hx => (hL0 x hx).trans (le_max_left _ _)) hb ha
    simpa [Real.norm_eq_abs] using this
  set K1 := 2 + 2 * L ^ 2 with hK1
  have hK1p : 0 ≤ K1 := by positivity
  set H := ((Measure.hausdorffMeasure 1 : Measure R2) (frontier D)).toReal with hH
  have hHp : 0 ≤ H := ENNReal.toReal_nonneg
  refine ⟨(1 + L) * (K1 * Real.pi + K1 * M * (2 * r)) + 1 / (Real.pi * r) * H, by positivity, ?_⟩
  intro x hxD hxb
  set φ : ℝ → R2 := fun t => p + Q.symm (pt t (g t)) with hφ
  have hφc : Continuous φ := by
    simp only [hφ, pt_eq]; have := hg.1.continuous; fun_prop
  have hxF : x ∉ frontier D := fun h => by rw [hDo.frontier_eq] at h; exact h.2 hxD
  have hsplit : frontier D ⊆ (frontier D ∩ ball p r) ∪ (frontier D \ ball p r) := fun y hy => by
    by_cases h : y ∈ ball p r
    exacts [Or.inl ⟨hy, h⟩, Or.inr ⟨hy, h⟩]
  -- far part
  have hfar : ∫⁻ y in frontier D \ ball p r,
      ENNReal.ofReal ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D y)‖
        ∂(Measure.hausdorffMeasure 1 : Measure R2) ≤ ENNReal.ofReal (1 / (Real.pi * r) * H) := by
    calc _ ≤ ∫⁻ y in frontier D \ ball p r, ENNReal.ofReal (1 / (Real.pi * r))
          ∂(Measure.hausdorffMeasure 1 : Measure R2) := by
          refine setLIntegral_mono' (isClosed_frontier.measurableSet.diff measurableSet_ball)
            fun y hy => ?_
          apply ENNReal.ofReal_le_ofReal
          have hyx : x ≠ y := fun h => hxF (h ▸ hy.1)
          have hd : r / 2 ≤ ‖x - y‖ := by
            have h1 : r ≤ dist y p := not_lt.1 hy.2
            have h2 : dist x p < r / 2 := hxb
            rw [← dist_eq_norm]; linarith [dist_triangle y x p, dist_comm x y]
          refine (kern x y _ hyx).trans ?_
          have hi : |@inner ℝ R2 _ (x - y) (outwardNormal D y)| ≤ ‖x - y‖ :=
            (abs_real_inner_le_norm _ _).trans
              (by simpa using mul_le_mul_of_nonneg_left (nrm_le D y) (norm_nonneg (x - y)))
          have hpos : 0 < ‖x - y‖ := by linarith
          rw [div_le_iff₀ (by positivity)]
          have e : 1 / (Real.pi * r) * ‖x - y‖ ^ 2 =
              1 / (2 * Real.pi) * (‖x - y‖ * (2 * ‖x - y‖ / r)) := by field_simp
          have h1 : 1 ≤ 2 * ‖x - y‖ / r := by rw [le_div_iff₀ hr]; linarith
          rw [e]; gcongr
          calc _ ≤ ‖x - y‖ := hi
            _ = ‖x - y‖ * 1 := (mul_one _).symm
            _ ≤ _ := by gcongr
      _ = ENNReal.ofReal (1 / (Real.pi * r)) *
          (Measure.hausdorffMeasure 1 : Measure R2) (frontier D \ ball p r) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (1 / (Real.pi * r)) *
          (Measure.hausdorffMeasure 1 : Measure R2) (frontier D) := by gcongr; exact sdiff_subset
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity), hH, ENNReal.ofReal_toReal hfin]
  -- near part
  have hS : frontier D ∩ ball p r ⊆ φ '' Icc (-r) r := by
    rintro y ⟨hy, hyb⟩
    have hgr := LDN0.chart_on_graph D hDo p Q r g hg.1.continuous hch y hy hyb
    have h0 : |(Q (y - p)) 0| < r := by
      have := LDN0.abs_coord_le_norm (Q (y - p)) 0
      rw [Q.norm_map, ← dist_eq_norm] at this
      exact lt_of_le_of_lt this hyb
    refine ⟨(Q (y - p)) 0, ⟨by linarith [neg_abs_le ((Q (y - p)) 0)],
      by linarith [le_abs_self ((Q (y - p)) 0)]⟩, ?_⟩
    simp only [hφ, ← hgr, pt_coords, LinearIsometryEquiv.symm_apply_apply]
    abel
  have hdom := dom _ φ hφc _ _ (phi_lip Q p g r L hL hgL) hS
  set X := Q (x - p) with hX
  have hX0 : X 0 ∈ Icc (-r) r := by
    have := LDN0.abs_coord_le_norm X 0
    rw [hX, Q.norm_map, ← dist_eq_norm] at this
    have h2 : dist x p < r / 2 := hxb
    constructor <;> linarith [neg_abs_le (X 0), le_abs_self (X 0)]
  set h := X 1 - g (X 0) with hh
  set B : R2 → ENNReal := fun y => ENNReal.ofReal
    (1 / (2 * Real.pi) * |@inner ℝ R2 _ (x - y) (LDN0.chartNormal Q p g y)| / ‖x - y‖ ^ 2) with hB
  have hpt : ∀ t ∈ Icc (-r) r, B (φ t) ≤
      ENNReal.ofReal K1 * ENNReal.ofReal (|h| / ((X 0 - t) ^ 2 + h ^ 2)) + ENNReal.ofReal (K1 * M) := by
    intro t ht
    rw [← ENNReal.ofReal_mul hK1p, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hc := chart_calc Q p x g t
    dsimp only at hc
    obtain ⟨hi, hn⟩ := hc
    simp only [hφ]
    rw [hi, hn, ← hX]
    set n := (X 1 - g t) - deriv g t * (X 0 - t) with hnd
    have hsc := scal (X 0 - t) h (g (X 0) - g t) n M L (hgL _ hX0 _ ht)
      (by rw [show n - h = g (X 0) - g t - deriv g t * (X 0 - t) by rw [hnd, hh]; ring]
          exact tay g hg.1 r M hMb t (X 0) ht hX0) hM hL
    rw [show h + (g (X 0) - g t) = X 1 - g t by rw [hh]; ring] at hsc
    have hs1 : |(Real.sqrt (1 + deriv g t ^ 2))⁻¹| ≤ 1 := by
      rw [abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (deriv g t)]))
    have hp1 : 1 / (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
    calc 1 / (2 * Real.pi) * |(Real.sqrt (1 + deriv g t ^ 2))⁻¹ * n| /
          ((X 0 - t) ^ 2 + (X 1 - g t) ^ 2)
        ≤ |n| / ((X 0 - t) ^ 2 + (X 1 - g t) ^ 2) := by
          gcongr
          rw [abs_mul]
          calc 1 / (2 * Real.pi) * (|(Real.sqrt (1 + deriv g t ^ 2))⁻¹| * |n|) ≤ 1 * (1 * |n|) := by
                gcongr
            _ = |n| := by ring
      _ ≤ K1 * (|h| / ((X 0 - t) ^ 2 + h ^ 2) + M) := hsc
      _ = _ := by ring
  have hnear : ∫⁻ y in frontier D ∩ ball p r,
      ENNReal.ofReal ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D y)‖
        ∂(Measure.hausdorffMeasure 1 : Measure R2) ≤
        ENNReal.ofReal ((1 + L) * (K1 * Real.pi + K1 * M * (2 * r))) := by
    calc _ ≤ ∫⁻ y in frontier D ∩ ball p r, B y ∂(Measure.hausdorffMeasure 1 : Measure R2) := by
          refine setLIntegral_mono' (isClosed_frontier.measurableSet.inter measurableSet_ball)
            fun y hy => ?_
          apply ENNReal.ofReal_le_ofReal
          have hyx : x ≠ y := fun h => hxF (h ▸ hy.1)
          rw [normal_eq lam D hDo p Q r g hg hch y hy.1 hy.2]
          exact kern x y _ hyx
      _ ≤ ∫⁻ y, B y ∂(Measure.map φ (((Real.toNNReal (1 + L) : NNReal) : ENNReal) •
            volume.restrict (Icc (-r) r))) := lintegral_mono' hdom le_rfl
      _ ≤ ∫⁻ t, B (φ t) ∂(((Real.toNNReal (1 + L) : NNReal) : ENNReal) •
            volume.restrict (Icc (-r) r)) := lintegral_map_le _ _
      _ = ((Real.toNNReal (1 + L) : NNReal) : ENNReal) * ∫⁻ t in Icc (-r) r, B (φ t) :=
          lintegral_smul_measure _ _
      _ ≤ ((Real.toNNReal (1 + L) : NNReal) : ENNReal) * ∫⁻ t in Icc (-r) r,
            (ENNReal.ofReal K1 * ENNReal.ofReal (|h| / ((X 0 - t) ^ 2 + h ^ 2)) +
              ENNReal.ofReal (K1 * M)) := by
          exact mul_le_mul_right (setLIntegral_mono' measurableSet_Icc hpt) _
      _ = ENNReal.ofReal (1 + L) * (ENNReal.ofReal K1 * (∫⁻ t in Icc (-r) r,
            ENNReal.ofReal (|h| / ((X 0 - t) ^ 2 + h ^ 2))) +
            ENNReal.ofReal (K1 * M) * ENNReal.ofReal (2 * r)) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const, Real.volume_Icc, show r - -r = 2 * r by ring]
          rfl
      _ ≤ ENNReal.ofReal (1 + L) * (ENNReal.ofReal K1 * ENNReal.ofReal Real.pi +
            ENNReal.ofReal (K1 * M) * ENNReal.ofReal (2 * r)) := by
          gcongr; exact atan_int (X 0) h r hr
      _ = _ := by
          rw [← ENNReal.ofReal_mul hK1p, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by linarith)]
  calc _ ≤ ∫⁻ y in (frontier D ∩ ball p r) ∪ (frontier D \ ball p r),
        ENNReal.ofReal ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D y)‖
          ∂(Measure.hausdorffMeasure 1 : Measure R2) := lintegral_mono_set hsplit
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ _ := add_le_add hnear hfar
    _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm

end LDN


open MeasureTheory Set Metric
open RoughSurfaceScattering

theorem solution (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (D0 : Set R2) (hD0 : IsC2LambdaDomain lam D0) :
    ∃ r0 > (0 : ℝ), ∃ K0 : ℝ, ∀ x ∈ D0, Metric.infDist x (frontier D0) < r0 →
      ∫ y, ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D0 y)‖
        ∂((Measure.hausdorffMeasure 1 : Measure R2).restrict (frontier D0)) ≤ K0 := by
  have hfin := frontier_hausdorff_finite lam D0 hD0
  have hcpt : IsCompact (frontier D0) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hD0.2.2.1.closure.subset frontier_subset_closure)
  have hloc : ∀ p : frontier D0, ∃ r > (0 : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ D0, x ∈ ball (p : R2) (r / 2) →
      ∫⁻ y in frontier D0, ENNReal.ofReal ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D0 y)‖
        ∂(Measure.hausdorffMeasure 1 : Measure R2) ≤ ENNReal.ofReal K := by
    intro p
    obtain ⟨Q, r, g, hr, hg, hch⟩ := hD0.2.2.2 p p.2
    obtain ⟨K, hK, hb⟩ := LDN.chart_bound lam D0 hD0.1 p Q r hr g hg hch hfin
    exact ⟨r, hr, K, hK, hb⟩
  choose r hr K hK hb using hloc
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover (fun p : frontier D0 => ball (p : R2) (r p / 2))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (by linarith [hr ⟨y, hy⟩])⟩)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hcpt
    (c := fun i : t => ball ((i : frontier D0) : R2) (r i / 2)) (fun _ => isOpen_ball)
    (by
      intro y hy
      obtain ⟨i, hi, hy'⟩ := mem_iUnion₂.1 (ht hy)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hy'⟩)
  have hKs : 0 ≤ ∑ i ∈ t, K i := Finset.sum_nonneg fun i _ => hK i
  refine ⟨δ, hδ, ∑ i ∈ t, K i, ?_⟩
  intro x hx hxd
  by_cases hI : Integrable (fun y => ‖fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D0 y)‖)
      ((Measure.hausdorffMeasure 1 : Measure R2).restrict (frontier D0))
  swap
  · rw [integral_undef hI]; exact hKs
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => norm_nonneg _)
    hI.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal hKs
  by_cases hne : (frontier D0).Nonempty
  · obtain ⟨z, hz, hzx⟩ := (infDist_lt_iff hne).1 hxd
    obtain ⟨i, hi⟩ := hleb z hz
    have hxi : x ∈ ball ((i : frontier D0) : R2) (r i / 2) := hi (by rw [mem_ball]; exact hzx)
    refine (hb i x hx hxi).trans (ENNReal.ofReal_le_ofReal ?_)
    exact Finset.single_le_sum (f := K) (fun j _ => hK j) i.2
  · rw [not_nonempty_iff_eq_empty] at hne
    have h0 : (Measure.hausdorffMeasure 1 : Measure R2).restrict (frontier D0) = 0 := by
      rw [hne, Measure.restrict_empty]
    rw [h0, lintegral_zero_measure]; exact zero_le
