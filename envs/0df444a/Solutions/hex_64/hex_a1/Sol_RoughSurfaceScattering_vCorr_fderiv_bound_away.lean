-- Prove2me | solution 1 for RoughSurfaceScattering.vCorr_fderiv_bound_away
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T08:24:13.036483+00:00
-- url     : https://prove2.me/submissions/97ee1042-095b-44f0-9916-0f05d540d811

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_04.hex_6c.Thm_RoughSurfaceScattering_frontier_hausdorff_finite
import Theorems.hex_bc.hex_21.Thm_RoughSurfaceScattering_dipole_pair_frontier_bound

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

open MeasureTheory Set Filter Topology

namespace ARC
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma chord_le (S : Set E) (hS : IsPreconnected S) (a b : E) (ha : a ∈ S) (hb : b ∈ S) :
    ENNReal.ofReal ‖b - a‖ ≤ (Measure.hausdorffMeasure 1 : Measure E) S := by
  by_cases hab : a = b
  · simp [hab]
  have hn : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hab))
  set u : E := ‖b - a‖⁻¹ • (b - a) with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  set π : E → ℝ := fun v => @inner ℝ E _ u v with hπ
  have hL : LipschitzWith 1 π := by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    simp only [hπ, Real.dist_eq, ← inner_sub_right, NNReal.coe_one, one_mul, dist_eq_norm]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hu1, one_mul]
  have himg := hL.hausdorffMeasure_image_le (s := S) (d := 1) zero_le_one
  have hconn : IsPreconnected (π '' S) := hS.image _ hL.continuous.continuousOn
  have hsub : Icc (π a) (π b) ⊆ π '' S :=
    hconn.Icc_subset (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  have hpb : π b - π a = ‖b - a‖ := by
    simp only [hπ, ← inner_sub_right, hu, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
    rw [← inner_sub_right, real_inner_self_eq_norm_sq]
  calc ENNReal.ofReal ‖b - a‖ = volume (Icc (π a) (π b)) := by rw [Real.volume_Icc, hpb]
    _ ≤ (Measure.hausdorffMeasure 1 : Measure ℝ) (π '' S) := by
        rw [hausdorffMeasure_real]; exact measure_mono hsub
    _ ≤ _ := by simpa using himg

lemma piece_le (γ : ℝ → E) (s t : ℝ) (C : NNReal) (hγ : LipschitzOnWith C γ (Icc s t)) :
    (Measure.hausdorffMeasure 1 : Measure E) (γ '' Icc s t) ≤ C * ENNReal.ofReal (t - s) := by
  have := hγ.hausdorffMeasure_image_le (d := 1) zero_le_one
  rwa [hausdorffMeasure_real, Real.volume_Icc, ENNReal.rpow_one] at this

lemma H1_single (x : E) : (Measure.hausdorffMeasure 1 : Measure E) {x} = 0 := by
  have := piece_le (fun _ : ℝ => x) 0 0 0 (LipschitzWith.const x).lipschitzOnWith
  simpa using this

lemma lip_bd (γ : ℝ → E) (hd : Differentiable ℝ γ) (s t K : ℝ) (hst : s ≤ t)
    (hK : ∀ u ∈ Icc s t, ‖deriv γ u‖ ≤ K) :
    (Measure.hausdorffMeasure 1 : Measure E) (γ '' Icc s t) ≤ ENNReal.ofReal (K * (t - s)) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK s ⟨le_rfl, hst⟩)
  have hL : LipschitzOnWith (Real.toNNReal K) γ (Icc s t) :=
    (convex_Icc s t).lipschitzOnWith_of_nnnorm_deriv_le (fun x _ => hd x) (fun x hx => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hK0]; exact hK x hx)
  refine (piece_le γ s t _ hL).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hK0]; rfl

lemma add_piece (γ : ℝ → E) (hc : Continuous γ) (hinj : Function.Injective γ) (c s t : ℝ)
    (hcs : c ≤ s) (hst : s ≤ t) :
    (Measure.hausdorffMeasure 1 : Measure E) (γ '' Icc c t) =
      (Measure.hausdorffMeasure 1 : Measure E) (γ '' Icc c s) +
        (Measure.hausdorffMeasure 1 : Measure E) (γ '' Icc s t) := by
  have hB : MeasurableSet (γ '' Icc s t) := (isCompact_Icc.image hc).isClosed.measurableSet
  have h := measure_union_add_inter (μ := (Measure.hausdorffMeasure 1 : Measure E))
    (γ '' Icc c s) hB
  rw [← image_inter hinj, Icc_inter_Icc, max_eq_right hcs, min_eq_left hst, Icc_self,
    image_singleton, H1_single, add_zero, ← image_union, Icc_union_Icc_eq_Icc hcs hst] at h
  exact h

lemma fin_piece (γ : ℝ → E) (hγ : ContDiff ℝ 1 γ) (s t : ℝ) :
    (Measure.hausdorffMeasure 1 : Measure E) (γ '' Icc s t) ≠ ⊤ := by
  rcases lt_or_ge t s with h | h
  · rw [Icc_eq_empty_of_lt h, image_empty, measure_empty]; exact ENNReal.zero_ne_top
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc s t)
    (hγ.continuous_deriv le_rfl).continuousOn
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lip_bd γ (hγ.differentiable one_ne_zero) s t K h hK)

theorem arc_len (γ : ℝ → E) (hγ : ContDiff ℝ 1 γ) (hinj : Function.Injective γ) (c d : ℝ)
    (hcd : c ≤ d) :
    (Measure.hausdorffMeasure 1 : Measure E) (γ '' Icc c d) =
      ENNReal.ofReal (∫ t in c..d, ‖deriv γ t‖) := by
  have hd : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  have hdc : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  set L : ℝ → ℝ := fun s => ((Measure.hausdorffMeasure 1 : Measure E) (γ '' Icc c s)).toReal
    with hLdef
  set A : ℝ → ℝ := fun s => ∫ t in c..s, ‖deriv γ t‖ with hA
  have hdiff : ∀ s t, c ≤ s → s ≤ t →
      L t - L s = ((Measure.hausdorffMeasure 1 : Measure E) (γ '' Icc s t)).toReal := by
    intro s t hcs hst
    simp only [hLdef]
    rw [add_piece γ hd.continuous hinj c s t hcs hst,
      ENNReal.toReal_add (fin_piece γ hγ c s) (fin_piece γ hγ s t)]
    ring
  -- right derivative of L
  have hLd : ∀ s, c ≤ s → HasDerivWithinAt L ‖deriv γ s‖ (Ici s) s := by
    intro s hcs
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuous_iff.1 hdc s (ε / 2) (by linarith)
    refine ⟨δ, hδ, fun t ht htd => ?_⟩
    have hts : s < t := lt_of_le_of_ne ht.1 (Ne.symm ht.2)
    have hbd : ∀ u ∈ Icc s t, ‖deriv γ u - deriv γ s‖ ≤ ε / 2 := by
      intro u hu
      have : dist u s < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
        rw [Real.dist_eq, abs_of_pos (by linarith)] at htd; linarith [hu.2]
      exact (le_of_lt (by simpa [dist_eq_norm] using hδc u this))
    have hup := lip_bd γ hd s t (‖deriv γ s‖ + ε / 2) hts.le (fun u hu => by
      have := norm_le_insert' (deriv γ u) (deriv γ s)
      linarith [hbd u hu, norm_sub_norm_le (deriv γ u) (deriv γ s)])
    have hmvt := (convex_Icc s t).norm_image_sub_le_of_norm_deriv_le
      (f := fun u => γ u - u • deriv γ s) (C := ε / 2)
      (fun x _ => (hd x).sub (differentiableAt_id.smul_const _))
      (fun x hx => by
        have hD : HasDerivAt (fun u => γ u - u • deriv γ s) (deriv γ x - deriv γ s) x := by
          exact ((hd x).hasDerivAt.sub ((hasDerivAt_id x).smul_const (deriv γ s))).congr_deriv
            (by simp)
        rw [hD.deriv]; exact hbd x hx)
      ⟨le_rfl, hts.le⟩ ⟨hts.le, le_rfl⟩
    have hlow := chord_le (γ '' Icc s t) (isPreconnected_Icc.image _ hd.continuous.continuousOn)
      (γ s) (γ t) (mem_image_of_mem _ ⟨le_rfl, hts.le⟩) (mem_image_of_mem _ ⟨hts.le, le_rfl⟩)
    have hfin := fin_piece γ hγ s t
    set H := ((Measure.hausdorffMeasure 1 : Measure E) (γ '' Icc s t)).toReal with hH
    have hH1 : H ≤ (‖deriv γ s‖ + ε / 2) * (t - s) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hup
    have hH2 : ‖γ t - γ s‖ ≤ H := by
      rw [hH, ← ENNReal.ofReal_le_iff_le_toReal hfin]; exact hlow
    have hchord : (‖deriv γ s‖ - ε / 2) * (t - s) ≤ ‖γ t - γ s‖ := by
      have e : γ t - γ s = (γ t - t • deriv γ s - (γ s - s • deriv γ s)) + (t - s) • deriv γ s := by
        rw [sub_smul]; abel
      have h1 := norm_sub_norm_le ((t - s) • deriv γ s) (-(γ t - t • deriv γ s - (γ s - s • deriv γ s)))
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
      have h2 : (t - s) • deriv γ s - -(γ t - t • deriv γ s - (γ s - s • deriv γ s)) = γ t - γ s := by
        rw [e]; abel
      rw [h2] at h1
      have h3 : ‖t - s‖ = t - s := by rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
      rw [h3] at hmvt
      nlinarith
    rw [slope_def_module, hdiff s t hcs hts.le, ← hH, smul_eq_mul, Real.dist_eq]
    have hp : 0 < t - s := by linarith
    have hq : (t - s)⁻¹ * H * (t - s) = H := by field_simp
    rw [abs_lt]; constructor <;> nlinarith [hq, hH1, hH2, hchord]
  have hAd : ∀ s, HasDerivWithinAt A ‖deriv γ s‖ (Ici s) s := fun s =>
    (hdc.norm.integral_hasStrictDerivAt c s).hasDerivAt.hasDerivWithinAt
  -- continuity of L on Icc c d
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc c d) hdc.continuousOn
  have hLc : ContinuousOn L (Icc c d) := by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c ⟨le_rfl, hcd⟩)
    have hlip : LipschitzOnWith (Real.toNNReal M) L (Icc c d) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.coe_toNNReal _ hM0]
      wlog hxy : x ≤ y generalizing x y
      · rw [dist_comm, dist_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (L x), hdiff x y hx.1 hxy,
        abs_of_nonneg ENNReal.toReal_nonneg, abs_sub_comm, abs_of_nonneg (by linarith)]
      exact ENNReal.toReal_le_of_le_ofReal (by nlinarith) (lip_bd γ hd x y M hxy
        (fun u hu => hM u ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩))
    exact hlip.continuousOn
  have hAc : ContinuousOn A (Icc c d) :=
    fun x _ => (hdc.norm.integral_hasStrictDerivAt c x).hasDerivAt.continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero (f := fun s => L s - A s) (hLc.sub hAc)
    (fun s hs => by
      have := (hLd s hs.1).sub (hAd s); rw [sub_self] at this; exact this) d ⟨hcd, le_rfl⟩
  have hLc0 : L c = 0 := by
    simp only [hLdef, Icc_self, image_singleton, H1_single, ENNReal.toReal_zero]
  have hAc0 : A c = 0 := by simp [hA]
  simp only [hLc0, hAc0, sub_zero] at hconst
  rw [← ENNReal.ofReal_toReal (fin_piece γ hγ c d)]
  congr 1
  have := sub_eq_zero.1 hconst
  exact this

end ARC

open MeasureTheory Set Filter Topology RoughSurfaceScattering

namespace ARC

theorem meas_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] (γ : ℝ → E) (hγ : ContDiff ℝ 1 γ) (hinj : Function.Injective γ)
    (π : E → ℝ) (hπ : Continuous π) (hπγ : ∀ t, π (γ t) = t) (a b : ℝ) :
    (Measure.hausdorffMeasure 1 : Measure E).restrict (γ '' Icc a b) =
      Measure.map γ ((volume.restrict (Icc a b)).withDensity
        (fun t => ENNReal.ofReal ‖deriv γ t‖)) := by
  set μ1 := (Measure.hausdorffMeasure 1 : Measure E).restrict (γ '' Icc a b) with hμ1
  have hc : Continuous γ := hγ.continuous
  haveI : IsFiniteMeasure μ1 := isFiniteMeasure_restrict.2 (fin_piece γ hγ a b)
  have hS : MeasurableSet (γ '' Icc a b) := (isCompact_Icc.image hc).isClosed.measurableSet
  have hpush : Measure.map π μ1 = (volume.restrict (Icc a b)).withDensity
      (fun t => ENNReal.ofReal ‖deriv γ t‖) := by
    apply Measure.ext_of_Icc
    intro c d _
    rw [Measure.map_apply hπ.measurable measurableSet_Icc,
      Measure.restrict_apply (hπ.measurable measurableSet_Icc),
      withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
    have hset : π ⁻¹' Icc c d ∩ γ '' Icc a b = γ '' (Icc c d ∩ Icc a b) := by
      ext y; constructor
      · rintro ⟨hy1, t, ht, rfl⟩
        exact ⟨t, ⟨by simpa [hπγ] using hy1, ht⟩, rfl⟩
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        exact ⟨by simpa [hπγ] using ht1, t, ht2, rfl⟩
    rw [hset, Icc_inter_Icc]
    rcases le_or_gt (max c a) (min d b) with h | h
    · rw [arc_len γ hγ hinj _ _ h, intervalIntegral.integral_of_le h,
        ← integral_Icc_eq_integral_Ioc,
        ofReal_integral_eq_lintegral_ofReal
          ((hγ.continuous_deriv le_rfl).norm.integrableOn_Icc)
          (ae_of_all _ fun _ => norm_nonneg _)]
    · rw [Icc_eq_empty_of_lt h]; simp
  calc μ1 = Measure.map (γ ∘ π) μ1 := by
        rw [Measure.map_congr (g := id) ?_, Measure.map_id]
        rw [Filter.EventuallyEq, hμ1, ae_restrict_iff' hS]
        exact ae_of_all _ fun y ⟨t, _, ht⟩ => by rw [← ht]; simp [hπγ]
    _ = Measure.map γ (Measure.map π μ1) := (Measure.map_map hc.measurable hπ.measurable).symm
    _ = _ := by rw [hpush]

/-- The graph chart curve. -/
noncomputable def gcur (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (g : ℝ → ℝ) (t : ℝ) : R2 :=
  p + Q.symm (pt t (g t))

lemma gcur_hasDeriv (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (g : ℝ → ℝ) (hg : Differentiable ℝ g) (t : ℝ) :
    HasDerivAt (gcur Q p g) (Q.symm (pt 1 (deriv g t))) t := by
  have h1 : HasDerivAt (fun t => pt t (g t)) (pt 1 (deriv g t)) t := by
    simp only [LDN.pt_eq]
    have := ((hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      ((hg t).hasDerivAt.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    simp only [one_smul] at this ⊢
    exact this
  have h2 := (Q.symm.toContinuousLinearEquiv : R2 →L[ℝ] R2).hasFDerivAt.comp_hasDerivAt t h1
  exact (h2.const_add p).congr_deriv rfl

lemma gcur_cd (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (gcur Q p g) := by
  have e : gcur Q p g = fun t => p + (Q.symm.toContinuousLinearEquiv : R2 →L[ℝ] R2)
      (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + g t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    funext t; simp [gcur, LDN.pt_eq]
  rw [e]
  exact contDiff_const.add ((ContinuousLinearMap.contDiff _).comp
    ((contDiff_id.smul contDiff_const).add (hg.smul contDiff_const)))

lemma gcur_coord (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (g : ℝ → ℝ) (t : ℝ) :
    (Q (gcur Q p g t - p)) 0 = t := by
  simp [gcur, LDN.pt0]

lemma norm_deriv_gcur (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (g : ℝ → ℝ) (hg : Differentiable ℝ g) (t : ℝ) :
    ‖deriv (gcur Q p g) t‖ = Real.sqrt (1 + deriv g t ^ 2) := by
  rw [(gcur_hasDeriv Q p g hg t).deriv, LinearIsometryEquiv.norm_map,
    ← Real.sqrt_sq (norm_nonneg _), LDN.nsq2, LDN.pt0, LDN.pt1, one_pow]

theorem chart_meas (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (a b : ℝ) :
    (Measure.hausdorffMeasure 1 : Measure R2).restrict (gcur Q p g '' Icc a b) =
      Measure.map (gcur Q p g) ((volume.restrict (Icc a b)).withDensity
        (fun t => ENNReal.ofReal (Real.sqrt (1 + deriv g t ^ 2)))) := by
  have hinj : Function.Injective (gcur Q p g) := fun s t h => by
    have h1 := gcur_coord Q p g s
    have h2 := gcur_coord Q p g t
    rw [h] at h1; linarith
  rw [meas_eq (gcur Q p g) (gcur_cd Q p g hg) hinj (fun y => (Q (y - p)) 0)
    (LDN0.continuous_coord Q p 0) (gcur_coord Q p g) a b]
  congr 2; funext t
  rw [norm_deriv_gcur Q p g (hg.differentiable one_ne_zero)]

end ARC

open MeasureTheory Set Filter Topology

namespace DIV

noncomputable def d1 (F : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := fderiv ℝ F x (1, 0)
noncomputable def d2 (F : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := fderiv ℝ F x (0, 1)

lemma out_abs {u T : ℝ} (hu : u ∉ Icc (-T) T) : T < |u| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hu
  rcases hu with h | h
  · exact lt_of_lt_of_le (by linarith) (neg_le_abs u)
  · exact lt_of_lt_of_le h (le_abs_self u)

lemma int_of_vanish (f : ℝ → ℝ) (hf : Continuous f) (T : ℝ) (h : ∀ u, T < |u| → f u = 0) :
    Integrable f :=
  hf.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc fun u hu => h u (out_abs hu))

lemma int2_of_vanish (f : ℝ × ℝ → ℝ) (hf : Continuous f) (T : ℝ)
    (h : ∀ x : ℝ × ℝ, T < |x.1| ∨ T < |x.2| → f x = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc) fun x hx => by
      apply h
      rw [mem_prod, not_and_or] at hx
      rcases hx with h1 | h1
      · exact Or.inl (out_abs h1)
      · exact Or.inr (out_abs h1))

variable {F : ℝ × ℝ → ℝ}

lemma box (hc : HasCompactSupport F) :
    ∃ R > 0, ∀ x : ℝ × ℝ, R < |x.1| ∨ R < |x.2| → F x = 0 ∧ fderiv ℝ F x = 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 1, by positivity, fun x hx => ?_⟩
  have hn : x ∉ tsupport F := by
    intro h
    have := hR h
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at this
    have h1 := le_max_left |x.1| |x.2|
    have h2 := le_max_right |x.1| |x.2|
    have h3 := le_max_left R 1
    rcases hx with h | h <;> linarith
  exact ⟨image_eq_zero_of_notMem_tsupport hn,
    image_eq_zero_of_notMem_tsupport fun h => hn (tsupport_fderiv_subset ℝ h)⟩

lemma hd2 (hD : Differentiable ℝ F) (s u : ℝ) :
    HasDerivAt (fun u => F (s, u)) (d2 F (s, u)) u :=
  (hD (s, u)).hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_const u s).prodMk (hasDerivAt_id u))

lemma hshear (hD : Differentiable ℝ F) (g : ℝ → ℝ) (hg : Differentiable ℝ g) (w s : ℝ) :
    HasDerivAt (fun s => F (s, g s + w))
      (d1 F (s, g s + w) + deriv g s * d2 F (s, g s + w)) s := by
  have := (hD (s, g s + w)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk ((hg s).hasDerivAt.add_const w))
  refine this.congr_deriv ?_
  have e : ((1 : ℝ), deriv g s) = ((1 : ℝ), (0 : ℝ)) + deriv g s • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, smul_eq_mul]; rfl

lemma cont_d1 (hF : ContDiff ℝ 1 F) : Continuous (d1 F) :=
  (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
lemma cont_d2 (hF : ContDiff ℝ 1 F) : Continuous (d2 F) :=
  (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma ftc_Iic (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (s c : ℝ) :
    ∫ u in Iic c, d2 F (s, u) = F (s, c) := by
  obtain ⟨R, hR, hb⟩ := box hc
  have hD : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hcont : Continuous fun u => d2 F (s, u) :=
    (cont_d2 hF).comp (continuous_const.prodMk continuous_id)
  have hint : Integrable fun u => d2 F (s, u) := int_of_vanish _ hcont R fun u hu => by
    simp [d2, (hb (s, u) (Or.inr hu)).2]
  have ht : Tendsto (fun u => F (s, u)) atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (-R)] with u hu
    exact ((hb (s, u) (Or.inr (by rw [abs_of_neg (by linarith)]; linarith))).1).symm
  have := integral_Iic_of_hasDerivAt_of_tendsto (f := fun u => F (s, u))
    (f' := fun u => d2 F (s, u)) (a := c) (m := 0)
    ((hD.continuous.comp (continuous_const.prodMk continuous_id)).continuousWithinAt)
    (fun x _ => hd2 hD s x) hint.integrableOn ht
  simpa using this

lemma Iic_shift (h : ℝ → ℝ) (c : ℝ) : ∫ u in Iic c, h u = ∫ w in Iic 0, h (c + w) := by
  calc ∫ u in Iic c, h u = ∫ u, (Iic c).indicator h u := (integral_indicator measurableSet_Iic).symm
    _ = ∫ w, (Iic c).indicator h (c + w) := (integral_add_left_eq_self _ c).symm
    _ = ∫ w, (Iic 0).indicator (fun w => h (c + w)) w := by
        congr 1; funext w
        simp only [Set.indicator, mem_Iic, add_le_iff_nonpos_right]
    _ = _ := integral_indicator measurableSet_Iic

theorem main1 (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (g : ℝ → ℝ) :
    ∫ s, ∫ u in Iic (g s), d2 F (s, u) = ∫ s, F (s, g s) := by
  congr 1; funext s; exact ftc_Iic hF hc s (g s)

theorem main0 (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (g : ℝ → ℝ)
    (hg : ContDiff ℝ 1 g) :
    ∫ s, ∫ u in Iic (g s), d1 F (s, u) = -∫ s, deriv g s * F (s, g s) := by
  obtain ⟨R, hR, hb⟩ := box hc
  have hD : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hgD : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hgc : Continuous (deriv g) := hg.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
    hg.continuous.continuousOn
  set k' : ℝ × ℝ → ℝ := fun p =>
    d1 F (p.1, g p.1 + p.2) + deriv g p.1 * d2 F (p.1, g p.1 + p.2) with hk'
  have hk'c : Continuous k' := by
    have hp : Continuous fun p : ℝ × ℝ => (p.1, g p.1 + p.2) :=
      continuous_fst.prodMk ((hg.continuous.comp continuous_fst).add continuous_snd)
    exact ((cont_d1 hF).comp hp).add ((hgc.comp continuous_fst).mul ((cont_d2 hF).comp hp))
  have hz : ∀ x : ℝ × ℝ, R < |x.1| ∨ R < |x.2| → d1 F x = 0 ∧ d2 F x = 0 := fun x hx => by
    simp [d1, d2, (hb x hx).2]
  -- vanishing of the sheared derivative
  have hkz : ∀ p : ℝ × ℝ, (R + M) < |p.1| ∨ (R + M) < |p.2| → k' p = 0 := by
    intro p hp
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by linarith, by linarith⟩)
    by_cases h1 : R < |p.1|
    · have h := hz (p.1, g p.1 + p.2) (Or.inl h1)
      simp [hk', h.1, h.2]
    · push_neg at h1
      have hgp : |g p.1| ≤ M := by
        have := hM p.1 ⟨by linarith [neg_abs_le p.1], by linarith [le_abs_self p.1]⟩
        rwa [Real.norm_eq_abs] at this
      have h2 : R < |g p.1 + p.2| := by
        rcases hp with hp | hp
        · linarith
        · have := abs_sub_abs_le_abs_sub p.2 (-(g p.1))
          rw [abs_neg, sub_neg_eq_add, add_comm] at this; linarith
      have h := hz (p.1, g p.1 + p.2) (Or.inr h2)
      simp [hk', h.1, h.2]
  have hkint : Integrable k' := int2_of_vanish k' hk'c (R + M) hkz
  -- per-s identity
  have hint1 : ∀ s, Integrable fun w => k' (s, w) := fun s =>
    int_of_vanish _ (hk'c.comp (continuous_const.prodMk continuous_id)) (R + M)
      fun w hw => hkz (s, w) (Or.inr hw)
  have hint2 : ∀ s, Integrable fun w => deriv g s * d2 F (s, g s + w) := fun s => by
    refine int_of_vanish _ (continuous_const.mul ((cont_d2 hF).comp
      (continuous_const.prodMk (continuous_const.add continuous_id)))) (R + |g s|) fun w hw => ?_
    have : R < |g s + w| := by
      have := abs_sub_abs_le_abs_sub w (-(g s))
      rw [abs_neg, sub_neg_eq_add, add_comm] at this; linarith
    simp [(hz (s, g s + w) (Or.inr this)).2]
  have s1 : ∀ s, ∫ u in Iic (g s), d1 F (s, u) =
      (∫ w in Iic 0, k' (s, w)) - deriv g s * F (s, g s) := by
    intro s
    rw [Iic_shift (fun u => d1 F (s, u)) (g s)]
    have e2 : ∫ w in Iic 0, deriv g s * d2 F (s, g s + w) = deriv g s * F (s, g s) := by
      rw [integral_const_mul, ← Iic_shift (fun u => d2 F (s, u)) (g s), ftc_Iic hF hc]
    rw [← e2, ← integral_sub (hint1 s).integrableOn (hint2 s).integrableOn]
    congr 1; funext w; simp only [hk']; ring
  -- the k' part vanishes
  have s2 : ∫ s, ∫ w in Iic 0, k' (s, w) = 0 := by
    have hJ : Integrable (Function.uncurry fun s w => k' (s, w))
        ((volume : Measure ℝ).prod (volume.restrict (Iic (0:ℝ)))) := by
      have : (volume : Measure ℝ).prod (volume.restrict (Iic (0:ℝ))) =
          ((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Iic (0:ℝ)) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [this]
      exact (hkint.restrict (s := univ ×ˢ Iic (0:ℝ)))
    rw [integral_integral_swap hJ]
    have : ∀ w, ∫ s, k' (s, w) = 0 := fun w =>
      integral_eq_zero_of_hasDerivAt_of_integrable (f := fun s => F (s, g s + w))
        (fun s => hshear hD g hgD w s)
        (int_of_vanish _ (hk'c.comp (continuous_id.prodMk continuous_const)) (R + M)
          fun s hs => hkz (s, w) (Or.inl hs))
        (int_of_vanish _ (hD.continuous.comp (continuous_id.prodMk
          (hg.continuous.add continuous_const))) R fun s hs => (hb (s, g s + w) (Or.inl hs)).1)
    simp [this]
  have hA : Integrable fun s => ∫ w in Iic 0, k' (s, w) := by
    have hJ : Integrable (fun p : ℝ × ℝ => k' p)
        ((volume : Measure ℝ).prod (volume.restrict (Iic (0:ℝ)))) := by
      have : (volume : Measure ℝ).prod (volume.restrict (Iic (0:ℝ))) =
          ((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Iic (0:ℝ)) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [this]; exact hkint.restrict
    exact hJ.integral_prod_left
  have hB : Integrable fun s => deriv g s * F (s, g s) :=
    int_of_vanish _ (hgc.mul (hD.continuous.comp (continuous_id.prodMk hg.continuous))) R
      fun s hs => by simp [(hb (s, g s) (Or.inl hs)).1]
  rw [integral_congr_ae (ae_of_all _ s1), integral_sub hA hB, s2, zero_sub]

end DIV

open MeasureTheory Set Filter Topology Metric RoughSurfaceScattering

namespace DIV

/-- chart coordinates `(a,b) ↦ p + Q⁻¹ (a,b)` -/
noncomputable def Ψ (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (z : ℝ × ℝ) : R2 := p + Q.symm (pt z.1 z.2)

lemma Q_Ψ (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (z : ℝ × ℝ) : Q (Ψ Q p z - p) = pt z.1 z.2 := by
  simp [Ψ]

noncomputable def Ψequiv (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) : ℝ × ℝ ≃ R2 where
  toFun := Ψ Q p
  invFun x := ((Q (x - p)) 0, (Q (x - p)) 1)
  left_inv z := by simp [Q_Ψ, LDN.pt0, LDN.pt1]
  right_inv x := by
    simp only [Ψ, LDN.pt_coords, LinearIsometryEquiv.symm_apply_apply]; abel

lemma cont_inv (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) :
    Continuous fun x : R2 => ((Q (x - p)) 0, (Q (x - p)) 1) :=
  (LDN0.continuous_coord Q p 0).prodMk (LDN0.continuous_coord Q p 1)

lemma cont_Ψ (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) : Continuous (Ψ Q p) := by
  have : Ψ Q p = fun z : ℝ × ℝ => p + Q.symm (z.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      z.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    funext z; simp [Ψ, LDN.pt_eq]
  rw [this]; fun_prop

noncomputable def Ψhomeo (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) : ℝ × ℝ ≃ₜ R2 :=
  { Ψequiv Q p with continuous_toFun := cont_Ψ Q p, continuous_invFun := cont_inv Q p }

noncomputable def Ψmeas (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) : ℝ × ℝ ≃ᵐ R2 :=
  (Ψhomeo Q p).toMeasurableEquiv

lemma Ψmeas_coe (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) : ⇑(Ψmeas Q p) = Ψ Q p := rfl

lemma Ψ_mp (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) : MeasurePreserving (Ψ Q p) volume volume := by
  have h := (measurePreserving_add_left (volume : Measure R2) p).comp
    ((Q.symm.measurePreserving).comp ((PiLp.volume_preserving_toLp (Fin 2)).comp
      (volume_preserving_finTwoArrow ℝ).symm))
  convert h using 1
  funext z; simp [Ψ, pt, Function.comp]

lemma fderiv_Ψ (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (f : R2 → ℝ) (hf : Differentiable ℝ f) (z : ℝ × ℝ)
    (a b : ℝ) : fderiv ℝ (fun z => f (Ψ Q p z)) z (a, b) = fderiv ℝ f (Ψ Q p z) (Q.symm (pt a b)) := by
  set L : ℝ × ℝ →L[ℝ] R2 := (Q.symm.toContinuousLinearEquiv : R2 →L[ℝ] R2).comp
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have hΨ : ∀ z, Ψ Q p z = p + L z := fun z => by simp [Ψ, L, LDN.pt_eq]
  have hD : HasFDerivAt (Ψ Q p) L z := by
    have : Ψ Q p = fun z => p + L z := funext hΨ
    rw [this]; exact (L.hasFDerivAt).const_add p
  rw [show (fun z => f (Ψ Q p z)) = f ∘ Ψ Q p from rfl, ((hf _).hasFDerivAt.comp z hD).fderiv]
  simp [L, LDN.pt_eq]

lemma Ψ_cd (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) : ContDiff ℝ 1 (Ψ Q p) := by
  set L : ℝ × ℝ →L[ℝ] R2 := (Q.symm.toContinuousLinearEquiv : R2 →L[ℝ] R2).comp
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have : Ψ Q p = fun z => p + L z := funext fun z => by simp [Ψ, L, LDN.pt_eq]
  rw [this]; exact contDiff_const.add L.contDiff

lemma hcs_comp (f : R2 → ℝ) (hfs : HasCompactSupport f) (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) :
    HasCompactSupport (fun z => f (Ψ Q p z)) := hfs.comp_homeomorph (Ψhomeo Q p)

lemma hcs_d (F : ℝ × ℝ → ℝ) (hF : HasCompactSupport F) (e : ℝ × ℝ) :
    HasCompactSupport (fun z => fderiv ℝ F z e) :=
  (hF.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℝ × ℝ →L[ℝ] ℝ => L e) rfl

theorem lhs_val (D : Set R2) (hDm : MeasurableSet D) (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (r : ℝ) (g : ℝ → ℝ)
    (hg : ContDiff ℝ 1 g)
    (hch : ∀ x ∈ ball p r, (x ∈ D ↔ (Q (x - p)) 1 < g ((Q (x - p)) 0)))
    (f : R2 → ℝ) (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) (hsub : tsupport f ⊆ ball p r)
    (v : R2) :
    ∫ x in D, fderiv ℝ f x v =
      ∫ s, f (Ψ Q p (s, g s)) * ((Q v) 1 - deriv g s * (Q v) 0) := by
  classical
  set F : ℝ × ℝ → ℝ := fun z => f (Ψ Q p z) with hFdef
  set w0 := (Q v) 0
  set w1 := (Q v) 1
  have hD : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hF : ContDiff ℝ 1 F := hf.comp (Ψ_cd Q p)
  have hFc : HasCompactSupport F := hcs_comp f hfs Q p
  have hpt : ∀ z, fderiv ℝ f (Ψ Q p z) v = w0 * d1 F z + w1 * d2 F z := by
    intro z
    simp only [d1, d2, hFdef, fderiv_Ψ Q p f hD]
    have hv : v = w0 • Q.symm (pt 1 0) + w1 • Q.symm (pt 0 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      apply Q.injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      ext i; fin_cases i <;> simp [w0, w1, LDN.pt_eq]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  set S : Set (ℝ × ℝ) := {z | z.2 < g z.1} with hSdef
  have hSm : MeasurableSet S :=
    (isOpen_lt continuous_snd (hg.continuous.comp continuous_fst)).measurableSet
  set h : ℝ × ℝ → ℝ := fun z => w0 * d1 F z + w1 * d2 F z with hhdef
  have step1 : ∫ x in D, fderiv ℝ f x v = ∫ z, S.indicator h z := by
    rw [← integral_indicator hDm]
    rw [← (Ψ_mp Q p).integral_comp (Ψmeas Q p).measurableEmbedding]
    congr 1; funext z
    simp only [Set.indicator_apply, hhdef, ← hpt z]
    by_cases hb : Ψ Q p z ∈ ball p r
    · have hiff := hch _ hb
      rw [Q_Ψ, LDN.pt0, LDN.pt1] at hiff
      by_cases hz : z.2 < g z.1
      · simp [hz, hiff.2 hz, hSdef]
      · simp [hz, mt hiff.1 hz, hSdef]
    · have h0 : fderiv ℝ f (Ψ Q p z) = 0 :=
        image_eq_zero_of_notMem_tsupport fun ht => hb (hsub (tsupport_fderiv_subset ℝ ht))
      simp [h0]
  have hi1 : Integrable (d1 F) := (cont_d1 hF).integrable_of_hasCompactSupport (hcs_d F hFc _)
  have hi2 : Integrable (d2 F) := (cont_d2 hF).integrable_of_hasCompactSupport (hcs_d F hFc _)
  have fub : ∀ G : ℝ × ℝ → ℝ, Integrable G →
      ∫ z, S.indicator G z = ∫ s, ∫ u in Iic (g s), G (s, u) := by
    intro G hG
    rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hG.indicator hSm)]
    congr 1; funext s
    rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
    congr 1
  have step2 : ∫ z, S.indicator h z =
      w0 * (∫ z, S.indicator (d1 F) z) + w1 * ∫ z, S.indicator (d2 F) z := by
    calc ∫ z, S.indicator h z
        = ∫ z, (w0 * S.indicator (d1 F) z + w1 * S.indicator (d2 F) z) := by
          congr 1; funext z
          simp only [Set.indicator_apply, hhdef]; split_ifs <;> ring
      _ = _ := by
          rw [integral_add ((hi1.indicator hSm).const_mul _) ((hi2.indicator hSm).const_mul _),
            integral_const_mul, integral_const_mul]
  obtain ⟨R, hR, hb⟩ := box hFc
  have hg0 : Integrable fun s => F (s, g s) :=
    int_of_vanish _ (hF.continuous.comp (continuous_id.prodMk hg.continuous)) R
      fun s hs => (hb (s, g s) (Or.inl hs)).1
  have hg1 : Integrable fun s => deriv g s * F (s, g s) :=
    int_of_vanish _ ((hg.continuous_deriv le_rfl).mul
      (hF.continuous.comp (continuous_id.prodMk hg.continuous))) R
      fun s hs => by simp [(hb (s, g s) (Or.inl hs)).1]
  have i1 : Integrable fun a => -(w0 * (deriv g a * F (a, g a))) := (hg1.const_mul w0).neg
  have e1 := fub _ hi1
  have e2 := fub _ hi2
  rw [step1, step2, e1, e2]
  rw [main0 hF hFc g hg, main1 hF hFc g, mul_neg,
    ← integral_const_mul, ← integral_const_mul, ← integral_neg,
    ← integral_add i1 (hg0.const_mul w1)]
  congr 1; funext s; ring

lemma frontier_ball (D : Set R2) (hDo : IsOpen D) (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (r : ℝ)
    (g : ℝ → ℝ) (hg : Continuous g)
    (hch : ∀ x ∈ ball p r, (x ∈ D ↔ (Q (x - p)) 1 < g ((Q (x - p)) 0))) :
    frontier D ∩ ball p r = ARC.gcur Q p g '' Icc (-r) r ∩ ball p r := by
  ext y; constructor
  · rintro ⟨hy, hyb⟩
    refine ⟨?_, hyb⟩
    have hgr := LDN0.chart_on_graph D hDo p Q r g hg hch y hy hyb
    have h0 : |(Q (y - p)) 0| < r := by
      have := LDN0.abs_coord_le_norm (Q (y - p)) 0
      rw [Q.norm_map, ← dist_eq_norm] at this
      exact lt_of_le_of_lt this hyb
    refine ⟨(Q (y - p)) 0, ⟨by linarith [neg_abs_le ((Q (y - p)) 0)],
      by linarith [le_abs_self ((Q (y - p)) 0)]⟩, ?_⟩
    simp only [ARC.gcur, ← hgr, LDN.pt_coords, LinearIsometryEquiv.symm_apply_apply]
    abel
  · rintro ⟨⟨t, _, rfl⟩, hyb⟩
    refine ⟨?_, hyb⟩
    rw [frontier, hDo.interior_eq]
    have hc : (Q (ARC.gcur Q p g t - p)) = pt t (g t) := by simp [ARC.gcur]
    refine ⟨?_, fun hD => ?_⟩
    · set γ : ℝ → R2 := fun ε => p + Q.symm (pt t (g t - ε)) with hγ
      have hγc : Continuous γ := by
        simp only [hγ, LDN.pt_eq]; fun_prop
      have hT : Tendsto γ (𝓝[>] 0) (𝓝 (ARC.gcur Q p g t)) := by
        have : γ 0 = ARC.gcur Q p g t := by simp [hγ, ARC.gcur]
        rw [← this]; exact hγc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hT ?_
      filter_upwards [hT (isOpen_ball.mem_nhds hyb), self_mem_nhdsWithin] with ε hεb hε
      have hb : γ ε ∈ ball p r := hεb
      rw [hch _ hb]
      have : Q (γ ε - p) = pt t (g t - ε) := by simp [hγ]
      rw [this, LDN.pt0, LDN.pt1]
      have : (0 : ℝ) < ε := hε
      linarith
    · have := (hch _ hyb).1 hD
      rw [hc, LDN.pt0, LDN.pt1] at this
      exact lt_irrefl _ this

lemma gcur_eq (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (g : ℝ → ℝ) (t : ℝ) :
    ARC.gcur Q p g t = Ψ Q p (t, g t) := rfl

lemma normal_val (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (g : ℝ → ℝ) (v : R2) (t : ℝ) :
    Real.sqrt (1 + deriv g t ^ 2) *
      @inner ℝ R2 _ v (LDN0.chartNormal Q p g (ARC.gcur Q p g t)) =
      (Q v) 1 - deriv g t * (Q v) 0 := by
  unfold LDN0.chartNormal
  rw [ARC.gcur_coord]
  have hs : 0 < Real.sqrt (1 + deriv g t ^ 2) := Real.sqrt_pos.2 (by positivity)
  conv_lhs => rw [← LinearIsometryEquiv.symm_apply_apply Q v]
  rw [LinearIsometryEquiv.inner_map_map, inner_smul_right, LDN.inner2, LDN.pt0, LDN.pt1]
  field_simp
  ring

theorem rhs_val (lam : ℝ) (D : Set R2) (hDo : IsOpen D) (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (r : ℝ)
    (g : ℝ → ℝ) (hg : IsC2Lambda lam g)
    (hch : ∀ x ∈ ball p r, (x ∈ D ↔ (Q (x - p)) 1 < g ((Q (x - p)) 0)))
    (f : R2 → ℝ) (hf : Continuous f) (hsub : tsupport f ⊆ ball p r) (v : R2) :
    ∫ y in frontier D, f y * @inner ℝ R2 _ v (outwardNormal D y)
        ∂(Measure.hausdorffMeasure 1 : Measure R2) =
      ∫ s, f (Ψ Q p (s, g s)) * ((Q v) 1 - deriv g s * (Q v) 0) := by
  have hg1 : ContDiff ℝ 1 g := hg.1.of_le (by norm_num)
  have hgc : Continuous g := hg.1.continuous
  have hf0 : ∀ y, y ∉ ball p r → f y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hsub h)
  set G := ARC.gcur Q p g '' Icc (-r) r with hG
  have hGm : MeasurableSet G :=
    (isCompact_Icc.image (ARC.gcur_cd Q p g hg1).continuous).isClosed.measurableSet
  set k : R2 → ℝ := fun y => f y * @inner ℝ R2 _ v (LDN0.chartNormal Q p g y) with hk
  have hkc : Continuous k := hf.mul (continuous_const.inner (LDN0.continuous_chartNormal lam Q p g hg))
  calc ∫ y in frontier D, f y * @inner ℝ R2 _ v (outwardNormal D y)
        ∂(Measure.hausdorffMeasure 1 : Measure R2)
      = ∫ y in frontier D ∩ ball p r, f y * @inner ℝ R2 _ v (outwardNormal D y)
          ∂(Measure.hausdorffMeasure 1 : Measure R2) :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_frontier.measurableSet
          inter_subset_left fun y hy => by
            rw [hf0 y fun hb => hy.2 ⟨hy.1, hb⟩, zero_mul]
    _ = ∫ y in frontier D ∩ ball p r, k y ∂(Measure.hausdorffMeasure 1 : Measure R2) := by
        refine setIntegral_congr_fun (isClosed_frontier.measurableSet.inter measurableSet_ball)
          fun y hy => ?_
        simp only [hk]
        rw [LDN.normal_eq lam D hDo p Q r g hg hch y hy.1 hy.2]
    _ = ∫ y in G, k y ∂(Measure.hausdorffMeasure 1 : Measure R2) := by
        rw [frontier_ball D hDo Q p r g hgc hch]
        exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hGm inter_subset_left
          fun y hy => by simp only [hk]; rw [hf0 y fun hb => hy.2 ⟨hy.1, hb⟩, zero_mul]).symm
    _ = ∫ t in Icc (-r) r, f (Ψ Q p (t, g t)) * ((Q v) 1 - deriv g t * (Q v) 0) := by
        rw [ARC.chart_meas Q p g hg1 (-r) r,
          integral_map (ARC.gcur_cd Q p g hg1).continuous.aemeasurable
            hkc.aestronglyMeasurable,
          integral_withDensity_eq_integral_toReal_smul
            (by fun_prop : Measurable fun t => ENNReal.ofReal (Real.sqrt (1 + deriv g t ^ 2)))
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        congr 1; funext t
        rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul, hk]
        simp only
        rw [← normal_val Q p g v t, gcur_eq]; ring
    _ = _ := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
        have : Ψ Q p (t, g t) ∉ ball p r := by
          intro hb
          apply ht
          have h1 := LDN0.abs_coord_le_norm (Q (Ψ Q p (t, g t) - p)) 0
          rw [Q.norm_map, ← dist_eq_norm, Q_Ψ, LDN.pt0] at h1
          have h2 : dist (Ψ Q p (t, g t)) p < r := hb
          exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
        rw [hf0 _ this, zero_mul]

/-- **Local divergence theorem** (directional form) for a field supported in one chart ball. -/
theorem loc_div (lam : ℝ) (D : Set R2) (hDo : IsOpen D) (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (r : ℝ)
    (g : ℝ → ℝ) (hg : IsC2Lambda lam g)
    (hch : ∀ x ∈ ball p r, (x ∈ D ↔ (Q (x - p)) 1 < g ((Q (x - p)) 0)))
    (f : R2 → ℝ) (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) (hsub : tsupport f ⊆ ball p r)
    (v : R2) :
    ∫ x in D, fderiv ℝ f x v =
      ∫ y in frontier D, f y * @inner ℝ R2 _ v (outwardNormal D y)
        ∂(Measure.hausdorffMeasure 1 : Measure R2) := by
  rw [lhs_val D hDo.measurableSet Q p r g (hg.1.of_le (by norm_num)) hch f hf hfs hsub v,
    rhs_val lam D hDo Q p r g hg hch f hf.continuous hsub v]

end DIV

open MeasureTheory Set Filter Topology Metric RoughSurfaceScattering

namespace DIV

lemma normal_contOn (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) :
    ContinuousOn (outwardNormal D) (frontier D) := by
  intro y0 hy0
  obtain ⟨Q, r, g, hr, hg, hch⟩ := hD.2.2.2 y0 hy0
  have heq : ∀ y ∈ frontier D ∩ ball y0 r, outwardNormal D y = LDN0.chartNormal Q y0 g y :=
    fun y hy => LDN.normal_eq lam D hD.1 y0 Q r g hg hch y hy.1 hy.2
  have hc := (LDN0.continuous_chartNormal lam Q y0 g hg).continuousAt (x := y0)
  refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (heq y0 ⟨hy0, mem_ball_self hr⟩)
  filter_upwards [inter_mem_nhdsWithin (frontier D) (ball_mem_nhds y0 hr)] with y hy
  exact heq y hy

lemma dir_split (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (f : R2 → ℝ) (hD : Differentiable ℝ f) (v : R2)
    (z : ℝ × ℝ) :
    fderiv ℝ f (Ψ Q p z) v = (Q v) 0 * d1 (fun z => f (Ψ Q p z)) z +
      (Q v) 1 * d2 (fun z => f (Ψ Q p z)) z := by
  simp only [d1, d2, fderiv_Ψ Q p f hD]
  have hv : v = (Q v) 0 • Q.symm (pt 1 0) + (Q v) 1 • Q.symm (pt 0 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    apply Q.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext i; fin_cases i <;> simp [LDN.pt_eq]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

lemma hd1 {F : ℝ × ℝ → ℝ} (hD : Differentiable ℝ F) (s u : ℝ) :
    HasDerivAt (fun s => F (s, u)) (d1 F (s, u)) s :=
  (hD (s, u)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s u))

/-- The integral over the plane of a directional derivative of a compactly supported `C¹`
function vanishes. -/
lemma int_zero (f : R2 → ℝ) (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) (v : R2) :
    ∫ x, fderiv ℝ f x v = 0 := by
  set Q := LinearIsometryEquiv.refl ℝ R2
  set F : ℝ × ℝ → ℝ := fun z => f (Ψ Q 0 z) with hFdef
  have hD : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hF : ContDiff ℝ 1 F := hf.comp (Ψ_cd Q 0)
  have hFD : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hFc : HasCompactSupport F := hcs_comp f hfs Q 0
  obtain ⟨R, hR, hb⟩ := box hFc
  have hz : ∀ x : ℝ × ℝ, R < |x.1| ∨ R < |x.2| → d1 F x = 0 ∧ d2 F x = 0 := fun x hx => by
    simp [d1, d2, (hb x hx).2]
  have hi1 : Integrable (d1 F) := (cont_d1 hF).integrable_of_hasCompactSupport (hcs_d F hFc _)
  have hi2 : Integrable (d2 F) := (cont_d2 hF).integrable_of_hasCompactSupport (hcs_d F hFc _)
  have z1 : ∫ z, d1 F z = 0 := by
    rw [Measure.volume_eq_prod, integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact hi1)]
    have : ∀ u, ∫ s, d1 F (s, u) = 0 := fun u =>
      integral_eq_zero_of_hasDerivAt_of_integrable (f := fun s => F (s, u)) (fun s => hd1 hFD s u)
        (int_of_vanish _ ((cont_d1 hF).comp (continuous_id.prodMk continuous_const)) R
          fun s hs => (hz (s, u) (Or.inl hs)).1)
        (int_of_vanish _ (hF.continuous.comp (continuous_id.prodMk continuous_const)) R
          fun s hs => (hb (s, u) (Or.inl hs)).1)
    simp [this]
  have z2 : ∫ z, d2 F z = 0 := by
    rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hi2)]
    have : ∀ s, ∫ u, d2 F (s, u) = 0 := fun s =>
      integral_eq_zero_of_hasDerivAt_of_integrable (f := fun u => F (s, u)) (fun u => hd2 hFD s u)
        (int_of_vanish _ ((cont_d2 hF).comp (continuous_const.prodMk continuous_id)) R
          fun u hu => (hz (s, u) (Or.inr hu)).2)
        (int_of_vanish _ (hF.continuous.comp (continuous_const.prodMk continuous_id)) R
          fun u hu => (hb (s, u) (Or.inr hu)).1)
    simp [this]
  rw [← (Ψ_mp Q 0).integral_comp (Ψmeas Q 0).measurableEmbedding]
  show ∫ z, fderiv ℝ f (Ψ Q 0 z) v = 0
  simp_rw [dir_split Q 0 f hD v]
  rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
    z1, z2]
  ring

/-- **Divergence theorem** (directional form) on a bounded `C^{2,λ}` domain. -/
theorem glob_div (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) (f : R2 → ℝ)
    (hf : ContDiff ℝ 1 f) (v : R2) :
    ∫ x in D, fderiv ℝ f x v =
      ∫ y in frontier D, f y * @inner ℝ R2 _ v (outwardNormal D y)
        ∂(Measure.hausdorffMeasure 1 : Measure R2) := by
  classical
  have hDo : IsOpen D := hD.1
  have hfin := frontier_hausdorff_finite lam D hD
  haveI : IsFiniteMeasure ((Measure.hausdorffMeasure 1 : Measure R2).restrict (frontier D)) :=
    isFiniteMeasure_restrict.2 hfin
  have hcpt : IsCompact (frontier D) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hD.2.2.1.closure.subset frontier_subset_closure)
  have hcl : IsCompact (closure D) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hD.2.2.1.closure
  have hloc : ∀ p : frontier D, ∃ (Q : R2 ≃ₗᵢ[ℝ] R2) (r : ℝ) (g : ℝ → ℝ), 0 < r ∧
      IsC2Lambda lam g ∧ ∀ x ∈ ball (p : R2) r, (x ∈ D ↔ (Q (x - p)) 1 < g ((Q (x - p)) 0)) :=
    fun p => hD.2.2.2 p p.2
  choose Q r g hr hg hch using hloc
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover (fun p : frontier D => ball (p : R2) (r p))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hr ⟨y, hy⟩)⟩)
  set U : Option t → Set R2 := fun i => Option.elim i D (fun p => ball ((p : frontier D) : R2) (r p))
    with hU
  have hUo : ∀ i, IsOpen (U i) := by
    rintro (_ | p)
    · exact hDo
    · exact isOpen_ball
  have hUb : ∀ i, Bornology.IsBounded (U i) := by
    rintro (_ | p)
    · exact hD.2.2.1
    · exact isBounded_ball
  have hcover : closure D ⊆ ⋃ i, U i := by
    intro x hx
    by_cases hxD : x ∈ D
    · exact mem_iUnion.2 ⟨none, hxD⟩
    · have hxf : x ∈ frontier D := by rw [frontier, hDo.interior_eq]; exact ⟨hx, hxD⟩
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht hxf)
      exact mem_iUnion.2 ⟨some ⟨p, hp⟩, hxp⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ R2) isClosed_closure U hUo hcover
  have hρc : ∀ i, ContDiff ℝ 1 (ρ i) := fun i =>
    (contMDiff_iff_contDiff.1 (ρ i).contMDiff).of_le (by exact_mod_cast le_top)
  have hsum : ∀ x ∈ closure D, ∑ i, ρ i x = 1 := fun x hx => by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one hx
  set fi : Option t → R2 → ℝ := fun i x => ρ i x * f x with hfi
  have hfic : ∀ i, ContDiff ℝ 1 (fi i) := fun i => (hρc i).mul hf
  have hfisub : ∀ i, tsupport (fi i) ⊆ U i := fun i =>
    (tsupport_mul_subset_left).trans (hρ i)
  have hfis : ∀ i, HasCompactSupport (fi i) := fun i =>
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hUb i).subset (hfisub i))
  have hfi0 : ∀ i, ∀ y, y ∉ U i → fi i y = 0 := fun i y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hfisub i h)
  -- each piece
  have piece : ∀ i, ∫ x in D, fderiv ℝ (fi i) x v =
      ∫ y in frontier D, fi i y * @inner ℝ R2 _ v (outwardNormal D y)
        ∂(Measure.hausdorffMeasure 1 : Measure R2) := by
    rintro (_ | ⟨p, hp⟩)
    · have hl : ∫ x in D, fderiv ℝ (fi none) x v = 0 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ (fi none))
            fun h => hx (hfisub none (tsupport_fderiv_subset ℝ h))]; rfl]
        exact int_zero _ (hfic none) (hfis none) v
      have hr0 : ∫ y in frontier D, fi none y * @inner ℝ R2 _ v (outwardNormal D y)
          ∂(Measure.hausdorffMeasure 1 : Measure R2) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
        have : y ∉ D := by rw [frontier, hDo.interior_eq] at hy; exact hy.2
        rw [hfi0 none y this, zero_mul]
      rw [hl, hr0]
    · exact loc_div lam D hDo (Q p) p (r p) (g p) (hg p) (hch p) (fi (some ⟨p, hp⟩))
        (hfic _) (hfis _) (hfisub _) v
  -- sum over pieces
  have hL : ∫ x in D, fderiv ℝ f x v = ∑ i, ∫ x in D, fderiv ℝ (fi i) x v := by
    rw [← integral_finsetSum]
    · refine setIntegral_congr_fun hDo.measurableSet fun x hx => ?_
      have hev : (fun y => ∑ i, fi i y) =ᶠ[𝓝 x] f := by
        filter_upwards [hDo.mem_nhds hx] with y hy
        simp only [hfi, ← Finset.sum_mul, hsum y (subset_closure hy), one_mul]
      rw [← hev.fderiv_eq, fderiv_fun_sum fun i _ =>
        ((hfic i).differentiable one_ne_zero x)]
      simp
    · intro i _
      exact ((((hfic i).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).continuousOn.integrableOn_compact hcl).mono_set subset_closure
  have hR : ∫ y in frontier D, f y * @inner ℝ R2 _ v (outwardNormal D y)
        ∂(Measure.hausdorffMeasure 1 : Measure R2) =
      ∑ i, ∫ y in frontier D, fi i y * @inner ℝ R2 _ v (outwardNormal D y)
        ∂(Measure.hausdorffMeasure 1 : Measure R2) := by
    rw [← integral_finsetSum]
    · refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy => ?_
      simp only [hfi, ← Finset.sum_mul, hsum y (frontier_subset_closure hy), one_mul]
    · intro i _
      have hco : ContinuousOn (fun y => fi i y * @inner ℝ R2 _ v (outwardNormal D y))
          (frontier D) :=
        (hfic i).continuous.continuousOn.mul (continuousOn_const.inner (normal_contOn lam D hD))
      obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hco
      exact Integrable.of_bound (hco.aestronglyMeasurable isClosed_frontier.measurableSet) C
        ((ae_restrict_iff' isClosed_frontier.measurableSet).2 (ae_of_all _ hC))
  rw [hL, hR]
  exact Finset.sum_congr rfl fun i _ => piece i

end DIV

open MeasureTheory Set Filter Topology Metric RoughSurfaceScattering

namespace GAU

noncomputable def η (c0 c1 ρ : ℝ) : ℝ := Real.smoothTransition ((c1 - ρ) / (c1 - c0))
noncomputable def hh (c0 c1 ρ : ℝ) : ℝ := (1 - η c0 c1 ρ) * (-(1 / (4 * Real.pi)) * Real.log ρ)
noncomputable def kk (c0 c1 ρ : ℝ) : ℝ := ρ * deriv (hh c0 c1) ρ

variable {c0 c1 : ℝ}

lemma η_one (hc : c0 < c1) {ρ : ℝ} (h : ρ ≤ c0) : η c0 c1 ρ = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

lemma η_zero (hc : c0 < c1) {ρ : ℝ} (h : c1 ≤ ρ) : η c0 c1 ρ = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma η_cd : ContDiff ℝ 2 (η c0 c1) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

lemma hh_near (hc : c0 < c1) {ρ : ℝ} (h : ρ ≤ c0) : hh c0 c1 ρ = 0 := by
  simp [hh, η_one hc h]

lemma hh_far (hc : c0 < c1) {ρ : ℝ} (h : c1 ≤ ρ) :
    hh c0 c1 ρ = -(1 / (4 * Real.pi)) * Real.log ρ := by
  simp [hh, η_zero hc h]

lemma hh_cd (h0 : 0 < c0) (hc : c0 < c1) : ContDiff ℝ 2 (hh c0 c1) := by
  rw [contDiff_iff_contDiffAt]; intro ρ0
  rcases lt_or_ge ρ0 c0 with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with ρ hρ
    exact hh_near hc hρ.le
  · exact ((contDiffAt_const.sub η_cd.contDiffAt).mul
      (contDiffAt_const.mul (Real.contDiffAt_log.2 (by linarith))))

lemma deriv_hh_far (h0 : 0 < c0) (hc : c0 < c1) {ρ : ℝ} (h : c1 < ρ) :
    deriv (hh c0 c1) ρ = -(1 / (4 * Real.pi)) / ρ := by
  have hρ : 0 < ρ := by linarith
  have he : hh c0 c1 =ᶠ[𝓝 ρ] fun r => -(1 / (4 * Real.pi)) * Real.log r := by
    filter_upwards [eventually_gt_nhds h] with r hr using hh_far hc hr.le
  rw [he.deriv_eq, deriv_const_mul _ (Real.differentiableAt_log hρ.ne'), Real.deriv_log]
  ring

lemma deriv_hh_near (hc : c0 < c1) {ρ : ℝ} (h : ρ < c0) : deriv (hh c0 c1) ρ = 0 := by
  have he : hh c0 c1 =ᶠ[𝓝 ρ] fun _ => (0:ℝ) := by
    filter_upwards [eventually_lt_nhds h] with r hr using hh_near hc hr.le
  rw [he.deriv_eq, deriv_const]

lemma kk_far (h0 : 0 < c0) (hc : c0 < c1) {ρ : ℝ} (h : c1 < ρ) : kk c0 c1 ρ = -(1 / (4 * Real.pi)) := by
  have hρ : 0 < ρ := by linarith
  rw [kk, deriv_hh_far h0 hc h]; field_simp

lemma kk_zero (hc : c0 < c1) (h0 : 0 < c0) : kk c0 c1 0 = 0 := by simp [kk]

lemma kk_cd (h0 : 0 < c0) (hc : c0 < c1) : ContDiff ℝ 1 (kk c0 c1) :=
  contDiff_id.mul ((hh_cd h0 hc).iterate_deriv' 1 1)

lemma ball_vol : (volume : Measure R2).real (ball 0 1) = Real.pi := by
  rw [measureReal_def, EuclideanSpace.volume_ball]
  simp
  rw [one_add_one_eq_two, Real.Gamma_two, Real.sq_sqrt Real.pi_pos.le, div_one,
    ENNReal.toReal_ofReal Real.pi_pos.le]

lemma kk_const_far (h0 : 0 < c0) (hc : c0 < c1) {ρ : ℝ} (h : c1 < ρ) : deriv (kk c0 c1) ρ = 0 := by
  have he : kk c0 c1 =ᶠ[𝓝 ρ] fun _ => -(1 / (4 * Real.pi)) := by
    filter_upwards [eventually_gt_nhds h] with r hr using kk_far h0 hc hr
  rw [he.deriv_eq, deriv_const]

lemma radial (h0 : 0 < c0) (hc : c0 < c1) :
    ∫ y : R2, 4 * deriv (kk c0 c1) (‖y‖ ^ 2) = -1 := by
  have hk := kk_cd h0 hc
  have hkc : Continuous (deriv (kk c0 c1)) := hk.continuous_deriv le_rfl
  rw [integral_fun_norm_addHaar volume (fun r => 4 * deriv (kk c0 c1) (r ^ 2)), ball_vol]
  have hfin : Module.finrank ℝ R2 = 2 := by simp
  rw [hfin]
  simp only [smul_eq_mul, Nat.add_one_sub_one, pow_one]
  have hI : ∫ y in Ioi (0:ℝ), y * (4 * deriv (kk c0 c1) (y ^ 2)) = 2 * (-(1 / (4 * Real.pi))) - 2 * kk c0 c1 (0 ^ 2) := by
    apply integral_Ioi_of_hasDerivAt_of_tendsto (f := fun r => 2 * kk c0 c1 (r ^ 2))
    · exact ((continuous_const.mul (hk.continuous.comp (continuous_pow 2)))).continuousWithinAt
    · intro x _
      have h1 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have h2 := ((hk.differentiable one_ne_zero (x ^ 2)).hasDerivAt.comp x h1).const_mul 2
      exact h2.congr_deriv (by ring)
    · have hR : ∀ y ∈ Ioi (Real.sqrt c1 + 1), y * (4 * deriv (kk c0 c1) (y ^ 2)) = 0 := by
        intro y hy
        have hy' : Real.sqrt c1 < y := by simp only [mem_Ioi] at hy; linarith
        have : c1 < y ^ 2 := by
          have := Real.lt_sq_of_sqrt_lt hy'
          exact this
        rw [kk_const_far h0 hc this]; ring
      have hsplit : Ioi (0:ℝ) ⊆ Ioc 0 (Real.sqrt c1 + 1) ∪ Ioi (Real.sqrt c1 + 1) := by
        intro y hy; by_cases h : y ≤ Real.sqrt c1 + 1
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr (not_le.1 h)
      refine IntegrableOn.mono_set (IntegrableOn.union ?_ ?_) hsplit
      · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
      · exact (integrableOn_zero).congr_fun (fun y hy => (hR y hy).symm) measurableSet_Ioi
    · have : ∀ᶠ r in atTop, 2 * kk c0 c1 (r ^ 2) = 2 * (-(1 / (4 * Real.pi))) := by
        filter_upwards [eventually_gt_atTop (Real.sqrt c1 + 1)] with r hr
        have hy' : Real.sqrt c1 < r := by linarith
        rw [kk_far h0 hc (Real.lt_sq_of_sqrt_lt hy')]
      exact tendsto_const_nhds.congr' (this.mono fun _ h => h.symm)
  rw [hI]
  simp [kk]
  field_simp
  ring

end GAU

open MeasureTheory Set Filter Topology Metric RoughSurfaceScattering

namespace GAU

variable {c0 c1 : ℝ}

/-- the field whose `v`-divergence we integrate -/
noncomputable def FF (c0 c1 : ℝ) (x v y : R2) : ℝ :=
  deriv (hh c0 c1) (‖y - x‖ ^ 2) * (2 * innerSL ℝ v (y - x))

lemma hN (x y : R2) : HasFDerivAt (fun y : R2 => ‖y - x‖ ^ 2)
    ((2 : ℝ) • (innerSL ℝ (y - x))) y := by
  have h := ((hasFDerivAt_id y).sub_const x).norm_sq
  simp only [id] at h
  refine h.congr_fderiv ?_
  ext w; simp

lemma hI (x v y : R2) : HasFDerivAt (fun y : R2 => 2 * innerSL ℝ v (y - x))
    ((2 : ℝ) • (innerSL ℝ v)) y := by
  have h := ((innerSL ℝ v).hasFDerivAt (x := y - x)).comp y ((hasFDerivAt_id y).sub_const x)
  have h2 := h.const_mul (2 : ℝ)
  refine h2.congr_fderiv ?_
  ext w; simp

lemma FF_hasF (h0 : 0 < c0) (hc : c0 < c1) (x v y : R2) :
    HasFDerivAt (FF c0 c1 x v)
      ((deriv (hh c0 c1) (‖y - x‖ ^ 2)) • ((2 : ℝ) • (innerSL ℝ v)) +
        (2 * innerSL ℝ v (y - x)) • (deriv (deriv (hh c0 c1)) (‖y - x‖ ^ 2) •
          ((2 : ℝ) • (innerSL ℝ (y - x))))) y := by
  have hd : Differentiable ℝ (deriv (hh c0 c1)) :=
    ((hh_cd h0 hc).iterate_deriv' 1 1).differentiable one_ne_zero
  have h1 := (hd (‖y - x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt y (hN x y)
  have := h1.mul (hI x v y)
  refine this.congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Function.comp_apply]

lemma FF_dir (h0 : 0 < c0) (hc : c0 < c1) (x v y : R2) :
    fderiv ℝ (FF c0 c1 x v) y v =
      deriv (hh c0 c1) (‖y - x‖ ^ 2) * (2 * @inner ℝ R2 _ v v) +
        deriv (deriv (hh c0 c1)) (‖y - x‖ ^ 2) * (2 * @inner ℝ R2 _ v (y - x)) ^ 2 := by
  rw [(FF_hasF h0 hc x v y).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    innerSL_apply_apply]
  rw [real_inner_comm (y - x) v]
  ring

lemma FF_cd (h0 : 0 < c0) (hc : c0 < c1) (x v : R2) : ContDiff ℝ 1 (FF c0 c1 x v) := by
  have hd : ContDiff ℝ 1 (deriv (hh c0 c1)) := (hh_cd h0 hc).iterate_deriv' 1 1
  unfold FF
  exact (hd.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)).mul
    (contDiff_const.mul ((innerSL ℝ v).contDiff.comp (contDiff_id.sub contDiff_const)))

lemma inner_pt (a b : ℝ) (w : R2) : @inner ℝ R2 _ (pt a b) w = a * w 0 + b * w 1 := by
  simp [pt, PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma sum_sq (w : R2) :
    @inner ℝ R2 _ (pt 1 0) w ^ 2 + @inner ℝ R2 _ (pt 0 1) w ^ 2 = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), inner_pt, inner_pt]
  simp [Fin.sum_univ_two]

lemma sum_in (w n : R2) :
    @inner ℝ R2 _ (pt 1 0) w * @inner ℝ R2 _ (pt 1 0) n +
      @inner ℝ R2 _ (pt 0 1) w * @inner ℝ R2 _ (pt 0 1) n = @inner ℝ R2 _ w n := by
  rw [inner_pt, inner_pt, inner_pt, inner_pt]
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma deriv_kk (h0 : 0 < c0) (hc : c0 < c1) (ρ : ℝ) :
    deriv (kk c0 c1) ρ = deriv (hh c0 c1) ρ + ρ * deriv (deriv (hh c0 c1)) ρ := by
  have hd : Differentiable ℝ (deriv (hh c0 c1)) :=
    ((hh_cd h0 hc).iterate_deriv' 1 1).differentiable one_ne_zero
  have : kk c0 c1 = fun r => r * deriv (hh c0 c1) r := rfl
  have h := (hasDerivAt_id' ρ).fun_mul (hd ρ).hasDerivAt
  rw [this, h.deriv]; ring

lemma lap (h0 : 0 < c0) (hc : c0 < c1) (x y : R2) :
    fderiv ℝ (FF c0 c1 x (pt 1 0)) y (pt 1 0) + fderiv ℝ (FF c0 c1 x (pt 0 1)) y (pt 0 1) =
      4 * deriv (kk c0 c1) (‖y - x‖ ^ 2) := by
  rw [FF_dir h0 hc, FF_dir h0 hc, deriv_kk h0 hc, ← sum_sq (y - x)]
  rw [inner_pt 1 0 (pt 1 0), inner_pt 0 1 (pt 0 1)]
  simp [pt]; ring

lemma bdry (x n y : R2) :
    FF c0 c1 x (pt 1 0) y * @inner ℝ R2 _ (pt 1 0) n + FF c0 c1 x (pt 0 1) y * @inner ℝ R2 _ (pt 0 1) n =
      deriv (hh c0 c1) (‖y - x‖ ^ 2) * (2 * @inner ℝ R2 _ (y - x) n) := by
  rw [← sum_in (y - x) n]
  simp only [FF, innerSL_apply_apply]; ring

end GAU

open MeasureTheory Set Filter Topology Metric RoughSurfaceScattering

namespace GAU

lemma phi_fd (x y v : R2) (hxy : x ≠ y) :
    fderiv ℝ (fun y' => Phi 0 x y') y v =
      ((-(1 / (2 * Real.pi)) * @inner ℝ R2 _ (y - x) v / ‖y - x‖ ^ 2 : ℝ) : ℂ) := by
  have hne : ‖x - y‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hxy))
  have hN : HasFDerivAt (fun y' : R2 => ‖x - y'‖ ^ 2)
      (2 • (innerSL ℝ) (x - y) ∘SL (-ContinuousLinearMap.id ℝ R2)) y :=
    ((hasFDerivAt_id y).const_sub x).norm_sq
  have hL := (hN.log hne).const_mul (-(1 / (4 * Real.pi)))
  have hC := Complex.ofRealCLM.hasFDerivAt.comp y hL
  rw [LDN.phi0_eq']
  have : (fun y' : R2 => (((-(1 / (4 * Real.pi))) * Real.log (‖x - y'‖ ^ 2) : ℝ) : ℂ)) =
      Complex.ofRealCLM ∘ (fun y' => (-(1 / (4 * Real.pi))) * Real.log (‖x - y'‖ ^ 2)) := rfl
  rw [this, hC.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Complex.ofRealCLM_apply, innerSL_apply_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply, inner_neg_right, id]
  congr 1
  rw [show x - y = -(y - x) by abel, norm_neg, inner_neg_left]
  have hn0 : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hxy))
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  field_simp
  ring

theorem gauss_real (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) (x : R2) (hx : x ∈ D) :
    ∫ y in frontier D, (-(1 / (2 * Real.pi)) * @inner ℝ R2 _ (y - x) (outwardNormal D y) /
      ‖y - x‖ ^ 2) ∂(Measure.hausdorffMeasure 1 : Measure R2) = -1 := by
  have hDo : IsOpen D := hD.1
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hDo x hx
  set ε := r / 2 with hε
  have hε0 : 0 < ε := by positivity
  set c0 := ε ^ 2 / 2
  set c1 := ε ^ 2
  have h0 : 0 < c0 := by positivity
  have hc : c0 < c1 := by simp only [c0, c1]; nlinarith [sq_pos_of_pos hε0]
  -- points outside D are far
  have hfar : ∀ y, y ∉ D → c1 < ‖y - x‖ ^ 2 := by
    intro y hy
    have : r ≤ ‖y - x‖ := by
      by_contra h; push_neg at h
      exact hy (hrD (by rw [mem_ball, dist_eq_norm]; exact h))
    simp only [c1, hε]; nlinarith
  have hfrD : ∀ y ∈ frontier D, y ∉ D := fun y hy => by
    rw [frontier, hDo.interior_eq] at hy; exact hy.2
  have hfin := frontier_hausdorff_finite lam D hD
  haveI : IsFiniteMeasure ((Measure.hausdorffMeasure 1 : Measure R2).restrict (frontier D)) :=
    isFiniteMeasure_restrict.2 hfin
  have hcpt : IsCompact (frontier D) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hD.2.2.1.closure.subset frontier_subset_closure)
  have hcl : IsCompact (closure D) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hD.2.2.1.closure
  set e0 : R2 := pt 1 0
  set e1 : R2 := pt 0 1
  have G0 := DIV.glob_div lam D hD (FF c0 c1 x e0) (FF_cd h0 hc x e0) e0
  have G1 := DIV.glob_div lam D hD (FF c0 c1 x e1) (FF_cd h0 hc x e1) e1
  have hintD : ∀ v : R2, IntegrableOn (fun y => fderiv ℝ (FF c0 c1 x v) y v) D := fun v =>
    ((((FF_cd h0 hc x v).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).continuousOn.integrableOn_compact hcl).mono_set subset_closure
  have hintB : ∀ v : R2, IntegrableOn (fun y => FF c0 c1 x v y * @inner ℝ R2 _ v (outwardNormal D y))
      (frontier D) (Measure.hausdorffMeasure 1) := fun v => by
    have hco : ContinuousOn (fun y => FF c0 c1 x v y * @inner ℝ R2 _ v (outwardNormal D y))
        (frontier D) :=
      (FF_cd h0 hc x v).continuous.continuousOn.mul
        (continuousOn_const.inner (DIV.normal_contOn lam D hD))
    obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hco
    exact Integrable.of_bound (hco.aestronglyMeasurable isClosed_frontier.measurableSet) C
      ((ae_restrict_iff' isClosed_frontier.measurableSet).2 (ae_of_all _ hC))
  -- left side
  have hL : (∫ y in D, fderiv ℝ (FF c0 c1 x e0) y e0) + ∫ y in D, fderiv ℝ (FF c0 c1 x e1) y e1
      = -1 := by
    rw [← integral_add (hintD e0) (hintD e1)]
    simp_rw [e0, e1, lap h0 hc x]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [kk_const_far h0 hc (hfar y hy), mul_zero]]
    rw [integral_sub_right_eq_self (fun y : R2 => 4 * deriv (kk c0 c1) (‖y‖ ^ 2)) x]
    exact radial h0 hc
  -- right side
  have hR : (∫ y in frontier D, FF c0 c1 x e0 y * @inner ℝ R2 _ e0 (outwardNormal D y)
        ∂(Measure.hausdorffMeasure 1 : Measure R2)) +
      ∫ y in frontier D, FF c0 c1 x e1 y * @inner ℝ R2 _ e1 (outwardNormal D y)
        ∂(Measure.hausdorffMeasure 1 : Measure R2) =
      ∫ y in frontier D, (-(1 / (2 * Real.pi)) * @inner ℝ R2 _ (y - x) (outwardNormal D y) /
        ‖y - x‖ ^ 2) ∂(Measure.hausdorffMeasure 1 : Measure R2) := by
    rw [← integral_add (hintB e0) (hintB e1)]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy => ?_
    simp only [e0, e1]
    rw [bdry, deriv_hh_far h0 hc (hfar y (hfrD y hy))]
    have : ‖y - x‖ ≠ 0 := by
      intro h; apply hfrD y hy; rw [norm_eq_zero, sub_eq_zero] at h; rw [h]; exact hx
    field_simp
    ring
  rw [← hR, ← G0, ← G1, hL]

/-- Gauss's lemma: `∫_{∂D} ∂Φ₀(x,y)/∂n(y) ds(y) = -1` for `x ∈ D`. -/
theorem gauss (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) (x : R2) (hx : x ∈ D) :
    ∫ y, fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D y)
      ∂((Measure.hausdorffMeasure 1 : Measure R2).restrict (frontier D)) = -1 := by
  have hDo : IsOpen D := hD.1
  have hfrD : ∀ y ∈ frontier D, y ∉ D := fun y hy => by
    rw [frontier, hDo.interior_eq] at hy; exact hy.2
  have : ∫ y, fderiv ℝ (fun y' => Phi 0 x y') y (outwardNormal D y)
      ∂((Measure.hausdorffMeasure 1 : Measure R2).restrict (frontier D)) =
      ∫ y in frontier D, (((-(1 / (2 * Real.pi)) * @inner ℝ R2 _ (y - x) (outwardNormal D y) /
        ‖y - x‖ ^ 2 : ℝ)) : ℂ) ∂(Measure.hausdorffMeasure 1 : Measure R2) := by
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy => ?_
    have hxy : x ≠ y := fun h => hfrD y hy (h ▸ hx)
    exact phi_fd x y _ hxy
  rw [this, integral_complex_ofReal, gauss_real lam D hD x hx]
  simp

end GAU

open MeasureTheory Set Filter Topology Metric RoughSurfaceScattering

namespace VC

/-- chart normal as a function of the chart parameter -/
noncomputable def Nn (g : ℝ → ℝ) (s : ℝ) : R2 :=
  (Real.sqrt (1 + deriv g s ^ 2))⁻¹ • pt (-deriv g s) 1

lemma Nn_cd (lam : ℝ) (g : ℝ → ℝ) (hg : IsC2Lambda lam g) : ContDiff ℝ 1 (Nn g) := by
  have hd : ContDiff ℝ 1 (deriv g) := hg.1.iterate_deriv' 1 1
  have hpt : ContDiff ℝ 1 (fun s => pt (-deriv g s) 1) := by
    have : (fun s => pt (-deriv g s) 1) = fun s => (-deriv g s) • pt 1 0 + pt 0 1 := by
      funext s; rw [LDN.pt_eq, LDN.pt_eq, LDN.pt_eq]; simp
    rw [this]; exact (hd.neg.smul contDiff_const).add contDiff_const
  have hsq : ContDiff ℝ 1 (fun s => (Real.sqrt (1 + deriv g s ^ 2))⁻¹) :=
    ((contDiff_const.add (hd.pow 2)).sqrt (fun s => by positivity)).inv
      (fun s => (Real.sqrt_pos.2 (by positivity)).ne')
  exact hsq.fun_smul hpt

lemma chartN_lip (lam : ℝ) (Q : R2 ≃ₗᵢ[ℝ] R2) (p : R2) (g : ℝ → ℝ) (hg : IsC2Lambda lam g)
    (r : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y z : R2, |(Q (y - p)) 0| ≤ r → |(Q (z - p)) 0| ≤ r →
      ‖LDN0.chartNormal Q p g y - LDN0.chartNormal Q p g z‖ ≤ K * ‖y - z‖ := by
  obtain ⟨K, hK⟩ := ((Nn_cd lam g hg).contDiffOn (s := Icc (-r) r)).exists_lipschitzOnWith
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨K, K.2, fun y z hy hz => ?_⟩
  have h1 : LDN0.chartNormal Q p g y - LDN0.chartNormal Q p g z =
      Q.symm (Nn g ((Q (y - p)) 0) - Nn g ((Q (z - p)) 0)) := by
    simp [LDN0.chartNormal, Nn, map_sub]
  rw [h1, LinearIsometryEquiv.norm_map]
  refine (hK.norm_sub_le (abs_le.1 hy |>.elim fun a b => ⟨a, b⟩)
    (abs_le.1 hz |>.elim fun a b => ⟨a, b⟩)).trans ?_
  gcongr
  rw [Real.norm_eq_abs, ← PiLp.sub_apply, ← map_sub, show y - p - (z - p) = y - z by abel]
  exact (LDN0.abs_coord_le_norm _ 0).trans (by rw [LinearIsometryEquiv.norm_map])

lemma norm_n_le (D : Set R2) (y : R2) : ‖outwardNormal D y‖ ≤ 1 := by
  unfold outwardNormal
  split_ifs with h
  · exact h.choose_spec.1.le
  · simp

theorem normal_lip (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ frontier D, ∀ z ∈ frontier D,
      ‖outwardNormal D y - outwardNormal D z‖ ≤ L * ‖y - z‖ := by
  classical
  have hcpt : IsCompact (frontier D) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hD.2.2.1.closure.subset frontier_subset_closure)
  have hloc : ∀ p : frontier D, ∃ (Q : R2 ≃ₗᵢ[ℝ] R2) (r : ℝ) (g : ℝ → ℝ), 0 < r ∧
      IsC2Lambda lam g ∧ ∀ x ∈ ball (p : R2) r, (x ∈ D ↔ (Q (x - p)) 1 < g ((Q (x - p)) 0)) :=
    fun p => hD.2.2.2 p p.2
  choose Q r g hr hg hch using hloc
  have hK : ∀ p : frontier D, ∃ K : ℝ, 0 ≤ K ∧ ∀ y z : R2, |(Q p (y - p)) 0| ≤ r p →
      |(Q p (z - p)) 0| ≤ r p →
      ‖LDN0.chartNormal (Q p) p (g p) y - LDN0.chartNormal (Q p) p (g p) z‖ ≤ K * ‖y - z‖ :=
    fun p => chartN_lip lam (Q p) p (g p) (hg p) (r p)
  choose K hK0 hKl using hK
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover (fun p : frontier D => ball (p : R2) (r p))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hr ⟨y, hy⟩)⟩)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (ι := t) (c := fun i => ball ((i : frontier D) : R2) (r i))
    hcpt (fun _ => isOpen_ball) (by
      intro y hy
      obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (ht hy)
      exact mem_iUnion.2 ⟨⟨p, hp⟩, hyp⟩)
  have hsum0 : 0 ≤ ∑ i ∈ t, K i := Finset.sum_nonneg fun i _ => hK0 i
  refine ⟨2 / δ + ∑ i ∈ t, K i, by positivity, fun y hy z hz => ?_⟩
  by_cases hyz : ‖y - z‖ < δ
  · obtain ⟨⟨i, hit⟩, hball⟩ := hleb y hy
    have hyb : y ∈ ball (i : R2) (r i) := hball (mem_ball_self hδ)
    have hzb : z ∈ ball (i : R2) (r i) := hball (by rw [mem_ball, dist_comm, dist_eq_norm]; exact hyz)
    rw [LDN.normal_eq lam D hD.1 i (Q i) (r i) (g i) (hg i) (hch i) y hy hyb,
      LDN.normal_eq lam D hD.1 i (Q i) (r i) (g i) (hg i) (hch i) z hz hzb]
    have hc : ∀ w ∈ ball (i : R2) (r i), |(Q i (w - i)) 0| ≤ r i := fun w hw => by
      refine ((LDN0.abs_coord_le_norm _ 0).trans ?_)
      rw [LinearIsometryEquiv.norm_map]; rw [mem_ball, dist_eq_norm] at hw; exact hw.le
    refine (hKl i y z (hc y hyb) (hc z hzb)).trans ?_
    gcongr
    calc K i ≤ ∑ j ∈ t, K j := Finset.single_le_sum (fun j _ => hK0 j) hit
      _ ≤ _ := by linarith [show 0 ≤ 2 / δ by positivity]
  · push Not at hyz
    calc ‖outwardNormal D y - outwardNormal D z‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_; linarith [norm_n_le D y, norm_n_le D z]
      _ ≤ 2 / δ * ‖y - z‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; nlinarith
      _ ≤ _ := by gcongr; linarith

end VC

open MeasureTheory Set Filter Topology Metric RoughSurfaceScattering

namespace VC

/-- integrability of a function continuous on a compact set w.r.t. a finite measure on it -/
lemma int_of_contOn {E : Type*} [NormedAddCommGroup E] (S : Set R2) (hS : IsCompact S)
    (μ : Measure R2) [IsFiniteMeasure (μ.restrict S)] (f : R2 → E) (hf : ContinuousOn f S) :
    Integrable f (μ.restrict S) := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hf
  exact Integrable.of_bound (hf.aestronglyMeasurable hS.isClosed.measurableSet) C
    ((ae_restrict_iff' hS.isClosed.measurableSet).2 (ae_of_all _ hC))

/-- differentiation under the integral sign for kernels smooth off `S` -/
lemma diff_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set R2) (hS : IsCompact S)
    (μ : Measure R2) [IsFiniteMeasure (μ.restrict S)]
    (F : R2 → R2 → E) (F' : R2 → R2 → (R2 →L[ℝ] E))
    (hF : ∀ x ∉ S, ∀ y ∈ S, HasFDerivAt (fun x => F x y) (F' x y) x)
    (hFc : ContinuousOn (Function.uncurry F) (Sᶜ ×ˢ S))
    (hF'c : ContinuousOn (Function.uncurry F') (Sᶜ ×ˢ S)) (x0 : R2) (hx0 : x0 ∉ S) :
    HasFDerivAt (fun x => ∫ y, F x y ∂(μ.restrict S)) (∫ y, F' x0 y ∂(μ.restrict S)) x0 := by
  have hSo : IsOpen Sᶜ := hS.isClosed.isOpen_compl
  obtain ⟨ρ, hρ, hρS⟩ := Metric.isOpen_iff.1 hSo x0 hx0
  have hcb : closedBall x0 (ρ / 2) ⊆ Sᶜ := (closedBall_subset_ball (by linarith)).trans hρS
  have hK : IsCompact (closedBall x0 (ρ / 2) ×ˢ S) := (isCompact_closedBall _ _).prod hS
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hF'c.mono (prod_mono hcb le_rfl))
  have hsec : ∀ x ∉ S, ContinuousOn (F x) S := fun x hx =>
    hFc.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)
  have hsec' : ∀ x ∉ S, ContinuousOn (F' x) S := fun x hx =>
    hF'c.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)
  have hms := hS.isClosed.measurableSet
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => B)
    (s := ball x0 (ρ / 2)) (ball_mem_nhds x0 (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [ball_mem_nhds x0 hρ] with x hx
    exact (hsec x (hρS hx)).aestronglyMeasurable hms
  · exact int_of_contOn S hS μ _ (hsec x0 hx0)
  · exact (hsec' x0 hx0).aestronglyMeasurable hms
  · refine (ae_restrict_iff' hms).2 (ae_of_all _ fun y hy x hx => ?_)
    exact hB (x, y) ⟨ball_subset_closedBall hx, hy⟩
  · exact integrable_const _
  · refine (ae_restrict_iff' hms).2 (ae_of_all _ fun y hy x hx => ?_)
    exact hF x (hρS ((ball_subset_ball (by linarith)) hx)) y hy

end VC

open MeasureTheory Set Filter Topology Metric RoughSurfaceScattering

namespace VC

/-- derivative in `x` of `⟨y - x, n⟩ / ‖y - x‖²` -/
noncomputable def Lx (x y n : R2) : R2 →L[ℝ] ℝ :=
  (‖y - x‖ ^ 2)⁻¹ • ((2 * (@inner ℝ R2 _ (y - x) n / ‖y - x‖ ^ 2)) • innerSL ℝ (y - x) -
    innerSL ℝ n)

lemma kappa_hasFDerivAt (x y n : R2) (hxy : x ≠ y) :
    HasFDerivAt (fun x => @inner ℝ R2 _ (y - x) n / ‖y - x‖ ^ 2) (Lx x y n) x := by
  have hw : HasFDerivAt (fun x : R2 => y - x) (-(ContinuousLinearMap.id ℝ R2)) x :=
    (hasFDerivAt_id x).const_sub y
  have hp := hw.inner ℝ (hasFDerivAt_const n x)
  have hq := hw.norm_sq
  have hne : ‖y - x‖ ^ 2 ≠ 0 := by
    have : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    positivity
  have hd := hp.mul ((hasDerivAt_inv hne).comp_hasFDerivAt x hq)
  rw [show (fun x => @inner ℝ R2 _ (y - x) n / ‖y - x‖ ^ 2) =
    fun x => @inner ℝ R2 _ (y - x) n * (‖y - x‖ ^ 2)⁻¹ from by funext x; rw [div_eq_mul_inv]]
  refine hd.congr_fderiv ?_
  ext h
  simp [Lx, fderivInnerCLM_apply, inner_neg_left]
  have hw0 : ‖y - x‖ ≠ 0 := by
    have : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    exact norm_ne_zero_iff.mpr this
  rw [real_inner_comm h n]
  field_simp
  ring

lemma Lx_norm_le (x y n : R2) (hxy : x ≠ y) (hn : ‖n‖ ≤ 1) :
    ‖Lx x y n‖ ≤ 3 / ‖y - x‖ ^ 2 := by
  have hw0 : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  simp only [Lx, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    innerSL_apply_apply, smul_eq_mul]
  have h1 := abs_real_inner_le_norm (y - x) n
  have h2 := abs_real_inner_le_norm (y - x) h
  have h3 := abs_real_inner_le_norm n h
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  have hh := norm_nonneg h
  have key : |2 * (@inner ℝ R2 _ (y - x) n / ‖y - x‖ ^ 2) * @inner ℝ R2 _ (y - x) h -
      @inner ℝ R2 _ n h| ≤ 3 * ‖h‖ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_two, abs_of_pos (by positivity : (0:ℝ) < ‖y - x‖ ^ 2)]
    have e1 : |@inner ℝ R2 _ (y - x) n| / ‖y - x‖ ^ 2 ≤ 1 / ‖y - x‖ := by
      rw [div_le_div_iff₀ (by positivity) hw0]
      nlinarith [mul_le_mul_of_nonneg_left hn (norm_nonneg (y - x))]
    calc 2 * (|@inner ℝ R2 _ (y - x) n| / ‖y - x‖ ^ 2) * |@inner ℝ R2 _ (y - x) h| +
          |@inner ℝ R2 _ n h|
        ≤ 2 * (1 / ‖y - x‖) * (‖y - x‖ * ‖h‖) + ‖n‖ * ‖h‖ := by gcongr
      _ ≤ 2 * (1 / ‖y - x‖) * (‖y - x‖ * ‖h‖) + 1 * ‖h‖ := by gcongr
      _ = 3 * ‖h‖ := by field_simp; ring
  calc (‖y - x‖ ^ 2)⁻¹ * |_| ≤ (‖y - x‖ ^ 2)⁻¹ * (3 * ‖h‖) := by gcongr
    _ = 3 / ‖y - x‖ ^ 2 * ‖h‖ := by ring

lemma Lx_continuousOn {X : Type*} [TopologicalSpace X] (fx fy fn : X → R2) (s : Set X)
    (hx : ContinuousOn fx s) (hy : ContinuousOn fy s) (hn : ContinuousOn fn s)
    (hne : ∀ t ∈ s, fx t ≠ fy t) : ContinuousOn (fun t => Lx (fx t) (fy t) (fn t)) s := by
  have hd : ContinuousOn (fun t => fy t - fx t) s := hy.sub hx
  have hsq : ContinuousOn (fun t => ‖fy t - fx t‖ ^ 2) s := (hd.norm).pow 2
  have hsq0 : ∀ t ∈ s, ‖fy t - fx t‖ ^ 2 ≠ 0 := fun t ht => by
    have : fy t - fx t ≠ 0 := sub_ne_zero.mpr (Ne.symm (hne t ht))
    positivity
  have hI := (innerSL ℝ (E := R2)).continuous
  unfold Lx
  refine (hsq.inv₀ hsq0).smul (ContinuousOn.sub ?_ (hI.comp_continuousOn hn))
  refine ContinuousOn.smul (f := fun t => (2:ℝ) * (@inner ℝ R2 _ (fy t - fx t) (fn t) / ‖fy t - fx t‖ ^ 2)) ?_ (hI.comp_continuousOn hd)
  exact continuousOn_const.mul ((hd.inner hn).div hsq hsq0)


/-- the double-layer kernel `∂Φ₀(x,y)/∂n(y)` (real form) -/
noncomputable def kap (D : Set R2) (x y : R2) : ℝ :=
  -(1 / (2 * Real.pi)) * (@inner ℝ R2 _ (y - x) (outwardNormal D y) / ‖y - x‖ ^ 2)

noncomputable def kapD (D : Set R2) (x y : R2) : R2 →L[ℝ] ℝ :=
  (-(1 / (2 * Real.pi))) • Lx x y (outwardNormal D y)

lemma kap_hasF (D : Set R2) (x y : R2) (hxy : x ≠ y) :
    HasFDerivAt (fun x => kap D x y) (kapD D x y) x :=
  (kappa_hasFDerivAt x y _ hxy).const_mul _

lemma ne_of_S {D : Set R2} {x y : R2} (hx : x ∉ frontier D) (hy : y ∈ frontier D) : x ≠ y :=
  fun h => hx (h ▸ hy)

lemma kap_cont (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) :
    ContinuousOn (Function.uncurry (kap D)) ((frontier D)ᶜ ×ˢ frontier D) := by
  have hN := DIV.normal_contOn lam D hD
  have h2 : ContinuousOn (fun q : R2 × R2 => q.2 - q.1) ((frontier D)ᶜ ×ˢ frontier D) := by fun_prop
  have hn : ContinuousOn (fun q : R2 × R2 => outwardNormal D q.2) ((frontier D)ᶜ ×ˢ frontier D) :=
    hN.comp continuous_snd.continuousOn (fun q hq => hq.2)
  have hne : ∀ q ∈ (frontier D)ᶜ ×ˢ frontier D, ‖q.2 - q.1‖ ^ 2 ≠ 0 := fun q hq => by
    have : q.2 - q.1 ≠ 0 := sub_ne_zero.2 (ne_of_S hq.1 hq.2).symm
    positivity
  exact continuousOn_const.mul ((h2.inner hn).div (h2.norm.pow 2) hne)

lemma kapD_cont (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) :
    ContinuousOn (Function.uncurry (kapD D)) ((frontier D)ᶜ ×ˢ frontier D) := by
  have hN := DIV.normal_contOn lam D hD
  have hn : ContinuousOn (fun q : R2 × R2 => outwardNormal D q.2) ((frontier D)ᶜ ×ˢ frontier D) :=
    hN.comp continuous_snd.continuousOn (fun q hq => hq.2)
  exact (Lx_continuousOn (fun q : R2 × R2 => q.1) (fun q => q.2) _ _ continuous_fst.continuousOn
    continuous_snd.continuousOn hn (fun q hq => ne_of_S hq.1 hq.2)).const_smul (-(1 / (2 * Real.pi)) : ℝ)

lemma fin_meas (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) :
    IsFiniteMeasure ((Measure.hausdorffMeasure 1 : Measure R2).restrict (frontier D)) :=
  isFiniteMeasure_restrict.2 (frontier_hausdorff_finite lam D hD)

lemma cpt (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) : IsCompact (frontier D) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (hD.2.2.1.closure.subset frontier_subset_closure)

lemma notS (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) {x : R2} (hx : x ∈ D) :
    x ∉ frontier D := fun h => by
  rw [frontier, hD.1.interior_eq] at h; exact h.2 hx

/-- Gauss's lemma differentiated: `∫ ∇ₓ ∂Φ₀/∂n = 0` inside `D` -/
theorem kapD_int_zero (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) (x : R2) (hx : x ∈ D) :
    ∫ y, kapD D x y ∂((Measure.hausdorffMeasure 1 : Measure R2).restrict (frontier D)) = 0 := by
  have := fin_meas lam D hD
  have h1 := diff_int (frontier D) (cpt lam D hD) (Measure.hausdorffMeasure 1) (kap D) (kapD D)
    (fun x hx y hy => kap_hasF D x y (ne_of_S hx hy)) (kap_cont lam D hD) (kapD_cont lam D hD) x
    (notS lam D hD hx)
  have hconst : (fun x => ∫ y, kap D x y ∂((Measure.hausdorffMeasure 1 : Measure R2).restrict
      (frontier D))) =ᶠ[𝓝 x] fun _ => (-1 : ℝ) := by
    filter_upwards [hD.1.mem_nhds hx] with x' hx'
    rw [← GAU.gauss_real lam D hD x' hx']
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [kap]; ring
  have h2 := (hasFDerivAt_const (𝕜 := ℝ) (-1 : ℝ) x).congr_of_eventuallyEq hconst
  exact h1.unique h2

end VC

open MeasureTheory Set Filter Topology Metric RoughSurfaceScattering

namespace VC
open GAU

lemma setup (D : Set R2) (hDo : IsOpen D) (x : R2) (hx : x ∈ D) :
    ∃ c0 c1 : ℝ, 0 < c0 ∧ c0 < c1 ∧ ∀ y, y ∉ D → c1 < ‖y - x‖ ^ 2 := by
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hDo x hx
  refine ⟨(r / 2) ^ 2 / 2, (r / 2) ^ 2, by positivity, by nlinarith [sq_pos_of_pos hr], ?_⟩
  intro y hy
  have : r ≤ ‖y - x‖ := by
    by_contra h; push Not at h
    exact hy (hrD (by rw [mem_ball, dist_eq_norm]; exact h))
  nlinarith

lemma FF_symm {c0 c1 : ℝ} (h0 : 0 < c0) (hc : c0 < c1) (x y v w : R2) :
    fderiv ℝ (FF c0 c1 x v) y w = fderiv ℝ (FF c0 c1 x w) y v := by
  rw [(FF_hasF h0 hc x v y).fderiv, (FF_hasF h0 hc x w y).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    innerSL_apply_apply]
  rw [real_inner_comm v w, real_inner_comm (y - x) w, real_inner_comm (y - x) v]
  ring

lemma FF_far {c0 c1 : ℝ} (h0 : 0 < c0) (hc : c0 < c1) (x v y : R2) (h : c1 < ‖y - x‖ ^ 2) :
    FF c0 c1 x v y = -(1 / (2 * Real.pi)) * (@inner ℝ R2 _ v (y - x) / ‖y - x‖ ^ 2) := by
  have hp : 0 < ‖y - x‖ ^ 2 := by linarith
  rw [FF, deriv_hh_far h0 hc h, innerSL_apply_apply]
  field_simp; ring

lemma bd_int (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) (f : R2 → ℝ)
    (hf : ContinuousOn f (frontier D)) :
    IntegrableOn f (frontier D) (Measure.hausdorffMeasure 1) := by
  have := fin_meas lam D hD
  exact int_of_contOn (frontier D) (cpt lam D hD) _ f hf

lemma dom_int (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) (f : R2 → ℝ)
    (hf : Continuous f) : IntegrableOn f D := by
  have hcl : IsCompact (closure D) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hD.2.2.1.closure
  exact (hf.continuousOn.integrableOn_compact hcl).mono_set subset_closure

/-- tangential exactness: `∫_{∂D} ∂_τ Φ₀(x,·) ds = 0` -/
theorem tang_zero (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) (x : R2) (hx : x ∈ D) :
    ∫ y in frontier D, (@inner ℝ R2 _ (pt 1 0) (y - x) * @inner ℝ R2 _ (pt 0 1) (outwardNormal D y) -
      @inner ℝ R2 _ (pt 0 1) (y - x) * @inner ℝ R2 _ (pt 1 0) (outwardNormal D y)) / ‖y - x‖ ^ 2
      ∂(Measure.hausdorffMeasure 1 : Measure R2) = 0 := by
  obtain ⟨c0, c1, h0, hc, hfar⟩ := setup D hD.1 x hx
  have hfrD : ∀ y ∈ frontier D, y ∉ D := fun y hy => by
    rw [frontier, hD.1.interior_eq] at hy; exact hy.2
  set e0 : R2 := pt 1 0
  set e1 : R2 := pt 0 1
  have G0 := DIV.glob_div lam D hD (FF c0 c1 x e0) (FF_cd h0 hc x e0) e1
  have G1 := DIV.glob_div lam D hD (FF c0 c1 x e1) (FF_cd h0 hc x e1) e0
  have hL : ∫ x' in D, fderiv ℝ (FF c0 c1 x e0) x' e1 = ∫ x' in D, fderiv ℝ (FF c0 c1 x e1) x' e0 :=
    integral_congr_ae (ae_of_all _ fun y => FF_symm h0 hc x y e0 e1)
  have hc' : ∀ v w : R2, ContinuousOn (fun y => FF c0 c1 x v y * @inner ℝ R2 _ w (outwardNormal D y))
      (frontier D) := fun v w =>
    (FF_cd h0 hc x v).continuous.continuousOn.mul
      (continuousOn_const.inner (DIV.normal_contOn lam D hD))
  have hsub := integral_sub (bd_int lam D hD _ (hc' e0 e1)) (bd_int lam D hD _ (hc' e1 e0))
  rw [← G0, ← G1, hL, sub_self] at hsub
  have hk : (-(1 / (2 * Real.pi))) ≠ 0 := by
    have : 0 < 1 / (2 * Real.pi) := by positivity
    linarith
  have : ∫ y in frontier D, (FF c0 c1 x e0 y * @inner ℝ R2 _ e1 (outwardNormal D y) -
      FF c0 c1 x e1 y * @inner ℝ R2 _ e0 (outwardNormal D y)) ∂(Measure.hausdorffMeasure 1 : Measure R2) =
      (-(1 / (2 * Real.pi))) * ∫ y in frontier D, (@inner ℝ R2 _ e0 (y - x) *
        @inner ℝ R2 _ e1 (outwardNormal D y) - @inner ℝ R2 _ e1 (y - x) *
        @inner ℝ R2 _ e0 (outwardNormal D y)) / ‖y - x‖ ^ 2
        ∂(Measure.hausdorffMeasure 1 : Measure R2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy => ?_
    rw [FF_far h0 hc x _ y (hfar y (hfrD y hy)), FF_far h0 hc x _ y (hfar y (hfrD y hy))]
    ring
  rw [this] at hsub
  exact (mul_eq_zero.1 hsub).resolve_left hk

/-- the real fundamental solution `Φ₀(x,y) = -(1/4π) log ‖y-x‖²` -/
noncomputable def phr (x y : R2) : ℝ := -(1 / (4 * Real.pi)) * Real.log (‖y - x‖ ^ 2)

lemma kk_supp {c0 c1 : ℝ} (h0 : 0 < c0) (hc : c0 < c1) (e : R2) :
    Integrable (fun w : R2 => @inner ℝ R2 _ e w * (4 * deriv (kk c0 c1) (‖w‖ ^ 2))) := by
  have hkc : Continuous (deriv (kk c0 c1)) := (kk_cd h0 hc).continuous_deriv le_rfl
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : R2) (Real.sqrt c1 + 1)) fun w hw => ?_
  have hw' : Real.sqrt c1 < ‖w‖ := by
    simp only [mem_closedBall, dist_zero_right, not_le] at hw; linarith
  rw [kk_const_far h0 hc (Real.lt_sq_of_sqrt_lt hw')]; simp

lemma rad_aff {c0 c1 : ℝ} (h0 : 0 < c0) (hc : c0 < c1) (x e z : R2) :
    ∫ y : R2, @inner ℝ R2 _ e (y - z) * (4 * deriv (kk c0 c1) (‖y - x‖ ^ 2)) =
      -@inner ℝ R2 _ e (x - z) := by
  have hkc : Continuous (deriv (kk c0 c1)) := (kk_cd h0 hc).continuous_deriv le_rfl
  rw [← integral_add_right_eq_self _ x]
  simp only [add_sub_cancel_right]
  have hsplit : (fun w : R2 => @inner ℝ R2 _ e (w + x - z) * (4 * deriv (kk c0 c1) (‖w‖ ^ 2))) =
      fun w => @inner ℝ R2 _ e w * (4 * deriv (kk c0 c1) (‖w‖ ^ 2)) +
        @inner ℝ R2 _ e (x - z) * (4 * deriv (kk c0 c1) (‖w‖ ^ 2)) := by
    funext w; rw [show w + x - z = w + (x - z) by abel, inner_add_right]; ring
  have hI2 : Integrable (fun w : R2 => 4 * deriv (kk c0 c1) (‖w‖ ^ 2)) := by
    have := kk_supp h0 hc (pt 1 0)
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R2) (Real.sqrt c1 + 1)) fun w hw => ?_
    have hw' : Real.sqrt c1 < ‖w‖ := by
      simp only [mem_closedBall, dist_zero_right, not_le] at hw; linarith
    rw [kk_const_far h0 hc (Real.lt_sq_of_sqrt_lt hw')]; simp
  rw [hsplit, integral_add (kk_supp h0 hc e) (hI2.const_mul _), integral_const_mul, radial h0 hc]
  have hodd : ∫ w : R2, @inner ℝ R2 _ e w * (4 * deriv (kk c0 c1) (‖w‖ ^ 2)) = 0 := by
    have h := integral_neg_eq_self (fun w : R2 => @inner ℝ R2 _ e w * (4 * deriv (kk c0 c1) (‖w‖ ^ 2)))
      volume
    simp only [inner_neg_right, norm_neg, neg_mul] at h
    rw [integral_neg] at h
    linarith
  rw [hodd]; ring

lemma U_hasF {c0 c1 : ℝ} (h0 : 0 < c0) (hc : c0 < c1) (x y : R2) :
    HasFDerivAt (fun y : R2 => hh c0 c1 (‖y - x‖ ^ 2))
      (deriv (hh c0 c1) (‖y - x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ (y - x))) y :=
  (((hh_cd h0 hc).differentiable two_ne_zero) _).hasDerivAt.comp_hasFDerivAt y (hN x y)

/-- Green's identity for an affine density -/
theorem green_aff (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) (x : R2) (hx : x ∈ D)
    (e z : R2) :
    ∫ y in frontier D, kap D x y * @inner ℝ R2 _ e (y - z) ∂(Measure.hausdorffMeasure 1 : Measure R2) =
      -@inner ℝ R2 _ e (x - z) +
        ∫ y in frontier D, phr x y * @inner ℝ R2 _ e (outwardNormal D y)
          ∂(Measure.hausdorffMeasure 1 : Measure R2) := by
  obtain ⟨c0, c1, h0, hc, hfar⟩ := setup D hD.1 x hx
  have hfrD : ∀ y ∈ frontier D, y ∉ D := fun y hy => by
    rw [frontier, hD.1.interior_eq] at hy; exact hy.2
  set e0 : R2 := pt 1 0
  set e1 : R2 := pt 0 1
  set U : R2 → ℝ := fun y => hh c0 c1 (‖y - x‖ ^ 2) with hU
  set ℓ : R2 → ℝ := fun y => @inner ℝ R2 _ e (y - z) with hℓ
  set f : R2 → R2 → ℝ := fun v y => ℓ y * FF c0 c1 x v y - U y * @inner ℝ R2 _ e v with hf
  have hℓd : ∀ y, HasFDerivAt ℓ (innerSL ℝ e) y := fun y => by
    have := ((innerSL ℝ e).hasFDerivAt (x := y - z)).comp y ((hasFDerivAt_id y).sub_const z)
    exact this.congr_fderiv (by ext w; simp)
  have hUc : ContDiff ℝ 1 U :=
    ((hh_cd h0 hc).of_le (by norm_num)).comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hℓc : ContDiff ℝ 1 ℓ := (innerSL ℝ e).contDiff.comp (contDiff_id.sub contDiff_const)
  have hfc : ∀ v, ContDiff ℝ 1 (f v) := fun v =>
    (hℓc.mul (FF_cd h0 hc x v)).sub (hUc.mul contDiff_const)
  have hfd : ∀ v y, fderiv ℝ (f v) y v = ℓ y * fderiv ℝ (FF c0 c1 x v) y v := by
    intro v y
    have h := ((hℓd y).mul (FF_hasF h0 hc x v y)).sub ((U_hasF h0 hc x y).mul_const
      (@inner ℝ R2 _ e v))
    have h' : HasFDerivAt (f v) _ y := h
    rw [h'.fderiv, ← (FF_hasF h0 hc x v y).fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply, FF]
    rw [real_inner_comm (y - x) v]; ring
  have G0 := DIV.glob_div lam D hD (f e0) (hfc e0) e0
  have G1 := DIV.glob_div lam D hD (f e1) (hfc e1) e1
  have hintD : ∀ v : R2, IntegrableOn (fun y => fderiv ℝ (f v) y v) D := fun v =>
    dom_int lam D hD _ (((hfc v).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hintB : ∀ v : R2, IntegrableOn (fun y => f v y * @inner ℝ R2 _ v (outwardNormal D y))
      (frontier D) (Measure.hausdorffMeasure 1) := fun v =>
    bd_int lam D hD _ ((hfc v).continuous.continuousOn.mul
      (continuousOn_const.inner (DIV.normal_contOn lam D hD)))
  have hL : (∫ y in D, fderiv ℝ (f e0) y e0) + ∫ y in D, fderiv ℝ (f e1) y e1 =
      -@inner ℝ R2 _ e (x - z) := by
    rw [← integral_add (hintD e0) (hintD e1)]
    simp_rw [hfd, ← mul_add, e0, e1, lap h0 hc x]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [kk_const_far h0 hc (hfar y hy)]; simp]
    exact rad_aff h0 hc x e z
  have hR : (∫ y in frontier D, f e0 y * @inner ℝ R2 _ e0 (outwardNormal D y)
        ∂(Measure.hausdorffMeasure 1 : Measure R2)) +
      ∫ y in frontier D, f e1 y * @inner ℝ R2 _ e1 (outwardNormal D y)
        ∂(Measure.hausdorffMeasure 1 : Measure R2) =
      ∫ y in frontier D, (kap D x y * @inner ℝ R2 _ e (y - z) -
        phr x y * @inner ℝ R2 _ e (outwardNormal D y)) ∂(Measure.hausdorffMeasure 1 : Measure R2) := by
    rw [← integral_add (hintB e0) (hintB e1)]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy => ?_
    have hyf := hfar y (hfrD y hy)
    have hp : 0 < ‖y - x‖ ^ 2 := by linarith
    have hb := bdry (c0 := c0) (c1 := c1) x (outwardNormal D y) y
    have hs := sum_in e (outwardNormal D y)
    simp only [hf, hU, hℓ, e0, e1]
    rw [hh_far hc hyf.le]
    have key : (@inner ℝ R2 _ e (y - z) * FF c0 c1 x (pt 1 0) y -
          -(1 / (4 * Real.pi)) * Real.log (‖y - x‖ ^ 2) * @inner ℝ R2 _ e (pt 1 0)) *
          @inner ℝ R2 _ (pt 1 0) (outwardNormal D y) +
        (@inner ℝ R2 _ e (y - z) * FF c0 c1 x (pt 0 1) y -
          -(1 / (4 * Real.pi)) * Real.log (‖y - x‖ ^ 2) * @inner ℝ R2 _ e (pt 0 1)) *
          @inner ℝ R2 _ (pt 0 1) (outwardNormal D y) =
        @inner ℝ R2 _ e (y - z) * (FF c0 c1 x (pt 1 0) y * @inner ℝ R2 _ (pt 1 0) (outwardNormal D y) +
          FF c0 c1 x (pt 0 1) y * @inner ℝ R2 _ (pt 0 1) (outwardNormal D y)) -
        -(1 / (4 * Real.pi)) * Real.log (‖y - x‖ ^ 2) *
          (@inner ℝ R2 _ (pt 1 0) e * @inner ℝ R2 _ (pt 1 0) (outwardNormal D y) +
            @inner ℝ R2 _ (pt 0 1) e * @inner ℝ R2 _ (pt 0 1) (outwardNormal D y)) := by
      rw [real_inner_comm (pt 1 0) e, real_inner_comm (pt 0 1) e]; ring
    rw [key, hb, hs, deriv_hh_far h0 hc hyf, kap, phr]
    field_simp; ring
  rw [integral_sub (bd_int lam D hD _ ?_) (bd_int lam D hD _ ?_)] at hR
  · rw [← G0, ← G1, hL] at hR
    linarith
  · exact (kap_cont lam D hD).comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy => ⟨notS lam D hD hx, hy⟩) |>.mul (by fun_prop)
  · refine ContinuousOn.mul ?_ (continuousOn_const.inner (DIV.normal_contOn lam D hD))
    refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun y hy => ?_)
    have : y - x ≠ 0 := sub_ne_zero.2 (ne_of_S (notS lam D hD hx) hy).symm
    positivity

end VC

open MeasureTheory Set Filter Topology Metric RoughSurfaceScattering

namespace VC

lemma n_unit (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) (y : R2) (hy : y ∈ frontier D) :
    ‖outwardNormal D y‖ = 1 := by
  obtain ⟨Q, r, g, hr, hg, hch⟩ := hD.2.2.2 y hy
  rw [LDN.normal_eq lam D hD.1 y Q r g hg hch y hy (mem_ball_self hr)]
  exact (LDN0.chart_isOutwardNormal lam D hD.1 y Q r g hg hch y hy (mem_ball_self hr)).1

lemma front_ne (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) : (frontier D).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, ← isClopen_iff_frontier_eq_empty] at h
  have := h.eq_univ hD.2.1.nonempty
  exact NormedSpace.unbounded_univ ℝ R2 (this ▸ hD.2.2.1)

lemma nearest (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) (x : R2) :
    ∃ z ∈ frontier D, ∀ y ∈ frontier D, ‖z - x‖ ≤ ‖y - x‖ := by
  obtain ⟨z, hz, hd⟩ := (cpt lam D hD).exists_infDist_eq_dist (front_ne lam D hD) x
  refine ⟨z, hz, fun y hy => ?_⟩
  have := infDist_le_dist_of_mem (x := x) hy
  rw [hd, dist_comm, dist_comm x y, dist_eq_norm, dist_eq_norm] at this
  exact this

/-- the basic "subtract the value at the nearest point" estimate -/
lemma sub_bound (S : Set R2) (μ : Measure R2) (hμ : μ S < ⊤) (x z : R2) (hxS : x ∉ S)
    (hz : ∀ y ∈ S, ‖z - x‖ ≤ ‖y - x‖) (k φ : R2 → ℝ) (A L : ℝ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hkb : ∀ y ∈ S, |k y| ≤ A / ‖y - x‖) (hφb : ∀ y ∈ S, |φ y - φ z| ≤ L * ‖y - z‖) :
    |∫ y in S, k y * (φ y - φ z) ∂μ| ≤ 2 * A * L * μ.real S := by
  have := norm_setIntegral_le_of_norm_le_const (f := fun y => k y * (φ y - φ z)) (C := 2 * A * L) hμ
    (fun y hy => by
      have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hxS (h ▸ hy))
      have hyz : ‖y - z‖ ≤ 2 * ‖y - x‖ := by
        calc ‖y - z‖ = ‖(y - x) - (z - x)‖ := by congr 1; abel
          _ ≤ ‖y - x‖ + ‖z - x‖ := norm_sub_le _ _
          _ ≤ _ := by linarith [hz y hy]
      rw [Real.norm_eq_abs, abs_mul]
      calc |k y| * |φ y - φ z| ≤ A / ‖y - x‖ * (L * (2 * ‖y - x‖)) := by
            gcongr
            · exact hkb y hy
            · exact (hφb y hy).trans (by gcongr)
        _ = 2 * A * L := by field_simp)
  simpa [Real.norm_eq_abs] using this

lemma cross_le (u v : R2) : |u 0 * v 1 - u 1 * v 0| ≤ ‖u‖ * ‖v‖ := by
  have hu : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp [Fin.sum_univ_two]
  have hv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp [Fin.sum_univ_two]
  rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v)), ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, hu, hv]; nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1)]

lemma dot_le (u v : R2) : |u 0 * v 0 + u 1 * v 1| ≤ ‖u‖ * ‖v‖ := by
  have := abs_real_inner_le_norm u v
  rwa [LDN.inner2] at this

/-- boundedness of the gradient of the single-layer potential with Lipschitz density -/
theorem sl_grad (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ D, ∀ (ψ : R2 → ℝ) (Lψ Mψ : ℝ), 0 ≤ Lψ → 0 ≤ Mψ →
      ContinuousOn ψ (frontier D) →
      (∀ y ∈ frontier D, ∀ y' ∈ frontier D, |ψ y - ψ y'| ≤ Lψ * ‖y - y'‖) →
      (∀ y ∈ frontier D, |ψ y| ≤ Mψ) → ∀ h : R2,
      |∫ y in frontier D, ψ y * (@inner ℝ R2 _ (y - x) h / ‖y - x‖ ^ 2)
        ∂(Measure.hausdorffMeasure 1 : Measure R2)| ≤ C * (Lψ + Mψ) * ‖h‖ := by
  obtain ⟨Ln, hLn0, hLn⟩ := normal_lip lam D hD
  set S := frontier D with hS
  set μ : Measure R2 := Measure.hausdorffMeasure 1
  have hμS : μ S < ⊤ := lt_top_iff_ne_top.2 (frontier_hausdorff_finite lam D hD)
  set m := μ.real S
  have hm : 0 ≤ m := measureReal_nonneg
  refine ⟨2 * m + 4 * Ln * m + 2 * Real.pi, by positivity, ?_⟩
  intro x hx ψ Lψ Mψ hL0 hM0 hψc hψL hψM h
  have hxS := notS lam D hD hx
  obtain ⟨z, hzS, hz⟩ := nearest lam D hD x
  set n := outwardNormal D
  have hnc : ContinuousOn n S := DIV.normal_contOn lam D hD
  have hne : ∀ y ∈ S, ‖y - x‖ ^ 2 ≠ 0 := fun y hy => by
    have : y - x ≠ 0 := sub_ne_zero.2 (ne_of_S hxS hy).symm
    positivity
  have hpos : ∀ y ∈ S, 0 < ‖y - x‖ := fun y hy => norm_pos_iff.2 (sub_ne_zero.2 (ne_of_S hxS hy).symm)
  have hi : ∀ f : R2 → ℝ, ContinuousOn f S → IntegrableOn f S μ := fun f hf => bd_int lam D hD f hf
  have hN : ContinuousOn (fun y : R2 => ‖y - x‖ ^ 2) S := by fun_prop
  have hc0 : ContinuousOn (fun y : R2 => (n y) 0) S := (PiLp.continuous_apply 2 _ 0).comp_continuousOn hnc
  have hc1 : ContinuousOn (fun y : R2 => (n y) 1) S := (PiLp.continuous_apply 2 _ 1).comp_continuousOn hnc
  have ha0 : Continuous (fun y : R2 => (y - x) 0) := (PiLp.continuous_apply 2 _ 0).comp (by fun_prop)
  have ha1 : Continuous (fun y : R2 => (y - x) 1) := (PiLp.continuous_apply 2 _ 1).comp (by fun_prop)
  -- kernels
  set k1 : R2 → ℝ := fun y => @inner ℝ R2 _ (y - x) h / ‖y - x‖ ^ 2
  set k2 : R2 → ℝ := fun y => @inner ℝ R2 _ (y - x) (n y) / ‖y - x‖ ^ 2
  set k4 : R2 → ℝ := fun y => ((y - x) 1 * (n y) 0 - (y - x) 0 * (n y) 1) / ‖y - x‖ ^ 2
  set P : R2 → ℝ := fun y => @inner ℝ R2 _ (n y) h
  set R : R2 → ℝ := fun y => (n y) 0 * h 1 - (n y) 1 * h 0
  have ck1 : ContinuousOn k1 S := ContinuousOn.div (by fun_prop) hN hne
  have ck2 : ContinuousOn k2 S := ContinuousOn.div ((continuousOn_id.sub continuousOn_const).inner hnc) hN hne
  have ck4 : ContinuousOn k4 S :=
    ContinuousOn.div ((ha1.continuousOn.mul hc0).sub (ha0.continuousOn.mul hc1)) hN hne
  have cP : ContinuousOn P S := hnc.inner continuousOn_const
  have cR : ContinuousOn R S := (hc0.mul continuousOn_const).sub (hc1.mul continuousOn_const)
  -- Gauss and tangential identities
  have hI2 : ∫ y in S, k2 y ∂μ = 2 * Real.pi := by
    have hg := GAU.gauss_real lam D hD x hx
    have : ∫ y in S, k2 y ∂μ = -(2 * Real.pi) * ∫ y in S, (-(1 / (2 * Real.pi)) *
        @inner ℝ R2 _ (y - x) (outwardNormal D y) / ‖y - x‖ ^ 2) ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [k2, n]; field_simp
    rw [this, hg]; ring
  have hI4 : ∫ y in S, k4 y ∂μ = 0 := by
    have ht := tang_zero lam D hD x hx
    have : ∫ y in S, k4 y ∂μ = -∫ y in S, (@inner ℝ R2 _ (pt 1 0) (y - x) *
        @inner ℝ R2 _ (pt 0 1) (outwardNormal D y) - @inner ℝ R2 _ (pt 0 1) (y - x) *
        @inner ℝ R2 _ (pt 1 0) (outwardNormal D y)) / ‖y - x‖ ^ 2 ∂μ := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [k4, n, GAU.inner_pt]; ring
    rw [this, ht, neg_zero]
  -- decomposition of `k1`
  have hdec : ∀ y ∈ S, k1 y = k2 y * (P y - P z) + P z * k2 y + (k4 y * (R y - R z) + R z * k4 y) := by
    intro y hy
    have hu := n_unit lam D hD y hy
    have hu2 : (n y) 0 ^ 2 + (n y) 1 ^ 2 = 1 := by
      have : ‖n y‖ ^ 2 = 1 := by rw [hu]; norm_num
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at this
      simpa [Fin.sum_univ_two] using this
    have key : (y - x) 0 * h 0 + (y - x) 1 * h 1 =
        ((y - x) 0 * (n y) 0 + (y - x) 1 * (n y) 1) * ((n y) 0 * h 0 + (n y) 1 * h 1) +
        ((y - x) 1 * (n y) 0 - (y - x) 0 * (n y) 1) * ((n y) 0 * h 1 - (n y) 1 * h 0) := by
      linear_combination (-(((y - x) 0) * h 0 + ((y - x) 1) * h 1)) * hu2
    simp only [k1, k2, k4, P, R, LDN.inner2]
    rw [key]; ring
  have hk1 : ∫ y in S, k1 y ∂μ = (∫ y in S, k2 y * (P y - P z) ∂μ) + P z * (2 * Real.pi) +
      ((∫ y in S, k4 y * (R y - R z) ∂μ) + R z * 0) := by
    rw [← hI2, ← hI4, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi (fun y => k2 y * (P y - P z)) (ck2.mul (cP.sub continuousOn_const)))
        (hi (fun y => P z * k2 y) (continuousOn_const.mul ck2)),
      ← integral_add (hi (fun y => k4 y * (R y - R z)) (ck4.mul (cR.sub continuousOn_const)))
        (hi (fun y => R z * k4 y) (continuousOn_const.mul ck4)),
      ← integral_add (hi (fun y => k2 y * (P y - P z) + P z * k2 y)
        ((ck2.mul (cP.sub continuousOn_const)).add (continuousOn_const.mul ck2)))
        (hi (fun y => k4 y * (R y - R z) + R z * k4 y)
        ((ck4.mul (cR.sub continuousOn_const)).add (continuousOn_const.mul ck4)))]
    exact setIntegral_congr_fun isClosed_frontier.measurableSet hdec
  have hmain : ∫ y in S, ψ y * k1 y ∂μ = (∫ y in S, k1 y * (ψ y - ψ z) ∂μ) + ψ z * ∫ y in S, k1 y ∂μ := by
    rw [← integral_const_mul, ← integral_add (hi (fun y => k1 y * (ψ y - ψ z))
      (ck1.mul (hψc.sub continuousOn_const))) (hi (fun y => ψ z * k1 y) (continuousOn_const.mul ck1))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    ring
  -- the three estimates
  have b1 := sub_bound S μ hμS x z hxS hz k1 ψ ‖h‖ Lψ (norm_nonneg _) hL0
    (fun y hy => by
      simp only [k1]; rw [abs_div, abs_of_pos (pow_pos (hpos y hy) 2)]
      rw [div_le_div_iff₀ (pow_pos (hpos y hy) 2) (hpos y hy)]
      nlinarith [abs_real_inner_le_norm (y - x) h, hpos y hy, norm_nonneg h])
    (fun y hy => hψL y hy z hzS)
  have b2 := sub_bound S μ hμS x z hxS hz k2 P 1 (Ln * ‖h‖) zero_le_one (by positivity)
    (fun y hy => by
      simp only [k2]; rw [abs_div, abs_of_pos (pow_pos (hpos y hy) 2)]
      rw [div_le_div_iff₀ (pow_pos (hpos y hy) 2) (hpos y hy)]
      have := abs_real_inner_le_norm (y - x) (n y)
      rw [n_unit lam D hD y hy, mul_one] at this
      nlinarith [hpos y hy])
    (fun y hy => by
      simp only [P]; rw [← inner_sub_left]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have := hLn y hy z hzS
      calc ‖n y - n z‖ * ‖h‖ ≤ Ln * ‖y - z‖ * ‖h‖ := by gcongr
        _ = _ := by ring)
  have b4 := sub_bound S μ hμS x z hxS hz k4 R 1 (Ln * ‖h‖) zero_le_one (by positivity)
    (fun y hy => by
      simp only [k4]; rw [abs_div, abs_of_pos (pow_pos (hpos y hy) 2)]
      rw [div_le_div_iff₀ (pow_pos (hpos y hy) 2) (hpos y hy)]
      have := cross_le (n y) (y - x)
      rw [n_unit lam D hD y hy, one_mul] at this
      have e : (y - x) 1 * (n y) 0 - (y - x) 0 * (n y) 1 = (n y) 0 * (y - x) 1 - (n y) 1 * (y - x) 0 := by ring
      rw [e]; nlinarith [hpos y hy])
    (fun y hy => by
      simp only [R]
      have e : (n y) 0 * h 1 - (n y) 1 * h 0 - ((n z) 0 * h 1 - (n z) 1 * h 0) =
          (n y - n z) 0 * h 1 - (n y - n z) 1 * h 0 := by simp; ring
      rw [e]
      refine (cross_le _ _).trans ?_
      have := hLn y hy z hzS
      calc ‖n y - n z‖ * ‖h‖ ≤ Ln * ‖y - z‖ * ‖h‖ := by gcongr
        _ = _ := by ring)
  have hPz : |P z| ≤ ‖h‖ := by
    have := abs_real_inner_le_norm (n z) h
    rwa [n_unit lam D hD z hzS, one_mul] at this
  have hψz := hψM z hzS
  -- assemble
  show |∫ y in S, ψ y * k1 y ∂μ| ≤ _
  rw [hmain, hk1]
  have hh := norm_nonneg h
  set A1 := ∫ y in S, k1 y * (ψ y - ψ z) ∂μ
  set A2 := ∫ y in S, k2 y * (P y - P z) ∂μ
  set A4 := ∫ y in S, k4 y * (R y - R z) ∂μ
  have t1 : |A2 + P z * (2 * Real.pi) + (A4 + R z * 0)| ≤ |A2| + |P z| * (2 * Real.pi) + |A4| := by
    simp only [mul_zero, add_zero]
    calc |A2 + P z * (2 * Real.pi) + A4| ≤ |A2 + P z * (2 * Real.pi)| + |A4| := abs_add_le _ _
      _ ≤ |A2| + |P z * (2 * Real.pi)| + |A4| := by gcongr; exact abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
  have hψz' : |ψ z| ≤ Mψ := hψz
  calc |A1 + ψ z * (A2 + P z * (2 * Real.pi) + (A4 + R z * 0))|
      ≤ |A1| + |ψ z| * (|A2| + |P z| * (2 * Real.pi) + |A4|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]; gcongr
    _ ≤ 2 * ‖h‖ * Lψ * m + Mψ * (2 * 1 * (Ln * ‖h‖) * m + ‖h‖ * (2 * Real.pi) +
        2 * 1 * (Ln * ‖h‖) * m) := by gcongr
    _ ≤ (2 * m + 4 * Ln * m + 2 * Real.pi) * (Lψ + Mψ) * ‖h‖ := by
        nlinarith [mul_nonneg (mul_nonneg hL0 hm) hh, mul_nonneg (mul_nonneg hM0 hm) hh,
          mul_nonneg (mul_nonneg (mul_nonneg hM0 hm) hh) hLn0,
          mul_nonneg (mul_nonneg (mul_nonneg hL0 hm) hh) hLn0, Real.pi_pos,
          mul_nonneg (mul_nonneg hL0 hh) Real.pi_pos.le]

end VC

open MeasureTheory Set Filter Topology Metric RoughSurfaceScattering

namespace VC

noncomputable def phrD (x y : R2) : R2 →L[ℝ] ℝ :=
  ((2 * Real.pi)⁻¹ * (‖y - x‖ ^ 2)⁻¹) • innerSL ℝ (y - x)

lemma phr_hasF (x y : R2) (hxy : x ≠ y) : HasFDerivAt (fun x => phr x y) (phrD x y) x := by
  have hne : ‖y - x‖ ^ 2 ≠ 0 := by
    have : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
    positivity
  have hq : HasFDerivAt (fun x : R2 => ‖y - x‖ ^ 2)
      (2 • (innerSL ℝ (y - x)).comp (-ContinuousLinearMap.id ℝ R2)) x :=
    ((hasFDerivAt_id x).const_sub y).norm_sq
  have h := (hq.log hne).const_mul (-(1 / (4 * Real.pi)))
  refine h.congr_fderiv ?_
  ext w
  simp only [phrD, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul,
    inner_neg_right, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp
  ring

lemma phr_cont (S : Set R2) : ContinuousOn (Function.uncurry phr) (Sᶜ ×ˢ S) := by
  have e : Function.uncurry phr =
      fun q : R2 × R2 => -(1 / (4 * Real.pi)) * Real.log (‖q.2 - q.1‖ ^ 2) := rfl
  rw [e]
  refine continuousOn_const.mul (ContinuousOn.log
    ((continuous_snd.sub continuous_fst).norm.pow 2).continuousOn fun q hq => ?_)
  have : q.2 - q.1 ≠ 0 := sub_ne_zero.2 (fun h => hq.1 (h ▸ hq.2))
  positivity

lemma phrD_cont (S : Set R2) : ContinuousOn (Function.uncurry phrD) (Sᶜ ×ˢ S) := by
  have hI := (innerSL ℝ (E := R2)).continuous
  have e : Function.uncurry phrD = fun q : R2 × R2 =>
      ((2 * Real.pi)⁻¹ * (‖q.2 - q.1‖ ^ 2)⁻¹) • innerSL ℝ (q.2 - q.1) := rfl
  rw [e]
  refine ContinuousOn.smul (f := fun q : R2 × R2 => (2 * Real.pi)⁻¹ * (‖q.2 - q.1‖ ^ 2)⁻¹) ?_
    (hI.comp (continuous_snd.sub continuous_fst)).continuousOn
  refine continuousOn_const.mul (ContinuousOn.inv₀
    ((continuous_snd.sub continuous_fst).norm.pow 2).continuousOn fun q hq => ?_)
  have : q.2 - q.1 ≠ 0 := sub_ne_zero.2 (fun h => hq.1 (h ▸ hq.2))
  positivity

lemma uncurry_snd (S : Set R2) (ψ : R2 → ℝ) (hψ : ContinuousOn ψ S) :
    ContinuousOn (fun q : R2 × R2 => ψ q.2) (Sᶜ ×ˢ S) :=
  hψ.comp continuous_snd.continuousOn (fun q hq => hq.2)

/-- derivative of the single-layer potential -/
lemma sl_hasF (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) (ψ : R2 → ℝ)
    (hψ : ContinuousOn ψ (frontier D)) (x : R2) (hx : x ∉ frontier D) :
    HasFDerivAt (fun x => ∫ y in frontier D, phr x y * ψ y ∂(Measure.hausdorffMeasure 1 : Measure R2))
      (∫ y in frontier D, ψ y • phrD x y ∂(Measure.hausdorffMeasure 1 : Measure R2)) x := by
  have := fin_meas lam D hD
  refine diff_int (frontier D) (cpt lam D hD) _ (fun x y => phr x y * ψ y) (fun x y => ψ y • phrD x y)
    (fun x hx y hy => ?_) ?_ ?_ x hx
  · have := (phr_hasF x y (ne_of_S hx hy)).mul_const (ψ y)
    exact this.congr_fderiv (by ext w; simp [mul_comm])
  · exact (phr_cont _).mul (uncurry_snd _ ψ hψ)
  · exact (uncurry_snd _ ψ hψ).smul (phrD_cont _)

/-- derivative of the double-layer potential -/
lemma dl_hasF (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) (G : R2 → ℝ)
    (hG : ContinuousOn G (frontier D)) (x : R2) (hx : x ∉ frontier D) :
    HasFDerivAt (fun x => ∫ y in frontier D, kap D x y * G y ∂(Measure.hausdorffMeasure 1 : Measure R2))
      (∫ y in frontier D, G y • kapD D x y ∂(Measure.hausdorffMeasure 1 : Measure R2)) x := by
  have := fin_meas lam D hD
  refine diff_int (frontier D) (cpt lam D hD) _ (fun x y => kap D x y * G y) (fun x y => G y • kapD D x y)
    (fun x hx y hy => ?_) ?_ ?_ x hx
  · have := (kap_hasF D x y (ne_of_S hx hy)).mul_const (G y)
    exact this.congr_fderiv (by ext w; simp [mul_comm])
  · exact (kap_cont lam D hD).mul (uncurry_snd _ G hG)
  · exact (uncurry_snd _ G hG).smul (kapD_cont lam D hD)

end VC

open MeasureTheory Set Filter Topology Metric RoughSurfaceScattering

namespace VC

lemma pt_decomp (w : R2) : w = (w 0) • (pt 1 0 : R2) + (w 1) • (pt 0 1 : R2) := by
  ext i; fin_cases i <;> simp [pt]

lemma norm_e0 : ‖(pt 1 0 : R2)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [pt, Fin.sum_univ_two]
lemma norm_e1 : ‖(pt 0 1 : R2)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [pt, Fin.sum_univ_two]

lemma phrD_sec (S : Set R2) (x : R2) (hx : x ∉ S) : ContinuousOn (phrD x) S := by
  have hI := (innerSL ℝ (E := R2)).continuous
  unfold phrD
  refine ContinuousOn.smul (f := fun y : R2 => (2 * Real.pi)⁻¹ * (‖y - x‖ ^ 2)⁻¹) ?_
    (hI.comp (continuous_id.sub continuous_const)).continuousOn
  refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun y hy => ?_)
  have : y - x ≠ 0 := sub_ne_zero.2 (fun h => hx (h ▸ hy))
  positivity

lemma kapD_sec (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) (x : R2) (hx : x ∉ frontier D) :
    ContinuousOn (kapD D x) (frontier D) := by
  unfold kapD
  exact (Lx_continuousOn (fun _ => x) id _ _ continuousOn_const continuousOn_id
    (DIV.normal_contOn lam D hD) (fun y hy => ne_of_S hx hy)).const_smul (-(1 / (2 * Real.pi)) : ℝ)

/-- gradient of the double layer potential of an affine density -/
lemma aff_grad (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) (x : R2) (hx : x ∈ D)
    (e z : R2) :
    ∫ y in frontier D, @inner ℝ R2 _ e (y - z) • kapD D x y ∂(Measure.hausdorffMeasure 1 : Measure R2) =
      -innerSL ℝ e + ∫ y in frontier D, @inner ℝ R2 _ e (outwardNormal D y) • phrD x y
        ∂(Measure.hausdorffMeasure 1 : Measure R2) := by
  have hxS := notS lam D hD hx
  have h1 := dl_hasF lam D hD (fun y => @inner ℝ R2 _ e (y - z)) (by fun_prop) x hxS
  have hψ : ContinuousOn (fun y => @inner ℝ R2 _ e (outwardNormal D y)) (frontier D) :=
    continuousOn_const.inner (DIV.normal_contOn lam D hD)
  have h2 := sl_hasF lam D hD _ hψ x hxS
  have hl : HasFDerivAt (fun x' : R2 => -@inner ℝ R2 _ e (x' - z)) (-innerSL ℝ e) x := by
    have := (((innerSL ℝ e).hasFDerivAt (x := x - z)).comp x ((hasFDerivAt_id x).sub_const z)).neg
    exact this.congr_fderiv (by ext w; simp)
  have h3 := hl.add h2
  have heq : (fun x' => ∫ y in frontier D, kap D x' y * @inner ℝ R2 _ e (y - z)
      ∂(Measure.hausdorffMeasure 1 : Measure R2)) =ᶠ[𝓝 x]
      (fun x' => -@inner ℝ R2 _ e (x' - z) + ∫ y in frontier D, phr x' y *
        @inner ℝ R2 _ e (outwardNormal D y) ∂(Measure.hausdorffMeasure 1 : Measure R2)) := by
    filter_upwards [hD.1.mem_nhds hx] with x' hx'
    exact green_aff lam D hD x' hx' e z
  exact h1.unique (h3.congr_of_eventuallyEq heq)

lemma sl_op (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) (C Ln : ℝ) (hC0 : 0 ≤ C)
    (hLn0 : 0 ≤ Ln)
    (hLn : ∀ y ∈ frontier D, ∀ z ∈ frontier D, ‖outwardNormal D y - outwardNormal D z‖ ≤ Ln * ‖y - z‖)
    (hC : ∀ x ∈ D, ∀ (ψ : R2 → ℝ) (Lψ Mψ : ℝ), 0 ≤ Lψ → 0 ≤ Mψ →
      ContinuousOn ψ (frontier D) →
      (∀ y ∈ frontier D, ∀ y' ∈ frontier D, |ψ y - ψ y'| ≤ Lψ * ‖y - y'‖) →
      (∀ y ∈ frontier D, |ψ y| ≤ Mψ) → ∀ h : R2,
      |∫ y in frontier D, ψ y * (@inner ℝ R2 _ (y - x) h / ‖y - x‖ ^ 2)
        ∂(Measure.hausdorffMeasure 1 : Measure R2)| ≤ C * (Lψ + Mψ) * ‖h‖)
    (x : R2) (hx : x ∈ D) (e : R2) (he : ‖e‖ = 1) :
    ‖∫ y in frontier D, @inner ℝ R2 _ e (outwardNormal D y) • phrD x y
        ∂(Measure.hausdorffMeasure 1 : Measure R2)‖ ≤ (2 * Real.pi)⁻¹ * (C * (Ln + 1)) := by
  have hxS := notS lam D hD hx
  have hψ : ContinuousOn (fun y => @inner ℝ R2 _ e (outwardNormal D y)) (frontier D) :=
    continuousOn_const.inner (DIV.normal_contOn lam D hD)
  have hint : Integrable (fun y => @inner ℝ R2 _ e (outwardNormal D y) • phrD x y)
      ((Measure.hausdorffMeasure 1 : Measure R2).restrict (frontier D)) := by
    have := fin_meas lam D hD
    have hpc : ContinuousOn (phrD x) (frontier D) := phrD_sec _ x hxS
    exact int_of_contOn (frontier D) (cpt lam D hD) (Measure.hausdorffMeasure 1)
      (fun y => @inner ℝ R2 _ e (outwardNormal D y) • phrD x y) (hψ.smul hpc)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [ContinuousLinearMap.integral_apply hint]
  have e1 : ∫ y in frontier D, (@inner ℝ R2 _ e (outwardNormal D y) • phrD x y) h
      ∂(Measure.hausdorffMeasure 1 : Measure R2) = (2 * Real.pi)⁻¹ *
      ∫ y in frontier D, @inner ℝ R2 _ e (outwardNormal D y) * (@inner ℝ R2 _ (y - x) h / ‖y - x‖ ^ 2)
        ∂(Measure.hausdorffMeasure 1 : Measure R2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [phrD, ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  rw [e1, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  have hb := hC x hx (fun y => @inner ℝ R2 _ e (outwardNormal D y)) Ln 1 hLn0 zero_le_one hψ
    (fun y hy y' hy' => by
      rw [← inner_sub_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [he, one_mul]; exact hLn y hy y' hy')
    (fun y hy => by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [he, one_mul, n_unit lam D hD y hy]) h
  calc (2 * Real.pi)⁻¹ * |_| ≤ (2 * Real.pi)⁻¹ * (C * (Ln + 1) * ‖h‖) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **core estimate**: the gradient of the double-layer potential with a `C^{1,1}`-type density
is bounded inside `D`, uniformly in the point. -/
theorem dl_grad (lam : ℝ) (D : Set R2) (hD : IsC2LambdaDomain lam D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ D, ∀ (G : R2 → ℝ) (L : R2 → (R2 →L[ℝ] ℝ)) (M1 M2 : ℝ),
      0 ≤ M1 → 0 ≤ M2 → ContinuousOn G (frontier D) →
      (∀ z ∈ frontier D, ‖L z‖ ≤ M1) →
      (∀ y ∈ frontier D, ∀ z ∈ frontier D, |G y - G z - L z (y - z)| ≤ M2 * ‖y - z‖ ^ 2) →
      ‖∫ y in frontier D, G y • kapD D x y ∂(Measure.hausdorffMeasure 1 : Measure R2)‖ ≤
        K * (M1 + M2) := by
  obtain ⟨C, hC0, hC⟩ := sl_grad lam D hD
  obtain ⟨Ln, hLn0, hLn⟩ := normal_lip lam D hD
  set S := frontier D
  set μ : Measure R2 := Measure.hausdorffMeasure 1
  have hμS : μ S < ⊤ := lt_top_iff_ne_top.2 (frontier_hausdorff_finite lam D hD)
  set m := μ.real S
  have hm : 0 ≤ m := measureReal_nonneg
  set B := 1 + (2 * Real.pi)⁻¹ * (C * (Ln + 1))
  have hB : 0 ≤ B := by positivity
  refine ⟨6 * m / Real.pi + 2 * B, by positivity, ?_⟩
  intro x hx G L M1 M2 hM1 hM2 hGc hL hT
  have hxS := notS lam D hD hx
  obtain ⟨z, hzS, hz⟩ := nearest lam D hD x
  have := fin_meas lam D hD
  have hkc : ContinuousOn (kapD D x) S := kapD_sec lam D hD x hxS
  have hi : ∀ f : R2 → ℝ, ContinuousOn f S → Integrable (fun y => f y • kapD D x y) (μ.restrict S) :=
    fun f hf => int_of_contOn S (cpt lam D hD) μ (fun y => f y • kapD D x y) (hf.smul hkc)
  set e0 : R2 := pt 1 0
  set e1 : R2 := pt 0 1
  set Rm : R2 → ℝ := fun y => G y - G z - L z (y - z)
  have hRc : ContinuousOn Rm S := (hGc.sub continuousOn_const).sub (by fun_prop)
  have hdec : ∀ y, G y • kapD D x y = Rm y • kapD D x y + G z • kapD D x y +
      (L z e0 • (@inner ℝ R2 _ e0 (y - z) • kapD D x y) +
        L z e1 • (@inner ℝ R2 _ e1 (y - z) • kapD D x y)) := by
    intro y
    have hw : L z (y - z) = L z e0 * @inner ℝ R2 _ e0 (y - z) + L z e1 * @inner ℝ R2 _ e1 (y - z) := by
      conv_lhs => rw [pt_decomp (y - z)]
      rw [map_add, map_smul, map_smul, GAU.inner_pt, GAU.inner_pt, smul_eq_mul, smul_eq_mul]
      ring
    simp only [Rm, smul_smul, ← add_smul]
    congr 1
    rw [hw]; ring
  have hsplit : ∫ y in S, G y • kapD D x y ∂μ = (∫ y in S, Rm y • kapD D x y ∂μ) +
      G z • (∫ y in S, kapD D x y ∂μ) +
      (L z e0 • (∫ y in S, @inner ℝ R2 _ e0 (y - z) • kapD D x y ∂μ) +
        L z e1 • (∫ y in S, @inner ℝ R2 _ e1 (y - z) • kapD D x y ∂μ)) := by
    simp_rw [hdec]
    have i1 : Integrable (fun y => Rm y • kapD D x y) (μ.restrict S) := hi Rm hRc
    have i2 : Integrable (fun y => G z • kapD D x y) (μ.restrict S) := hi (fun _ => G z) continuousOn_const
    have i3 : Integrable (fun y => @inner ℝ R2 _ e0 (y - z) • kapD D x y) (μ.restrict S) :=
      hi (fun y => @inner ℝ R2 _ e0 (y - z)) (by fun_prop)
    have i4 : Integrable (fun y => @inner ℝ R2 _ e1 (y - z) • kapD D x y) (μ.restrict S) :=
      hi (fun y => @inner ℝ R2 _ e1 (y - z)) (by fun_prop)
    have j12 : Integrable (fun y => Rm y • kapD D x y + G z • kapD D x y) (μ.restrict S) := by
      have := hi (fun y => Rm y + G z) (hRc.add continuousOn_const)
      simpa only [add_smul] using this
    have j3 : Integrable (fun y => L z e0 • (@inner ℝ R2 _ e0 (y - z) • kapD D x y)) (μ.restrict S) := by
      have := hi (fun y => L z e0 * @inner ℝ R2 _ e0 (y - z)) (by fun_prop)
      simpa only [mul_smul] using this
    have j4 : Integrable (fun y => L z e1 • (@inner ℝ R2 _ e1 (y - z) • kapD D x y)) (μ.restrict S) := by
      have := hi (fun y => L z e1 * @inner ℝ R2 _ e1 (y - z)) (by fun_prop)
      simpa only [mul_smul] using this
    have j34 : Integrable (fun y => L z e0 • (@inner ℝ R2 _ e0 (y - z) • kapD D x y) +
        L z e1 • (@inner ℝ R2 _ e1 (y - z) • kapD D x y)) (μ.restrict S) := by
      have := hi (fun y => L z e0 * @inner ℝ R2 _ e0 (y - z) + L z e1 * @inner ℝ R2 _ e1 (y - z))
        (by fun_prop)
      simpa only [add_smul, mul_smul] using this
    rw [integral_add j12 j34, integral_add i1 i2, integral_add j3 j4,
      integral_smul, integral_smul, integral_smul]
  rw [hsplit, kapD_int_zero lam D hD x hx, smul_zero, add_zero,
    aff_grad lam D hD x hx e0 z, aff_grad lam D hD x hx e1 z]
  -- remainder estimate
  have hR : ‖∫ y in S, Rm y • kapD D x y ∂μ‖ ≤ 6 * M2 / Real.pi * m := by
    refine norm_setIntegral_le_of_norm_le_const hμS fun y hy => ?_
    have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (ne_of_S hxS hy).symm)
    have hyz : ‖y - z‖ ≤ 2 * ‖y - x‖ := by
      calc ‖y - z‖ = ‖(y - x) - (z - x)‖ := by congr 1; abel
        _ ≤ ‖y - x‖ + ‖z - x‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [hz y hy]
    have hk : ‖kapD D x y‖ ≤ (1 / (2 * Real.pi)) * (3 / ‖y - x‖ ^ 2) := by
      rw [kapD, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      gcongr
      exact Lx_norm_le x y _ (ne_of_S hxS hy) (norm_n_le D y)
    rw [norm_smul, Real.norm_eq_abs]
    calc |Rm y| * ‖kapD D x y‖ ≤ (M2 * (2 * ‖y - x‖) ^ 2) * ((1 / (2 * Real.pi)) * (3 / ‖y - x‖ ^ 2)) := by
          gcongr
          exact (hT y hy z hzS).trans (by gcongr)
      _ = 6 * M2 / Real.pi := by field_simp; ring
  have hA : ∀ e : R2, ‖e‖ = 1 → ‖-innerSL ℝ e + ∫ y in S, @inner ℝ R2 _ e (outwardNormal D y) • phrD x y ∂μ‖
      ≤ B := fun e he => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, innerSL_apply_norm, he]
    have := sl_op lam D hD C Ln hC0 hLn0 hLn hC x hx e he
    simp only [B]; linarith
  have hLe : ∀ e : R2, ‖e‖ = 1 → ‖L z e‖ ≤ M1 := fun e he => by
    have := (L z).le_opNorm e
    rw [he, mul_one] at this
    exact this.trans (hL z hzS)
  calc _ ≤ ‖∫ y in S, Rm y • kapD D x y ∂μ‖ + (‖L z e0‖ * B + ‖L z e1‖ * B) := by
        refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul]
        gcongr
        · exact hA e0 norm_e0
        · exact hA e1 norm_e1
    _ ≤ 6 * M2 / Real.pi * m + (M1 * B + M1 * B) := by
        gcongr
        · exact hLe e0 norm_e0
        · exact hLe e1 norm_e1
    _ ≤ (6 * m / Real.pi + 2 * B) * (M1 + M2) := by
        have h1 : 6 * M2 / Real.pi * m = 6 * m / Real.pi * M2 := by ring
        rw [h1]
        nlinarith [mul_nonneg (show 0 ≤ 6 * m / Real.pi by positivity) hM1, mul_nonneg hB hM2]

end VC


open RoughSurfaceScattering

namespace VCA
lemma dpf_phi0 (x z : R2) : Phi 0 x z = ((-(1 / (4 * Real.pi)) * Real.log (‖x - z‖ ^ 2) : ℝ) : ℂ) := by
  simp only [Phi, if_true]
  congr 1
  rw [Real.log_pow, show (1:ℝ) / ‖x - z‖ = ‖x - z‖⁻¹ from one_div _, Real.log_inv]
  push_cast
  field_simp
  ring

lemma dpf_dipole (z ν y : R2) (hyz : y ≠ z) :
    dipoleSource 0 z ν y =
      ((-(1 / (2 * Real.pi)) * (@inner ℝ R2 _ (y - z) ν) / ‖y - z‖ ^ 2 : ℝ) : ℂ) := by
  have hne : ‖y - z‖ ^ 2 ≠ 0 := by
    have : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
    positivity
  have h1 : HasFDerivAt (fun x : R2 => ‖x - z‖ ^ 2) (2 • (innerSL ℝ (y - z)).comp
      (ContinuousLinearMap.id ℝ R2)) y :=
    ((hasFDerivAt_id y).sub_const z).norm_sq
  have h2 := (h1.log hne).const_mul (-(1 / (4 * Real.pi)))
  have h3 := (Complex.ofRealCLM.hasFDerivAt (x := _)).comp y h2
  have hfun : (fun x' : R2 => Phi 0 x' z) =
      Complex.ofRealCLM ∘ fun x => -(1 / (4 * Real.pi)) * Real.log (‖x - z‖ ^ 2) := by
    funext x; simp [dpf_phi0]
  unfold dipoleSource
  rw [hfun, h3.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  congr 1
  field_simp
  ring

lemma dpf_real (h r ε B : ℝ) (hε : 0 < ε) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hh1 : |h| ≤ B * r ^ 2) (hh2 : |h| ≤ r / 2) :
    0 < r ^ 2 + 2 * ε * h + ε ^ 2 ∧ 0 < r ^ 2 - 2 * ε * h + ε ^ 2 ∧
    |(h + ε) / (r ^ 2 + 2 * ε * h + ε ^ 2) + (h - ε) / (r ^ 2 - 2 * ε * h + ε ^ 2)| ≤ 8 * B := by
  set q := r ^ 2 + ε ^ 2
  have hq : 0 < q := by positivity
  have hεh : |2 * ε * h| ≤ q / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * ε)]
    nlinarith [sq_nonneg (r - ε)]
  have hab := abs_le.mp hεh
  have hd1 : q / 2 ≤ r ^ 2 + 2 * ε * h + ε ^ 2 := by linarith [hab.1]
  have hd2 : q / 2 ≤ r ^ 2 - 2 * ε * h + ε ^ 2 := by linarith [hab.2]
  have hp1 : 0 < r ^ 2 + 2 * ε * h + ε ^ 2 := by linarith
  have hp2 : 0 < r ^ 2 - 2 * ε * h + ε ^ 2 := by linarith
  refine ⟨hp1, hp2, ?_⟩
  rw [div_add_div _ _ hp1.ne' hp2.ne', abs_div, abs_of_pos (mul_pos hp1 hp2), div_le_iff₀ (mul_pos hp1 hp2)]
  have hnum : (h + ε) * (r ^ 2 - 2 * ε * h + ε ^ 2) + (r ^ 2 + 2 * ε * h + ε ^ 2) * (h - ε) =
      2 * h * (r ^ 2 - ε ^ 2) := by ring
  rw [hnum, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hre : |r ^ 2 - ε ^ 2| ≤ q := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg r, sq_nonneg ε]
  have h1 : 2 * |h| * |r ^ 2 - ε ^ 2| ≤ 2 * (B * r ^ 2) * q := by
    have := mul_le_mul hh1 hre (abs_nonneg _) (by positivity)
    linarith
  have h2 : 2 * (B * r ^ 2) * q ≤ 8 * B * ((q / 2) * (q / 2)) := by
    have : r ^ 2 ≤ q := by simp [q]; positivity
    have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * B * q)
    nlinarith
  have h3 : (q / 2) * (q / 2) ≤ (r ^ 2 + 2 * ε * h + ε ^ 2) * (r ^ 2 - 2 * ε * h + ε ^ 2) :=
    mul_le_mul hd1 hd2 (by positivity) hp1.le
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 8 * B)
  linarith

lemma dpf_near (a n : R2) (hn : ‖n‖ = 1) (ε B : ℝ) (hε : 0 < ε) (hB : 0 ≤ B)
    (hh1 : |@inner ℝ R2 _ a n| ≤ B * ‖a‖ ^ 2) (hh2 : |@inner ℝ R2 _ a n| ≤ ‖a‖ / 2) :
    0 < ‖a + ε • n‖ ^ 2 ∧ 0 < ‖a - ε • n‖ ^ 2 ∧
    |@inner ℝ R2 _ (a + ε • n) n / ‖a + ε • n‖ ^ 2 +
      @inner ℝ R2 _ (a - ε • n) n / ‖a - ε • n‖ ^ 2| ≤ 8 * B := by
  have hnn : @inner ℝ R2 _ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have e1 : ‖a + ε • n‖ ^ 2 = ‖a‖ ^ 2 + 2 * ε * @inner ℝ R2 _ a n + ε ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, hn, Real.norm_eq_abs, abs_of_pos hε]; ring
  have e2 : ‖a - ε • n‖ ^ 2 = ‖a‖ ^ 2 - 2 * ε * @inner ℝ R2 _ a n + ε ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hn, Real.norm_eq_abs, abs_of_pos hε]; ring
  have i1 : @inner ℝ R2 _ (a + ε • n) n = @inner ℝ R2 _ a n + ε := by
    rw [inner_add_left, inner_smul_left, hnn]; simp
  have i2 : @inner ℝ R2 _ (a - ε • n) n = @inner ℝ R2 _ a n - ε := by
    rw [inner_sub_left, inner_smul_left, hnn]; simp
  rw [e1, e2, i1, i2]
  exact dpf_real _ _ _ _ hε (norm_nonneg _) hB hh1 hh2

lemma dpf_far (w n : R2) (hn : ‖n‖ = 1) (δ : ℝ) (hδ : 0 < δ) (hw : δ ≤ ‖w‖) :
    |@inner ℝ R2 _ w n / ‖w‖ ^ 2| ≤ 1 / δ := by
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le hδ hw
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < ‖w‖ ^ 2)]
  have hcs : |@inner ℝ R2 _ w n| ≤ ‖w‖ := by
    have := abs_real_inner_le_norm w n; rwa [hn, mul_one] at this
  rw [div_le_div_iff₀ (by positivity) hδ]
  nlinarith

lemma dpf_arcDen_ge (f : ℝ → ℝ) (s : ℝ) : 1 ≤ arcDen f s := by
  unfold arcDen
  calc (1:ℝ) = Real.sqrt 1 := by simp
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (deriv f s)])

lemma dpf_inner (f : ℝ → ℝ) (s0 : ℝ) (a : R2) :
    @inner ℝ R2 _ a (normal f s0) = (arcDen f s0)⁻¹ * (a 0 * deriv f s0 - a 1) := by
  rw [normal, inner_smul_right]
  congr 1
  simp [pt, PiLp.inner_apply, Fin.sum_univ_two]
  ring

lemma dpf_normal_norm (f : ℝ → ℝ) (s0 : ℝ) : ‖normal f s0‖ = 1 := by
  have hL : 0 < arcDen f s0 := lt_of_lt_of_le one_pos (dpf_arcDen_ge f s0)
  have hsq : arcDen f s0 ^ 2 = 1 + deriv f s0 ^ 2 := by
    unfold arcDen; rw [Real.sq_sqrt (by positivity)]
  have h2 : ‖normal f s0‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, dpf_inner]
    simp only [normal, pt, PiLp.smul_apply, smul_eq_mul]
    simp
    field_simp
    rw [hsq]; ring
  have := norm_nonneg (normal f s0)
  nlinarith [sq_nonneg (‖normal f s0‖ - 1)]

lemma dpf_taylor (f : ℝ → ℝ) (hd : Differentiable ℝ f) (B : ℝ)
    (hB : ∀ s t, |deriv f s - deriv f t| ≤ B * |s - t|) (s0 t : ℝ) :
    |f t - f s0 - deriv f s0 * (t - s0)| ≤ B * (t - s0) ^ 2 := by
  set g : ℝ → ℝ := fun x => f x - deriv f s0 * x
  have hg : ∀ x, HasDerivAt g (deriv f x - deriv f s0) x := fun x => by
    have := ((hd x).hasDerivAt).sub ((hasDerivAt_id' x).const_mul (deriv f s0))
    rw [mul_one] at this
    exact this
  have key := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Set.uIcc s0 t)
    (C := B * |t - s0|) (fun x _ => (hg x).differentiableAt)
    (fun x hx => by
      rw [(hg x).deriv, Real.norm_eq_abs]
      refine le_trans (hB x s0) ?_
      have hB0 : 0 ≤ B := by
        have h1 := hB 1 0; norm_num at h1; exact le_trans (abs_nonneg _) h1
      exact mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc hx) hB0)
    (convex_uIcc s0 t) Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [g, Real.norm_eq_abs] at key
  have : f t - deriv f s0 * t - (f s0 - deriv f s0 * s0) = f t - f s0 - deriv f s0 * (t - s0) := by ring
  rw [this] at key
  calc _ ≤ B * |t - s0| * |t - s0| := key
    _ = B * (t - s0) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

lemma dpf_on_gamma (f : ℝ → ℝ) (hfc : Continuous f) (x0 : R2) (r : ℝ) (D0 : Set R2)
    (hD : IsOpen D0) (hball : Metric.ball x0 r ∩ Dminus f ⊆ D0) (hsub : D0 ⊆ Dminus f)
    (y : R2) (hy : y ∈ frontier D0) (hyb : y ∈ Metric.ball x0 r) : y 1 = f (y 0) := by
  rw [hD.frontier_eq] at hy
  have hc0 : Continuous fun x : R2 => x 0 := by fun_prop
  have hc1 : Continuous fun x : R2 => x 1 := by fun_prop
  rcases lt_trichotomy (y 1) (f (y 0)) with h | h | h
  · exact absurd (hball ⟨hyb, h⟩) hy.2
  · exact h
  · exfalso
    have hcl : closure D0 ⊆ {x : R2 | x 1 ≤ f (x 0)} :=
      closure_minimal (fun x hx => le_of_lt (show x 1 < f (x 0) from hsub hx)) (isClosed_le hc1 (hfc.comp hc0))
    have := hcl hy.1
    simp only [Set.mem_setOf_eq] at this
    linarith

lemma dpf_sum_norm (c X1 R1 X2 R2' : ℝ) (hc : 0 < c) :
    ‖(((-c) * X1 / R1 : ℝ) : ℂ) + (((-c) * X2 / R2' : ℝ) : ℂ)‖ = c * |X1 / R1 + X2 / R2'| := by
  rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  have : (-c) * X1 / R1 + (-c) * X2 / R2' = -c * (X1 / R1 + X2 / R2') := by ring
  rw [this, abs_mul, abs_neg, abs_of_pos hc]


end VCA

open RoughSurfaceScattering

namespace VCA

/-- boundary points of `D0` never hit the dipole positions -/
lemma hne (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (B : ℝ) (hB0 : 0 ≤ B)
    (hB' : ∀ s t, |deriv f s - deriv f t| ≤ B * |s - t|) (s0 δ : ℝ) (hδ : 0 < δ)
    (hδ0 : δ < 1 / (4 * (B + 1))) (D0 : Set R2) (hD0o : IsOpen D0)
    (hball : Metric.ball (gpt f s0) (2 * δ) ∩ Dminus f ⊆ D0) (hsub : D0 ⊆ Dminus f)
    (ε : ℝ) (hε : 0 < ε) (hεδ : ε ≤ δ) (y : R2) (hy : y ∈ frontier D0) :
    y ≠ gpt f s0 - ε • normal f s0 ∧ y ≠ gpt f s0 + ε • normal f s0 := by
  set x0 := gpt f s0 with hx0
  set n := normal f s0 with hn_def
  have hn : ‖n‖ = 1 := dpf_normal_norm f s0
  set a := y - x0 with ha_def
  have ha1 : y - (x0 - ε • n) = a + ε • n := by rw [ha_def]; abel
  have ha2 : y - (x0 + ε • n) = a - ε • n := by rw [ha_def]; abel
  by_cases hyb : y ∈ Metric.ball x0 (2 * δ)
  · have hyG : y 1 = f (y 0) := dpf_on_gamma f hf.1.continuous x0 (2 * δ) D0 hD0o hball hsub y hy hyb
    have ha0 : a 0 = y 0 - s0 := by simp [ha_def, hx0, gpt, pt]
    have ha1' : a 1 = f (y 0) - f s0 := by
      rw [ha_def, PiLp.sub_apply, hyG]; simp [hx0, gpt, pt]
    have hnormsq : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hL := dpf_arcDen_ge f s0
    have hLinv : (arcDen f s0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
    have hLinv0 : 0 ≤ (arcDen f s0)⁻¹ := inv_nonneg.mpr (by linarith)
    have htay := dpf_taylor f hf.1 B hB' s0 (y 0)
    have hh1 : |@inner ℝ R2 _ a n| ≤ B * ‖a‖ ^ 2 := by
      rw [hn_def, dpf_inner, abs_mul, abs_of_nonneg hLinv0, ha0, ha1']
      have e : (y 0 - s0) * deriv f s0 - (f (y 0) - f s0) =
          -(f (y 0) - f s0 - deriv f s0 * (y 0 - s0)) := by ring
      rw [e, abs_neg]
      calc _ ≤ 1 * (B * (y 0 - s0) ^ 2) := mul_le_mul hLinv htay (abs_nonneg _) zero_le_one
        _ ≤ B * ‖a‖ ^ 2 := by
          rw [one_mul, hnormsq, ← ha0]
          exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a 1)]) hB0
    have hra : ‖a‖ < 2 * δ := by
      have := Metric.mem_ball.mp hyb; rwa [dist_eq_norm] at this
    have hBa : B * ‖a‖ ≤ 1 / 2 := by
      have h1 : B * ‖a‖ ≤ B * (2 * δ) := mul_le_mul_of_nonneg_left hra.le hB0
      have h2 : B * (2 * δ) ≤ B * (2 * (1 / (4 * (B + 1)))) :=
        mul_le_mul_of_nonneg_left (by linarith) hB0
      have h3 : B * (2 * (1 / (4 * (B + 1)))) ≤ 1 / 2 := by
        rw [show B * (2 * (1 / (4 * (B + 1)))) = B / (2 * (B + 1)) by field_simp; ring]
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hh2 : |@inner ℝ R2 _ a n| ≤ ‖a‖ / 2 := by
      have := mul_le_mul_of_nonneg_right hBa (norm_nonneg a)
      nlinarith [norm_nonneg a]
    obtain ⟨p1, p2, -⟩ := dpf_near a n hn ε B hε hB0 hh1 hh2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← sub_eq_zero, ha1] at h; rw [h, norm_zero] at p1; norm_num at p1
    · rw [← sub_eq_zero, ha2] at h; rw [h, norm_zero] at p2; norm_num at p2
  · have hra : 2 * δ ≤ ‖a‖ := by
      rw [Metric.mem_ball, not_lt, dist_eq_norm] at hyb; exact hyb
    have hεn : ‖ε • n‖ = ε := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hε]
    have hw1 : δ ≤ ‖a + ε • n‖ := by
      have := norm_sub_norm_le a (-(ε • n)); rw [sub_neg_eq_add, norm_neg, hεn] at this
      linarith
    have hw2 : δ ≤ ‖a - ε • n‖ := by
      have := norm_sub_norm_le a (ε • n); rw [hεn] at this
      linarith
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← sub_eq_zero, ha1] at h; rw [h, norm_zero] at hw1; linarith
    · rw [← sub_eq_zero, ha2] at h; rw [h, norm_zero] at hw2; linarith

end VCA

open MeasureTheory Set Filter Topology Metric RoughSurfaceScattering

namespace VCA

/-- real Laplace dipole with pole `a` and direction `n0` -/
noncomputable def dr (n0 a y : R2) : ℝ :=
  -(1 / (2 * Real.pi)) * (@inner ℝ R2 _ (y - a) n0) / ‖y - a‖ ^ 2

/-- the cut-off dipole pair, jointly in `(t, y)` -/
noncomputable def HH (χ : R2 → ℝ) (p n0 : R2) (q : ℝ × R2) : ℝ :=
  (1 - χ q.2) * (dr n0 (p - q.1 • n0) q.2 + dr n0 (p + q.1 • n0) q.2)

lemma dr_cda (n0 : R2) (a : ℝ × R2 → R2) (ha : ContDiff ℝ 2 a) (q : ℝ × R2) (hq : q.2 ≠ a q) :
    ContDiffAt ℝ 2 (fun q : ℝ × R2 => dr n0 (a q) q.2) q := by
  unfold dr
  have hs : ContDiff ℝ 2 (fun q : ℝ × R2 => q.2 - a q) := contDiff_snd.sub ha
  refine ContDiffAt.div ?_ ((hs.norm_sq ℝ).contDiffAt) ?_
  · exact contDiffAt_const.mul ((hs.inner ℝ contDiff_const).contDiffAt)
  · have : q.2 - a q ≠ 0 := sub_ne_zero.2 hq
    positivity

lemma HH_cd (χ : R2 → ℝ) (hχ : ContDiff ℝ 2 χ) (p n0 : R2) (hn : ‖n0‖ = 1) (r : ℝ)
    (hχ1 : ∀ y, ‖y - p‖ < r → χ y = 1) :
    ContDiffOn ℝ 2 (HH χ p n0) {q | |q.1| < r} := by
  intro q hq
  simp only [mem_setOf_eq] at hq
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hy : ‖q.2 - p‖ < r
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hopen : IsOpen {q : ℝ × R2 | ‖q.2 - p‖ < r} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds hy] with q' hq'
    simp [HH, hχ1 q'.2 hq']
  · push Not at hy
    have hne : ∀ s : ℝ, |s| < r → ‖q.2 - (p + s • n0)‖ > 0 := fun s hs => by
      have h1 := norm_sub_norm_le (q.2 - p) (s • n0)
      rw [norm_smul, hn, mul_one, Real.norm_eq_abs] at h1
      rw [show q.2 - (p + s • n0) = q.2 - p - s • n0 by abel]
      linarith
    have h1 : q.2 ≠ p - q.1 • n0 := fun h => by
      have := hne (-q.1) (by rwa [abs_neg])
      rw [neg_smul, ← sub_eq_add_neg, ← h, sub_self, norm_zero] at this
      exact lt_irrefl _ this
    have h2 : q.2 ≠ p + q.1 • n0 := fun h => by
      have := hne q.1 hq
      rw [← h, sub_self, norm_zero] at this
      exact lt_irrefl _ this
    unfold HH
    refine ContDiffAt.mul ((contDiffAt_const.sub (hχ.comp contDiff_snd).contDiffAt)) ?_
    refine ContDiffAt.add ?_ ?_
    · exact dr_cda n0 (fun q => p - q.1 • n0) (contDiff_const.sub (contDiff_fst.smul contDiff_const)) q h1
    · exact dr_cda n0 (fun q => p + q.1 • n0) (contDiff_const.add (contDiff_fst.smul contDiff_const)) q h2

/-- uniform `C^{1,1}` bounds for the cut-off dipole pair -/
theorem unif_taylor (χ : R2 → ℝ) (hχ : ContDiff ℝ 2 χ) (p n0 : R2) (hn : ‖n0‖ = 1) (r δ : ℝ)
    (hδ : 0 ≤ δ) (hδr : δ < r) (hχ1 : ∀ y, ‖y - p‖ < r → χ y = 1) (R : ℝ) :
    ∃ M1 M2 : ℝ, 0 ≤ M1 ∧ 0 ≤ M2 ∧ ∀ t ∈ Icc 0 δ,
      (∀ z ∈ closedBall p R, ‖fderiv ℝ (fun w => HH χ p n0 (t, w)) z‖ ≤ M1) ∧
      ∀ y ∈ closedBall p R, ∀ z ∈ closedBall p R,
        |HH χ p n0 (t, y) - HH χ p n0 (t, z) - fderiv ℝ (fun w => HH χ p n0 (t, w)) z (y - z)| ≤
          M2 * ‖y - z‖ ^ 2 := by
  set U : Set (ℝ × R2) := {q | |q.1| < r}
  have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hH := HH_cd χ hχ p n0 hn r hχ1
  set Lf : ℝ × R2 → (R2 →L[ℝ] ℝ) := fun q => (fderiv ℝ (HH χ p n0) q).comp
    (ContinuousLinearMap.inr ℝ ℝ R2)
  have hLc : ContDiffOn ℝ 1 Lf U := by
    have hd : ContDiffOn ℝ 1 (fderiv ℝ (HH χ p n0)) U := hH.fderiv_of_isOpen hUo (by norm_num)
    exact hd.clm_comp contDiffOn_const
  set K : Set (ℝ × R2) := Icc 0 δ ×ˢ closedBall p R
  have hKU : K ⊆ U := fun q hq => by
    simp only [U, mem_setOf_eq]
    rw [abs_of_nonneg hq.1.1]; exact lt_of_le_of_lt hq.1.2 hδr
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKv : Convex ℝ K := (convex_Icc _ _).prod (convex_closedBall _ _)
  obtain ⟨K2, hK2⟩ := (hLc.mono hKU).exists_lipschitzOnWith one_ne_zero hKv hKc
  obtain ⟨M1, hM1⟩ := hKc.exists_bound_of_continuousOn (hLc.continuousOn.mono hKU)
  have hderiv : ∀ t w, (t, w) ∈ U →
      HasFDerivAt (fun w => HH χ p n0 (t, w)) (Lf (t, w)) w := fun t w hq => by
    have h1 : HasFDerivAt (HH χ p n0) (fderiv ℝ (HH χ p n0) (t, w)) (t, w) :=
      ((hH.contDiffAt (hUo.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasFDerivAt (fun w : R2 => ((t, w) : ℝ × R2)) (ContinuousLinearMap.inr ℝ ℝ R2) w :=
      (hasFDerivAt_const t w).prodMk (hasFDerivAt_id w)
    exact h1.comp w h2
  clear_value Lf
  refine ⟨max M1 0, K2, le_max_right _ _, K2.2, fun t ht => ⟨fun z hz => ?_, fun y hy z hz => ?_⟩⟩
  · rw [(hderiv t z (hKU ⟨ht, hz⟩)).fderiv]
    exact (hM1 (t, z) ⟨ht, hz⟩).trans (le_max_left _ _)
  · rw [(hderiv t z (hKU ⟨ht, hz⟩)).fderiv]
    set φ : R2 → ℝ := fun w => HH χ p n0 (t, w) - Lf (t, z) (w - z)
    have hseg : segment ℝ z y ⊆ closedBall p R := (convex_closedBall p R).segment_subset hz hy
    have hφ : ∀ w ∈ segment ℝ z y, HasFDerivWithinAt φ (Lf (t, w) - Lf (t, z)) (segment ℝ z y) w :=
      fun w hw => by
        have h1 := hderiv t w (hKU ⟨ht, hseg hw⟩)
        have h2 : HasFDerivAt (fun w => Lf (t, z) (w - z)) (Lf (t, z)) w := by
          have := (Lf (t, z)).hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const z)
          exact this.congr_fderiv (by ext; simp)
        exact (h1.sub h2).hasFDerivWithinAt
    have hb : ∀ w ∈ segment ℝ z y, ‖Lf (t, w) - Lf (t, z)‖ ≤ K2 * ‖y - z‖ := fun w hw => by
      have hm1 : ((t, w) : ℝ × R2) ∈ K := Set.mk_mem_prod ht (hseg hw)
      have hm2 : ((t, z) : ℝ × R2) ∈ K := Set.mk_mem_prod ht hz
      have := hK2.norm_sub_le hm1 hm2
      refine this.trans ?_
      have hwz : ‖((t, w) : ℝ × R2) - (t, z)‖ = ‖w - z‖ := by
        simp [Prod.norm_def]
      rw [hwz]
      gcongr
      have := (convex_closedBall z ‖y - z‖).segment_subset (mem_closedBall_self (norm_nonneg _))
        (by rw [mem_closedBall, dist_eq_norm]) hw
      rwa [mem_closedBall, dist_eq_norm] at this
    have := (convex_segment z y).norm_image_sub_le_of_norm_hasFDerivWithin_le hφ hb
      (left_mem_segment ℝ z y) (right_mem_segment ℝ z y)
    have e : φ y - φ z = HH χ p n0 (t, y) - HH χ p n0 (t, z) - Lf (t, z) (y - z) := by
      simp only [φ, sub_self, map_zero]; ring
    rw [e, Real.norm_eq_abs] at this
    calc _ ≤ K2 * ‖y - z‖ * ‖y - z‖ := this
      _ = _ := by ring

end VCA

open MeasureTheory Set Filter Topology Metric RoughSurfaceScattering

namespace VCF

/-- `vCorr` as the complexification of a real double-layer potential -/
lemma vCorr_eq (μ : ℝ) (D0 : Set R2) (n0 xj yj x : R2) (hx : x ∉ frontier D0)
    (hj : ∀ y ∈ frontier D0, y ≠ xj ∧ y ≠ yj) :
    vCorr μ D0 n0 xj yj x = (((2 * μ * (1 - μ) / (μ + 1) ^ 2) *
      ∫ y in frontier D0, VC.kap D0 x y * (VCA.dr n0 xj y + VCA.dr n0 yj y)
        ∂(Measure.hausdorffMeasure 1 : Measure R2) : ℝ) : ℂ) := by
  unfold vCorr
  rw [Complex.ofReal_mul, ← integral_complex_ofReal]
  congr 1
  refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy => ?_
  have hxy : x ≠ y := VC.ne_of_S hx hy
  rw [GAU.phi_fd x y _ hxy, VCA.dpf_dipole _ _ _ (hj y hy).1, VCA.dpf_dipole _ _ _ (hj y hy).2]
  simp only [VC.kap, VCA.dr]
  push_cast; ring

lemma dr_contOn (n0 a : R2) (S : Set R2) (h : ∀ y ∈ S, y ≠ a) : ContinuousOn (VCA.dr n0 a) S := by
  unfold VCA.dr
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_
  have : y - a ≠ 0 := sub_ne_zero.2 (h y hy)
  positivity

set_option maxHeartbeats 2000000 in
theorem main (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hf2 : IsC2Lambda lam f)
    (μ : ℝ) (s0 : ℝ) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ D0 : Set R2, IsC2LambdaDomain lam D0 →
        Metric.ball (gpt f s0) (2 * δ) ∩ Dminus f ⊆ D0 → D0 ⊆ Dminus f →
          ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ x ∈ D0 \ Metric.closedBall (gpt f s0) (3 * δ / 2),
            ‖fderiv ℝ (vCorr μ D0 (normal f s0) (gpt f s0 - (δ / (j : ℝ)) • normal f s0)
                (gpt f s0 + (δ / (j : ℝ)) • normal f s0)) x‖ ≤ C := by
  obtain ⟨Bh, hBh⟩ := hf.2.2.2.2
  set B := max Bh 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB' : ∀ s t, |deriv f s - deriv f t| ≤ B * |s - t| := fun s t => by
    have := hBh s t
    rw [Real.rpow_one] at this
    exact le_trans this (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  obtain ⟨δ1, hδ1, HM⟩ := dipole_pair_frontier_bound f hf lam hlam0 hlam1 hf2 s0
  refine ⟨min δ1 (1 / (4 * (B + 1))), lt_min hδ1 (by positivity), ?_⟩
  intro δ hδ hδ0 D0 hD0 hball hsub
  obtain ⟨M0, hM⟩ := HM δ hδ (lt_of_lt_of_le hδ0 (min_le_left _ _)) D0 hD0 hball hsub
  have hδB : δ < 1 / (4 * (B + 1)) := lt_of_lt_of_le hδ0 (min_le_right _ _)
  set M := max M0 0
  set p := gpt f s0
  set n0 := normal f s0
  have hn : ‖n0‖ = 1 := VCA.dpf_normal_norm f s0
  set S := frontier D0
  set ν : Measure R2 := Measure.hausdorffMeasure 1
  have hμS : ν S < ⊤ := lt_top_iff_ne_top.2 (frontier_hausdorff_finite lam D0 hD0)
  set m := ν.real S
  have hm : 0 ≤ m := measureReal_nonneg
  -- cut-off
  let χ : ContDiffBump p := ⟨9 * δ / 8, 5 * δ / 4, by positivity, by linarith⟩
  have hχc : ContDiff ℝ 2 (χ : R2 → ℝ) := χ.contDiff
  have hχ1 : ∀ y, ‖y - p‖ < 9 * δ / 8 → (χ : R2 → ℝ) y = 1 := fun y hy =>
    χ.one_of_mem_closedBall (by rw [mem_closedBall, dist_eq_norm]; exact hy.le)
  have hχ0 : ∀ y, ¬ ‖y - p‖ < 5 * δ / 4 → (χ : R2 → ℝ) y = 0 := fun y hy => by
    have : y ∉ Function.support (χ : R2 → ℝ) := by
      rw [χ.support_eq, mem_ball, dist_eq_norm]; exact hy
    simpa using this
  -- uniform Taylor bounds
  obtain ⟨R, hR⟩ := (hD0.2.2.1.closure.subset frontier_subset_closure :
    Bornology.IsBounded S).subset_closedBall p
  obtain ⟨M1, M2, hM1, hM2, hT⟩ := VCA.unif_taylor χ hχc p n0 hn (9 * δ / 8) δ hδ.le (by linarith)
    hχ1 R
  obtain ⟨K, hK0, hK⟩ := VC.dl_grad lam D0 hD0
  set c' : ℝ := 2 * μ * (1 - μ) / (μ + 1) ^ 2
  refine ⟨|c'| * (M * (1 / (2 * Real.pi)) * (3 / (δ / 4) ^ 2) * m + K * (M1 + M2)), ?_⟩
  intro j hj x hx
  obtain ⟨hxD, hxB⟩ := hx
  have hxS : x ∉ S := VC.notS lam D0 hD0 hxD
  have hxp : 3 * δ / 2 < ‖x - p‖ := by
    rw [mem_closedBall, not_le, dist_eq_norm] at hxB; exact hxB
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set t : ℝ := δ / (j : ℝ)
  have ht0 : 0 < t := div_pos hδ (by linarith)
  have htδ : t ≤ δ := div_le_self hδ.le hj'
  set xj := p - t • n0
  set yj := p + t • n0
  have hneS : ∀ y ∈ S, y ≠ xj ∧ y ≠ yj := fun y hy =>
    VCA.hne f hf B hB0 hB' s0 δ hδ hδB D0 hD0.1 hball hsub t ht0 htδ y hy
  set g : R2 → ℝ := fun y => VCA.dr n0 xj y + VCA.dr n0 yj y
  have hgc : ContinuousOn g S :=
    (dr_contOn n0 xj S fun y hy => (hneS y hy).1).add (dr_contOn n0 yj S fun y hy => (hneS y hy).2)
  have hgM : ∀ y ∈ S, |g y| ≤ M := fun y hy => by
    have h := hM j hj y hy
    rw [VCA.dpf_dipole _ _ _ (hneS y hy).1, VCA.dpf_dipole _ _ _ (hneS y hy).2,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  set G : R2 → ℝ := fun y => VCA.HH χ p n0 (t, y)
  have hGeq : ∀ y, G y = (1 - (χ : R2 → ℝ) y) * g y := fun y => rfl
  set gN : R2 → ℝ := fun y => (χ : R2 → ℝ) y * g y
  have hGc : ContinuousOn G S := by
    have hH := VCA.HH_cd χ hχc p n0 hn (9 * δ / 8) hχ1
    refine (hH.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn ?_)
    intro y _; simp only [mem_setOf_eq]; rw [abs_of_pos ht0]; linarith
  have hgNc : ContinuousOn gN S := χ.continuous.continuousOn.mul hgc
  -- real potential and its derivative
  set Fr : R2 → ℝ := fun x' => ∫ y in S, VC.kap D0 x' y * g y ∂ν
  have hFd := VC.dl_hasF lam D0 hD0 g hgc x hxS
  have heq : vCorr μ D0 n0 xj yj =ᶠ[𝓝 x] fun x' => ((c' * Fr x' : ℝ) : ℂ) := by
    filter_upwards [hD0.1.mem_nhds hxD] with x' hx'
    exact vCorr_eq μ D0 n0 xj yj x' (VC.notS lam D0 hD0 hx') hneS
  set Fr' := ∫ y in S, g y • VC.kapD D0 x y ∂ν
  have hV : HasFDerivAt (vCorr μ D0 n0 xj yj) (Complex.ofRealCLM.comp (c' • Fr')) x := by
    have := Complex.ofRealCLM.hasFDerivAt.comp x (hFd.const_mul c')
    exact this.congr_of_eventuallyEq heq
  rw [hV.fderiv]
  have hcomp : ‖Complex.ofRealCLM.comp (c' • Fr')‖ ≤ |c'| * ‖Fr'‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.ofRealCLM_norm, one_mul, norm_smul, Real.norm_eq_abs]
  refine hcomp.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  -- split the density
  have := VC.fin_meas lam D0 hD0
  have hkc : ContinuousOn (VC.kapD D0 x) S := VC.kapD_sec lam D0 hD0 x hxS
  have iN : Integrable (fun y => gN y • VC.kapD D0 x y) (ν.restrict S) :=
    VC.int_of_contOn S (VC.cpt lam D0 hD0) ν _ (hgNc.smul hkc)
  have iG : Integrable (fun y => G y • VC.kapD D0 x y) (ν.restrict S) :=
    VC.int_of_contOn S (VC.cpt lam D0 hD0) ν _ (hGc.smul hkc)
  have hsplit : Fr' = (∫ y in S, gN y • VC.kapD D0 x y ∂ν) + ∫ y in S, G y • VC.kapD D0 x y ∂ν := by
    rw [← integral_add iN iG]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [← add_smul, gN, hGeq]; congr 1; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- near part: kernel is smooth there
    refine norm_setIntegral_le_of_norm_le_const hμS fun y hy => ?_
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hyp : ‖y - p‖ < 5 * δ / 4
    · have hyx : δ / 4 ≤ ‖y - x‖ := by
        have := norm_sub_norm_le (x - p) (y - p)
        rw [show x - p - (y - p) = -(y - x) by abel, norm_neg] at this
        linarith
      have hk : ‖VC.kapD D0 x y‖ ≤ (1 / (2 * Real.pi)) * (3 / (δ / 4) ^ 2) := by
        rw [VC.kapD, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
        gcongr
        refine (VC.Lx_norm_le x y _ (VC.ne_of_S hxS hy) (VC.norm_n_le D0 y)).trans ?_
        gcongr
      have hgN : |gN y| ≤ M := by
        simp only [gN, abs_mul]
        calc |(χ : R2 → ℝ) y| * |g y| ≤ 1 * M := by
              gcongr
              · rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
              · exact hgM y hy
          _ = M := one_mul _
      calc |gN y| * ‖VC.kapD D0 x y‖ ≤ M * ((1 / (2 * Real.pi)) * (3 / (δ / 4) ^ 2)) := by
            gcongr
        _ = _ := by ring
    · simp only [gN, hχ0 y hyp, zero_mul, abs_zero]
      have : 0 ≤ M := le_max_right _ _
      positivity
  · -- far part: the core estimate
    have hTt := hT t ⟨ht0.le, htδ⟩
    exact hK x hxD G (fun z => fderiv ℝ (fun w => VCA.HH χ p n0 (t, w)) z) M1 M2 hM1 hM2 hGc
      (fun z hz => hTt.1 z (hR hz)) (fun y hy z hz => hTt.2 y (hR hy) z (hR hz))

end VCF


open MeasureTheory Set Metric
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hf2 : IsC2Lambda lam f)
    (μ : ℝ) (s0 : ℝ) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ D0 : Set R2, IsC2LambdaDomain lam D0 →
        Metric.ball (gpt f s0) (2 * δ) ∩ Dminus f ⊆ D0 → D0 ⊆ Dminus f →
          ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ x ∈ D0 \ Metric.closedBall (gpt f s0) (3 * δ / 2),
            ‖fderiv ℝ (vCorr μ D0 (normal f s0) (gpt f s0 - (δ / (j : ℝ)) • normal f s0)
                (gpt f s0 + (δ / (j : ℝ)) • normal f s0)) x‖ ≤ C :=
  VCF.main f hf lam hlam0 hlam1 hf2 μ s0
