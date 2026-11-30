-- Prove2me | solution 1 for LCAntiConc.normalized_logconcave_has_bounded_mode
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T12:33:35.054117+00:00
-- url     : https://prove2.me/submissions/f80897c0-fe81-47f2-9d54-2b4acf9b96e5

import Mathlib
open MeasureTheory

section -- PDensityDecay


open MeasureTheory Set

namespace LCAntiConc.ModeBounds

/-- At distance at least `4 / H` from a point of density `H > 0`,
the density cannot exceed `H / 2`. The segment would otherwise have mass at least two. -/
theorem density_le_half_of_far {f : ℝ → ℝ} {m H : ℝ}
    (hnonneg : ∀ x, 0 ≤ f x) (hint : Integrable f) (hmass : (∫ x, f x) = 1)
    (hlog : ∀ x y θ : ℝ, θ ∈ Set.Icc 0 1 →
      f x ^ (1 - θ) * f y ^ θ ≤ f ((1 - θ) * x + θ * y))
    (hm : f m = H) (hH : 0 < H) (y : ℝ) (hy : 4 / H ≤ |y - m|) :
    f y ≤ H / 2 := by
  by_contra! hcontra
  have hfloor : ∀ z ∈ uIcc m y, H / 2 ≤ f z := by
    intro z hz
    rw [← segment_eq_uIcc, segment_eq_image] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    have hθ0 : 0 ≤ θ := hθ.1
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
    have hpos : 0 < H / 2 := by positivity
    have hHm : H / 2 ≤ f m := by rw [hm]; linarith
    change H / 2 ≤ f ((1 - θ) * m + θ * y)
    calc
      H / 2 = (H / 2) ^ (1 - θ) * (H / 2) ^ θ := by
        rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
      _ ≤ f m ^ (1 - θ) * f y ^ θ :=
        mul_le_mul (Real.rpow_le_rpow hpos.le hHm hθ1)
          (Real.rpow_le_rpow hpos.le hcontra.le hθ0)
          (Real.rpow_nonneg hpos.le _) (Real.rpow_nonneg (hnonneg _) _)
      _ ≤ f ((1 - θ) * m + θ * y) := hlog m y θ hθ
  have hconst : IntegrableOn (fun _ : ℝ ↦ H / 2) (uIcc m y) volume :=
    integrableOn_const (by rw [Real.volume_interval]; exact ENNReal.ofReal_ne_top)
  have hlow : (∫ z in uIcc m y, H / 2) ≤ ∫ z in uIcc m y, f z :=
    setIntegral_mono_on hconst hint.integrableOn measurableSet_uIcc hfloor
  have hup : (∫ z in uIcc m y, f z) ≤ 1 := by
    rw [← hmass]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall hnonneg)
  have hmassConst : 2 ≤ ∫ z in uIcc m y, H / 2 := by
    rw [setIntegral_const, Real.volume_real_interval, smul_eq_mul]
    calc
      2 = 4 / H * (H / 2) := by
        field_simp
        ring
      _ ≤ |y - m| * (H / 2) := mul_le_mul_of_nonneg_right hy (by positivity)
  linarith

/-- A probability density satisfying the geometric log-concavity inequality has
an exponential envelope around any point where it attains its positive maximum. -/
theorem density_decay_of_mode {f : ℝ → ℝ} {m H : ℝ}
    (hnonneg : ∀ x, 0 ≤ f x) (hint : Integrable f) (hmass : (∫ x, f x) = 1)
    (hlog : ∀ x y θ : ℝ, θ ∈ Set.Icc 0 1 →
      f x ^ (1 - θ) * f y ^ θ ≤ f ((1 - θ) * x + θ * y))
    (hm : f m = H) (hH : 0 < H) (hmax : ∀ x, f x ≤ H) (x : ℝ) :
    f x ≤ 2 * H * Real.exp (-(Real.log 2) * H * |x - m| / 4) := by
  let k : ℝ := H * |x - m| / 4
  have hscale : -(Real.log 2) * H * |x - m| / 4 = -(Real.log 2) * k := by
    dsimp [k]
    ring
  rw [hscale]
  have htwo : (0 : ℝ) < 2 := by norm_num
  by_cases hk : k ≤ 1
  · have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hexp : -(Real.log 2) ≤ -(Real.log 2) * k := by
      simpa using mul_le_mul_of_nonpos_left hk (neg_nonpos.mpr hlog2)
    calc
      f x ≤ H := hmax x
      _ = 2 * H * Real.exp (-(Real.log 2)) := by
        rw [Real.exp_neg, Real.exp_log htwo]
        ring
      _ ≤ 2 * H * Real.exp (-(Real.log 2) * k) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
  · have hk' : 1 < k := lt_of_not_ge hk
    have hkpos : 0 < k := by linarith
    let θ : ℝ := 1 / k
    have hθpos : 0 < θ := one_div_pos.mpr hkpos
    have hθle : θ ≤ 1 := (div_le_iff₀ hkpos).mpr (by simpa using hk'.le)
    have hθk : θ * k = 1 := div_mul_cancel₀ 1 hkpos.ne'
    let y : ℝ := (1 - θ) * m + θ * x
    have hy : |y - m| = 4 / H := by
      have hy' : y - m = θ * (x - m) := by dsimp [y]; ring
      rw [hy', abs_mul, abs_of_pos hθpos]
      apply (eq_div_iff hH.ne').mpr
      calc
        θ * |x - m| * H = 4 * (θ * k) := by dsimp [k]; ring
        _ = 4 := by rw [hθk, mul_one]
    by_cases hfx : 0 < f x
    · have hprod : H ^ (1 - θ) * f x ^ θ ≤ H / 2 := by
        calc
          H ^ (1 - θ) * f x ^ θ ≤ f y := by
            simpa only [hm] using hlog m x θ ⟨hθpos.le, hθle⟩
          _ ≤ H / 2 := density_le_half_of_far hnonneg hint hmass hlog hm hH y hy.ge
      have hpow1 := Real.rpow_pos_of_pos hH (1 - θ)
      have hpow2 := Real.rpow_pos_of_pos hfx θ
      have hlogs := Real.log_le_log (mul_pos hpow1 hpow2) hprod
      rw [Real.log_mul hpow1.ne' hpow2.ne', Real.log_rpow hH, Real.log_rpow hfx,
        Real.log_div hH.ne' htwo.ne'] at hlogs
      have hbound : Real.log (f x) ≤ Real.log H + -(Real.log 2) * k := by
        apply (mul_le_mul_iff_right₀ hθpos).mp
        rw [mul_add, mul_left_comm θ (-(Real.log 2)) k, hθk, mul_one]
        linarith
      have htail := Real.exp_le_exp.mpr hbound
      rw [Real.exp_log hfx, Real.exp_add, Real.exp_log hH] at htail
      exact htail.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
    · have hz : f x = 0 := le_antisymm (le_of_not_gt hfx) (hnonneg x)
      rw [hz]
      positivity

end LCAntiConc.ModeBounds

#print axioms LCAntiConc.ModeBounds.density_le_half_of_far
#print axioms LCAntiConc.ModeBounds.density_decay_of_mode

end

section -- ModeMomentBounds


namespace LCAntiConc.ModeBounds

open MeasureTheory Set

private noncomputable def secondMomentKernel (t : ℝ) : ℝ := t ^ 2 * Real.exp (-|t|)

private theorem secondMomentKernel_integrable : Integrable secondMomentKernel := by
  have hbase := integrableOn_rpow_mul_exp_neg_rpow (s := (2 : ℝ)) (p := (1 : ℝ))
    (by norm_num : (-1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
  have hpos : IntegrableOn secondMomentKernel (Ioi (0 : ℝ)) := by
    refine hbase.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht0 : 0 < t := ht
    simp [secondMomentKernel, abs_of_pos ht0 ]
  have hneg : IntegrableOn secondMomentKernel (Iic (0 : ℝ)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let hnegMap : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [hnegMap.integrableOn_map_iff]
    simp only [Function.comp_def, neg_preimage, neg_Iic, neg_zero]
    have hE : (fun x => secondMomentKernel (-x)) = secondMomentKernel := by
      funext x
      simp [secondMomentKernel, neg_sq, abs_neg]
    rw [hE]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hpos
  simpa only [Iic_union_Ioi, integrableOn_univ] using hneg.union hpos

private theorem unit_mass_lower_height (f : ℝ → ℝ) (H : ℝ)
    (hf : ∀ t, 0 ≤ f t) (hmax : ∀ t, f t ≤ H)
    (hfi : Integrable f)
    (h2i : Integrable (fun t => t ^ 2 * f t))
    (hmass : (∫ t, f t) = 1)
    (h2 : (∫ t, t ^ 2 * f t) = 1) :
    3 / 16 ≤ H := by
  let I := Icc (-2 : ℝ) 2
  let B : ℝ → ℝ := I.indicator (fun _ => H)
  have hH : 0 ≤ H := (hf 0).trans (hmax 0)
  have hBi : Integrable B :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by dsimp [I]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hqi : Integrable (fun t => (1 / 4 : ℝ) * (t ^ 2 * f t)) := h2i.const_mul _
  have hBint : (∫ t, B t) = 4 * H := by
    unfold B
    rw [integral_indicator_const _ measurableSet_Icc]
    change volume.real (Icc (-2 : ℝ) 2) * H = _
    rw [Real.volume_real_Icc_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    ring
  have hz : ∀ t : ℝ, f t ≤ B t + (1/4 : ℝ) * (t ^ 2 * f t) := by
    intro t
    by_cases h : t ∈ I
    · change f t ≤ I.indicator (fun _ => H) t + (1/4 : ℝ) * (t ^ 2 * f t)
      rw [Set.indicator_of_mem h]
      exact (hmax t).trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg t) (hf t))))
    · change f t ≤ I.indicator (fun _ => H) t + (1/4 : ℝ) * (t ^ 2 * f t)
      rw [Set.indicator_of_notMem h, zero_add]
      have habs : 2 < |t| := by
        refine lt_of_not_ge fun ha => ?_
        exact h (abs_le.mp ha)
      have hsq : 4 ≤ t ^ 2 := by
        have hsq0 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) habs.le 2
        norm_num [sq_abs] at hsq0
        exact hsq0
      calc
        f t = (1/4 : ℝ) * (4 * f t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (hf t))
          (by norm_num)
  have he := integral_mono hfi (hBi.add hqi) hz
  rw [hmass, integral_add' hBi hqi, hBint, integral_const_mul, h2] at he
  linarith

private theorem integral_shifted_density_sq (f : ℝ → ℝ) (m : ℝ)
    (hfi : Integrable f) (h1i : Integrable (fun x => x * f x))
    (h2i : Integrable (fun x => x ^ 2 * f x))
    (hmass : (∫ x, f x) = 1) (h1 : (∫ x, x * f x) = 0)
    (h2 : (∫ x, x ^ 2 * f x) = 1) :
    Integrable (fun x => (x - m)^2 * f x) ∧ (∫ x, (x - m)^2 * f x) = 1 + m^2 := by
  have hEq : (fun x => (x - m)^2 * f x) =
        fun x => x ^ 2 * f x - (2*m) * (x * f x) + m^2 * f x := by
    funext x
    ring
  rw [hEq]
  have hB : Integrable (fun x => (2*m) * (x * f x)) := h1i.const_mul _
  have hC : Integrable (fun x => m^2 * f x) := hfi.const_mul _
  have hAB : Integrable (fun x => x ^ 2 * f x - (2*m) * (x * f x)) := h2i.sub hB
  refine ⟨hAB.add hC, ?_⟩
  rw [integral_add hAB hC, integral_sub h2i hB, integral_const_mul,
      integral_const_mul, hmass, h1, h2]
  ring

private theorem laplace_shifted_second_moment {a : ℝ} (ha : 0 < a) (m : ℝ) :
    Integrable (fun x => (x - m)^2 * Real.exp (-(a * |x - m|))) ∧
    (∫ x, (x - m)^2 * Real.exp (-(a * |x - m|))) =
      (∫ x, secondMomentKernel x) / a ^ 3 := by
  have hEq : (fun x => (x - m)^2 * Real.exp (-(a * |x - m|))) =
      fun x => (a^2)⁻¹ * secondMomentKernel (a * (x - m)) := by
    funext x
    unfold secondMomentKernel
    rw [abs_mul, abs_of_pos ha]
    field_simp
  rw [hEq]
  have hu : Integrable (fun x => secondMomentKernel (a * x)) :=
    secondMomentKernel_integrable.comp_mul_left' ha.ne'
  have hs : Integrable (fun x => secondMomentKernel (a * (x - m))) := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ) (-m)).integrable_comp_of_integrable hu
  refine ⟨hs.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hInt :
      (∫ x, secondMomentKernel (a * (x - m))) =
        |a⁻¹| * ∫ x, secondMomentKernel x := by
    calc
      _ = ∫ x : ℝ, secondMomentKernel (a * x) := by
        simpa only [sub_eq_add_neg] using
          (integral_add_right_eq_self (μ := (volume : Measure ℝ))
            (fun x => secondMomentKernel (a*x)) (-m))
      _ = _ := by simpa only [smul_eq_mul] using Measure.integral_comp_mul_left secondMomentKernel a
  rw [hInt, abs_of_pos (inv_pos.mpr ha)]
  field_simp

/-- The pointwise exponential envelope at an attained height yields quantitative,
dimension-free mode bounds after mean and variance normalization. -/
theorem mode_bounds_from_decay :
    ∃ M > 0, ∃ R > 0, ∀ (f : ℝ → ℝ) (m H : ℝ),
      (∀ t, 0 ≤ f t) → 0 < H → (∀ t, f t ≤ H) →
      Integrable f → Integrable (fun t => t * f t) → Integrable (fun t => t ^ 2 * f t) →
      (∫ t, f t) = 1 → (∫ t, t * f t) = 0 → (∫ t, t ^ 2 * f t) = 1 →
      (∀ t, f t ≤ 2 * H * Real.exp (-(Real.log 2) * H * |t-m| / 4)) →
      3 / 16 ≤ H ∧ H ≤ M ∧ |m| ≤ R := by
  let G := ∫ x, secondMomentKernel x
  have hG : 0 ≤ G := integral_nonneg (fun x => by unfold secondMomentKernel; positivity)
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let C := 128 * G / L^3 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, Real.sqrt (64*C), Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro f m H hf hH hmax hfi h1i h2i hmass h1 h2 hdecay
  let a := L*H/4
  have ha : 0 < a := by dsimp [a]; positivity
  have hdec (t : ℝ) : f t ≤ 2 * H * Real.exp (-(a * |t-m|)) := by
    have he : -Real.log 2 * H * |t-m| / 4 = -(a * |t-m|) := by dsimp [a,L]; ring
    simpa only [he] using hdecay t
  have hlow := unit_mass_lower_height f H hf hmax hfi h2i hmass h2
  obtain ⟨hshiftI, hshift⟩ := integral_shifted_density_sq f m hfi h1i h2i hmass h1 h2
  obtain ⟨hboundI, hbound⟩ := laplace_shifted_second_moment ha m
  have hscaledI : Integrable (fun x => (2 * H) * ((x-m)^2 * Real.exp (-(a*|x-m|)))) :=
    hboundI.const_mul _
  have hmoment :
      (∫ x, (x-m)^2 * f x) ≤ ∫ x, (2*H) * ((x-m)^2 * Real.exp (-(a*|x-m|))) := by
    apply integral_mono hshiftI hscaledI
    intro x
    calc
      _ ≤ (x-m)^2 * (2*H * Real.exp (-(a*|x-m|))) :=
        mul_le_mul_of_nonneg_left (hdec x) (sq_nonneg _)
      _ = _ := by ring
  rw [hshift, integral_const_mul, hbound] at hmoment
  change 1 + m ^ 2 ≤ 2 * H * (G / a ^ 3) at hmoment
  have hscale : 2 * H * (G / a ^ 3) = (128 * G / L ^ 3) / H ^ 2 := by
    dsimp [a]
    field_simp
    ring
  rw [hscale] at hmoment
  have hmul := (le_div_iff₀ (by positivity : 0 < H^2)).mp hmoment
  have hHC : H^2 * (1 + m^2) ≤ C := by
    rw [mul_comm]
    exact hmul.trans (by dsimp [C]; linarith)
  have hsqH : H^2 ≤ C := by
    nlinarith [mul_nonneg (sq_nonneg H) (sq_nonneg m)]
  have hHs : 1 / 64 ≤ H^2 := by
    have h8 : (1 / 8 : ℝ) ≤ H := by linarith
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) h8 2
    norm_num at hh
    exact hh
  have hmC : m^2 ≤ 64*C := by
    nlinarith only [hHC, mul_le_mul_of_nonneg_right hHs (sq_nonneg m), sq_nonneg H]
  exact ⟨hlow, (Real.le_sqrt hH.le hC.le).2 hsqH,
    (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by simpa [sq_abs] using hmC)⟩

#print axioms mode_bounds_from_decay

end LCAntiConc.ModeBounds

end

section -- ModeNormalized


namespace LCAntiConc.ModeBounds

open MeasureTheory Set

/-- A continuous, nonnegative and geometrically log-concave density of
unit mass has an attained positive global maximum. -/
theorem exists_positive_mode_of_continuous_density (f : ℝ → ℝ)
    (hcont : Continuous f) (hf : ∀ t, 0 ≤ f t)
    (hi : Integrable f) (hunit : (∫ t, f t) = 1)
    (hconc : ∀ x y, ∀ θ ∈ Icc (0 : ℝ) 1,
      f x ^ (1-θ) * f y ^ θ ≤ f ((1-θ)*x+θ*y)) :
    ∃ m, 0 < f m ∧ ∀ x, f x ≤ f m := by
  have hex : ∃ a, 0 < f a := by
    by_contra! hz
    have hz' : f = fun _ => 0 := funext (fun x => le_antisymm (hz x) (hf x))
    simp [hz'] at hunit
  obtain ⟨a, ha⟩ := hex
  let R := 4 / f a
  have hR : 0 < R := by dsimp [R]; positivity
  have haI : a ∈ Icc (a - R) (a + R) := ⟨by linarith, by linarith⟩
  obtain ⟨m, _, hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨a,haI⟩ hcont.continuousOn
  have hma : f a ≤ f m := hMax haI
  refine ⟨m, ha.trans_le hma, fun t => ?_⟩
  by_cases ht : t ∈ Icc (a - R) (a + R)
  · exact hMax ht
  · have hdist : R ≤ |t-a| := by
      by_contra! hlt
      obtain ⟨hl,hr⟩ := abs_lt.mp hlt
      exact ht ⟨by linarith, by linarith⟩
    have hcut := density_le_half_of_far hf hi hunit hconc rfl ha t hdist
    linarith

/-- Absolute bounds for a mode of a continuous log-concave density of
unit mass, mean zero and second moment one. -/
theorem normalized_continuous_logconcave_modes :
    ∃ M > 0, ∃ R > 0, ∀ f : ℝ → ℝ,
      Continuous f → (∀ x, 0 ≤ f x) →
      Integrable f → Integrable (fun x => x * f x) → Integrable (fun x => x ^ 2 * f x) →
      (∫ x, f x) = 1 → (∫ x, x * f x) = 0 → (∫ x, x ^ 2 * f x) = 1 →
      (∀ x y, ∀ θ ∈ Icc (0 : ℝ) 1,
        f x ^ (1 - θ) * f y ^ θ ≤ f ((1 - θ) * x + θ * y)) →
      ∃ m, 3 / 16 ≤ f m ∧ f m ≤ M ∧ |m| ≤ R ∧ (∀ x, f x ≤ f m) := by
  obtain ⟨M,hM,R,hR,hB⟩ := mode_bounds_from_decay
  refine ⟨M,hM,R,hR,?_⟩
  intro f hc hf hfi h1i h2i hmass hmean hvariance hconc
  obtain ⟨m,hpos,hmax⟩ := exists_positive_mode_of_continuous_density f hc hf hfi hmass hconc
  have hdecay := density_decay_of_mode hf hfi hmass hconc rfl hpos hmax
  obtain ⟨hlo,hheight,hlocation⟩ := hB f m (f m) hf hpos hmax hfi h1i h2i hmass hmean hvariance hdecay
  exact ⟨m,hlo,hheight,hlocation,hmax⟩

#print axioms exists_positive_mode_of_continuous_density
#print axioms normalized_continuous_logconcave_modes

end LCAntiConc.ModeBounds

end

namespace LCAntiConc

theorem _root_.solution :
    ∃ M > 0, ∃ R > 0, ∀ f : ℝ → ℝ,
      Continuous f → (∀ x, 0 ≤ f x) →
      Integrable f → Integrable (fun x => x * f x) → Integrable (fun x => x ^ 2 * f x) →
      (∫ x, f x) = 1 → (∫ x, x * f x) = 0 → (∫ x, x ^ 2 * f x) = 1 →
      (∀ x y, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        f x ^ (1 - θ) * f y ^ θ ≤ f ((1 - θ) * x + θ * y)) →
      ∃ m, 3 / 16 ≤ f m ∧ f m ≤ M ∧ |m| ≤ R ∧ (∀ x, f x ≤ f m) := LCAntiConc.ModeBounds.normalized_continuous_logconcave_modes

end LCAntiConc
