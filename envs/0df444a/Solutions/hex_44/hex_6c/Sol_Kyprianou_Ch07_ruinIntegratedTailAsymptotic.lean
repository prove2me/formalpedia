-- Prove2me | solution 1 for Kyprianou.Ch07.ruinIntegratedTailAsymptotic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:28:14.43473+00:00
-- url     : https://prove2.me/submissions/7099159e-ac67-4f91-a46e-cefa2a936b1a

import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
import Mathlib
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
import Theorems.hex_14.hex_1c.Thm_Kyprianou_Ch04_exercise46ExponentialDensityLaplaceV1
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
import Theorems.hex_35.hex_33.Thm_Kyprianou_Ch06_Bridges_negRealLevyProcessV2
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_91.hex_10.Thm_Kyprianou_Ch06_snFiniteMeanNegativeTailKernel
import Theorems.hex_3f.hex_36.Thm_Kyprianou_Ch06_snSourcePositiveMeanInfimumLimit
import Theorems.hex_7f.hex_3d.Thm_Kyprianou_Ch07_convolutionPowerOne
import Theorems.hex_98.hex_86.Thm_Kyprianou_Ch07_convolutionPowerProbability
import Theorems.hex_d7.hex_da.Thm_Kyprianou_Ch07_finiteMeanContinuousTimeLevyStrongLaw
import Theorems.hex_ff.hex_29.Thm_Kyprianou_Ch07_infinitelyDivisibleRegularlyVaryingTail
import Theorems.hex_64.hex_02.Thm_Kyprianou_Ch07_kestenBoundSubexponentialConvolution
import Theorems.hex_fb.hex_78.Thm_Kyprianou_Ch07_kestenOnefoldTailRatio
import Theorems.hex_a5.hex_59.Thm_Kyprianou_Ch07_largeJumpNormalisedLawMassOne
import Theorems.hex_60.hex_4f.Thm_Kyprianou_Ch07_regularVariationConvolutionAllOrdersRatioTendstoOne
import Theorems.hex_8e.hex_8d.Thm_Kyprianou_Ch07_regularlyVaryingAtInfinity_of_tendsto_ratio_one
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false

private theorem monotoneRegularVariationDyadicMajorantV1
    (f : Real → Real) (rho p : Real) (hrp : rho < p) (hp : p < 0)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity f rho)
    (hMon : ∀ x y : Real, 0 < x → x ≤ y → f y ≤ f x) :
    ∃ T : Real, 0 < T ∧ ∀ x : Real, T ≤ x → ∀ y : Real, 1 < y →
      f (x*y) / f x ≤ ((2:Real)^p)⁻¹ * y^p := by
  classical
  obtain ⟨hpos,hscale⟩ := hR
  let c : Real := (2:Real)^p
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hρc : (2:Real)^rho < c := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hrp
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp ((hscale 2 (by norm_num)).eventually (Iio_mem_nhds hρc))
  let T := max T₀ 1
  have hT : 0 < T := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨T,hT,?_⟩
  intro x hx y hy
  have hxpos : 0 < x := hT.trans_le hx
  have hstep (z : Real) (hz : T ≤ z) : f (2*z) ≤ c * f z :=
    ((div_lt_iff₀ (hpos z (hT.trans_le hz))).mp (hT₀ z ((le_max_left _ _).trans hz))).le
  have hbound (n : Nat) : f (x*(2:Real)^n) ≤ c^n * f x := by
    induction n with
    | zero => simp
    | succ n ih =>
        have he : x*(2:Real)^(n+1) = 2*(x*(2:Real)^n) := by rw [pow_succ]; ring
        have hh : x ≤ x*(2:Real)^n :=
          le_mul_of_one_le_right hxpos.le (one_le_pow₀ (by norm_num))
        rw [he]
        calc
          f (2*(x*(2:Real)^n)) ≤ c * f (x*(2:Real)^n) := hstep _ (hx.trans hh)
          _ ≤ c * (c^n*f x) := mul_le_mul_of_nonneg_left ih hc.le
          _ = c^(n+1)*f x := by rw [pow_succ]; ring
  have hex : ∃ n : Nat, y ≤ (2:Real)^n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt y (show (1:Real)<2 by norm_num)
    exact ⟨n,hn.le⟩
  let n := Nat.find hex
  have hn : y ≤ (2:Real)^n := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h; rw [h,pow_zero] at hn; exact (not_le_of_gt hy) hn
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hip : (2:Real)^i < y := by
    apply lt_of_not_ge
    apply Nat.find_min hex
    change i < n
    rw [hi]; omega
  have hc_pow (j : Nat) : c^j = ((2:Real)^j)^p := by
    calc
      c^j = (2:Real)^(p * (j:Real)) := by
        rw [Real.rpow_mul (by norm_num : (0:Real)≤2),Real.rpow_natCast]
      _ = (2:Real)^((j:Real) * p) := by rw [mul_comm p]
      _ = ((2:Real)^j)^p := by
        rw [Real.rpow_mul (by norm_num : (0:Real)≤2),Real.rpow_natCast]
  have hcy : c^(i+1) ≤ y^p := by
    rw [hi] at hn
    rw [hc_pow]
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hy) hn hp.le
  calc
    f (x*y)/f x ≤ f (x*(2:Real)^i)/f x :=
      div_le_div_of_nonneg_right (hMon _ _ (by positivity) (mul_le_mul_of_nonneg_left hip.le hxpos.le)) (hpos _ hxpos).le
    _ ≤ c^i := (div_le_iff₀ (hpos _ hxpos)).mpr (hbound i)
    _ ≤ c⁻¹ * y^p := by
      apply (le_inv_mul_iff₀ hc).mpr
      rw [mul_comm c,← pow_succ]
      exact hcy

private theorem monotoneRegularVariationIntegratedTailV1
    (f : Real → Real) (rho : Real) (hrho : rho < -1)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity f rho)
    (hMon : ∀ x y : Real, 0 < x → x ≤ y → f y ≤ f x)
    (hMeas : Measurable f) :
    (Tendsto (fun x : Real => (∫ y in Ioi x, f y) / (x * f x)) atTop
      (nhds (-1 / (rho + 1)))) ∧
    Kyprianou.Ch05.RegularlyVaryingAtInfinity (fun x : Real => ∫ y in Ioi x, f y) (rho + 1) := by
  classical
  let p : Real := (rho - 1)/2
  have hp1 : p < -1 := by dsimp [p]; linarith
  obtain ⟨T,hT,hbd⟩ := monotoneRegularVariationDyadicMajorantV1 f rho p
    (by dsimp [p]; linarith) (by linarith) hR hMon
  have hInt (x : Real) (hx : 0 < x) : IntegrableOn f (Ioi x) := by
    let c : Real := ((2:Real)^p)⁻¹
    let A : Real := f x / T^p
    let B : Real := c * f T * (T⁻¹)^p
    have hAp : 0 ≤ A := div_nonneg (hR.1 _ hx).le (Real.rpow_nonneg hT.le _)
    have hBp : 0 ≤ B := mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) _))
      (hR.1 _ hT).le) (Real.rpow_nonneg (inv_nonneg.mpr hT.le) _)
    apply ((integrableOn_Ioi_rpow_of_lt hp1 hx).const_mul (A+B)).mono' hMeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hxy : x < y := hy
    have hyp := hx.trans hxy
    rw [Real.norm_eq_abs,abs_of_pos (hR.1 y hyp)]
    have hypow : 0 ≤ y^p := Real.rpow_nonneg hyp.le _
    by_cases hyT : y ≤ T
    · have h := Real.rpow_le_rpow_of_nonpos hyp hyT (by linarith : p ≤ 0)
      calc
        f y ≤ f x := hMon x y hx hxy.le
        _ = A * T^p := by dsimp [A]; field_simp [(Real.rpow_pos_of_pos hT p).ne']
        _ ≤ A * y^p := mul_le_mul_of_nonneg_left h hAp
        _ ≤ (A+B)*y^p := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hBp) hypow
    · have hz : 1 < y / T := (lt_div_iff₀ hT).mpr (by simpa using lt_of_not_ge hyT)
      have hh := hbd T le_rfl (y/T) hz
      rw [show T*(y/T) = y by field_simp [hT.ne']] at hh
      have h' := (div_le_iff₀ (hR.1 _ hT)).mp hh
      rw [div_eq_mul_inv,Real.mul_rpow hyp.le (inv_nonneg.mpr hT.le)] at h'
      calc
        f y ≤ c * (y^p * (T⁻¹)^p) * f T := h'
        _ = B*y^p := by dsimp [B]; ring
        _ ≤ (A+B)*y^p := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hAp) hypow
  let F (x : Real) := ∫ y in Ioi x, f y
  let C : Real := -1/(rho+1)
  have hC : 0 < C := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have hD : Tendsto (fun x : Real => ∫ y in Ioi (1:Real), f (x*y)/f x)
      atTop (nhds C) := by
    have hID : (∫ y in Ioi (1:Real), y^rho) = C := by
      rw [integral_Ioi_rpow_of_lt hrho zero_lt_one]
      simp [C]
    rw [← hID]
    refine tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure Real).restrict (Ioi 1))
      (fun y : Real => ((2:Real)^p)⁻¹ * y^p) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall (fun x =>
        ((hMeas.comp (measurable_const.mul measurable_id)).div measurable_const).aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop T] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy' : 1 < y := hy
      have hxp : 0 < x := hT.trans_le hx
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hR.1 _ (by positivity)).le (hR.1 _ hxp).le)]
      exact hbd x hx y hy'
    · exact (integrableOn_Ioi_rpow_of_lt hp1 zero_lt_one).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy' : (1:Real) < y := hy
      simpa only [mul_comm] using hR.2 y (zero_lt_one.trans hy')
  have hScale : ∀ x : Real, 0 < x → (∫ y in Ioi (1:Real), f (x*y)/f x) = F x / (x * f x) := by
    intro x hx
    rw [integral_div,integral_comp_mul_left_Ioi f 1 hx,mul_one,smul_eq_mul]
    dsimp [F]
    field_simp [hx.ne',(hR.1 x hx).ne']
  have hLim : Tendsto (fun x : Real => F x/(x*f x)) atTop (nhds C) := by
    apply hD.congr'
    filter_upwards [eventually_gt_atTop (0:Real)] with x hx
    exact hScale x hx
  refine ⟨hLim,⟨?_,?_⟩⟩
  · intro x hx
    obtain ⟨y,hy,hqy⟩ := ((eventually_gt_atTop x).and
      (hLim.eventually (Ioi_mem_nhds hC))).exists
    have hyp : 0 < y := hx.trans hy
    have hyF : 0 < F y := by
      have hh : 0 * (y * f y) < F y := (lt_div_iff₀ (mul_pos hyp (hR.1 y hyp))).mp hqy
      simpa using hh
    refine hyF.trans_le ?_
    apply setIntegral_mono_set (hInt x hx)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact (hR.1 z (hx.trans hz)).le
    · exact Eventually.of_forall (Ioi_subset_Ioi hy.le)
  · intro a ha
    have ht : Tendsto (fun x : Real => a*x) atTop atTop := tendsto_id.const_mul_atTop ha
    have hratio := (((hLim.comp ht).div hLim hC.ne').mul
      ((hR.2 a ha).const_mul a))
    rw [div_self hC.ne',one_mul] at hratio
    have hPow : a * a^rho = a^(rho+1) := by rw [Real.rpow_add ha,Real.rpow_one,mul_comm]
    rw [hPow] at hratio
    apply hratio.congr'
    filter_upwards [eventually_gt_atTop (0:Real)] with x hx
    have hax : 0 < a*x := mul_pos ha hx
    change (F (a*x)/(a*x*f (a*x)))/(F x/(x*f x)) *
      (a*(f (a*x)/f x)) = F (a*x)/F x
    by_cases hfx : F x = 0
    · simp [hfx]
    · field_simp [hfx,ha.ne',hx.ne',(hR.1 x hx).ne',(hR.1 _ hax).ne'] <;> ring


private theorem levyJumpRegularVariationIntegratedTailV1
    (Pi : Measure Real) (alpha : Real) (ha : 0 < alpha)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => (Pi (Ioi x)).toReal) (-(alpha+1))) :
    Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => ∫ y in Ioi x, (Pi (Ioi y)).toReal) (-alpha) := by
  let f (x : Real) := (Pi (Ioi x)).toReal
  have hMon : ∀ x y : Real, 0 < x → x ≤ y → f y ≤ f x := by
    intro x y hx hxy
    have hFin : Pi (Ioi x) ≠ ⊤ := by
      intro he
      have hh := hR.1 x hx
      change 0 < (Pi (Ioi x)).toReal at hh
      rw [he,ENNReal.toReal_top] at hh
      exact (lt_irrefl 0) hh
    exact ENNReal.toReal_mono hFin (measure_mono (Ioi_subset_Ioi hxy))
  have hMeas : Measurable f :=
    ((show Antitone (fun x : Real => Pi (Ioi x)) from fun a b hab =>
      measure_mono (Ioi_subset_Ioi hab)).measurable).ennreal_toReal
  have hh := (monotoneRegularVariationIntegratedTailV1 f (-(alpha+1)) (by linarith) hR hMon hMeas).2
  rwa [show -(alpha+1)+1 = -alpha by ring] at hh


open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem realLevyTripletReflectedV1
    {W : Type} [MeasurableSpace W] (P : Measure W)
    (X : NNReal → W → Real) (b : Real) (s : NNReal) (nu : Measure Real)
    (h : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b s nu) :
    Kyprianou.Ch06.IsLevyKhintchineTriplet P (fun t w => -X t w) (-b) s
      (nu.map fun z : Real => -z) ∧
    ∀ a : Real, (nu.map fun z : Real => -z) (Iio (-a)) = nu (Ioi a) := by
  have hn : Measurable (fun z : Real => -z) := continuous_neg.measurable
  have hpre (a : Real) : (fun z : Real => -z) ⁻¹' Iio (-a) = Ioi a := by ext z; simp
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · rw [Measure.map_apply hn (measurableSet_singleton (0:Real))]
    simpa using h.1
  · have hm : Measurable (fun z : Real => ENNReal.ofReal (min 1 (z^2))) := by fun_prop
    rw [lintegral_map hm hn]
    simpa using h.2.1
  · let J (theta z : Real) :=
      Complex.exp (Complex.I * (↑(theta*z) : Complex)) - 1 -
        if |z| < 1 then Complex.I * (↑(theta*z) : Complex) else 0
    have hj (theta : Real) : Measurable (J theta) := by
      dsimp [J]
      apply Measurable.sub (by fun_prop)
      exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
        (by fun_prop) measurable_const
    have hev (theta z : Real) : J theta (-z) = J (-theta) z := by
      simp only [J,abs_neg,mul_neg,neg_mul]
    intro theta
    apply (integrable_map_measure (hj theta).aestronglyMeasurable hn.aemeasurable).mpr
    change Integrable (fun z : Real => J theta (-z)) nu
    simp only [hev]
    exact h.2.2.1 (-theta)
  · let J (theta z : Real) :=
      Complex.exp (Complex.I * (↑(theta*z) : Complex)) - 1 -
        if |z| < 1 then Complex.I * (↑(theta*z) : Complex) else 0
    have hj (theta : Real) : Measurable (J theta) := by
      dsimp [J]
      apply Measurable.sub (by fun_prop)
      exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
        (by fun_prop) measurable_const
    intro t theta
    have hi := integral_map (μ := nu) hn.aemeasurable (hj theta).aestronglyMeasurable
    have hev (z : Real) : J theta (-z) = J (-theta) z := by
      simp only [J,abs_neg,mul_neg,neg_mul]
    rw [show (∫ z : Real, Complex.exp (Complex.I * (↑(theta*z) : Complex)) - 1 -
        (if |z| < 1 then Complex.I * (↑(theta*z) : Complex) else 0) ∂(nu.map fun z : Real => -z)) =
        ∫ z : Real, J (-theta) z ∂nu by simpa only [hev] using hi]
    simpa only [J,mul_neg,neg_mul,neg_sq] using h.2.2.2 t (-theta)
  · intro a
    rw [Measure.map_apply hn measurableSet_Iio,hpre]


open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem unkilledPassageFiniteIffPositiveTimeExceedanceV1
    {W : Type} (X : NNReal → W → Real) (x : Real) (w : W) :
    Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w ↔
    ∃ t : NNReal, 0 < t ∧ x < X t w := by
  change sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
    {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w}) ≠ ⊤ ↔ _
  constructor
  · intro h
    by_contra! hn
    have he : {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w} = ∅ := by
      ext t
      simp only [mem_setOf_eq,notMem_empty,iff_false]
      intro ht
      exact (not_lt_of_ge (hn t ht.1)) ht.2.2
    rw [he,image_empty,sInf_empty] at h
    exact h rfl
  · rintro ⟨t,ht,hxt⟩
    have hle : sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w}) ≤ (t : WithTop NNReal) :=
      sInf_le (mem_image_of_mem _ ⟨ht,WithTop.coe_lt_top _,hxt⟩)
    exact (hle.trans_lt (WithTop.coe_lt_top _)).ne

private theorem exercise73AllTimeSupremumObservableV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X) :
    ∃ V : Omega → ENNReal, AEMeasurable V P ∧
      (∀ᵐ w ∂P, (∀ x : ℝ, 0 ≤ x → (ENNReal.ofReal x < V w ↔ ∃ t : NNReal, x < X t w)) ∧
        (V w ≠ ⊤ ↔ BddAbove (range (fun t : NNReal => X t w))) ∧
        (V w ≠ ⊤ → (V w).toReal = sSup (range (fun t : NNReal => X t w)))) := by
  let V (w : Omega) : ENNReal := ⨆ n : ℕ, ENNReal.ofReal (runningMaximum X (n:NNReal) w)
  have hm (n : ℕ) : AEMeasurable (fun w => runningMaximum X (n:NNReal) w) P :=
    Kyprianou.Ch06.Bridges.randomMaximumAEMeasurableAllTimesV2 P X hX (fun _ => (n:NNReal)) aemeasurable_const
  refine ⟨V,AEMeasurable.iSup (fun n => (hm n).ennreal_ofReal),?_⟩
  filter_upwards [hX.2.1,hX.2.2.2.2] with w hz hw
  let f : NNReal → ℝ := fun t => X t w
  have hr (t : NNReal) : Tendsto f (nhdsWithin t (Ici t)) (nhds (f t)) := (hw t).1
  have hl (t : NNReal) : ∃ l : ℝ, Tendsto f (nhdsWithin t (Iio t)) (nhds l) := by
    rcases (hw t).2 with e | h
    · subst t
      exact ⟨0,by simp⟩
    · exact h
  have hb (t : NNReal) : BddAbove (f '' Icc 0 t) := by
    obtain ⟨B,hB⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc f hr hl t
    refine ⟨B,?_⟩
    rintro y ⟨a,ha,rfl⟩
    exact hB ⟨⟨a,ha⟩,rfl⟩
  have hrng : (range f).Nonempty := ⟨f 0,⟨0,rfl⟩⟩
  have htail (x : ℝ) (hx : 0 ≤ x) : ENNReal.ofReal x < V w ↔ ∃ t : NNReal, x < X t w := by
    change ENNReal.ofReal x < ⨆ n : ℕ, ENNReal.ofReal (sSup (f '' Icc 0 (n:NNReal))) ↔ _
    rw [lt_iSup_iff]
    constructor
    · rintro ⟨n,hn⟩
      have hn' : x < sSup (f '' Icc 0 (n:NNReal)) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx).mp hn
      obtain ⟨y,⟨t,_,rfl⟩,hy⟩ := exists_lt_of_lt_csSup (show (f '' Icc 0 (n:NNReal)).Nonempty from
        ⟨f 0,⟨0,⟨le_rfl,(by positivity)⟩,rfl⟩⟩) hn'
      exact ⟨t,hy⟩
    · rintro ⟨t,ht⟩
      obtain ⟨n,hn⟩ := exists_nat_ge t
      refine ⟨n,(ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx).mpr ?_⟩
      exact ht.trans_le (le_csSup (hb n) ⟨t,⟨(by positivity),hn⟩,rfl⟩)
  have hfin : V w ≠ ⊤ ↔ BddAbove (range f) := by
    constructor
    · intro h
      refine ⟨(V w).toReal,?_⟩
      rintro _ ⟨t,rfl⟩
      change f t ≤ (V w).toReal
      by_contra! hn
      have e := (htail _ ENNReal.toReal_nonneg).mpr ⟨t,hn⟩
      rw [ENNReal.ofReal_toReal h] at e
      exact lt_irrefl _ e
    · rintro ⟨x,hx⟩
      have hx0 : 0 ≤ x := by simpa [f,hz] using hx (mem_range_self (0:NNReal))
      have hle : V w ≤ ENNReal.ofReal x := by
        by_contra! hn
        obtain ⟨t,ht⟩ := (htail x hx0).mp hn
        exact (not_lt_of_ge (hx (mem_range_self t))) ht
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine ⟨htail,hfin,?_⟩
  intro h
  have hB := hfin.mp h
  have hnon : 0 ≤ sSup (range f) := by simpa [f,hz] using le_csSup hB (mem_range_self (0:NNReal))
  apply le_antisymm
  · by_contra! hn
    have hlt : ENNReal.ofReal (sSup (range f)) < V w := by
      rw [← ENNReal.ofReal_toReal h]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnon).mpr hn
    obtain ⟨t,ht⟩ := (htail _ hnon).mp hlt
    exact (not_lt_of_ge (le_csSup hB (mem_range_self t))) ht
  · apply csSup_le hrng
    rintro _ ⟨t,rfl⟩
    by_contra! hn
    have e := (htail _ ENNReal.toReal_nonneg).mpr ⟨t,hn⟩
    rw [ENNReal.ofReal_toReal h] at e
    exact lt_irrefl _ e

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Classical
set_option autoImplicit false

private theorem negativeMeanAllTimeMaximumRuinAndLaplaceV1
    {W : Type} [MeasurableSpace W] (P : Measure W) [IsProbabilityMeasure P]
    (X : NNReal → W → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hInt : Integrable (X 1) P) (hNeg : (∫ w, X 1 w ∂P) < 0) :
    ∃ H : W → Real, Measurable H ∧ (∀ᵐ w ∂P, 0 ≤ H w) ∧
      (∀ x : Real, 0 < x → P {w | x < H w} =
        P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w}) ∧
      ∀ q : Real, 0 < q →
        Tendsto (fun t : NNReal => ∫ w, Real.exp (-q * runningMaximum X t w) ∂P)
          atTop (nhds (∫ w, Real.exp (-q * H w) ∂P)) := by
  obtain ⟨V,hV,hObs⟩ := exercise73AllTimeSupremumObservableV1 P X hX
  let H := fun w => (hV.mk V w).toReal
  have hHEq : H =ᵐ[P] (fun w => (V w).toReal) :=
    hV.ae_eq_mk.symm.mono (fun _ h => congrArg ENNReal.toReal h)
  have hlim := Kyprianou.Ch07.finiteMeanContinuousTimeLevyStrongLaw P X hX hInt.abs
  have hBounded : ∀ᵐ w ∂P, BddAbove (range (fun t : NNReal => X t w)) := by
    filter_upwards [hlim,hX.2.2.2.2] with w hwlim hw
    obtain ⟨T,hT⟩ := eventually_atTop.mp (hwlim.eventually (Iio_mem_nhds hNeg))
    let T' := max T 1
    have hTP : 0 < T' := zero_lt_one.trans_le (le_max_right _ _)
    let f : NNReal → Real := fun t => X t w
    have hr (t : NNReal) : Tendsto f (nhdsWithin t (Ici t)) (nhds (f t)) := (hw t).1
    have hl (t : NNReal) : ∃ l : Real, Tendsto f (nhdsWithin t (Iio t)) (nhds l) := by
      rcases (hw t).2 with e | h
      · subst t
        exact ⟨0,by simp⟩
      · exact h
    obtain ⟨B,hB⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc f hr hl T'
    refine ⟨max B 0,?_⟩
    rintro _ ⟨t,rfl⟩
    by_cases ht : t ≤ T'
    · exact (hB ⟨⟨t,⟨zero_le,ht⟩⟩,rfl⟩).trans (le_max_left _ _)
    · have ht' : T' ≤ t := (lt_of_not_ge ht).le
      have hz : (0:Real) < (t:Real) := by exact_mod_cast (hTP.trans_le ht')
      have hxt : X t w / (t:Real) < 0 := hT t ((le_max_left _ _).trans ht')
      have hxn : X t w < 0 := by simpa using (div_lt_iff₀ hz).mp hxt
      exact hxn.le.trans (le_max_right _ _)
  have hFinite (w : W) (h : (∀ x : Real, 0 ≤ x →
       (ENNReal.ofReal x < V w ↔ ∃ t : NNReal, x < X t w)) ∧
       (V w ≠ ⊤ ↔ BddAbove (range (fun t : NNReal => X t w))) ∧
       (V w ≠ ⊤ → (V w).toReal = sSup (range (fun t : NNReal => X t w))))
       (hb : BddAbove (range (fun t : NNReal => X t w))) : V w ≠ ⊤ := h.2.1.mpr hb
  refine ⟨H,(hV.measurable_mk).ennreal_toReal,Eventually.of_forall (fun _ => ENNReal.toReal_nonneg),?_,?_⟩
  · intro x hx
    apply measure_congr
    filter_upwards [hObs,hBounded,hHEq,hX.2.1] with w hw hb hH hzero
    apply propext
    change (x < H w) ↔ Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w
    rw [hH,← ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le,
      ENNReal.ofReal_toReal (hFinite w hw hb),hw.1 x hx.le,
      unkilledPassageFiniteIffPositiveTimeExceedanceV1]
    constructor
    · rintro ⟨t,ht⟩
      refine ⟨t,pos_of_ne_zero ?_,ht⟩
      intro h
      rw [h,hzero] at ht
      exact (not_lt_of_ge hx.le) ht
    · rintro ⟨t,_,ht⟩
      exact ⟨t,ht⟩
  · intro q hq
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : W => (1:Real)) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall (fun t =>
        ((Kyprianou.Ch06.Bridges.randomMaximumAEMeasurableAllTimesV2 P X hX
          (fun _ => t) aemeasurable_const).const_mul (-q)).exp.aestronglyMeasurable)
    · exact Eventually.of_forall (fun t => by
        filter_upwards [hBounded,hX.2.1] with w hw hzero
        have hFin : BddAbove ((fun u : NNReal => X u w) '' Icc 0 t) :=
          hw.mono (image_subset_range _ _)
        have hM : 0 ≤ runningMaximum X t w := by
          rw [← hzero]
          exact le_csSup hFin ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_zero]
        exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) hM))
    · filter_upwards [hObs,hBounded,hHEq] with w hw hb he
      have hH : H w = sSup (range (fun t : NNReal => X t w)) :=
        he.trans (hw.2.2 (hFinite w hw hb))
      have hM : Tendsto (fun t : NNReal => runningMaximum X t w) atTop (nhds (H w)) := by
        rw [hH]
        refine tendsto_order.2 ⟨?_,?_⟩
        · intro a ha
          obtain ⟨_,⟨t,rfl⟩,ht⟩ := exists_lt_of_lt_csSup (range_nonempty _) ha
          filter_upwards [eventually_ge_atTop t] with s hs
          exact ht.trans_le (le_csSup (hb.mono (image_subset_range _ _))
            ⟨t,⟨zero_le,hs⟩,rfl⟩)
        · intro a ha
          exact Eventually.of_forall (fun t => (csSup_le
            (show ((fun u : NNReal => X u w) '' Icc 0 t).Nonempty from
              ⟨X 0 w,⟨0,⟨le_rfl,zero_le⟩,rfl⟩⟩)
            (fun b hb' => le_csSup hb (image_subset_range _ _ hb'))).trans_lt ha)
      exact Real.continuous_exp.continuousAt.tendsto.comp (hM.const_mul (-q))


private theorem spectrallyPositiveRuinSupremumIntegratedTailLaplaceLawV1
    {W : Type} [MeasurableSpace W] (P : Measure W) [IsProbabilityMeasure P]
    (X : NNReal → W → Real) (b : Real) (s : NNReal) (Pi : Measure Real)
    (hX : IsRealLevyProcess P X)
    (hT : IsLevyKhintchineTriplet P X b s Pi)
    (hSpec : Pi (Iio (0:Real)) = 0)
    (hInt : Integrable (X 1) P) (hNeg : (∫ w, X 1 w ∂P) < 0) :
    let mu := -(∫ w, X 1 w ∂P)
    let g (x : Real) := (Pi (Ioi x)).toReal
    let psi (q : Real) := q*(s:Real)/2 + (∫ x in Ioi (0:Real), (1-Real.exp (-q*x))*g x)
    IntegrableOn (fun x : Real => (1-Real.exp (-x))*g x) (Ioi (0:Real)) ∧
    ∃ H : Measure Real, IsProbabilityMeasure H ∧ H (Iio (0:Real)) = 0 ∧
      (∀ x : Real, 0 < x → H (Ioi x) =
        P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w}) ∧
      ∀ q : Real, 0 < q →
        (∫⁻ x : Real, ENNReal.ofReal (Real.exp (-q*x)) ∂H) = ENNReal.ofReal (mu/(mu+psi q)) := by
  dsimp only
  let Y (t : NNReal) (w : W) := -X t w
  let nu := Pi.map (fun z : Real => -z)
  obtain ⟨hYT,htails⟩ := realLevyTripletReflectedV1 P X b s Pi hT
  have hY : IsRealLevyProcess P Y := Kyprianou.Ch06.Bridges.negRealLevyProcessV2 P X hX
  have hYn : nu (Ioi 0) = 0 := by
    rw [show nu = _ from rfl,Measure.map_apply measurable_neg measurableSet_Ioi]
    have ht : (fun z : Real => -z) ⁻¹' Ioi (0:Real) = Iio 0 := by ext z; simp
    rwa [ht]
  let mu := -(∫ w, X 1 w ∂P)
  have hm : 0 < mu := neg_pos.mpr hNeg
  have hMY : Integrable (Y 1) P ∧ (∫ w, Y 1 w ∂P) = mu ∧ 0 < mu := by
    refine ⟨hInt.neg,?_,hm⟩
    simp [Y,mu,integral_neg]
  have hKernel := (snFiniteMeanNegativeTailKernel P Y (-b) mu s nu hY hYT hYn hMY).2
  have hnT (x : Real) : nu (Iio (-x)) = Pi (Ioi x) := htails x
  simp_rw [hnT] at hKernel
  refine ⟨hKernel,?_⟩
  obtain ⟨H,hHm,hH0,hHT,hHL⟩ := negativeMeanAllTimeMaximumRuinAndLaplaceV1 P X hX hInt hNeg
  let U := P.map H
  have hSupp : U (Iio (0:Real)) = 0 := by
    rw [show U = P.map H from rfl,Measure.map_apply hHm measurableSet_Iio]
    change P {w | H w < 0} = 0
    simpa only [not_le] using ae_iff.mp hH0
  refine ⟨U,Measure.isProbabilityMeasure_map hHm.aemeasurable,hSupp,?_,?_⟩
  · intro x hx
    rw [show U = P.map H from rfl,Measure.map_apply hHm measurableSet_Ioi]
    exact hHT x hx
  · intro q hq
    have hlim := snSourcePositiveMeanInfimumLimit P Y (-b) mu s nu hY hYT hYn hMY q hq
    have heX : (fun u w => -Y u w) = X := by funext u w; simp [Y]
    simp_rw [heX,hnT] at hlim
    have he := tendsto_nhds_unique (hHL q hq) hlim
    let f (x : Real) := Real.exp (-q*x)
    have hfm : Measurable f := by dsimp [f]; fun_prop
    have hIntF : Integrable (fun w => f (H w)) P := by
      apply Integrable.of_bound (C := 1) (hfm.comp hHm).aestronglyMeasurable
      filter_upwards [hH0] with w hw
      change ‖Real.exp (-q*H w)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) hw
    rw [show U = P.map H from rfl,lintegral_map hfm.ennreal_ofReal hHm,
      ← ofReal_integral_eq_lintegral_ofReal hIntF
        (Eventually.of_forall (fun w => (Real.exp_pos _).le)),he]
    congr 1
    dsimp [mu]
    ring



open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

private theorem integratedJumpTailDensityMeasureV1
    (g : Real → Real) (hg : Measurable g) (hg0 : ∀ x : Real, 0 < x → 0 ≤ g x)
    (hI : IntegrableOn (fun x : Real => (1-Real.exp (-x))*g x) (Ioi 0))
    (hTail : ∀ x : Real, 0 < x → IntegrableOn g (Ioi x)) :
    let L := ((volume : Measure Real).restrict (Ioi (0:Real))).withDensity
      (fun x => ENNReal.ofReal (g x))
    L (Iic (0:Real)) = 0 ∧
    (∫⁻ x : Real in Ioi (0:Real), ENNReal.ofReal (min 1 x) ∂L) < ⊤ ∧
    ∀ x : Real, 0 < x → (L (Ioi x)).toReal = ∫ y in Ioi x, g y := by
  dsimp only
  let V := (volume : Measure Real).restrict (Ioi (0:Real))
  let L := V.withDensity (fun x => ENNReal.ofReal (g x))
  have hgE : Measurable (fun x => ENNReal.ofReal (g x)) := hg.ennreal_ofReal
  have hr (A : Set Real) (hA : MeasurableSet A) :
      L A = ∫⁻ y in A ∩ Ioi (0:Real), ENNReal.ofReal (g y) ∂volume := by
    rw [show L = V.withDensity (fun x => ENNReal.ofReal (g x)) from rfl,
      withDensity_apply _ hA,show V = (volume : Measure Real).restrict (Ioi 0) from rfl,
      Measure.restrict_restrict hA]
  have hlz : L (Iic (0:Real)) = 0 := by
    rw [hr _ measurableSet_Iic]
    have he : Iic (0:Real) ∩ Ioi 0 = ∅ := by ext x; simp
    rw [he]
    simp
  refine ⟨hlz,?_,?_⟩
  · have hLres : L.restrict (Ioi 0) = L := by
      apply Measure.restrict_eq_self_of_ae_mem
      apply ae_iff.mpr
      change L {x : Real | ¬ 0 < x} = 0
      simpa only [not_lt,Iic] using hlz
    rw [show (((volume : Measure Real).restrict (Ioi (0:Real))).withDensity
        (fun x => ENNReal.ofReal (g x))) = L from rfl,hLres]
    rw [show L = V.withDensity (fun x => ENNReal.ofReal (g x)) from rfl,
      lintegral_withDensity_eq_lintegral_mul V hgE
      (show Measurable (fun x : Real => ENNReal.ofReal (min 1 x)) by fun_prop)]
    have hb (x : Real) (hx : 0 < x) : min 1 x ≤ 2*(1-Real.exp (-x)) := by
      have he : Real.exp (-x) ≤ 1/(1+x) := by
        rw [Real.exp_neg]
        have hp : 0 < 1+x := by linarith
        have hExp : 1+x ≤ Real.exp x := by simpa [add_comm] using Real.add_one_le_exp x
        simpa only [one_div] using one_div_le_one_div_of_le hp hExp
      have he' : (1+x) * Real.exp (-x) ≤ 1 := by
        simpa [mul_comm] using (le_div_iff₀ (by linarith : 0 < 1+x)).mp he
      by_cases hx' : x ≤ 1
      · rw [min_eq_right hx']
        have h1 : 0 ≤ (1-x)*(1-Real.exp (-x)) := mul_nonneg (by linarith)
          (sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr (show -x ≤ 0 by linarith)))
        nlinarith
      · rw [min_eq_left (le_of_not_ge hx')]
        have h1 : 0 ≤ (x-1)*Real.exp (-x) := mul_nonneg (by linarith) (Real.exp_pos _).le
        nlinarith
    have hi2 := hI.const_mul 2
    have hInt : (∫⁻ x : Real, ENNReal.ofReal (2*((1-Real.exp (-x))*g x)) ∂V) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi2]
      · exact ENNReal.ofReal_lt_top
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hxp : 0 < x := hx
        have hp : 0 ≤ 1-Real.exp (-x) := sub_nonneg.mpr
          (by simpa using Real.exp_le_exp.mpr (show -x ≤ 0 by linarith))
        exact mul_nonneg (by norm_num) (mul_nonneg hp (hg0 x hxp))
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hInt
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxp : 0 < x := hx
    rw [Pi.mul_apply,← ENNReal.ofReal_mul (hg0 x hxp)]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_left (hb x hxp) (hg0 x hxp)
    linarith
  · intro x hx
    rw [hr _ measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi hx.le)]
    have hh := ofReal_integral_eq_lintegral_ofReal (hTail x hx)
      (show 0 ≤ᵐ[(volume : Measure Real).restrict (Ioi x)] g by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact hg0 y (hx.trans hy))
    rw [← hh, ENNReal.toReal_ofReal]
    exact integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact hg0 y (hx.trans hy))


open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

private theorem integratedTailDensityJumpLaplaceKernelV1
    (g : Real → Real) (hg : Measurable g) (hg0 : ∀ x : Real, 0 < x → 0 ≤ g x)
    (q : Real) (hq : 0 ≤ q) :
    let L := ((volume : Measure Real).restrict (Ioi (0:Real))).withDensity
      (fun x => ENNReal.ofReal (g x))
    (∫ x in Ioi (0:Real), (1-Real.exp (-q*x)) ∂L) =
      ∫ x in Ioi (0:Real), (1-Real.exp (-q*x))*g x := by
  dsimp only
  let V := (volume : Measure Real).restrict (Ioi (0:Real))
  let L := V.withDensity (fun x => ENNReal.ofReal (g x))
  let K (x : Real) := 1-Real.exp (-q*x)
  have hKm : Measurable K := by dsimp [K]; fun_prop
  have hK (x : Real) (hx : 0 < x) : 0 ≤ K x := by
    dsimp [K]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) hx.le))
  have hVae : ∀ᵐ x ∂V, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hLZ : L (Iic (0:Real)) = 0 := by
    rw [show L = V.withDensity (fun x => ENNReal.ofReal (g x)) from rfl,
      withDensity_apply _ measurableSet_Iic, show V = (volume : Measure Real).restrict (Ioi 0) from rfl,
      Measure.restrict_restrict measurableSet_Iic,
      show Iic (0:Real) ∩ Ioi 0 = ∅ by ext t; simp]
    simp
  have hLae : ∀ᵐ x ∂L, 0 < x := by
    apply ae_iff.mpr
    change L {x : Real | ¬ 0 < x} = 0
    simpa only [not_lt,Iic] using hLZ
  have hLR : L.restrict (Ioi (0:Real)) = L := Measure.restrict_eq_self_of_ae_mem hLae
  change (∫ x : Real, K x ∂ L.restrict (Ioi 0)) = (∫ x : Real, K x * g x ∂V)
  rw [hLR,integral_eq_lintegral_of_nonneg_ae (hLae.mono hK) hKm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (hVae.mono (fun x hx => mul_nonneg (hK x hx) (hg0 x hx)))
      (hKm.mul hg).aestronglyMeasurable]
  rw [show L = V.withDensity (fun x => ENNReal.ofReal (g x)) from rfl,
    lintegral_withDensity_eq_lintegral_mul _ hg.ennreal_ofReal hKm.ennreal_ofReal]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hVae] with x hx
  rw [Pi.mul_apply,ENNReal.ofReal_mul (hK x hx),mul_comm]


open MeasureTheory Set Filter Kyprianou.Ch07
open scoped ENNReal Topology
set_option autoImplicit false

private theorem supportedCompoundPoissonConvolutionSeriesTransformV1
    (G : Measure Real) [IsProbabilityMeasure G] (hG : G (Iio 0) = 0)
    (lam : Real) (hLam : 0 ≤ lam) :
    ∃ M : Measure Real, IsProbabilityMeasure M ∧ M (Iio 0) = 0 ∧
      (∀ x : Real, 0 < x → (M (Ioi x)).toReal =
        Real.exp (-lam) * ∑' n : Nat, (lam^(n+1) / ((n+1).factorial : Real)) *
          ((convolutionPower G (n+1)) (Ioi x)).toReal) ∧
      (∀ t : Real, let z := ∫⁻ x : Real, ENNReal.ofReal (Real.exp (t*x)) ∂G
        z ≠ ⊤ → (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂ M) =
          ENNReal.ofReal (Real.exp (lam * (z.toReal-1)))) := by
  let F := convolutionPower G
  have hProb (n : Nat) : IsProbabilityMeasure (F n) := by
    induction n with
    | zero =>
      change IsProbabilityMeasure (Measure.dirac (0 : Real))
      infer_instance
    | succ n ih =>
      letI := ih
      change IsProbabilityMeasure (Measure.map (fun z : Real × Real => z.1 + z.2) ((F n).prod G))
      exact Measure.isProbabilityMeasure_map (measurable_fst.add measurable_snd).aemeasurable
  let w (n : Nat) := Real.exp (-lam) * (lam^n / (n.factorial : Real))
  have hw (n : Nat) : 0 ≤ w n := by dsimp [w]; positivity
  let M := Measure.sum (fun n => ENNReal.ofReal (w n) • F n)
  have hS (z : Real) : HasSum (fun n : Nat => (lam*z)^n / (n.factorial : Real))
      (Real.exp (lam*z)) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (lam*z)
  have hW : HasSum w 1 := by
    have h := (hS 1).mul_left (Real.exp (-lam))
    simpa only [w,mul_one,← Real.exp_add,neg_add_cancel,Real.exp_zero] using h
  have hMP : IsProbabilityMeasure M := by
    constructor
    rw [show M = _ from rfl,Measure.sum_apply _ MeasurableSet.univ]
    have he (n : Nat) : (ENNReal.ofReal (w n) • F n) univ = ENNReal.ofReal (w n) := by
      letI := hProb n
      simp [Measure.smul_apply]
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw hW.summable,hW.tsum_eq,ENNReal.ofReal_one]
  have hSup (n : Nat) : (F n) (Iio 0) = 0 := by
    induction n with
    | zero =>
      change Measure.dirac (0:ℝ) (Iio 0) = 0
      rw [Measure.dirac_apply' _ measurableSet_Iio]
      simp
    | succ n ih =>
      let add : ℝ × ℝ → ℝ := fun p => p.1 + p.2
      have hAdd : Measurable add := measurable_fst.add measurable_snd
      change Measure.map add ((F n).prod G) (Iio 0) = 0
      rw [Measure.map_apply hAdd measurableSet_Iio,Measure.prod_apply (hAdd measurableSet_Iio)]
      have he : ∀ᵐ x ∂ F n, 0 ≤ x := by
        apply ae_iff.mpr
        simp only [not_le]
        change (F n) (Iio (0:Real)) = 0
        exact ih
      have hz : ∀ᵐ x ∂ F n, G (Prod.mk x ⁻¹' (add ⁻¹' Iio 0)) = 0 := by
        filter_upwards [he] with x hx
        apply measure_mono_null _ hG
        intro y hy
        change x+y < 0 at hy
        change y < 0
        linarith
      rw [lintegral_congr_ae hz,lintegral_zero]
  have hMsupp : M (Iio 0) = 0 := by
    rw [show M = _ from rfl,Measure.sum_apply _ measurableSet_Iio]
    simp [Measure.smul_apply,hSup]
  refine ⟨M,hMP,hMsupp,?_,?_⟩
  · intro x hx
    let f (n : Nat) := w n * ((F n) (Ioi x)).toReal
    have hFn (n : Nat) : 0 ≤ f n := mul_nonneg (hw n) ENNReal.toReal_nonneg
    have hBound (n : Nat) : f n ≤ w n := by
      letI := hProb n
      have h : ((F n) (Ioi x)).toReal ≤ 1 := by
        simpa using (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : (F n) (Ioi x) ≤ 1))
      exact mul_le_of_le_one_right (hw n) h
    have hfs : Summable f := Summable.of_nonneg_of_le hFn hBound hW.summable
    have hEq : M (Ioi x) = ENNReal.ofReal (∑' n, f n) := by
      rw [show M = _ from rfl,Measure.sum_apply _ measurableSet_Ioi,ENNReal.ofReal_tsum_of_nonneg hFn hfs]
      apply tsum_congr
      intro n
      letI := hProb n
      rw [Measure.smul_apply,smul_eq_mul, show f n = w n * ((F n) (Ioi x)).toReal from rfl,
        ENNReal.ofReal_mul (hw n),ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hf0 : f 0 = 0 := by
      dsimp [f,F,convolutionPower]
      rw [Measure.dirac_apply' _ measurableSet_Ioi]
      have hzero : (0:Real) ∉ Ioi x := fun h => (not_lt_of_gt hx) h
      simp [indicator_of_notMem hzero]
    have hpos : 0 ≤ ∑' n, f n := tsum_nonneg hFn
    rw [hEq,ENNReal.toReal_ofReal hpos,hfs.tsum_eq_zero_add,hf0,zero_add,← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp [f,w]
    ring
  · intro t z hz
    let f (x : Real) := ENNReal.ofReal (Real.exp (t*x))
    have hfm : Measurable f := (measurable_const.mul measurable_id).exp.ennreal_ofReal
    have hmul (x y : Real) : f (x+y) = f x * f y := by
      dsimp [f]
      rw [mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    have hPow : ∀ n : Nat, (∫⁻ x, f x ∂ F n) = z^n := by
      intro n
      induction n with
      | zero =>
        change (∫⁻ x, f x ∂ Measure.dirac (0:Real)) = z^0
        rw [lintegral_dirac,pow_zero]
        simp [f]
      | succ n ih =>
        letI := hProb n
        let g (p : Real × Real) := p.1 + p.2
        have hg : Measurable g := measurable_fst.add measurable_snd
        change (∫⁻ x, f x ∂ Measure.map g ((F n).prod G)) = _
        rw [lintegral_map hfm hg]
        have hfg : Measurable (fun a : Real × Real => f (g a)) := hfm.comp hg
        rw [lintegral_prod _ hfg.aemeasurable]
        change (∫⁻ x, ∫⁻ y, f (x+y) ∂G ∂ F n) = _
        simp_rw [hmul,lintegral_const_mul _ hfm]
        change (∫⁻ x, f x * z ∂ F n) = _
        rw [lintegral_mul_const _ hfm,ih,pow_succ]
    change (∫⁻ x, f x ∂ M) = _
    rw [show M = _ from rfl,lintegral_sum_measure]
    simp_rw [lintegral_smul_measure,smul_eq_mul,hPow]
    let u (n : Nat) := Real.exp (-lam) * ((lam*z.toReal)^n / (n.factorial : Real))
    have hu : HasSum u (Real.exp (-lam) * Real.exp (lam*z.toReal)) := (hS z.toReal).mul_left _
    have he (n : Nat) : ENNReal.ofReal (w n) * z^n = ENNReal.ofReal (u n) := by
      rw [← ENNReal.ofReal_toReal hz,← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (hw n)]
      congr 1
      dsimp [u,w]
      rw [mul_pow]
      ring
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by dsimp [u]; positivity) hu.summable,hu.tsum_eq,← Real.exp_add]
    congr 2 <;> ring

private theorem finiteNonnegativeIntensityCompoundPoissonTailAndTransformV1
    (nu : Measure Real) [IsFiniteMeasure nu] (hSupp : nu (Iio 0) = 0) :
    let lam := (nu univ).toReal
    let G := (nu univ)⁻¹ • nu
    ∃ M : Measure Real, IsProbabilityMeasure M ∧ M (Iio 0) = 0 ∧
      (0 < lam → ∀ x : Real, 0 < x → (M (Ioi x)).toReal =
        Real.exp (-lam) * ∑' n : Nat, (lam^(n+1) / ((n+1).factorial : Real)) *
          ((convolutionPower G (n+1)) (Ioi x)).toReal) ∧
      (∀ t : Real, let z := ∫⁻ x : Real, ENNReal.ofReal (Real.exp (t*x)) ∂nu
        z ≠ ⊤ → (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂M) =
          ENNReal.ofReal (Real.exp (z.toReal-lam))) := by
  let a := nu univ
  let lam := a.toReal
  let G := a⁻¹ • nu
  have hat : a ≠ ⊤ := measure_ne_top _ _
  by_cases ha : a = 0
  · have hZ : nu = 0 := by
      apply Measure.ext
      intro S _
      exact le_antisymm (by simpa [a,ha] using (measure_mono (subset_univ S) : nu S ≤ nu univ)) bot_le
    refine ⟨Measure.dirac (0:Real),inferInstance,?_,?_,?_⟩
    · simp [Measure.dirac_apply',measurableSet_Iio]
    · intro h
      exact False.elim ((not_lt_of_ge (show lam ≤ 0 by simp [lam,ha])) h)
    · intro t z _
      rw [lintegral_dirac]
      have hz : z = 0 := by simp [z,hZ]
      change ENNReal.ofReal (Real.exp (t*0)) = ENNReal.ofReal (Real.exp (z.toReal-lam))
      rw [hz,show lam = 0 by simp [lam,ha]]
      simp
  · have hlam : 0 < lam := ENNReal.toReal_pos_iff.mpr ⟨pos_iff_ne_zero.mpr ha,lt_top_iff_ne_top.mpr hat⟩
    haveI : IsProbabilityMeasure G := by
      constructor
      change (a⁻¹ • nu) univ = 1
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.inv_mul_cancel ha hat
    have hS : G (Iio 0) = 0 := by
      change (a⁻¹ • nu) (Iio 0) = _
      rw [Measure.smul_apply,hSupp,smul_eq_mul,mul_zero]
    obtain ⟨M,hM,hMS,hTail,hTrans⟩ := supportedCompoundPoissonConvolutionSeriesTransformV1 G hS lam hlam.le
    refine ⟨M,hM,hMS,fun _ => hTail,?_⟩
    intro t z hz
    let f (x : Real) := ENNReal.ofReal (Real.exp (t*x))
    let q := ∫⁻ x, f x ∂G
    have hq : q = a⁻¹ * z := by
      change (∫⁻ x, f x ∂ a⁻¹ • nu) = a⁻¹ * _
      rw [lintegral_smul_measure]
      rfl
    have hqa : q ≠ ⊤ := by
      rw [hq]
      exact ENNReal.mul_ne_top (by simpa using ENNReal.inv_ne_top.mpr ha) hz
    change (∫⁻ x, f x ∂M) = ENNReal.ofReal (Real.exp (z.toReal-lam))
    have hh := hTrans t hqa
    change (∫⁻ x, f x ∂M) = ENNReal.ofReal (Real.exp (lam * (q.toReal-1))) at hh
    rw [hh,hq,ENNReal.toReal_mul,ENNReal.toReal_inv]
    congr 2
    change lam * (lam⁻¹ * z.toReal - 1) = z.toReal - lam
    field_simp [ne_of_gt hlam]
    <;> ring

open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

private theorem nonnegativeLawsWithUniformExponentialMomentTightV1
    (mu : Nat → ProbabilityMeasure Real) (C : ENNReal) (hC : C ≠ ⊤)
    (hSupport : ∀ n, (mu n : Measure Real) (Iio 0) = 0)
    (hMom : ∀ n, (∫⁻ x : Real, ENNReal.ofReal (Real.exp x) ∂ (mu n : Measure Real)) ≤ C) :
    IsTightMeasureSet {v | ∃ n, (mu n : Measure Real) = v} := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro e he
  by_cases htop : e = ⊤
  · exact ⟨∅,isCompact_empty,fun _ _ => htop ▸ le_top⟩
  have hep : 0 < e.toReal := ENNReal.toReal_pos_iff.mpr ⟨he,lt_top_iff_ne_top.mpr htop⟩
  have hev := Real.tendsto_exp_atTop.eventually_gt_atTop (C.toReal / e.toReal)
  obtain ⟨S,hS⟩ := eventually_atTop.mp hev
  let R := max S 1
  have hR : C.toReal / e.toReal < Real.exp R := hS R (le_max_left _ _)
  refine ⟨Icc 0 R,isCompact_Icc,?_⟩
  rintro v ⟨n,rfl⟩
  let P := (mu n : Measure Real)
  have hComp : (Icc (0:Real) R)ᶜ = Iio 0 ∪ Ioi R := by
    ext x
    simp only [mem_compl_iff,mem_Icc,mem_union,mem_Iio,mem_Ioi,not_and_or,not_le]
  change P (Icc (0:Real) R)ᶜ ≤ e
  rw [hComp]
  have hMoment : ENNReal.ofReal (Real.exp R) * P (Ioi R) ≤ C := by
    calc
      _ = ∫⁻ _ : Real in Ioi R, ENNReal.ofReal (Real.exp R) ∂P := by simp [mul_comm]
      _ ≤ ∫⁻ x : Real in Ioi R, ENNReal.ofReal (Real.exp x) ∂P := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro x hx
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx.le)
      _ ≤ ∫⁻ x : Real, ENNReal.ofReal (Real.exp x) ∂P := setLIntegral_le_lintegral _ _
      _ ≤ C := hMom n
  have hz : P (Iio 0) = 0 := hSupport n
  apply (measure_union_le _ _).trans
  rw [hz,zero_add]
  apply (ENNReal.toReal_le_toReal (measure_ne_top P _) htop).mp
  have hleft := ENNReal.toReal_mono hC hMoment
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg R)] at hleft
  have hright := (div_lt_iff₀ hep).mp hR
  have hle : Real.exp R * (P (Ioi R)).toReal ≤ Real.exp R * e.toReal := by
    apply hleft.trans
    exact hright.le
  by_contra! hn
  exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_left hn (Real.exp_pos R))

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private theorem supportedTightLawsAdmitLaplaceLimitWithExponentialBoundV1
    (mu : Nat → ProbabilityMeasure Real) (C : ENNReal) (L : Real → ENNReal)
    (hTight : IsTightMeasureSet {v | ∃ n, (mu n : Measure Real) = v})
    (hSupport : ∀ n, (mu n : Measure Real) (Iio 0) = 0)
    (hMom : ∀ n, (∫⁻ x : Real, ENNReal.ofReal (Real.exp x) ∂ (mu n : Measure Real)) ≤ C)
    (hLap : ∀ θ : Real, 0 ≤ θ → Tendsto (fun n => ∫⁻ x : Real,
      ENNReal.ofReal (Real.exp (-θ*x)) ∂ (mu n : Measure Real)) atTop (nhds (L θ))) :
    ∃ p : ProbabilityMeasure Real, (p : Measure Real) (Iio 0) = 0 ∧
      (∫⁻ x : Real, ENNReal.ofReal (Real.exp x) ∂ (p : Measure Real)) ≤ C ∧
      ∀ θ : Real, 0 ≤ θ → (∫⁻ x : Real, ENNReal.ofReal (Real.exp (-θ*x)) ∂ (p : Measure Real)) = L θ := by
  classical
  let B := Set.range mu
  have htR : IsTightMeasureSet {v | ∃ p ∈ B, (p : Measure Real) = v} := by
    convert hTight using 1
    ext v
    constructor
    · rintro ⟨p,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨mu n,mem_range_self n,rfl⟩
  have hc := isCompact_closure_of_isTightMeasureSet htR
  obtain ⟨p,_,hcl⟩ := hc.exists_mapClusterPt_of_frequently
    (show ∃ᶠ n in atTop, mu n ∈ closure B from
      (Eventually.of_forall fun n => subset_closure (Set.mem_range_self n)).frequently)
  let l := atTop ⊓ Filter.comap mu (nhds p)
  haveI : l.NeBot := by
    apply Filter.inf_neBot_iff.mpr
    intro s hs t ht
    obtain ⟨v,hv,hvt⟩ := Filter.mem_comap.mp ht
    have hf := (mapClusterPt_iff_frequently.mp hcl v hv).and_eventually hs
    obtain ⟨n,hn,hsn⟩ := hf.exists
    exact ⟨n,hsn,hvt hn⟩
  have hl : l ≤ atTop := inf_le_left
  have hp : Tendsto mu l (nhds p) := Filter.map_le_iff_le_comap.mpr inf_le_right
  have hpS : (p : Measure Real) (Iio 0) = 0 := by
    apply le_antisymm _ bot_le
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp
      (isOpen_Iio : IsOpen (Iio (0:Real)))
    change (p : Measure Real) (Iio (0:Real)) ≤ 0
    simpa only [hSupport,liminf_const] using h
  have hWeak := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hp
  have mkBCF (g : Real → NNReal) (hg : Continuous g) (b : NNReal) (hb : ∀ x, g x ≤ b) :
      ∃ f : BoundedContinuousFunction Real NNReal, ∀ x, f x = g x := by
    refine ⟨BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ (2*(b:Real)) ?_,fun _ => rfl⟩
    intro x y
    change dist ((g x):Real) ((g y):Real) ≤ 2*(b:Real)
    rw [Real.dist_eq]
    have hx : ((g x):Real) ≤ (b:Real) := hb x
    have hy : ((g y):Real) ≤ (b:Real) := hb y
    exact abs_le.mpr ⟨by linarith [NNReal.coe_nonneg (g x)],by linarith [NNReal.coe_nonneg (g y)]⟩
  refine ⟨p,hpS,?_,?_⟩
  · let f (n : Nat) (x : Real) := min ((n : ENNReal)) (ENNReal.ofReal (Real.exp x))
    have hf (n : Nat) : Measurable (f n) := measurable_const.min
      (Real.continuous_exp.measurable.ennreal_ofReal)
    have hmon : Monotone f := fun n m hnm x => min_le_min (by exact_mod_cast hnm) le_rfl
    have hSup (x : Real) : (⨆ n, f n x) = ENNReal.ofReal (Real.exp x) := by
      apply le_antisymm (iSup_le (fun _ => min_le_right _ _))
      obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp x)
      have ht : ENNReal.ofReal (Real.exp x) ≤ (n:ENNReal) := by
        exact_mod_cast (ENNReal.ofReal_le_ofReal hn.le)
      exact (show ENNReal.ofReal (Real.exp x) ≤ f n x by dsimp [f]; rw [min_eq_right ht]).trans
        (le_iSup (fun j => f j x) n)
    simp_rw [← hSup]
    rw [lintegral_iSup hf hmon]
    apply iSup_le
    intro n
    let g (x : Real) := (min (n:Real) (Real.exp x)).toNNReal
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hgb (x : Real) : g x ≤ (n : NNReal) := by
      dsimp [g]
      exact Real.toNNReal_le_iff_le_coe.mpr (by simpa using min_le_left (n:Real) (Real.exp x))
    obtain ⟨bc,hbc⟩ := mkBCF g hg n hgb
    have hEq (x : Real) : (bc x : ENNReal) = f n x := by
      rw [hbc]
      change ENNReal.ofReal (min (n:Real) (Real.exp x)) = _
      simp [f,ENNReal.ofReal_min]
    have ht := hWeak bc
    simp_rw [hEq] at ht
    apply le_of_tendsto ht
    exact Eventually.of_forall (fun j => (lintegral_mono (fun x => min_le_right _ _)).trans (hMom j))
  · intro θ hθ
    let g (x : Real) := (Real.exp (-θ * max x 0)).toNNReal
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hgb (x : Real) : g x ≤ 1 := by
      apply Real.toNNReal_le_iff_le_coe.mpr
      rw [NNReal.coe_one,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) (le_max_right _ _)
    obtain ⟨bc,hbc⟩ := mkBCF g hg 1 hgb
    have hEq (v : Measure Real) (hv : v (Iio 0) = 0) :
        (∫⁻ x, (bc x : ENNReal) ∂v) = ∫⁻ x, ENNReal.ofReal (Real.exp (-θ*x)) ∂v := by
      have hv' : ∀ᵐ x ∂v, 0 ≤ x := by
        apply ae_iff.mpr
        simp only [not_le]
        change v (Iio (0:Real)) = 0
        exact hv
      apply lintegral_congr_ae
      filter_upwards [hv'] with x hx
      rw [hbc]
      change ENNReal.ofReal (Real.exp (-θ * max x 0)) = _
      rw [max_eq_left hx]
    have ht := hWeak bc
    change Tendsto _ l (nhds (∫⁻ x, (bc x : ENNReal) ∂ (p : Measure Real))) at ht
    rw [hEq _ hpS] at ht
    have ht' := ht.congr (fun n => hEq _ (hSupport n))
    exact tendsto_nhds_unique ht' ((hLap θ hθ).mono_left hl)

open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

private theorem boundedSmallJumpExponentialIncrementsV1
    (theta x : Real) (hTheta : 0 ≤ theta) (hX : 0 ≤ x) (hOne : x ≤ 1) :
    0 ≤ Real.exp x - 1 ∧ Real.exp x - 1 ≤ Real.exp 1 * x ∧
      0 ≤ 1 - Real.exp (-theta*x) ∧ 1 - Real.exp (-theta*x) ≤ theta*x := by
  have hE := Real.add_one_le_exp (-x)
  have hEN := Real.exp_pos x
  have hh := mul_le_mul_of_nonneg_right hE hEN.le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
  have h1 : Real.exp x - 1 ≤ Real.exp x * x := by nlinarith
  have h2 : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hOne
  have ht : -theta*x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hTheta) hX
  have ht1 := Real.add_one_le_exp (-theta*x)
  exact ⟨sub_nonneg.mpr (Real.one_le_exp_iff.mpr hX),
    h1.trans (mul_le_mul_of_nonneg_right h2 hX),
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr ht),by linarith⟩

private theorem supportedBoundedJumpExponentIntegralV1
    (nu : Measure Real) [IsFiniteMeasure nu]
    (hNu : ∀ᵐ x ∂nu, x ∈ Icc (0:Real) 1) (t : Real) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂nu) ≠ ⊤ ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂nu).toReal - (nu univ).toReal =
        ∫ x, (Real.exp (t*x)-1) ∂nu := by
  have hf : Measurable (fun x : Real => Real.exp (t*x)) := (measurable_const.mul measurable_id).exp
  have hi : Integrable (fun x : Real => Real.exp (t*x)) nu := by
    apply Integrable.of_bound (C := Real.exp |t|) hf.aestronglyMeasurable
    filter_upwards [hNu] with x hx
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact (le_abs_self (t*x)).trans (by rw [abs_mul,abs_of_nonneg hx.1]; exact mul_le_of_le_one_right (abs_nonneg _) hx.2)
  have he : ∀ᵐ x ∂nu, 0 ≤ Real.exp (t*x) := Eventually.of_forall (fun _ => Real.exp_nonneg _)
  have hfin : (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂nu) ≠ ⊤ := by
    have hn := hi.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at hn
    exact (lt_top_iff_ne_top.mp (by simpa only [Real.enorm_eq_ofReal (Real.exp_nonneg _)] using hn))
  refine ⟨hfin,?_⟩
  rw [← integral_eq_lintegral_of_nonneg_ae he hf.aestronglyMeasurable,integral_sub hi (integrable_const 1)]
  simp
  rfl

private theorem boundedPositiveJumpIntensityLaplaceLawV1
    (nu : Measure Real) (hSupp : ∀ᵐ x ∂nu, x ∈ Ioc (0:Real) 1)
    (hi : Integrable (fun x : Real => x) nu) :
    ∃ P : ProbabilityMeasure Real, (P : Measure Real) (Iio 0) = 0 ∧
      (∫⁻ x : Real, ENNReal.ofReal (Real.exp x) ∂ (P : Measure Real)) < ⊤ ∧
      ∀ θ : Real, 0 ≤ θ → (∫⁻ x : Real, ENNReal.ofReal (Real.exp (-θ*x)) ∂ (P : Measure Real)) =
        ENNReal.ofReal (Real.exp (∫ x : Real, (Real.exp (-θ*x)-1) ∂nu)) := by
  let c (n : Nat) : Real := 1 / ((n : Real)+1)
  let U (n : Nat) : Set Real := Ioi (c n)
  let nuN (n : Nat) := nu.restrict (U n)
  have hcp (n : Nat) : 0 < c n := by dsimp [c]; positivity
  have hUm (n : Nat) : MeasurableSet (U n) := measurableSet_Ioi
  have hIN : (∫⁻ x : Real, ENNReal.ofReal x ∂nu) < ⊤ := by
    have hh := hi.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at hh
    have he : (fun x : Real => ‖x‖ₑ) =ᵐ[nu] (fun x : Real => ENNReal.ofReal x) := by
      filter_upwards [hSupp] with x hx
      exact Real.enorm_eq_ofReal hx.1.le
    rwa [lintegral_congr_ae he] at hh
  have hF (n : Nat) : IsFiniteMeasure (nuN n) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    have hle : ENNReal.ofReal (c n) * nu (U n) ≤ ∫⁻ x : Real, ENNReal.ofReal x ∂nu := by
      calc
        _ = ∫⁻ _ : Real in U n, ENNReal.ofReal (c n) ∂nu := by simp [mul_comm]
        _ ≤ ∫⁻ x : Real in U n, ENNReal.ofReal x ∂nu := by
          apply setLIntegral_mono' (hUm n)
          intro x hx
          exact ENNReal.ofReal_le_ofReal (show c n < x from hx).le
        _ ≤ _ := setLIntegral_le_lintegral _ _
    by_contra! hn
    have ht : nu (U n) = ⊤ := top_le_iff.mp hn
    rw [ht,ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (hcp n)))] at hle
    exact not_le_of_gt hIN hle
  have hNS (n : Nat) : ∀ᵐ x ∂ nuN n, x ∈ Icc (0:Real) 1 := by
    filter_upwards [ae_restrict_of_ae (s := U n) hSupp] with x hx
    exact ⟨hx.1.le,hx.2⟩
  have hNuZ (n : Nat) : nuN n (Iio 0) = 0 := by
    have he : ∀ᵐ x ∂ nuN n, 0 ≤ x := (hNS n).mono (fun _ hx => hx.1)
    have hh := ae_iff.mp he
    simpa [Iio] using hh
  have hCP (n : Nat) : ∃ P : ProbabilityMeasure Real, (P : Measure Real) (Iio 0) = 0 ∧
      (∀ t : Real, (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂ (P : Measure Real)) =
        ENNReal.ofReal (Real.exp (∫ x, (Real.exp (t*x)-1) ∂nuN n))) := by
    letI := hF n
    obtain ⟨M,hP,hMZ,_,hTransform⟩ :=
      finiteNonnegativeIntensityCompoundPoissonTailAndTransformV1 (nuN n) (hNuZ n)
    refine ⟨⟨M,hP⟩,hMZ,?_⟩
    intro t
    obtain ⟨hf,he⟩ := supportedBoundedJumpExponentIntegralV1 (nuN n) (hNS n) t
    exact (hTransform t hf).trans (congrArg (fun y : Real => ENNReal.ofReal (Real.exp y)) he)
  choose P hPZ hPTransform using hCP
  let K : ENNReal := ENNReal.ofReal (Real.exp (Real.exp 1 * ∫ x : Real, x ∂nu))
  have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hMom (n : Nat) : (∫⁻ x, ENNReal.ofReal (Real.exp x) ∂ (P n : Measure Real)) ≤ K := by
    have he := hPTransform n 1
    simp only [one_mul] at he
    rw [he]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [← integral_indicator (hUm n),← integral_const_mul]
    have hg : Measurable (fun x : Real => Real.exp x - 1) := Real.continuous_exp.measurable.sub measurable_const
    have hiG : Integrable (fun x : Real => Real.exp x - 1) nu := by
      apply (hi.const_mul (Real.exp 1)).mono' hg.aestronglyMeasurable
      filter_upwards [hSupp] with x hx
      obtain ⟨h₁,h₂,_,_⟩ := boundedSmallJumpExponentialIncrementsV1 0 x (by norm_num) hx.1.le hx.2
      rwa [Real.norm_eq_abs,abs_of_nonneg h₁]
    apply integral_mono_ae (hiG.indicator (hUm n)) (hi.const_mul (Real.exp 1))
    filter_upwards [hSupp] with x hx
    by_cases hxU : x ∈ U n
    · rw [indicator_of_mem hxU]
      exact (boundedSmallJumpExponentialIncrementsV1 0 x (by norm_num) hx.1.le hx.2).2.1
    · rw [indicator_of_notMem hxU]
      exact mul_nonneg (Real.exp_nonneg _) hx.1.le
  let L (θ : Real) := ENNReal.ofReal (Real.exp (∫ x : Real, (Real.exp (-θ*x)-1) ∂nu))
  have hL (θ : Real) (hθ : 0 ≤ θ) : Tendsto (fun n => ∫⁻ x : Real,
      ENNReal.ofReal (Real.exp (-θ*x)) ∂ (P n : Measure Real)) atTop (nhds (L θ)) := by
    let f (x : Real) := Real.exp (-θ*x)-1
    have hf : Measurable f := (measurable_const.mul measurable_id).exp.sub measurable_const
    have hDom (x : Real) (hx : x ∈ Ioc (0:Real) 1) : ‖f x‖ ≤ θ*x := by
      obtain ⟨_,_,ha,hb⟩ := boundedSmallJumpExponentialIncrementsV1 θ x hθ hx.1.le hx.2
      rw [Real.norm_eq_abs,abs_of_nonpos (show f x ≤ 0 by dsimp [f]; linarith)]
      dsimp [f]
      linarith
    have hlim : Tendsto (fun n => ∫ x, (U n).indicator f x ∂nu) atTop
        (nhds (∫ x, f x ∂nu)) := by
      apply tendsto_integral_of_dominated_convergence (fun x => θ*x)
        (fun n => (hf.indicator (hUm n)).aestronglyMeasurable) (hi.const_mul θ)
      · intro n
        filter_upwards [hSupp] with x hx
        by_cases h : x ∈ U n
        · rw [indicator_of_mem h]
          exact hDom x hx
        · rw [indicator_of_notMem h,norm_zero]
          exact mul_nonneg hθ hx.1.le
      · filter_upwards [hSupp] with x hx
        have hct : Tendsto c atTop (nhds (0:Real)) := tendsto_one_div_add_atTop_nhds_zero_nat
        have he := hct.eventually_lt_const hx.1
        apply (tendsto_const_nhds (x := f x)).congr'
        filter_upwards [he] with n hn
        exact (indicator_of_mem (show x ∈ U n from hn) f).symm
    simp_rw [integral_indicator (hUm _)] at hlim
    have hExp := hlim.rexp
    have hOf := (ENNReal.continuous_ofReal.tendsto _).comp hExp
    exact hOf.congr (fun n => (hPTransform n (-θ)).symm)
  have htight := nonnegativeLawsWithUniformExponentialMomentTightV1 P K hK hPZ hMom
  obtain ⟨p,hpZ,hpM,hpL⟩ := supportedTightLawsAdmitLaplaceLimitWithExponentialBoundV1 P K L htight hPZ hMom hL
  exact ⟨p,hpZ,lt_of_le_of_lt hpM (lt_top_iff_ne_top.mpr hK),hpL⟩


open Filter
open scoped Topology
set_option autoImplicit false

private theorem poissonPositiveCountWeightedRatioLimitV1
    (lam B C : Real) (hLam : 0 ≤ lam) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (f : Real → Nat → Real)
    (hLimits : ∀ n : Nat, Tendsto (fun x => f x n) atTop (nhds ((n : Real)+1)))
    (hDom : ∀ᶠ x : Real in atTop, ∀ n : Nat, |f x n| ≤ C * B^(n+1)) :
    Tendsto (fun x : Real =>
      Real.exp (-lam) * ∑' n : Nat, (lam^(n+1) / ((n+1).factorial : Real)) * f x n)
      atTop (nhds lam) := by
  let q (n : Nat) := lam^(n+1) / ((n+1).factorial : Real)
  have hq (n : Nat) : 0 ≤ q n := by dsimp [q]; positivity
  have hs : Summable (fun n : Nat => q n * (C * B^(n+1))) := by
    have hh := (Real.summable_pow_div_factorial (lam * B)).mul_left C
    have hs' := (summable_nat_add_iff (f := fun n : Nat => C * ((lam * B)^n / (n.factorial : Real))) 1).2 hh
    refine hs'.congr ?_
    intro n
    dsimp [q]
    rw [mul_pow]
    ring
  have hsum : Tendsto (fun x : Real => ∑' n : Nat, q n * f x n) atTop
      (nhds (∑' n : Nat, q n * ((n : Real)+1))) := by
    apply tendsto_tsum_of_dominated_convergence hs
      (fun n => (hLimits n).const_mul (q n))
    filter_upwards [hDom] with x hx
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hq n)]
    exact mul_le_mul_of_nonneg_left (hx n) (hq n)
  have hsen (n : Nat) : q n * ((n : Real)+1) = lam * (lam^n / (n.factorial : Real)) := by
    dsimp [q]
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    have hn : (n.factorial : Real) ≠ 0 := by positivity
    have hn' : (n : Real)+1 ≠ 0 := by positivity
    field_simp [hn,hn']
    <;> ring
  have hv : (∑' n : Nat, q n * ((n : Real)+1)) = lam * Real.exp lam := by
    simp_rw [hsen,tsum_mul_left]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hlim := hsum.const_mul (Real.exp (-lam))
  rw [hv] at hlim
  have he : Real.exp (-lam) * (lam * Real.exp lam) = lam := by
    calc
      _ = lam * (Real.exp (-lam) * Real.exp lam) := by ring
      _ = lam := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  simpa only [he] using hlim

open MeasureTheory Set Kyprianou.Ch07
open scoped ENNReal

private theorem compoundPoissonTailRatioFromConvolutionEnvelopeV1
    (G : Measure Real) [IsProbabilityMeasure G] (M : Measure Real)
    (lam C B : Real) (hLam : 0 < lam) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hPos : ∀ x : Real, 0 < x → 0 < G (Set.Ioi x))
    (hConv : ∀ n : Nat, 2 ≤ n → Tendsto (fun x : Real =>
      ((convolutionPower G n) (Set.Ioi x)).toReal /
      ((n : Real) * (G (Set.Ioi x)).toReal)) atTop (nhds (1 : Real)))
    (hEnvelope : ∀ n : Nat, 1 ≤ n → ∀ x : Real, 0 < x →
       ((convolutionPower G n) (Set.Ioi x)).toReal / (G (Set.Ioi x)).toReal ≤ C * B^n)
    (hSeries : ∀ x : Real, 0 < x → (M (Set.Ioi x)).toReal =
      Real.exp (-lam) * ∑' n : Nat, (lam^(n+1) / ((n+1).factorial : Real)) *
        ((convolutionPower G (n+1)) (Set.Ioi x)).toReal) :
    Tendsto (fun x : Real => (M (Set.Ioi x)).toReal /
      (lam * (G (Set.Ioi x)).toReal)) atTop (nhds (1 : Real)) := by
  let f (x : Real) (n : Nat) := ((convolutionPower G (n+1)) (Set.Ioi x)).toReal /
    (G (Set.Ioi x)).toReal
  have hTail (x : Real) (hx : 0 < x) : 0 < (G (Set.Ioi x)).toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨hPos x hx, measure_lt_top _ _⟩
  have hlim (n : Nat) : Tendsto (fun x => f x n) atTop (nhds ((n : Real)+1)) := by
    cases n with
    | zero =>
      have h₀ : Tendsto (fun _ : Real => (1 : Real)) atTop (nhds 1) := tendsto_const_nhds
      have hh : Tendsto (fun x => f x 0) atTop (nhds (1 : Real)) := by
        apply h₀.congr'
        filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
        symm
        exact kestenOnefoldTailRatio G hPos x hx
      simpa using hh
    | succ n =>
      have hh := (hConv (n+1+1) (by omega)).const_mul ((n+1+1 : Nat) : Real)
      rw [mul_one] at hh
      push_cast at hh
      push_cast
      apply hh.congr'
      filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
      dsimp [f]
      push_cast
      have hn : (n:Real)+1+1 ≠ 0 := by positivity
      field_simp [hn,ne_of_gt (hTail x hx)]
  have hdom : ∀ᶠ x : Real in atTop, ∀ n, |f x n| ≤ C * B^(n+1) := by
    filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
    intro n
    rw [abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    exact hEnvelope (n+1) (by omega) x hx
  have hh := poissonPositiveCountWeightedRatioLimitV1 lam B C hLam.le hB hC f hlim hdom
  have hs := hh.div_const lam
  rw [div_self (ne_of_gt hLam)] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
  rw [hSeries x hx]
  simp only [f,div_eq_mul_inv]
  have eqt :
      (∑' n : Nat, (lam^(n+1) * ((n+1).factorial : Real)⁻¹) *
        (((convolutionPower G (n+1)) (Set.Ioi x)).toReal * (G (Set.Ioi x)).toReal⁻¹))
      = (∑' n : Nat, (lam^(n+1) * ((n+1).factorial : Real)⁻¹) *
        ((convolutionPower G (n+1)) (Set.Ioi x)).toReal) * (G (Set.Ioi x)).toReal⁻¹ := by
    rw [← tsum_mul_right]
    exact tsum_congr (fun _ => by ring)
  rw [eqt,mul_inv_rev]
  ring

open Filter Set
open scoped Topology
set_option autoImplicit false

private theorem monotoneRegularVariationPolynomialLowerBoundV1
    (R : Real → Real) (rho : Real)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity R rho)
    (hMon : ∀ x y : Real, 0 < x → x ≤ y → R y ≤ R x) :
    ∃ (k : Nat) (C : Real), 0 < C ∧ ∀ᶠ x : Real in atTop, C ≤ R x * x ^ k := by
  classical
  obtain ⟨hP,hscale⟩ := hR
  let c : Real := (2:Real)^rho / 2
  have hpow : 0 < (2:Real)^rho := Real.rpow_pos_of_pos (by norm_num) _
  have hc : 0 < c := div_pos hpow (by norm_num)
  have hlt : c < (2:Real)^rho := by dsimp [c]; linarith
  have hE := (hscale 2 (by norm_num)).eventually (Ioi_mem_nhds hlt)
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp hE
  let T := max T₀ 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt c⁻¹ (show (1:Real)<2 by norm_num)
  have hkC : 1 ≤ (2:Real)^k * c := ((inv_le_iff_one_le_mul₀ hc).mp hk.le)
  let Q (x : Real) := R x * x^k
  have hStep (x : Real) (hx : T ≤ x) : Q x ≤ Q (2*x) := by
    have hxp : 0 < x := hT.trans_le hx
    have hr := hT₀ x ((le_max_left _ _).trans hx)
    have hr' : c * R x ≤ R (2*x) := ((lt_div_iff₀ (hP x hxp)).mp hr).le
    have hp : 0 ≤ Q x := mul_nonneg (hP x hxp).le (pow_nonneg hxp.le _)
    calc
      Q x = 1 * Q x := by simp
      _ ≤ ((2:Real)^k*c) * Q x := mul_le_mul_of_nonneg_right hkC hp
      _ = (c * R x) * (2*x)^k := by dsimp [Q]; rw [mul_pow]; ring
      _ ≤ Q (2*x) := mul_le_mul_of_nonneg_right hr' (pow_nonneg (by positivity) _)
  let u (n : Nat) := T * (2:Real)^n
  have huT (n : Nat) : T ≤ u n := by
    dsimp [u]
    exact le_mul_of_one_le_right hT.le (one_le_pow₀ (by norm_num))
  have hqu (n : Nat) : Q T ≤ Q (u n) := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have hs : u (n+1) = 2*u n := by simp only [u,pow_succ]; ring
      rw [hs]
      exact ih.trans (hStep (u n) (huT n))
  refine ⟨k,Q T / (2:Real)^k,div_pos (mul_pos (hP T hT) (pow_pos hT _)) (by positivity),?_⟩
  filter_upwards [eventually_gt_atTop T] with x hx
  have hxp : 0 < x := hT.trans hx
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (x/T) (show (1:Real)<2 by norm_num)
  have hex : ∃ n, x ≤ u n := by
    refine ⟨m,?_⟩
    simpa [u,mul_comm] using (div_le_iff₀ hT).mp hm.le
  let n := Nat.find hex
  have hun : x ≤ u n := Nat.find_spec hex
  have hn : n ≠ 0 := by
    intro he
    have hc : x ≤ T := by simpa [he,u] using hun
    exact (not_le_of_gt hx) hc
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hix : u i < x := by
    apply lt_of_not_ge
    apply Nat.find_min hex
    change i < n
    omega
  have hub : u n ≤ 2*x := by
    rw [hi]
    change T * (2:Real)^(i+1) ≤ 2*x
    rw [pow_succ,← mul_assoc]
    nlinarith [show u i = T * (2:Real)^i from rfl]
  have hmul : Q T ≤ (R x * x^k) * (2:Real)^k := by
    calc
      Q T ≤ Q (u n) := hqu n
      _ ≤ R x * (2*x)^k := by
        apply mul_le_mul (hMon x (u n) hxp hun)
          (pow_le_pow_left₀ (hT.le.trans (huT n)) hub k)
        · positivity
        · exact (hP x hxp).le
      _ = _ := by rw [mul_pow]; ring
  exact (div_le_iff₀ (by positivity : 0 < (2:Real)^k)).mpr hmul

private theorem exponentialTailNegligibleAgainstMonotoneRegularVariationV1
    (R L : Real → Real) (rho D b : Real) (hD : 0 ≤ D) (hb : 0 < b)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity R rho)
    (hMon : ∀ x y : Real, 0 < x → x ≤ y → R y ≤ R x)
    (hL : ∀ x : Real, 0 < x → 0 ≤ L x ∧ L x ≤ D * Real.exp (-b*x)) :
    ∀ s : Real, 0 < s → s < 1 →
      Tendsto (fun x : Real => L ((1-s)*x) / R x) atTop (nhds (0 : Real)) := by
  intro s hs hsl
  obtain ⟨k,C,hC,hCev⟩ := monotoneRegularVariationPolynomialLowerBoundV1 R rho hR hMon
  let q := b * (1-s)
  have hq : 0 < q := mul_pos hb (sub_pos.mpr hsl)
  have hscale : Tendsto (fun x : Real => q*x) atTop atTop := by
    simpa using tendsto_id.const_mul_atTop hq
  have hExp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hscale).const_mul (D/(C*q^k))
  rw [mul_zero] at hExp
  have hUpperLim : Tendsto (fun x : Real => (D/C) * (x^k * Real.exp (-q*x))) atTop (nhds 0) := by
    apply hExp.congr
    intro x
    change (D/(C*q^k)) * ((q*x)^k * Real.exp (-(q*x))) =
      (D/C) * (x^k * Real.exp (-q*x))
    have hPow : (q*x)^k = q^k*x^k := mul_pow _ _ _
    rw [hPow]
    have hCancel (a p e : ℝ) (hp : p ≠ 0) :
        D / (C*p) * (p*a*e) = (D/C) * (a*e) := by
      field_simp [ne_of_gt hC,hp]
      <;> ring
    simpa only [neg_mul] using hCancel (x^k) (q^k) (Real.exp (-(q*x)))
      (pow_ne_zero _ (ne_of_gt hq))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperLim
  · filter_upwards [eventually_gt_atTop (0:Real)] with x hx
    exact div_nonneg (hL _ (mul_pos (sub_pos.mpr hsl) hx)).1 (hR.1 x hx).le
  · filter_upwards [hCev,eventually_gt_atTop (0:Real)] with x hCx hx
    have hLx := hL _ (mul_pos (sub_pos.mpr hsl) hx)
    have hRpos := hR.1 x hx
    have hRec : 1 / R x ≤ x^k / C := by
      apply (le_div_iff₀ hC).mpr
      rw [div_mul_eq_mul_div,one_mul]
      exact (div_le_iff₀ hRpos).mpr (by simpa [mul_comm] using hCx)
    calc
      L ((1-s)*x) / R x ≤ (D * Real.exp (-b*((1-s)*x))) / R x :=
        div_le_div_of_nonneg_right hLx.2 hRpos.le
      _ = (D * Real.exp (-q*x)) * (1 / R x) := by
        congr 3 <;> simp only [q,div_eq_mul_inv,one_mul] <;> ring
      _ ≤ (D * Real.exp (-q*x)) * (x^k / C) :=
        mul_le_mul_of_nonneg_left hRec (mul_nonneg hD (Real.exp_pos _).le)
      _ = (D/C) * (x^k * Real.exp (-q*x)) := by ring

private theorem regularlyVaryingTailSandwichWithNegligibleRemainderV1
    (R A L H : Real → Real) (rho : Real)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity R rho)
    (hA : Tendsto (fun x : Real => A x / R x) atTop (nhds (1 : Real)))
    (hL : ∀ s : Real, 0 < s → s < 1 →
      Tendsto (fun x : Real => L ((1-s)*x) / R x) atTop (nhds (0 : Real)))
    (hLo : ∀ᶠ x : Real in atTop, A x ≤ H x)
    (hHi : ∀ s : Real, 0 < s → s < 1 →
      ∀ᶠ x : Real in atTop, H x ≤ A (s*x) + L ((1-s)*x)) :
    Tendsto (fun x : Real => H x / R x) atTop (nhds (1 : Real)) := by
  obtain ⟨hRp,hRs⟩ := hR
  apply tendsto_order.2
  constructor
  · intro a ha
    have h := hA.eventually (Ioi_mem_nhds ha)
    filter_upwards [h,hLo,eventually_gt_atTop (0 : Real)] with x hx hlox hxpos
    exact (show a < A x / R x from hx).trans_le (div_le_div_of_nonneg_right hlox (hRp x hxpos).le)
  · intro b hb
    have hc : ContinuousAt (fun s : ℝ => s ^ rho) 1 := by
      apply Real.continuousAt_rpow_const
      norm_num
    have hNear : {s : Real | s ^ rho < b} ∈ nhds (1 : Real) := by
      have hc' : Tendsto (fun s : ℝ => s ^ rho) (nhds 1) (nhds ((1:ℝ)^rho)) := hc
      have he : (1:ℝ)^rho < b := by simpa using hb
      exact hc'.eventually (Iio_mem_nhds he)
    obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp hNear
    let delta := min (e/2) (1/2 : Real)
    have hdp : 0 < delta := lt_min (by linarith) (by norm_num)
    have hdhalf : delta ≤ 1/2 := min_le_right _ _
    let s := 1 - delta
    have hsp : 0 < s := by dsimp [s]; linarith
    have hsl : s < 1 := by dsimp [s]; linarith
    have hsb : s ^ rho < b := by
      apply hball
      change dist s 1 < e
      rw [Real.dist_eq]
      have hh : s - 1 = -delta := by dsimp [s]; ring
      rw [hh,abs_neg,abs_of_pos hdp]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hs : Tendsto (fun x : Real => s * x) atTop atTop := by
      simpa using tendsto_id.const_mul_atTop hsp
    have ha := (hA.comp hs).mul (hRs s hsp)
    rw [one_mul] at ha
    have hscaled : Tendsto (fun x => A (s*x) / R x) atTop (nhds (s ^ rho)) := by
      apply ha.congr'
      filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
      change (A (s*x) / R (s*x)) * (R (s*x) / R x) = A (s*x) / R x
      field_simp [ne_of_gt (hRp _ (mul_pos hsp hx)),ne_of_gt (hRp x hx)]
    have hsum := hscaled.add (hL s hsp hsl)
    rw [add_zero] at hsum
    have hE := hsum.eventually_lt_const hsb
    filter_upwards [hE,hHi s hsp hsl,eventually_gt_atTop (0 : Real)] with x hEx hx hxp
    calc
      H x / R x ≤ (A (s*x) + L ((1-s)*x)) / R x :=
        div_le_div_of_nonneg_right hx (hRp x hxp).le
      _ = A (s*x) / R x + L ((1-s)*x) / R x := add_div _ _ _
      _ < b := hEx

open MeasureTheory Kyprianou.Ch07
open scoped ENNReal
private theorem nonnegativeSumTailRegularVariationWithLightRemainderV1
    {W : Type} [MeasurableSpace W] (P : Measure W) [IsProbabilityMeasure P]
    (X Y : W → Real) (R : Real → Real) (rho D b : Real) (hD : 0 ≤ D) (hb : 0 < b)
    (hY : ∀ᵐ w ∂ P, 0 ≤ Y w)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity R rho)
    (hRMon : ∀ x y : Real, 0 < x → x ≤ y → R y ≤ R x)
    (hA : Tendsto (fun x : Real => (P {w | x < X w}).toReal / R x) atTop (nhds (1 : Real)))
    (hB : ∀ x : Real, 0 < x → (P {w | x < Y w}).toReal ≤ D * Real.exp (-b*x)) :
    (Tendsto (fun x : Real => (P {w | x < X w + Y w}).toReal / R x) atTop (nhds (1 : Real))) ∧
      Kyprianou.Ch05.RegularlyVaryingAtInfinity (fun x : Real => (P {w | x < X w + Y w}).toReal) rho := by
  let A (x : Real) := (P {w | x < X w}).toReal
  let B (x : Real) := (P {w | x < Y w}).toReal
  let H (x : Real) := (P {w | x < X w + Y w}).toReal
  have hLo (x : Real) : A x ≤ H x := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hY] with w hw
    intro h
    change x < X w at h
    change x < X w + Y w
    linarith
  have hHi (s x : Real) : H x ≤ A (s*x) + B ((1-s)*x) := by
    let U : Set W := {w | s*x < X w}
    let V : Set W := {w | (1-s)*x < Y w}
    have hSub : {w | x < X w + Y w} ⊆ U ∪ V := by
      intro w hw
      by_contra! h
      have hX : X w ≤ s*x := le_of_not_gt (fun hlt => h (Or.inl hlt))
      have hY' : Y w ≤ (1-s)*x := le_of_not_gt (fun hlt => h (Or.inr hlt))
      change x < X w + Y w at hw
      nlinarith
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P U,measure_ne_top P V⟩)
      ((measure_mono hSub).trans (measure_union_le U V))
    rw [ENNReal.toReal_add (measure_ne_top P U) (measure_ne_top P V)] at hh
    exact hh
  have hNeg := exponentialTailNegligibleAgainstMonotoneRegularVariationV1 R B rho D b hD hb
    hR hRMon (fun x hx => ⟨ENNReal.toReal_nonneg,hB x hx⟩)
  have hr := regularlyVaryingTailSandwichWithNegligibleRemainderV1 R A B H rho
    hR hA hNeg (Eventually.of_forall hLo) (fun s _ _ => Eventually.of_forall (hHi s))
  have hH (x : Real) (hx : 0 < x) : 0 < H x := by
    have he : ∀ᶠ y : Real in atTop, (0 : Real) < A y / R y := hA.eventually (Ioi_mem_nhds zero_lt_one)
    obtain ⟨T,hT⟩ := eventually_atTop.mp he
    let y := max T x
    have hy : x ≤ y := le_max_right _ _
    have hp : 0 < A y := (div_pos_iff.mp (hT y (le_max_left _ _))).resolve_right
      (fun h => (not_lt_of_ge (hR.1 y (hx.trans_le hy)).le) h.2) |>.1
    have hh : H y ≤ H x :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun w hw => lt_of_le_of_lt hy hw))
    exact hp.trans_le ((hLo y).trans hh)
  exact ⟨hr,regularlyVaryingAtInfinity_of_tendsto_ratio_one hH hR.1 hr hR⟩

private theorem largeJumpCompoundPoissonLawAndRegularTailV1
    (Pi : Measure Real) (alpha : Real) (hAlpha : 0 < alpha)
    (hSupp : Pi (Iic 0) = 0)
    (hInt : (∫⁻ x : Real in Ioi 0, ENNReal.ofReal (min 1 x) ∂Pi) < ⊤)
    (hReg : Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => (Pi (Ioi x)).toReal) (-alpha)) :
    ∃ P : ProbabilityMeasure Real, (P : Measure Real) (Iio 0) = 0 ∧
      Tendsto (fun x : Real => ((P : Measure Real) (Ioi x)).toReal /
        (Pi (Ioi x)).toReal) atTop (nhds (1:Real)) ∧
      ∀ θ : Real, 0 ≤ θ → (∫⁻ x : Real, ENNReal.ofReal (Real.exp (-θ*x)) ∂ (P : Measure Real)) =
        ENNReal.ofReal (Real.exp (∫ x : Real in Ioi 1, (Real.exp (-θ*x)-1) ∂Pi)) := by
  let nu := Pi.restrict (Ioi (1:Real))
  let a := Pi (Ioi (1:Real))
  have hA : nu univ = a := by simp [nu,a,Measure.restrict_apply]
  have hAB : a ≤ ∫⁻ x : Real in Ioi 0, ENNReal.ofReal (min 1 x) ∂Pi := by
    calc
      a = ∫⁻ _ : Real in Ioi 1, (1:ENNReal) ∂Pi := by simp [a]
      _ = ∫⁻ x : Real in Ioi 1, ENNReal.ofReal (min 1 x) ∂Pi := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have h : (1:Real) ≤ x := (show (1:Real) < x from hx).le
        simp [min_eq_left h]
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono (Ioi_subset_Ioi (by norm_num)) le_rfl) le_rfl
  have hAF : a < ⊤ := hAB.trans_lt hInt
  have hAL : 0 < a.toReal := hReg.1 1 zero_lt_one
  have hAP : 0 < a := (ENNReal.toReal_pos_iff.mp hAL).1
  letI : IsFiniteMeasure nu := ⟨hA ▸ hAF⟩
  have hNZ : nu (Iio 0) = 0 := by
    rw [show nu = _ from rfl,Measure.restrict_apply measurableSet_Iio]
    have he : Iio (0:Real) ∩ Ioi 1 = ∅ := by
      ext x
      simp only [mem_inter_iff,mem_Iio,mem_Ioi,mem_empty_iff_false,iff_false]
      intro h
      linarith
    rw [he,measure_empty]
  obtain ⟨M,hMP,hMS,hSeries,hExp⟩ := finiteNonnegativeIntensityCompoundPoissonTailAndTransformV1 nu hNZ
  let lam := a.toReal
  let G := largeJumpNormalisedLaw Pi
  letI : IsProbabilityMeasure G := ⟨largeJumpNormalisedLawMassOne Pi hAF hAP⟩
  have hG : G = a⁻¹ • nu := by
    unfold G largeJumpNormalisedLaw
    rw [withDensity_const]
  have hN (x : Real) (hx : 1 ≤ x) : nu (Ioi x) = Pi (Ioi x) := by
    rw [show nu = _ from rfl,Measure.restrict_apply measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hx)]
  have hNorm (x : Real) (hx : 1 ≤ x) : lam * (G (Ioi x)).toReal = (Pi (Ioi x)).toReal := by
    rw [hG,Measure.smul_apply,smul_eq_mul,hN x hx,ENNReal.toReal_mul,ENNReal.toReal_inv]
    change lam * (lam⁻¹ * (Pi (Ioi x)).toReal) = _
    rw [← mul_assoc,mul_inv_cancel₀ (ne_of_gt hAL),one_mul]
  have hGP (x : Real) (hx : 0 < x) : 0 < G (Ioi x) := by
    let y := max 1 x
    have hr := hReg.1 y (zero_lt_one.trans_le (le_max_left _ _))
    change 0 < (Pi (Ioi y)).toReal at hr
    have hn := hNorm y (le_max_left _ _)
    have hGy : 0 < (G (Ioi y)).toReal := by
      by_contra! h
      rw [← hn] at hr
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hAL.le h)) hr
    exact ((ENNReal.toReal_pos_iff.mp hGy).1).trans_le
      (measure_mono (Ioi_subset_Ioi (le_max_right _ _)))
  have hConv := regularVariationConvolutionAllOrdersRatioTendstoOne Pi alpha hAlpha hSupp hAF hAP hReg
  obtain ⟨C,hC,hBound⟩ := kestenBoundSubexponentialConvolution G hGP hConv 1 zero_lt_one
  have hMSeries (x : Real) (hx : 0 < x) : (M (Ioi x)).toReal =
      Real.exp (-lam) * ∑' n : Nat, (lam^(n+1) / ((n+1).factorial : Real)) *
        ((convolutionPower G (n+1)) (Ioi x)).toReal := by
    have hs := hSeries (show 0 < (nu univ).toReal by rw [hA]; exact hAL) x hx
    rw [hA,← hG] at hs
    exact hs
  have hTail := compoundPoissonTailRatioFromConvolutionEnvelopeV1 G M lam C (1+1) hAL hC.le
    (by norm_num) hGP hConv hBound hMSeries
  refine ⟨⟨M,hMP⟩,hMS,?_,?_⟩
  · apply hTail.congr'
    filter_upwards [eventually_ge_atTop (1:Real)] with x hx
    change (M (Ioi x)).toReal / (lam * (G (Ioi x)).toReal) = (M (Ioi x)).toReal / (Pi (Ioi x)).toReal
    rw [hNorm x hx]
  · intro θ hθ
    let f (x : Real) := Real.exp (-θ*x)
    have hf : Measurable f := (measurable_const.mul measurable_id).exp
    have ha : ∀ᵐ x ∂nu, f x ≤ 1 := by
      apply (ae_restrict_iff' measurableSet_Ioi).2
      refine Eventually.of_forall (fun x hx => Real.exp_le_one_iff.mpr ?_)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) (zero_le_one.trans (show 1 < x from hx).le)
    have hi : Integrable f nu := by
      apply Integrable.of_bound (C := 1) hf.aestronglyMeasurable
      filter_upwards [ha] with x hx
      rwa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have hz : (∫⁻ x, ENNReal.ofReal (f x) ∂nu) ≠ ⊤ := by
      have hh := hi.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_enorm] at hh
      exact (lt_top_iff_ne_top.mp (by simpa only [f,Real.enorm_eq_ofReal (Real.exp_nonneg _)] using hh))
    have hh := hExp (-θ) hz
    change (∫⁻ x, ENNReal.ofReal (f x) ∂M) = _ at hh
    change (∫⁻ x, ENNReal.ofReal (f x) ∂M) = _
    rw [hh]
    congr 2
    rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => Real.exp_nonneg _)) hf.aestronglyMeasurable]
    change (∫ x, f x ∂nu) - (nu univ).toReal = ∫ x, (f x - 1) ∂nu
    rw [integral_sub hi (integrable_const 1)]
    simp [Measure.real]

open MeasureTheory Set Filter Kyprianou.Ch07 Kyprianou.Ch05
open scoped ENNReal Topology
set_option autoImplicit false

private theorem nonnegativeRegularLevyJumpIntensityLaplaceLawV1
    (PiH : Measure Real) (d alpha : Real) (hD : 0 ≤ d) (hAlpha : 0 < alpha)
    (hPiPositiveSupport : PiH (Iic (0:Real)) = 0)
    (hPiLevy : (∫⁻ x : Real in Ioi (0:Real), ENNReal.ofReal (min 1 x) ∂PiH) < ⊤)
    (hRegularPi : Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => (PiH (Ioi x)).toReal) (-alpha)) :
    ∃ M : Measure Real, IsProbabilityMeasure M ∧ M (Iio (0:Real)) = 0 ∧
      ∀ θ : Real, 0 < θ →
          (∫⁻ x : Real, ENNReal.ofReal (Real.exp (-θ*x)) ∂M) =
           ENNReal.ofReal (Real.exp (-(d*θ+∫ x : Real in Ioi 0, (1-Real.exp (-θ*x)) ∂PiH))) := by
  classical
  let nuS := PiH.restrict (Ioc (0:Real) 1)
  let nuL := PiH.restrict (Ioi (1:Real))
  let R (x : Real) := (PiH (Ioi x)).toReal
  have hSa : ∀ᵐ x ∂ nuS, x ∈ Ioc (0:Real) 1 := ae_restrict_mem measurableSet_Ioc
  have hIa : Integrable (fun x : Real => x) nuS := by
    refine ⟨measurable_id.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have he :
        (∫⁻ x : Real, ‖x‖ₑ ∂nuS) =
          ∫⁻ x : Real, ENNReal.ofReal (min 1 x) ∂nuS := by
      apply lintegral_congr_ae
      filter_upwards [hSa] with x hx
      rw [min_eq_right hx.2,Real.enorm_eq_ofReal hx.1.le]
    rw [he]
    exact (lintegral_mono' (Measure.restrict_mono (show Ioc (0:Real) 1 ⊆ Ioi 0 from fun _ hx => hx.1) le_rfl) le_rfl).trans_lt hPiLevy
  obtain ⟨A,hAS,hAT,hAL⟩ := largeJumpCompoundPoissonLawAndRegularTailV1 PiH alpha hAlpha
    hPiPositiveSupport hPiLevy hRegularPi
  obtain ⟨B,hBS,hBM,hBL⟩ := boundedPositiveJumpIntensityLaplaceLawV1 nuS hSa hIa
  let MA := (A : Measure Real)
  let MB := (B : Measure Real)
  let Q := MA.prod MB
  let X (w : Real × Real) := w.1
  let Y (w : Real × Real) := d+w.2
  let Z (w : Real × Real) := X w + Y w
  have hZm : Measurable Z := measurable_fst.add (measurable_const.add measurable_snd)
  have hPiSplit : PiH.restrict (Ioi (0:Real)) = nuS+nuL := by
    have he : Ioc (0:Real) 1 ∪ Ioi 1 = Ioi 0 := by
      ext x
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor
      · rintro (h|h)
        · exact h.1
        · linarith
      · intro h
        by_cases hx : x ≤ 1
        · exact Or.inl ⟨h,hx⟩
        · exact Or.inr (lt_of_not_ge hx)
    have hDis : Disjoint (Ioc (0:Real) 1) (Ioi 1) := by
      apply Set.disjoint_left.mpr
      intro x hs hl
      exact not_lt_of_ge hs.2 hl
    rw [← he,Measure.restrict_union hDis measurableSet_Ioi]
  have hLfin : IsFiniteMeasure nuL := by
    constructor
    rw [show nuL = _ from rfl,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    calc
      PiH (Ioi 1) = ∫⁻ _ : Real in Ioi 1, (1:ENNReal) ∂PiH := by simp
      _ ≤ ∫⁻ x : Real in Ioi 1, ENNReal.ofReal (min 1 x) ∂PiH := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro x hx
        simp [min_eq_left (show (1:Real) < x from hx).le]
      _ < ⊤ := (lintegral_mono' (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl) le_rfl).trans_lt hPiLevy
  letI := hLfin
  have hDiff (θ : Real) (hθ : 0 < θ) :
      (∫ x : Real in Ioi 1, (Real.exp (-θ*x)-1) ∂PiH)
        + (∫ x : Real in Ioc 0 1, (Real.exp (-θ*x)-1) ∂PiH) =
      -(∫ x : Real in Ioi 0, (1 - Real.exp (-θ*x)) ∂PiH) := by
    let f (x : Real) := Real.exp (-θ*x)-1
    have hf : Measurable f := (measurable_const.mul measurable_id).exp.sub measurable_const
    have hSI : Integrable f nuS := by
      apply (hIa.const_mul θ).mono' hf.aestronglyMeasurable
      filter_upwards [hSa] with x hx
      obtain ⟨_,_,ha,hb⟩ := boundedSmallJumpExponentialIncrementsV1 θ x hθ.le hx.1.le hx.2
      rw [Real.norm_eq_abs,abs_of_nonpos (show f x ≤ 0 by dsimp [f]; linarith)]
      dsimp [f]; linarith
    have hLI : Integrable f nuL := by
      apply Integrable.of_bound (C := 1) hf.aestronglyMeasurable
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      refine Eventually.of_forall (fun x hx => ?_)
      have hxp : 0 ≤ x := zero_le_one.trans (show 1 < x from hx).le
      have hle : Real.exp (-θ*x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) hxp)
      rw [Real.norm_eq_abs,abs_of_nonpos (show f x ≤ 0 by dsimp [f]; linarith)]
      dsimp [f]; linarith [Real.exp_nonneg (-θ*x)]
    have he : f = fun x : Real => -(1 - Real.exp (-θ*x)) := by funext x; dsimp [f]; ring
    change (∫ x, f x ∂nuL) + (∫ x, f x ∂nuS) = _
    rw [add_comm,← integral_add_measure hSI hLI,← hPiSplit,he,integral_neg]
  have hLapQ (θ : Real) (hθ : 0 < θ) :
      (∫⁻ x : Real, ENNReal.ofReal (Real.exp (-θ*x)) ∂ (Q.map Z)) =
      ENNReal.ofReal (Real.exp (-(d*θ+∫ x : Real in Ioi 0, (1-Real.exp (-θ*x)) ∂PiH))) := by
    let f (x : Real) := ENNReal.ofReal (Real.exp (-θ*x))
    have hf : Measurable f := (measurable_const.mul measurable_id).exp.ennreal_ofReal
    have hfm (x y : Real) : f (x+y) = f x * f y := by
      dsimp [f]
      rw [mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [lintegral_map hf hZm]
    have hfz : Measurable (fun w : Real × Real => f (Z w)) := hf.comp hZm
    rw [lintegral_prod _ hfz.aemeasurable]
    change (∫⁻ x : Real, ∫⁻ y : Real, f (x+(d+y)) ∂MB ∂MA) = _
    have hInner (x : Real) : (∫⁻ y : Real, f (x+(d+y)) ∂MB) =
        f x * (f d * ∫⁻ y : Real, f y ∂MB) := by
      have hh (y : Real) : f (x+(d+y)) = f x * (f d * f y) := by
        rw [hfm x (d+y),hfm d y]
      simp_rw [hh,← mul_assoc]
      exact lintegral_const_mul (f x * f d) hf
    simp_rw [hInner]
    rw [lintegral_mul_const _ hf]
    change (∫⁻ x, f x ∂MA) * (f d * ∫⁻ y, f y ∂MB) = _
    rw [hAL θ hθ.le,hBL θ hθ.le]
    dsimp [f]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add,← Real.exp_add]
    congr 2
    linarith [hDiff θ hθ]
  letI : IsProbabilityMeasure MA := A.property
  letI : IsProbabilityMeasure MB := B.property
  letI : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  refine ⟨Q.map Z,Measure.isProbabilityMeasure_map hZm.aemeasurable,?_,hLapQ⟩
  rw [Measure.map_apply hZm measurableSet_Iio]
  have hPre : Z ⁻¹' Iio 0 ⊆ (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0) := by
    intro z hz
    by_contra hn
    have hx : 0 ≤ z.1 := le_of_not_gt (fun hh => hn (Or.inl ⟨hh,mem_univ _⟩))
    have hy : 0 ≤ z.2 := le_of_not_gt (fun hh => hn (Or.inr ⟨mem_univ _,hh⟩))
    change z.1+(d+z.2) < 0 at hz
    linarith
  apply measure_mono_null hPre
  apply le_antisymm (measure_union_le _ _ |>.trans ?_) bot_le
  simp [Q,Measure.prod_prod,MA,MB,hAS,hBS]

private theorem regularJumpIntensityMarginalsForExponentialMixV1
    (L : Measure Real) (d alpha : Real) (hd : 0 ≤ d) (ha : 0 < alpha)
    (hL0 : L (Iic (0:Real)) = 0)
    (hLevy : (∫⁻ x : Real in Ioi (0:Real), ENNReal.ofReal (min 1 x) ∂L) < ⊤)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => (L (Ioi x)).toReal) (-alpha)) :
    let psi (q : Real) := d*q+∫ x in Ioi (0:Real), (1-Real.exp (-q*x)) ∂L
    ∃ M : NNReal → Measure Real,
      (∀ t : NNReal, IsProbabilityMeasure (M t)) ∧
      (∀ t : NNReal, M t (Iio (0:Real)) = 0) ∧
      (∀ (t : NNReal) (q : Real), 0 < q →
        (∫⁻ x : Real, ENNReal.ofReal (Real.exp (-q*x)) ∂M t) =
          ENNReal.ofReal (Real.exp (-(t:Real)*psi q))) ∧
      ∀ t : NNReal, 0 < t →
        Tendsto (fun x : Real => (M t (Ioi x)).toReal / (L (Ioi x)).toReal)
          atTop (nhds (t:Real)) := by
  dsimp only
  let Ls (t : NNReal) : Measure Real := ENNReal.ofReal (t:Real) • L
  let R (x : Real) := (L (Ioi x)).toReal
  let psi (q : Real) := d*q+∫ x in Ioi (0:Real), (1-Real.exp (-q*x)) ∂L
  have hLs0 (t : NNReal) : Ls t (Iic (0:Real)) = 0 := by
    simp [Ls,Measure.smul_apply,hL0]
  have hLsL (t : NNReal) :
      (∫⁻ x : Real in Ioi (0:Real), ENNReal.ofReal (min 1 x) ∂Ls t) < ⊤ := by
    rw [show Ls t = _ from rfl,Measure.restrict_smul,lintegral_smul_measure]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLevy
  have hLsT (t : NNReal) (x : Real) : (Ls t (Ioi x)).toReal = (t:Real)*R x := by
    simp [Ls,Measure.smul_apply,ENNReal.toReal_mul, R]
  have hLsR (t : NNReal) (ht : 0 < t) :
      Kyprianou.Ch05.RegularlyVaryingAtInfinity (fun x : Real => (Ls t (Ioi x)).toReal) (-alpha) := by
    refine ⟨fun x hx => ?_,fun a ha' => ?_⟩
    · change 0 < ((Ls t) (Ioi x)).toReal
      rw [hLsT]
      exact mul_pos (by exact_mod_cast ht) (hR.1 _ hx)
    · simp_rw [hLsT]
      simpa only [mul_div_mul_left _ _ (show (t:Real) ≠ 0 by exact_mod_cast ht.ne')] using hR.2 a ha'
  have hExpEq (t : NNReal) (q : Real) :
      -((t:Real)*d*q + ∫ x in Ioi (0:Real), (1-Real.exp (-q*x)) ∂Ls t) =
      -(t:Real)*psi q := by
    rw [show Ls t = _ from rfl,Measure.restrict_smul,integral_smul_measure]
    simp only [ENNReal.toReal_ofReal t.coe_nonneg,smul_eq_mul,psi]
    ring
  have hOne (t : NNReal) : ∃ Mt : Measure Real, IsProbabilityMeasure Mt ∧ Mt (Iio (0:Real)) = 0 ∧
      (∀ q : Real, 0 < q → (∫⁻ x : Real, ENNReal.ofReal (Real.exp (-q*x)) ∂Mt) =
        ENNReal.ofReal (Real.exp (-(t:Real)*psi q))) ∧
      (0 < t → Tendsto (fun x : Real => (Mt (Ioi x)).toReal / R x) atTop (nhds (t:Real))) := by
    by_cases ht : 0 < t
    · obtain ⟨N,hN,hN0,hNL⟩ := nonnegativeRegularLevyJumpIntensityLaplaceLawV1 (Ls t) ((t:Real)*d)
          alpha (mul_nonneg t.coe_nonneg hd) ha (hLs0 t) (hLsL t) (hLsR t ht)
      letI := hN
      refine ⟨N,hN,hN0,?_,?_⟩
      · intro q hq
        rw [hNL q hq,hExpEq]
      · intro _
        have hAe : ∀ᵐ x ∂N, 0 ≤ x := by
          exact ae_iff.mpr (by simpa only [not_le,Iio] using hN0)
        have hRL (q : Real) (hq : 0 ≤ q) :
            (∫ x : Real, Real.exp (-q*x) ∂N) =
              Real.exp (-((t:Real)*d*q + ∫ x in Ioi (0:Real), (1-Real.exp (-q*x)) ∂Ls t)) := by
          by_cases hq' : 0 < q
          · rw [integral_eq_lintegral_of_nonneg_ae
              (Eventually.of_forall (fun x => (Real.exp_pos (-q*x)).le))
              (by fun_prop),hNL q hq',ENNReal.toReal_ofReal (Real.exp_pos _).le]
          · have he : q = 0 := le_antisymm (le_of_not_gt hq') hq
            subst q
            simp
        have hA := (Kyprianou.Ch07.infinitelyDivisibleRegularlyVaryingTail N (fun x : Real => x)
          ((t:Real)*d) alpha (Ls t) measurable_id hAe (mul_nonneg t.coe_nonneg hd) ha
          (hLs0 t) (hLsL t) hRL (hLsR t ht)).1
        have hB := hA.const_mul (t:Real)
        rw [mul_one] at hB
        apply hB.congr'
        filter_upwards [eventually_gt_atTop (0:Real)] with x hx
        rw [hLsT]
        have htR : (t:Real) ≠ 0 := by exact_mod_cast ht.ne'
        field_simp [htR,(hR.1 x hx).ne'] <;> rfl
    · have ht' : t = 0 := le_antisymm (le_of_not_gt ht) t.coe_nonneg
      subst t
      refine ⟨Measure.dirac (0:Real),inferInstance,?_,?_,?_⟩
      · simp [Measure.dirac_apply' _ measurableSet_Iio]
      · intro q hq
        rw [lintegral_dirac' _ (by fun_prop)]
        simp
      · intro ht
        exact (lt_irrefl _ ht).elim
  choose M hP hS hLap hFixed using hOne
  exact ⟨M,hP,hS,hLap,hFixed⟩



open Filter
open scoped Topology
set_option autoImplicit false

private theorem geometricIndexWeightedTailRatiosV1
    (r B C D : Real) (hr : 0 ≤ r) (hr1 : r < 1)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hrB : r * B < 1)
    (f : Real → Nat → Real)
    (hLimits : ∀ n : Nat, Tendsto (fun x => f x n) atTop (nhds (D * (n:Real))))
    (hDom : ∀ᶠ x : Real in atTop, ∀ n : Nat, |f x n| ≤ C * B^n) :
    Tendsto (fun x : Real => (1-r) * ∑' n : Nat, r^n * f x n) atTop
      (nhds (D * r / (1-r))) := by
  have hs : Summable (fun n : Nat => r^n * (C * B^n)) := by
    have hh := (summable_geometric_of_lt_one (mul_nonneg hr hB) hrB).mul_left C
    refine hh.congr ?_
    intro n
    rw [mul_pow]
    ring
  have hsum : Tendsto (fun x : Real => ∑' n : Nat, r^n * f x n) atTop
      (nhds (∑' n : Nat, r^n * (D * (n:Real)))) := by
    apply tendsto_tsum_of_dominated_convergence hs
      (fun n => (hLimits n).const_mul (r^n))
    filter_upwards [hDom] with x hx
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr n)]
    exact mul_le_mul_of_nonneg_left (hx n) (pow_nonneg hr n)
  have hh := hsum.const_mul (1-r)
  have ht : (∑' n : Nat, r^n * (D * (n:Real))) = D * (r / (1-r)^2) := by
    simp_rw [show ∀ n : Nat, r^n * (D * (n:Real)) = D * ((n:Real) * r^n) by intro n; ring]
    rw [tsum_mul_left]
    congr 1
    exact tsum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs,abs_of_nonneg hr])
  rw [ht] at hh
  convert hh using 2
  field_simp

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

private theorem kestenGeometricConvolutionTailLimitV1
    (G : Measure Real) [IsProbabilityMeasure G]
    (R : Real → Real) (r D : Real) (hr : 0 < r) (hr1 : r < 1) (hD : 0 < D)
    (hR : ∀ x : Real, 0 < x → 0 < R x)
    (hPos : ∀ x : Real, 0 < x → 0 < G (Ioi x))
    (hG : Tendsto (fun x : Real => (G (Ioi x)).toReal / R x) atTop (nhds D))
    (hConv : ∀ n : Nat, 2 ≤ n → Tendsto (fun x : Real =>
       ((Kyprianou.Ch07.convolutionPower G n) (Ioi x)).toReal /
       ((n : Real) * (G (Ioi x)).toReal)) atTop (nhds (1:Real))) :
    let a (x : Real) (n : Nat) :=
      ((Kyprianou.Ch07.convolutionPower G n) (Ioi x)).toReal / R x
    Tendsto (fun x : Real => (1-r) * ∑' n : Nat, r^n * a x n) atTop
      (nhds (D * r / (1-r))) ∧
    Tendsto (fun x : Real => (1-r) * ∑' n : Nat, r^n * a x (n+1)) atTop
      (nhds (D / (1-r))) := by
  dsimp only
  let a (x : Real) (n : Nat) :=
    ((Kyprianou.Ch07.convolutionPower G n) (Ioi x)).toReal / R x
  have h0 (x : Real) (hx : 0 < x) : a x 0 = 0 := by
    change ((Measure.dirac (0:Real)) (Ioi x)).toReal / R x = 0
    rw [Measure.dirac_apply' _ measurableSet_Ioi]
    simp [not_lt_of_gt hx]
  have hTail (x : Real) (hx : 0 < x) : 0 < (G (Ioi x)).toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨hPos x hx, measure_lt_top _ _⟩
  have hlim (n : Nat) : Tendsto (fun x => a x n) atTop (nhds (D * (n:Real))) := by
    by_cases h : n = 0
    · subst n
      simp only [Nat.cast_zero,mul_zero]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:Real)] with x hx
      exact (h0 x hx).symm
    by_cases h' : n = 1
    · subst n
      simpa [a,Kyprianou.Ch07.convolutionPowerOne] using hG
    have hh := ((hConv n (by omega)).mul hG).const_mul (n:Real)
    simp only [one_mul,mul_comm (n:Real) D] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:Real)] with x hx
    dsimp [a]
    have hn : (n:Real) ≠ 0 := by exact_mod_cast h
    field_simp [hn,(hTail x hx).ne',(hR x hx).ne']
  let e := (1-r) / (2*r)
  have he : 0 < e := div_pos (sub_pos.mpr hr1) (by positivity)
  have hbr : r*(1+e) < 1 := by
    have h : r*e = (1-r)/2 := by dsimp [e]; field_simp [hr.ne']
    linarith
  obtain ⟨C,hC,hB⟩ := Kyprianou.Ch07.kestenBoundSubexponentialConvolution G hPos hConv e he
  have hEnv : ∀ᶠ x in atTop, ∀ n : Nat, |a x n| ≤ (C*(D+1))*(1+e)^n := by
    filter_upwards [eventually_gt_atTop (0:Real),
      hG.eventually_le_const (show D < D + 1 by linarith)] with x hx hg
    intro n
    by_cases hh : n = 0
    · subst n
      simp only [h0 x hx,abs_zero,pow_zero,mul_one]
      positivity
    have hbb := hB n (by omega) x hx
    have hmul := mul_le_mul hbb hg (div_nonneg ENNReal.toReal_nonneg (hR x hx).le)
      (mul_nonneg hC.le (pow_nonneg (by positivity) _))
    have hdef : a x n = (((Kyprianou.Ch07.convolutionPower G n) (Ioi x)).toReal /
      (G (Ioi x)).toReal) * ((G (Ioi x)).toReal / R x) := by
      dsimp [a]
      field_simp [(hTail x hx).ne',(hR x hx).ne']
    have hp : 0 ≤ a x n := div_nonneg ENNReal.toReal_nonneg (hR x hx).le
    rw [abs_of_nonneg hp,hdef]
    exact hmul.trans_eq (by ring)
  have hC' : 0 ≤ C*(D+1) := by positivity
  have hB' : 0 ≤ 1+e := by positivity
  have hh := geometricIndexWeightedTailRatiosV1 r (1+e) (C*(D+1)) D hr.le hr1
     hB' hC' hbr a hlim hEnv
  refine ⟨hh,?_⟩
  have hdiv := hh.div_const r
  have heq : D*r/(1-r)/r = D/(1-r) := by field_simp [hr.ne']
  rw [heq] at hdiv
  apply hdiv.congr'
  filter_upwards [eventually_gt_atTop (0:Real)] with x hx
  have hSumm (n : Nat) : 0 ≤ r^n * a x n :=
    mul_nonneg (pow_nonneg hr.le _) (div_nonneg ENNReal.toReal_nonneg (hR x hx).le)
  have hBound (n : Nat) : r^n * a x n ≤ r^n * (1 / R x) := by
    haveI := Kyprianou.Ch07.convolutionPowerProbability G n
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le _)
    apply div_le_div_of_nonneg_right _ (hR x hx).le
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using (prob_le_one :
      (Kyprianou.Ch07.convolutionPower G n) (Ioi x) ≤ 1))
  have hsum := Summable.of_nonneg_of_le hSumm hBound
    ((summable_geometric_of_lt_one hr.le hr1).mul_right (1 / R x))
  rw [hsum.tsum_eq_zero_add, h0 x hx]
  simp only [mul_zero,zero_add,pow_succ,show ∀ n : Nat, r^n*r*a x (n+1) =
    r*(r^n*a x (n+1)) by intro n; ring,tsum_mul_left]
  change ((1-r) * (r * ∑' n : Nat, r^n*a x (n+1)))/r = (1-r) * (∑' n : Nat, r^n*a x (n+1))
  field_simp [hr.ne']

open Filter Set
open scoped Topology
set_option autoImplicit false

private theorem exponentialGridRuinTailSqueezeV1
    (mu : Real) (hm : 0 < mu) (H : Real → Real) (lo hi : Real → Real → Real)
    (hlo : ∀ d : Real, 0 < d → Tendsto (lo d) atTop
      (nhds (d * Real.exp (-mu*d) / (1-Real.exp (-mu*d)))))
    (hhi : ∀ d : Real, 0 < d → Tendsto (hi d) atTop
      (nhds (d / (1-Real.exp (-mu*d)))))
    (hle : ∀ d : Real, 0 < d → ∀ᶠ x : Real in atTop, lo d x ≤ H x ∧ H x ≤ hi d x) :
    Tendsto H atTop (nhds (1/mu)) := by
  let l : Filter Real := nhdsWithin 0 (Ioi 0)
  have hDer : HasDerivAt (fun d : Real => 1 - Real.exp (-mu*d)) mu 0 := by
    have hh := ((hasDerivAt_id (0:Real)).const_mul (-mu)).exp
    simpa using hh.const_sub (1:Real)
  have hquot : Tendsto (fun d : Real => (1 - Real.exp (-mu*d))/d) l (nhds mu) := by
    have hh := hDer.tendsto_slope_zero_right
    simpa [slope,div_eq_mul_inv,mul_comm] using hh
  have hhi0 : Tendsto (fun d : Real => d / (1 - Real.exp (-mu*d))) l (nhds (1/mu)) := by
    have hh := (tendsto_const_nhds (x := (1:Real)) (f := l)).div hquot hm.ne'
    convert hh using 1
    funext d
    change d / (1 - Real.exp (-mu*d)) = 1 / ((1 - Real.exp (-mu*d))/d)
    rw [div_div_eq_mul_div,one_mul]
  have he : Tendsto (fun d : Real => Real.exp (-mu*d)) l (nhds 1) := by
    have hh : ContinuousAt (fun d : Real => Real.exp (-mu*d)) 0 := by fun_prop
    have ht : Tendsto (fun d : Real => Real.exp (-mu*d)) l (nhds (Real.exp (-mu*0))) :=
      hh.continuousWithinAt
    simpa using ht
  have hlo0 : Tendsto (fun d : Real => d * Real.exp (-mu*d) / (1 - Real.exp (-mu*d)))
      l (nhds (1/mu)) := by
    convert he.mul hhi0 using 1
    · funext d
      ring
    · simp
  have hpos : ∀ᶠ d : Real in l, 0 < d := self_mem_nhdsWithin
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    obtain ⟨d,hd,had⟩ := (hpos.and (hlo0.eventually (Ioi_mem_nhds ha))).exists
    filter_upwards [(hlo d hd).eventually (Ioi_mem_nhds had),hle d hd] with x h1 h2
    exact (show a < lo d x from h1).trans_le h2.1
  · intro a ha
    obtain ⟨d,hd,had⟩ := (hpos.and (hhi0.eventually (Iio_mem_nhds ha))).exists
    filter_upwards [(hhi d hd).eventually (Iio_mem_nhds had),hle d hd] with x h1 h2
    exact h2.2.trans_lt (show hi d x < a from h1)


open MeasureTheory Filter Set Function
open scoped ENNReal
set_option autoImplicit false

private theorem nonnegativeClockGridIntegralBoundsV1
    (eta : Measure Real) (d r : Real) (hd : 0 < d) (hr : 0 ≤ r) (hr1 : r < 1)
    (hClock : ∀ n : Nat, eta (Ico (d*(n:Real)) (d*((n:Real)+1))) =
        ENNReal.ofReal ((1-r)*r^n))
    (B : Real → ENNReal) (hB : ∀ t : Real, B t ≤ 1)
    (hMon : ∀ s t : Real, 0 ≤ s → s ≤ t → B s ≤ B t) :
    (1-r) * (∑' n : Nat, r^n * (B (d*(n:Real))).toReal) ≤
      (∫⁻ t in Ici (0:Real), B t ∂eta).toReal ∧
    (∫⁻ t in Ici (0:Real), B t ∂eta).toReal ≤
      (1-r) * (∑' n : Nat, r^n * (B (d*((n:Real)+1))).toReal) := by
  let W (n : Nat) := (1-r)*r^n
  let A (n : Nat) := Ico (d*(n:Real)) (d*((n:Real)+1))
  have hA (n : Nat) : MeasurableSet (A n) := measurableSet_Ico
  have hW (n : Nat) : 0 ≤ W n := mul_nonneg (sub_nonneg.mpr hr1.le) (pow_nonneg hr _)
  have hWS : Summable W := (summable_geometric_of_lt_one hr hr1).mul_left _
  have hCover : (⋃ n, A n) = Ici (0 : Real) := by
    ext t
    simp only [mem_iUnion,mem_Ici]
    constructor
    · rintro ⟨n,hn⟩
      exact (mul_nonneg hd.le (Nat.cast_nonneg n)).trans hn.1
    · intro ht
      have hDiv : 0 ≤ t / d := div_nonneg ht hd.le
      refine ⟨⌊t/d⌋₊,?_,?_⟩
      · simpa [A,mul_comm] using (le_div_iff₀ hd).mp (Nat.floor_le hDiv)
      · simpa [A,mul_comm] using (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (t/d))
  have hDisj : Pairwise (Disjoint on A) := by
    intro n m hnm
    wlog hlt : n < m generalizing n m
    · exact (this hnm.symm (by omega)).symm
    apply Set.disjoint_left.mpr
    intro t hn hm
    have hc : (n:Real) + 1 ≤ (m:Real) := by exact_mod_cast (show n+1 ≤ m by omega)
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hc hd.le).trans hm.1)) hn.2
  have hGrid (L : Nat → Real) :
      (∑' n : Nat, (eta (A n)) * B (L n)) =
        ENNReal.ofReal ((1-r) * (∑' n : Nat, r^n * (B (L n)).toReal)) := by
    let q (n : Nat) := W n * (B (L n)).toReal
    have hq (n : Nat) : 0 ≤ q n := mul_nonneg (hW n) ENNReal.toReal_nonneg
    have hbfin (n : Nat) : B (L n) ≠ ⊤ := ne_of_lt ((hB _).trans_lt ENNReal.one_lt_top)
    have hqW (n : Nat) : q n ≤ W n := mul_le_of_le_one_right (hW n)
       (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hB (L n)))
    have hqs : Summable q := Summable.of_nonneg_of_le hq hqW hWS
    have hqeq : (∑' n : Nat, q n) = (1-r) * (∑' n : Nat, r^n * (B (L n)).toReal) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      dsimp [q,W]
      ring
    rw [← hqeq, ENNReal.ofReal_tsum_of_nonneg hq hqs]
    apply tsum_congr
    intro n
    rw [show eta (A n) = ENNReal.ofReal (W n) from hClock n]
    dsimp [q]
    rw [ENNReal.ofReal_mul (hW n),ENNReal.ofReal_toReal (hbfin n)]
  rw [← hCover,lintegral_iUnion hA hDisj]
  have hlo (n : Nat) :
      eta (A n) * B (d*(n:Real)) ≤ ∫⁻ t in A n, B t ∂eta := by
    rw [mul_comm,← setLIntegral_const]
    apply setLIntegral_mono' (hA n)
    intro t ht
    exact hMon _ _ (mul_nonneg hd.le (Nat.cast_nonneg n)) ht.1
  have hhi (n : Nat) :
      (∫⁻ t in A n, B t ∂eta) ≤ eta (A n) * B (d*((n:Real)+1)) := by
    rw [mul_comm,← setLIntegral_const]
    apply setLIntegral_mono' (hA n)
    intro t ht
    exact hMon _ _ ((mul_nonneg hd.le (Nat.cast_nonneg n)).trans ht.1) ht.2.le
  have hl := ENNReal.tsum_le_tsum hlo
  have hh := ENNReal.tsum_le_tsum hhi
  rw [hGrid] at hl hh
  have hfin : (∑' n : Nat, ∫⁻ t in A n, B t ∂eta) ≠ ⊤ := ne_of_lt (hh.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨?_,?_⟩
  · have hz := ENNReal.toReal_mono hfin hl
    rwa [ENNReal.toReal_ofReal (by positivity)] at hz
  · have hz := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rwa [ENNReal.toReal_ofReal (by positivity)] at hz


open MeasureTheory Set Function
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem positiveLaplaceFamilySemigroupV1
    (M : NNReal → Measure Real) (psi : Real → Real)
    (hProb : ∀ t : NNReal, IsProbabilityMeasure (M t))
    (hSupp : ∀ t : NNReal, M t (Iio (0:Real)) = 0)
    (hLap : ∀ (t : NNReal) (q : Real), 0 < q →
        (∫⁻ x : Real, ENNReal.ofReal (Real.exp (-q*x)) ∂M t) =
          ENNReal.ofReal (Real.exp (-(t:Real)*psi q))) :
    Measurable M ∧ (∀ x : Real, Monotone (fun t : NNReal => M t (Ioi x))) ∧
      ∀ (d : NNReal) (n : Nat), Kyprianou.Ch07.convolutionPower (M d) n = M ((n:NNReal)*d) := by
  let A (z : Real × Real) := z.1+z.2
  have hA : Measurable A := measurable_fst.add measurable_snd
  have hSem (s t : NNReal) : M (s+t) = ((M s).prod (M t)).map A := by
    letI := hProb s
    letI := hProb t
    apply Kyprianou.Ch05.measureEqOfFinitePositiveLaplace
    · intro q hq
      rw [hLap _ _ hq]
      exact ENNReal.ofReal_lt_top
    · intro q hq
      let K (x : Real) := ENNReal.ofReal (Real.exp (-q*x))
      have hK : Measurable K := by dsimp [K]; fun_prop
      change (∫⁻ x, K x ∂M (s+t)) = ∫⁻ x, K x ∂((M s).prod (M t)).map A
      rw [lintegral_map hK hA]
      have hEq : (fun z : Real×Real => K (A z)) = fun z => K z.1 * K z.2 := by
        funext z
        dsimp [A,K]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,mul_add]
      rw [hEq,lintegral_prod_mul hK.aemeasurable hK.aemeasurable]
      dsimp [K]
      rw [hLap _ _ hq,hLap _ _ hq,hLap _ _ hq,← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      push_cast
      congr 2
      ring
  have h0 : M 0 = Measure.dirac (0:Real) := by
    apply Kyprianou.Ch05.measureEqOfFinitePositiveLaplace
    · intro q hq
      rw [hLap _ _ hq]
      exact ENNReal.ofReal_lt_top
    · intro q hq
      rw [hLap _ _ hq,lintegral_dirac' _ (by fun_prop)]
      simp
  have hMon (x : Real) : Monotone (fun t : NNReal => M t (Ioi x)) := by
    intro s t hst
    change M s (Ioi x) ≤ M t (Ioi x)
    let k := t-s
    letI := hProb k
    have ht : s+k = t := add_tsub_cancel_of_le hst
    have hMass : M k (Ici 0) = 1 := by
      have h := measure_compl (μ := M k) (s := Iio (0:Real)) measurableSet_Iio
        (measure_ne_top _ _)
      simpa [hSupp k] using h
    rw [← ht,hSem,Measure.map_apply hA measurableSet_Ioi]
    calc
      M s (Ioi x) = ((M s).prod (M k)) (Ioi x ×ˢ Ici 0) := by
        rw [Measure.prod_prod,hMass,mul_one]
      _ ≤ _ := measure_mono (fun z hz => by
        rcases hz with ⟨hz1,hz2⟩
        change x < z.1 at hz1
        change 0 ≤ z.2 at hz2
        change x < z.1 + z.2
        linarith)
  refine ⟨?_,hMon,?_⟩
  · apply Measure.measurable_of_measurable_coe
    apply MeasurableSpace.induction_on_inter
      (C := fun s _ => Measurable (fun t : NNReal => M t s))
      (borel_eq_generateFrom_Ioi (α := Real)) isPiSystem_Ioi
    · simp
    · rintro _ ⟨x,rfl⟩
      exact (hMon x).measurable
    · intro t ht hm
      have he (s : NNReal) : M s tᶜ = 1 - M s t := by
        letI := hProb s
        simp [measure_compl ht (measure_ne_top _ _)]
      simp_rw [he]
      exact measurable_const.sub hm
    · intro f hf hfm hm
      simp_rw [measure_iUnion hf hfm]
      exact Measurable.ennreal_tsum hm
  · intro d n
    induction n with
    | zero => simpa [Kyprianou.Ch07.convolutionPower] using h0.symm
    | succ n ih =>
        change (((Kyprianou.Ch07.convolutionPower (M d) n).prod (M d)).map A) =
          M ((↑(n+1):NNReal)*d)
        rw [ih,Nat.cast_add,Nat.cast_one,add_mul,one_mul,hSem]


open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

private theorem exponentialMeasureGridAndLaplaceV1 (mu : Real) (hm : 0 < mu) :
    ∃ eta : Measure Real, IsProbabilityMeasure eta ∧ eta (Iio (0:Real)) = 0 ∧
      (∀ a b : Real, 0 ≤ a → a ≤ b → eta (Ico a b) =
        ENNReal.ofReal (Real.exp (-mu*a) - Real.exp (-mu*b))) ∧
      ∀ psi : Real, 0 ≤ psi →
        (∫⁻ t : Real, ENNReal.ofReal (Real.exp (-psi*t)) ∂eta) =
        ENNReal.ofReal (mu / (mu + psi)) := by
  let g (t : Real) := ENNReal.ofReal (mu * Real.exp (-mu*t))
  have hg : Measurable g := by dsimp [g]; fun_prop
  let eta := ((volume : Measure Real).restrict (Ioi 0)).withDensity g
  have hP : IsProbabilityMeasure eta := by
    constructor
    have h := Kyprianou.Ch04.exercise46ExponentialDensityLaplaceV1 mu mu 0 hm.le hm le_rfl
    simpa [eta,g,ne_of_gt hm] using h
  letI := hP
  have hZero : eta (Iio (0:Real)) = 0 := by
    rw [show eta = _ from rfl,withDensity_apply _ measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio]
    have he : Iio (0:Real) ∩ Ioi 0 = ∅ := by
      ext x
      constructor
      · intro h
        have h1 : x < 0 := h.1
        have h2 : 0 < x := h.2
        exact (lt_asymm h1 h2).elim
      · intro h
        exact h.elim
    rw [he]
    simp
  have hTail (t : Real) (ht : 0 ≤ t) : eta (Ioi t) = ENNReal.ofReal (Real.exp (-mu*t)) := by
    rw [show eta = _ from rfl,withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi ht)]
    have he : g = fun s => ENNReal.ofReal mu * ENNReal.ofReal (Real.exp (-mu*s)) := by
      funext x
      exact ENNReal.ofReal_mul hm.le
    rw [he,lintegral_const_mul _ (by fun_prop),
      AvramDividend.Classical.positiveLIntegral_exp_neg_mul_Ioi mu t hm,
      ← ENNReal.ofReal_mul hm.le]
    congr 1
    field_simp [hm.ne']
  have hTailC (t : Real) (ht : 0 ≤ t) : eta (Ici t) = ENNReal.ofReal (Real.exp (-mu*t)) := by
    have hAtom : eta {t} = 0 := by
      rw [show eta = _ from rfl,withDensity_apply _ (measurableSet_singleton t)]
      apply setLIntegral_measure_zero
      rw [Measure.restrict_apply (measurableSet_singleton t)]
      apply measure_mono_null inter_subset_left
      simp
    have hIncl : Ici t = Ioi t ∪ {t} := by ext x; simp [le_iff_lt_or_eq,eq_comm]
    exact le_antisymm
      (calc
        eta (Ici t) ≤ eta (Ioi t) + eta {t} := hIncl ▸ measure_union_le _ _
        _ = _ := by rw [hAtom,add_zero,hTail t ht])
      ((hTail t ht).symm ▸ measure_mono Ioi_subset_Ici_self)
  refine ⟨eta,hP,hZero,?_,?_⟩
  · intro a b ha hab
    have hba : 0 ≤ b := ha.trans hab
    have hs : Ico a b = Ici a \ Ici b := by ext x; simp
    rw [hs,measure_sdiff (Ici_subset_Ici.mpr hab) measurableSet_Ici.nullMeasurableSet
      (measure_ne_top _ _), hTailC a ha, hTailC b hba]
    rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  · intro psi hp
    have he := lintegral_withDensity_eq_lintegral_mul ((volume : Measure Real).restrict (Ioi 0)) hg
      (show Measurable (fun t : Real => ENNReal.ofReal (Real.exp (-psi*t))) by fun_prop)
    rw [show eta = _ from rfl,he]
    have hEq : (g * fun t : Real => ENNReal.ofReal (Real.exp (-psi*t))) =
        (fun t => ENNReal.ofReal mu * ENNReal.ofReal (Real.exp (-(mu+psi)*t))) := by
      funext t
      simp only [Pi.mul_apply,g,ENNReal.ofReal_mul hm.le,mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      congr 2
      ring
    rw [hEq,lintegral_const_mul _ (by fun_prop),
      AvramDividend.Classical.positiveLIntegral_exp_neg_mul_Ioi (mu+psi) 0 (by linarith),
      ← ENNReal.ofReal_mul hm.le]
    simp [div_eq_mul_inv]


private theorem heavyPositiveLaplaceFamilyExponentialMixtureTailV1
    (M : NNReal → Measure Real) (psi R : Real → Real)
    (hProb : ∀ t : NNReal, IsProbabilityMeasure (M t))
    (hSupp : ∀ t : NNReal, M t (Iio (0:Real)) = 0)
    (hLap : ∀ (t : NNReal) (q : Real), 0 < q →
        (∫⁻ x : Real, ENNReal.ofReal (Real.exp (-q*x)) ∂M t) =
          ENNReal.ofReal (Real.exp (-(t:Real)*psi q)))
    (hPsi : ∀ q : Real, 0 < q → 0 ≤ psi q)
    (hR : ∀ x : Real, 0 < x → 0 < R x)
    (hFixed : ∀ d : NNReal, 0 < d →
       Tendsto (fun x : Real => (M d (Ioi x)).toReal / R x) atTop (nhds (d:Real)))
    (mu : Real) (hmu : 0 < mu) :
    ∃ U : Measure Real, IsProbabilityMeasure U ∧ U (Iio (0:Real)) = 0 ∧
      (∀ q : Real, 0 < q → (∫⁻ x : Real, ENNReal.ofReal (Real.exp (-q*x)) ∂U) =
        ENNReal.ofReal (mu/(mu+psi q))) ∧
      Tendsto (fun x : Real => (U (Ioi x)).toReal / R x) atTop (nhds (1/mu)) := by
  obtain ⟨hM,hMon,hConv⟩ := positiveLaplaceFamilySemigroupV1 M psi hProb hSupp hLap
  obtain ⟨eta,hEProb,hE0,hEGrid,hELap⟩ := exponentialMeasureGridAndLaplaceV1 mu hmu
  letI := hEProb
  let N (t : Real) := M t.toNNReal
  have hN : Measurable N := hM.comp measurable_real_toNNReal
  let U := eta.bind N
  have hU : IsProbabilityMeasure U := by
    constructor
    rw [show U = _ from rfl,Measure.bind_apply MeasurableSet.univ hN.aemeasurable]
    have h (t : Real) : N t univ = 1 := (hProb t.toNNReal).measure_univ
    simp_rw [h,lintegral_const,measure_univ,mul_one]
  have hU0 : U (Iio (0:Real)) = 0 := by
    rw [show U = _ from rfl,Measure.bind_apply measurableSet_Iio hN.aemeasurable]
    simp [N,hSupp]
  have hEae : ∀ᵐ t ∂eta, 0 ≤ t := by
    apply ae_iff.mpr
    simpa only [not_le,Iio] using hE0
  have hUL (q : Real) (hq : 0 < q) :
      (∫⁻ x : Real, ENNReal.ofReal (Real.exp (-q*x)) ∂U) =
        ENNReal.ofReal (mu/(mu+psi q)) := by
    rw [show U = _ from rfl,Measure.lintegral_bind hN.aemeasurable (by fun_prop)]
    have he : (fun t : Real => ∫⁻ x : Real, ENNReal.ofReal (Real.exp (-q*x)) ∂N t) =ᵐ[eta]
        (fun t => ENNReal.ofReal (Real.exp (-psi q*t))) := by
      filter_upwards [hEae] with t ht
      rw [show N t = M t.toNNReal from rfl,hLap _ _ hq,Real.coe_toNNReal t ht]
      congr 2
      ring
    rw [lintegral_congr_ae he,hELap _ (hPsi _ hq)]
  refine ⟨U,hU,hU0,hUL,?_⟩
  let A (d x : Real) (n : Nat) := (N (d*(n:Real)) (Ioi x)).toReal / R x
  let r (d : Real) := Real.exp (-mu*d)
  let lo (d x : Real) := (1-r d) * ∑' n : Nat, (r d)^n * A d x n
  let hi (d x : Real) := (1-r d) * ∑' n : Nat, (r d)^n * A d x (n+1)
  have hAp (d : Real) (hd : 0 < d) (n : Nat) :
      (d*(n:Real)).toNNReal = (n:NNReal) * d.toNNReal := by
    apply NNReal.coe_injective
    push_cast
    rw [Real.coe_toNNReal _ (by positivity),Real.coe_toNNReal _ hd.le,mul_comm]
  have hGp (d : NNReal) (hd : 0 < d) (x : Real) (hx : 0 < x) : 0 < M d (Ioi x) := by
    obtain ⟨y,hy,hyT⟩ := ((eventually_gt_atTop x).and
      ((hFixed d hd).eventually (Ioi_mem_nhds (by exact_mod_cast hd : 0 < (d:Real))))).exists
    have hyR := hR y (hx.trans hy)
    have hn : 0 < (M d (Ioi y)).toReal := by
      have hh : 0 * R y < (M d (Ioi y)).toReal := (lt_div_iff₀ hyR).mp hyT
      simpa using hh
    exact (ENNReal.toReal_pos_iff.mp hn).1.trans_le (measure_mono (Ioi_subset_Ioi hy.le))
  have hGConv (d : NNReal) (hd : 0 < d) (n : Nat) (hn : 2 ≤ n) :
      Tendsto (fun x : Real =>
        ((Kyprianou.Ch07.convolutionPower (M d) n) (Ioi x)).toReal /
         ((n:Real)*(M d (Ioi x)).toReal)) atTop (nhds 1) := by
    have hnp : 0 < (n:Real) := by exact_mod_cast (show 0<n by omega)
    have hdp : 0 < (d:Real) := by exact_mod_cast hd
    have hoc := (hFixed ((n:NNReal)*d) (mul_pos (by exact_mod_cast hnp) hd)).div
      ((hFixed d hd).const_mul (n:Real)) (mul_pos hnp hdp).ne'
    push_cast at hoc
    rw [div_self (mul_pos hnp hdp).ne'] at hoc
    apply hoc.congr'
    filter_upwards [eventually_gt_atTop (0:Real)] with x hx
    rw [hConv]
    letI := hProb d
    have hpos : 0 < (M d (Ioi x)).toReal :=
      ENNReal.toReal_pos_iff.mpr ⟨hGp d hd x hx,measure_lt_top _ _⟩
    change (((M ((n:NNReal)*d)) (Ioi x)).toReal / R x) /
      ((n:Real)*((M d (Ioi x)).toReal/R x)) =
      ((M ((n:NNReal)*d)) (Ioi x)).toReal / ((n:Real)*(M d (Ioi x)).toReal)
    field_simp [(hR x hx).ne',hpos.ne',hnp.ne']
  have hBoth (d : Real) (hd : 0 < d) :
      Tendsto (lo d) atTop (nhds (d*r d/(1-r d))) ∧
      Tendsto (hi d) atTop (nhds (d/(1-r d))) := by
    have hd' : 0 < d.toNNReal := Real.toNNReal_pos.mpr hd
    letI := hProb d.toNNReal
    have hrp : 0 < r d := Real.exp_pos _
    have hrl : r d < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hmu) hd)
    have hh := kestenGeometricConvolutionTailLimitV1 (M d.toNNReal) R (r d) d hrp hrl hd hR
      (fun x hx => hGp _ hd' x hx)
      (by simpa only [Real.coe_toNNReal d hd.le] using hFixed _ hd')
      (fun n hn => hGConv _ hd' n hn)
    simpa only [lo,hi,A,N,hAp d hd,hConv] using hh
  have hGrid (d : Real) (hd : 0 < d) (n : Nat) :
      eta (Ico (d*(n:Real)) (d*((n:Real)+1))) = ENNReal.ofReal ((1-r d)*(r d)^n) := by
    rw [hEGrid _ _ (by positivity) (by gcongr; linarith)]
    congr 1
    have he : Real.exp (-mu*(d*(n:Real))) = (r d)^n := by
      rw [show -mu*(d*(n:Real)) = (n:Real)*(-mu*d) by ring,Real.exp_nat_mul]
    have he' : Real.exp (-mu*(d*((n:Real)+1))) = (r d)^n * r d := by
      rw [show -mu*(d*((n:Real)+1)) = -mu*(d*(n:Real)) + (-mu*d) by ring,Real.exp_add,he]
    rw [he,he']
    ring
  have hBw (x : Real) : U (Ioi x) = ∫⁻ t in Ici (0:Real), N t (Ioi x) ∂eta := by
    rw [show U = _ from rfl,Measure.bind_apply measurableSet_Ioi hN.aemeasurable]
    have hh : eta.restrict (Ici (0:Real)) = eta :=
      Measure.restrict_eq_self_of_ae_mem hEae
    rw [hh]
  apply exponentialGridRuinTailSqueezeV1 mu hmu _ lo hi
    (fun d hd => (hBoth d hd).1) (fun d hd => (hBoth d hd).2)
  intro d hd
  filter_upwards [eventually_gt_atTop (0:Real)] with x hx
  have hrl : r d < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hmu) hd)
  have hh := nonnegativeClockGridIntegralBoundsV1 eta d (r d) hd (Real.exp_nonneg _) hrl
    (hGrid d hd) (fun t => N t (Ioi x))
    (fun t => by letI := hProb t.toNNReal; exact prob_le_one)
    (fun s t _ hst => hMon x (Real.toNNReal_mono hst))
  rw [← hBw] at hh
  have hl := div_le_div_of_nonneg_right hh.1 (hR x hx).le
  have hu := div_le_div_of_nonneg_right hh.2 (hR x hx).le
  have helo :
      (1-r d)*(∑' n : Nat, (r d)^n*(N (d*(n:Real)) (Ioi x)).toReal)/R x = lo d x := by
    rw [mul_div_assoc,← tsum_div_const]
    dsimp only [lo,A]
    congr 1
    apply tsum_congr
    intro n
    ring
  have hehi :
      (1-r d)*(∑' n : Nat, (r d)^n*(N (d*((n:Real)+1)) (Ioi x)).toReal)/R x = hi d x := by
    rw [mul_div_assoc,← tsum_div_const]
    dsimp only [hi,A]
    congr 1
    apply tsum_congr
    intro n
    push_cast
    ring
  rw [helo] at hl
  rw [hehi] at hu
  exact ⟨hl,hu⟩

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (alpha : Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hSpectralPositive : Pi (Set.Iio 0) = 0)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (hAlpha : 0 < alpha)
    (hMeanFinite : Integrable (X 1) P)
    (hMeanNegative : (∫ omega, X 1 omega ∂P) < 0)
    (hRegularTail : Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => (Pi (Set.Ioi x)).toReal) (-(alpha + 1))) :
    let lifetime : Omega → WithTop NNReal := fun _ => ⊤
    let ruin : Real → Set Omega := fun x =>
      {omega | Kyprianou.Ch05.PassageFinite X lifetime x omega}
    let overshoot : Real → Omega → Real := fun x omega =>
      Kyprianou.Ch05.passageOvershoot X lifetime x omega
    let prejump : Real → Omega → Real := fun x omega =>
      Xleft (Kyprianou.Ch05.passageFiniteTime X lifetime x omega) omega
    let integratedTail : Real → Real := fun x =>
      ∫ y : Real in Set.Ioi x, (Pi (Set.Ioi y)).toReal ∂volume
    (Tendsto (fun x : Real =>
       (P (ruin x)).toReal / integratedTail x)
       atTop (nhds (1 / |∫ omega, X 1 omega ∂P|))) := by
  dsimp only
  let mu := -(∫ w, X 1 w ∂P)
  let g (x : Real) := (Pi (Ioi x)).toReal
  let I (x : Real) := ∫ y in Ioi x, g y
  let L := ((volume : Measure Real).restrict (Ioi (0:Real))).withDensity
    (fun x => ENNReal.ofReal (g x))
  let d : Real := (sigma2:Real)/2
  let psi (q : Real) := d*q + (∫ x in Ioi (0:Real), (1-Real.exp (-q*x)) ∂L)
  have hm : 0 < mu := neg_pos.mpr hMeanNegative
  have hg : Measurable g :=
    ((show Antitone (fun x : Real => Pi (Ioi x)) from fun a b hab =>
      measure_mono (Ioi_subset_Ioi hab)).measurable).ennreal_toReal
  have hgpos (x : Real) (_ : 0 < x) : 0 ≤ g x := ENNReal.toReal_nonneg
  have hRV : Kyprianou.Ch05.RegularlyVaryingAtInfinity I (-alpha) :=
    levyJumpRegularVariationIntegratedTailV1 Pi alpha hAlpha hRegularTail
  have hTailI (x : Real) (hx : 0 < x) : IntegrableOn g (Ioi x) := by
    by_contra hn
    exact (ne_of_gt (hRV.1 x hx)) (integral_undef hn)
  obtain ⟨hKer,H,hHp,hHz,hHt,hHL⟩ := spectrallyPositiveRuinSupremumIntegratedTailLaplaceLawV1
    P X b sigma2 Pi hX hTriplet hSpectralPositive hMeanFinite hMeanNegative
  obtain ⟨hL0,hLLevy,hLT⟩ := integratedJumpTailDensityMeasureV1 g hg hgpos hKer hTailI
  have hLtail (x : Real) (hx : 0 < x) : (L (Ioi x)).toReal = I x := hLT x hx
  have hRegL : Kyprianou.Ch05.RegularlyVaryingAtInfinity (fun x : Real => (L (Ioi x)).toReal) (-alpha) := by
    refine ⟨fun x hx => ?_,fun a ha => ?_⟩
    · change 0 < (L (Ioi x)).toReal
      rw [hLtail _ hx]; exact hRV.1 x hx
    · apply (hRV.2 a ha).congr'
      filter_upwards [eventually_gt_atTop (0:Real)] with x hx
      rw [hLtail _ hx,hLtail _ (mul_pos ha hx)]
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hPsi (q : Real) (hq : 0 < q) : 0 ≤ psi q := by
    refine add_nonneg (mul_nonneg hd hq.le) ?_
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) (le_of_lt hx)))
  obtain ⟨M,hMP,hMS,hML,hMF⟩ :=
    regularJumpIntensityMarginalsForExponentialMixV1 L d alpha hd hAlpha hL0 hLLevy hRegL
  obtain ⟨U,hUP,hUS,hUL,hUT⟩ :=
    heavyPositiveLaplaceFamilyExponentialMixtureTailV1 M psi
      (fun x : Real => (L (Ioi x)).toReal) hMP hMS hML hPsi hRegL.1 hMF mu hm
  have hEq : U = H := by
    apply Kyprianou.Ch05.measureEqOfFinitePositiveLaplace
    · intro q hq
      rw [hUL q hq]
      exact ENNReal.ofReal_lt_top
    · intro q hq
      rw [hUL q hq,hHL q hq]
      have hK := integratedTailDensityJumpLaplaceKernelV1 g hg hgpos q hq.le
      change (∫ x in Ioi (0:Real), (1-Real.exp (-q*x)) ∂L) = _ at hK
      dsimp [psi,d]
      rw [hK]
      congr 3
      ring
  have hMu : mu = |∫ w, X 1 w ∂P| := (abs_of_neg hMeanNegative).symm
  rw [hMu] at hUT
  apply hUT.congr'
  filter_upwards [eventually_gt_atTop (0:Real)] with x hx
  rw [hEq,hHt x hx,hLtail x hx]

