-- Prove2me | solution 1 for conditionalExactJointRectangleImpliesJointLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:58:13.281159+00:00
-- url     : https://prove2.me/submissions/29ee0d3d-f0c4-46e5-a0cb-30eac67e51ee

import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_d7.hex_da.Thm_Kyprianou_Ch07_finiteMeanContinuousTimeLevyStrongLaw
import Theorems.hex_44.hex_6c.Thm_Kyprianou_Ch07_ruinIntegratedTailAsymptotic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology
open Filter Set
open MeasureTheory Filter
open scoped NNReal ENNReal
open scoped NNReal ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set
open Classical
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
      (fun x : Real => (Pi (Set.Ioi x)).toReal) (-(alpha + 1)))
    (hRect : ∀ x a z : ℝ, 0 < x → 0 < a → 0 < z →
      (P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w ∧
        a < Kyprianou.Ch05.passageOvershoot X (fun _ => ⊤) x w ∧
        z < -Xleft (Kyprianou.Ch05.passageFiniteTime X (fun _ => ⊤) x w) w}).toReal =
      ((1 - (P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w}).toReal) /
        |∫ w, X 1 w ∂P|) * ∫ y : ℝ in Ioi (x+a+z), (Pi (Ioi y)).toReal) :
    let lifetime : Omega → WithTop NNReal := fun _ => ⊤
    let ruin : Real → Set Omega := fun x =>
      {omega | Kyprianou.Ch05.PassageFinite X lifetime x omega}
    let overshoot : Real → Omega → Real := fun x omega =>
      Kyprianou.Ch05.passageOvershoot X lifetime x omega
    let prejump : Real → Omega → Real := fun x omega =>
      Xleft (Kyprianou.Ch05.passageFiniteTime X lifetime x omega) omega
    let integratedTail : Real → Real := fun x =>
      ∫ y : Real in Set.Ioi x, (Pi (Set.Ioi y)).toReal ∂volume
    ∀ u v : Real, 0 < u → 0 < v →
       Tendsto (fun x : Real =>
         (P {omega | omega ∈ ruin x ∧
             u < overshoot x omega / (x / alpha) ∧
             v < (-prejump x omega) / (x / alpha)}).toReal /
           (P (ruin x)).toReal)
         atTop (nhds ((1 + (u + v) / alpha) ^ (-alpha))) := by
  have monotoneRegularVariationDyadicMajorantV1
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

  have monotoneRegularVariationIntegratedTailV1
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


  have levyJumpRegularVariationIntegratedTailV1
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



  have jointScaledIntegratedTailRatioLimitV1
      (I R C J : Real → Real) (alpha u v mu : Real)
      (ha : 0 < alpha) (hu : 0 < u) (hv : 0 < v) (hm : 0 < mu)
      (hI : Kyprianou.Ch05.RegularlyVaryingAtInfinity I (-alpha))
      (hR : Tendsto (fun x : Real => R x / I x) atTop (nhds (1/mu)))
      (hC : Tendsto C atTop (nhds (1/mu)))
      (hJ : ∀ᶠ x : Real in atTop, J x = C x * I (x+u*(x/alpha)+v*(x/alpha))) :
      Tendsto (fun x : Real => J x/R x) atTop (nhds ((1+(u+v)/alpha)^(-alpha))) := by
    let s := 1+(u+v)/alpha
    have hs : 0 < s := by dsimp [s]; positivity
    have hNorm : 0 < 1/mu := div_pos zero_lt_one hm
    have hscale := hI.2 s hs
    have hmixed := (hC.mul hscale).div hR hNorm.ne'
    have hc : (1/mu) * s^(-alpha) / (1/mu) = s^(-alpha) := by
      field_simp [hm.ne']
    rw [hc] at hmixed
    refine hmixed.congr' ?_
    filter_upwards [hJ,eventually_gt_atTop (0:Real)] with x hx hxp
    rw [hx]
    have he : x+u*(x/alpha)+v*(x/alpha) = s*x := by
      dsimp [s]
      ring
    rw [he]
    change C x * (I (s*x) / I x) / (R x / I x) = C x * I (s*x) / R x
    by_cases hr : R x = 0
    · simp [hr]
    · field_simp [(hI.1 x hxp).ne',hr]


  have conditionalSourceRuinJointLimitV1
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
        (fun x : Real => (Pi (Set.Ioi x)).toReal) (-(alpha + 1)))
      (C : Real → Real) (hC : Tendsto C atTop (nhds (1 / |∫ w, X 1 w ∂P|)))
      (hAsym : Tendsto (fun x : Real =>
        (P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w}).toReal /
          (∫ y : Real in Set.Ioi x, (Pi (Set.Ioi y)).toReal ∂volume))
        atTop (nhds (1 / |∫ w, X 1 w ∂P|)))
      (hKernel : ∀ u v : Real, 0 < u → 0 < v →
        ∀ᶠ x : Real in atTop,
          (P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w ∧
            u < Kyprianou.Ch05.passageOvershoot X (fun _ => ⊤) x w / (x/alpha) ∧
            v < (-Xleft (Kyprianou.Ch05.passageFiniteTime X (fun _ => ⊤) x w) w) / (x/alpha)}).toReal =
              C x * (∫ y : Real in Set.Ioi (x+u*(x/alpha)+v*(x/alpha)),
                (Pi (Set.Ioi y)).toReal ∂volume))
      :
      let lifetime : Omega → WithTop NNReal := fun _ => ⊤
      let ruin : Real → Set Omega := fun x =>
        {omega | Kyprianou.Ch05.PassageFinite X lifetime x omega}
      let overshoot : Real → Omega → Real := fun x omega =>
        Kyprianou.Ch05.passageOvershoot X lifetime x omega
      let prejump : Real → Omega → Real := fun x omega =>
        Xleft (Kyprianou.Ch05.passageFiniteTime X lifetime x omega) omega
      let integratedTail : Real → Real := fun x =>
        ∫ y : Real in Set.Ioi x, (Pi (Set.Ioi y)).toReal ∂volume
      ∀ u v : Real, 0 < u → 0 < v →
         Tendsto (fun x : Real =>
           (P {omega | omega ∈ ruin x ∧
               u < overshoot x omega / (x / alpha) ∧
               v < (-prejump x omega) / (x / alpha)}).toReal /
             (P (ruin x)).toReal)
           atTop (nhds ((1 + (u + v) / alpha) ^ (-alpha))) := by
    dsimp only
    intro u v hu hv
    have hMp : 0 < |∫ w, X 1 w ∂P| := abs_pos.mpr hMeanNegative.ne
    exact jointScaledIntegratedTailRatioLimitV1 _ _ C _ alpha u v _ hAlpha hu hv hMp
      (levyJumpRegularVariationIntegratedTailV1 Pi alpha hAlpha hRegularTail)
      hAsym hC (hKernel u v hu hv)

  have unkilledPassageFiniteIffPositiveTimeExceedanceV1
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

  have exercise73AllTimeSupremumObservableV1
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


  have negativeMeanAllTimeMaximumRuinAndLaplaceV1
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
  let R (x : ℝ) := (P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w}).toReal
  let m := |∫ w, X 1 w ∂P|
  obtain ⟨H,hm,_,hH,_⟩ := negativeMeanAllTimeMaximumRuinAndLaplaceV1 P X hX hMeanFinite hMeanNegative
  let M := P.map H
  have hProb : IsProbabilityMeasure M := Measure.isProbabilityMeasure_map hm.aemeasurable
  letI := hProb
  have hc := (ENNReal.tendsto_toReal (measure_ne_top M univ)).comp (tendsto_measure_Iic_atTop M)
  change Tendsto (fun x : ℝ => (M (Iic x)).toReal) atTop (𝓝 (M univ).toReal) at hc
  rw [measure_univ,ENNReal.toReal_one] at hc
  have hR : Tendsto R atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => 1 - (M (Iic x)).toReal) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hc
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    dsimp only [R]
    rw [← hH x hx]
    change 1 - (M (Iic x)).toReal = (P (H ⁻¹' Ioi x)).toReal
    rw [← Measure.map_apply hm measurableSet_Ioi]
    change 1 - (M (Iic x)).toReal = (M (Ioi x)).toReal
    rw [← compl_Iic,measure_compl measurableSet_Iic (measure_ne_top M _),
      measure_univ,ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top,ENNReal.toReal_one]
  have hC : Tendsto (fun x : ℝ => (1-R x)/m) atTop (𝓝 (1/m)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hR).div_const m
  have hh := Kyprianou.Ch07.ruinIntegratedTailAsymptotic P X Xleft b sigma2 Pi alpha hX hTriplet hSpectralPositive hLeft hAlpha hMeanFinite hMeanNegative hRegularTail
  apply conditionalSourceRuinJointLimitV1 P X Xleft b sigma2 Pi alpha hX hTriplet hSpectralPositive hLeft hAlpha hMeanFinite hMeanNegative hRegularTail _ hC hh
  intro u v hu hv
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hd : 0 < x/alpha := div_pos hx hAlpha
  have h := hRect x (u*(x/alpha)) (v*(x/alpha)) hx (mul_pos hu hd) (mul_pos hv hd)
  simpa only [lt_div_iff₀ hd,R,m] using h
