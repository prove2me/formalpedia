-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.realLevyExponentialTimeTruncatedMomentV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:59:20.379524+00:00
-- url     : https://prove2.me/submissions/0156a8ab-32eb-42ee-b82a-05e4a440cfe5

import Theorems.hex_04.hex_47.Thm_Kyprianou_Ch06_WorkerA_realLevyTripletExists
import Theorems.hex_88.hex_fe.Thm_LevyFoundations_leanlevy_chat16_norm_compensated_integrand_le
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (p : Real)
    (psi : Real → Complex)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        Complex.exp (Complex.I *
          (↑(theta * X t omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * psi theta)) :
    (∫⁻ r in Ioi (0 : Real), ∫⁻ w,
      ENNReal.ofReal (Real.exp (-p*r)/r * min 1 (r + |X r.toNNReal w|))
      ∂P ∂volume) < ⊤ := by
  obtain ⟨b,sig,nu,hnu0,hnu,hcomp,hchar⟩ := WorkerA.realLevyTripletExists P X hX
  let m (x : Real) := min 1 (x^2)
  have hm0 (x : Real) : 0 ≤ m x := le_min zero_le_one (sq_nonneg _)
  have hm : Integrable m nu := by
    refine ⟨(show Measurable m by unfold m; fun_prop).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (hm0 _)]
    exact hnu
  let L := ∫ x, m x ∂nu
  have hL : 0 ≤ L := integral_nonneg hm0
  let G (u x : Real) := Complex.exp (Complex.I * (↑(u*x) : Complex)) - 1 -
    (if |x| < 1 then Complex.I * (↑(u*x) : Complex) else 0)
  have hG (u x : Real) : ‖G u x‖ ≤ (2+3*u^2)*m x := by
    have hh := LevyFoundations.leanlevy_chat16_norm_compensated_integrand_le u x
    have he : LevyFoundations.compensatedIntegrand u x = G u x := by
      unfold LevyFoundations.compensatedIntegrand G
      push_cast
      split_ifs <;> ring
    rwa [he] at hh
  have hGi (u : Real) : ‖∫ x, G u x ∂nu‖ ≤ (2+3*u^2)*L := by
    calc
      _ ≤ ∫ x, ‖G u x‖ ∂nu := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (2+3*u^2)*m x ∂nu :=
        integral_mono_ae (hcomp u).norm (hm.const_mul _) (Eventually.of_forall (hG u))
      _ = _ := by rw [integral_const_mul]
  let Q (u : Real) := Complex.I * (↑(b*u) : Complex) -
    (↑((sig : Real)*u^2/2 : Real) : Complex) + ∫ x, G u x ∂nu
  let C := |b| + (sig : Real)+3*L+1
  have hC : 0 < C := by dsimp [C]; linarith [abs_nonneg b,sig.2]
  have hQ (u : Real) : ‖Q u‖ ≤ C*(1+u^2) := by
    have hu : |u| ≤ 1+u^2 := by nlinarith [sq_nonneg (|u| - 1),sq_abs u]
    have hs : 0 ≤ (sig : Real)*u^2/2 := by positivity
    calc
      _ ≤ ‖Complex.I * (↑(b*u) : Complex) - (↑((sig : Real)*u^2/2 : Real) : Complex)‖ +
          ‖∫ x, G u x ∂nu‖ := norm_add_le _ _
      _ ≤ ‖Complex.I * (↑(b*u) : Complex)‖ + ‖(↑((sig : Real)*u^2/2 : Real) : Complex)‖ +
          (2+3*u^2)*L := add_le_add (norm_sub_le _ _) (hGi u)
      _ = |b| * |u|+(sig : Real)*u^2/2+(2+3*u^2)*L := by
        simp [norm_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hs]
      _ ≤ C*(1+u^2) := by
        dsimp [C]
        have hb := mul_le_mul_of_nonneg_left hu (abs_nonneg b)
        nlinarith [sq_nonneg u,mul_nonneg sig.2 (sq_nonneg u)]
  let mu (r : Real) := P.map (X r.toNNReal)
  have hprob (r : Real) : IsProbabilityMeasure (mu r) :=
    Measure.isProbabilityMeasure_map (hX.1 _).aemeasurable
  have hcf (r : Real) (hr : 0 < r) (u : Real) :
      charFun (mu r) u = Complex.exp ((r : Complex)*Q u) := by
    rw [charFun_apply_real,show mu r = P.map (X r.toNNReal) from rfl,
      integral_map (hX.1 _).aemeasurable (by fun_prop)]
    have he : (fun w => Complex.exp ((u : Complex)*(X r.toNNReal w : Complex)*Complex.I)) =
        fun w => Complex.exp (Complex.I*(↑(u*X r.toNNReal w) : Complex)) := by
      funext w
      push_cast
      congr 1
      ring
    rw [he,hchar,Real.coe_toNNReal _ hr.le]
  have hdiff (r : Real) (hr : 0 < r) (u : Real) :
      ‖(1 : Complex)-charFun (mu r) u‖ ≤ 2*r*C*(1+u^2) := by
    haveI := hprob r
    have hnorm : ‖(r : Complex)*Q u‖ ≤ r*C*(1+u^2) := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hQ u) hr.le
    by_cases h : ‖(r : Complex)*Q u‖ ≤ 1
    · rw [hcf r hr u,norm_sub_rev]
      exact (Complex.norm_exp_sub_one_le h).trans (by nlinarith)
    · have hh : ‖(1 : Complex)-charFun (mu r) u‖ ≤ 2 := norm_one_sub_charFun_le_two
      exact hh.trans (by nlinarith)
  have htail (r a : Real) (hr : 0 < r) (ha : 0 < a) :
      P {w | a < |X r.toNNReal w|} ≤ ENNReal.ofReal (4*r*C*(1+(2*a⁻¹)^2)) := by
    haveI := hprob r
    let U := 2*a⁻¹
    have hU : 0 < U := by dsimp [U]; positivity
    have hb : ‖∫ u in (-2*a⁻¹)..(2*a⁻¹), (1 : Complex)-charFun (mu r) u‖ ≤
        (2*r*C*(1+U^2))*(2*U) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := -U) (b := U) (C := 2*r*C*(1+U^2))
        (f := fun u => (1 : Complex)-charFun (mu r) u) (by
          intro u hu
          rw [uIoc_of_le (by linarith)] at hu
          have hu' : u^2 ≤ U^2 := by
            have huv := hu.1
            have huw := hu.2
            nlinarith [mul_nonneg (sub_nonneg.mpr huw) (show 0 ≤ u+U by linarith)]
          exact (hdiff r hr u).trans (by gcongr))
      have he : |U - -U| = 2*U := by rw [abs_of_nonneg (by linarith)]; ring
      rw [he] at h
      simpa [U,neg_mul] using h
    have h := measureReal_abs_gt_le_integral_charFun (μ := mu r) ha
    have hrb : (mu r).real {x | a < |x|} ≤ 4*r*C*(1+U^2) := by
      calc
        _ ≤ 2⁻¹*a*‖∫ u in (-2*a⁻¹)..(2*a⁻¹), (1 : Complex)-charFun (mu r) u‖ := h
        _ ≤ 2⁻¹*a*((2*r*C*(1+U^2))*(2*U)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by dsimp [U]; field_simp; ring
    have hmap : mu r {x | a < |x|} = P {w | a < |X r.toNNReal w|} := by
      exact Measure.map_apply (hX.1 _) (measurableSet_lt measurable_const
        (continuous_abs.measurable))
    rw [measureReal_def,hmap] at hrb
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal hrb
  let H (r : Real) := ∫⁻ w, ENNReal.ofReal (Real.exp (-p*r)/r *
    min 1 (r + |X r.toNNReal w|)) ∂P
  have hH (r : Real) (hr : 0 < r) (hr1 : r ≤ 1) :
      H r ≤ ENNReal.ofReal ((2+20*C)*r^(-3/4 : Real)) := by
    let a := r^(1/4 : Real)
    have ha : 0 < a := Real.rpow_pos_of_pos hr _
    have ha1 : a ≤ 1 := by
      have hh := Real.rpow_le_rpow_of_exponent_ge hr hr1 (show (0:Real) ≤ 1/4 by norm_num)
      simpa [a] using hh
    have ha4 : a^4 = r := by
      dsimp [a]
      rw [← Real.rpow_natCast,← Real.rpow_mul hr.le]
      norm_num
    have ha2 : a^2 ≤ a := by nlinarith
    have hra : r ≤ a := by
      rw [← ha4]
      calc a^4 = (a^2)^2 := by ring
        _ ≤ a^2 := by nlinarith [sq_nonneg a,mul_le_mul_of_nonneg_right ha2 ha.le]
        _ ≤ a := ha2
    let S : Set Omega := {w | a < |X r.toNNReal w|}
    have hS : MeasurableSet S := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hX.1 _))
    let d := Real.exp (-p*r)/r
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hmass : (∫⁻ w, ENNReal.ofReal (min 1 (r + |X r.toNNReal w|)) ∂P) ≤
        ENNReal.ofReal (r+a)+P S := by
      calc
        _ ≤ ∫⁻ w, ENNReal.ofReal (r+a)+S.indicator (fun _ => (1:ENNReal)) w ∂P := by
          apply lintegral_mono
          intro w
          change ENNReal.ofReal (min 1 (r + |X r.toNNReal w|)) ≤
            ENNReal.ofReal (r+a) + S.indicator (fun _ => (1 : ENNReal)) w
          by_cases hw : w ∈ S
          · rw [Set.indicator_of_mem hw]
            exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (by simp)
          · rw [Set.indicator_of_notMem hw,add_zero]
            apply ENNReal.ofReal_le_ofReal
            exact (min_le_right _ _).trans (add_le_add_right (le_of_not_gt hw) _)
        _ = _ := by
          rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
            lintegral_indicator hS,lintegral_const,Measure.restrict_apply_univ,one_mul]
    have hB : r+a+4*r*C*(1+(2*a⁻¹)^2) ≤ (2+20*C)*a := by
      have hrel : r*(1+(2*a⁻¹)^2) = r+4*a^2 := by
        rw [← ha4]
        field_simp
        ring
      have hle : r*(1+(2*a⁻¹)^2) ≤ 5*a := by rw [hrel]; linarith
      nlinarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ 4*C by positivity)]
    have hdle : d ≤ 1/r := by
      apply div_le_div_of_nonneg_right _ hr.le
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hker : H r = ENNReal.ofReal d *
        ∫⁻ w, ENNReal.ofReal (min 1 (r + |X r.toNNReal w|)) ∂P := by
      unfold H
      simp_rw [← show d = Real.exp (-p*r)/r from rfl,ENNReal.ofReal_mul hd]
      exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
        (show Measurable (fun w => min 1 (r + |X r.toNNReal w|)) by
          have hx := hX.1 r.toNNReal
          fun_prop))
    rw [hker]
    calc
      _ ≤ ENNReal.ofReal d*(ENNReal.ofReal (r+a)+P S) := mul_le_mul le_rfl hmass bot_le bot_le
      _ ≤ ENNReal.ofReal d*(ENNReal.ofReal (r+a)+ENNReal.ofReal (4*r*C*(1+(2*a⁻¹)^2))) :=
        mul_le_mul le_rfl (add_le_add_right (htail r a hr ha) _) bot_le bot_le
      _ = ENNReal.ofReal (d*(r+a+4*r*C*(1+(2*a⁻¹)^2))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul hd]
      _ ≤ ENNReal.ofReal ((1/r)*((2+20*C)*a)) := ENNReal.ofReal_le_ofReal (by gcongr)
      _ = _ := by
        have he : a/r = r^(-3/4 : Real) := by
          dsimp [a]
          rw [show (-3/4 : Real) = 1/4-1 by norm_num,Real.rpow_sub hr,Real.rpow_one]
        rw [← he]
        congr 1
        ring
  have hHlarge (r : Real) (hr : 1 < r) : H r ≤ ENNReal.ofReal (Real.exp (-p*r)) := by
    have hr0 : 0 < r := by linarith
    have hd : Real.exp (-p*r)/r ≤ Real.exp (-p*r) := by
      apply div_le_self (Real.exp_pos _).le hr.le
    calc
      _ ≤ ∫⁻ _ : Omega, ENNReal.ofReal (Real.exp (-p*r)) ∂P := by
        apply lintegral_mono
        intro w
        exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right (by positivity)
          (min_le_left _ _)).trans hd)
      _ = _ := by simp
  have hfinSmall : (∫⁻ r in Ioc (0:Real) 1, H r ∂volume) < ⊤ := by
    have hi : IntegrableOn (fun r : Real => (2+20*C)*r^(-3/4 : Real)) (Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (show (-1:Real) < -3/4 by norm_num)).const_mul _).1
    have hbound : (∫⁻ r in Ioc (0:Real) 1, H r ∂volume) ≤
        ∫⁻ r in Ioc (0:Real) 1, ENNReal.ofReal ((2+20*C)*r^(-3/4 : Real)) ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
      exact hH r hr.1 hr.2
    exact lt_of_le_of_lt hbound (by
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (by filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
            exact mul_nonneg (by positivity) (Real.rpow_nonneg hr.1.le _))]
      exact ENNReal.ofReal_lt_top)
  have hfinLarge : (∫⁻ r in Ioi (1:Real), H r ∂volume) < ⊤ := by
    have hi := integrableOn_exp_mul_Ioi (a := -p) (neg_neg_of_pos hp) 1
    have hbound : (∫⁻ r in Ioi (1:Real), H r ∂volume) ≤
        ∫⁻ r in Ioi (1:Real), ENNReal.ofReal (Real.exp (-p*r)) ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
      exact hHlarge r hr
    exact lt_of_le_of_lt hbound (by
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun r => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_lt_top)
  change (∫⁻ r in Ioi (0:Real), H r ∂volume) < ⊤
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:Real) ≤ 1 by norm_num),
    Measure.restrict_union (by
      rw [Set.disjoint_left]
      intro r hr hs
      exact not_lt_of_ge hr.2 hs) measurableSet_Ioi,lintegral_add_measure]
  exact ENNReal.add_lt_top.mpr ⟨hfinSmall,hfinLarge⟩
