-- Prove2me | solution 1 for Kyprianou.Ch06.stableStrictUpwardPassageTransform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:11:56.402137+00:00
-- url     : https://prove2.me/submissions/df1d45cf-cfbe-4b95-ba17-e80173a7bcf5

import Theorems.hex_62.hex_b2.Thm_Kyprianou_Ch06_strictUpperEntranceAEMeasurable
import Theorems.hex_1d.hex_d4.Thm_Kyprianou_Ch03_upwardFirstPassageLaplaceTransform
import Theorems.hex_88.hex_c0.Thm_Kyprianou_Ch06_Bridges_entranceEqualsShiftedHitting
import Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_spectrallyNegativeSourceToAvram
import Theorems.hex_8e.hex_cb.Thm_AvramDividend_Classical_levy_positive_root_true_exp_clock_supremum_full_law_ws01d
import Theorems.hex_20.hex_dd.Thm_AvramDividend_Classical_runningSup_continuous_actual
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Theorems.hex_ec.hex_fe.Thm_AvramDividend_Classical_levy_runningSup_joint_time_path_measurable
import Theorems.hex_b9.hex_1d.Thm_Kyprianou_Ch06_gammaRealMomentGeneratingFunction
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06 AvramDividend.Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
theorem solution
    {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (alpha : ℝ) (ha : 0 < alpha)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : ℝ), 0 ≤ lambda →
      (∫ w, Real.exp (lambda * X t w) ∂P) =
        Real.exp ((t : ℝ) * lambda ^ alpha))
    (b : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hneg : nu (Ici (0 : ℝ)) = 0)
    (q x : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) :
    (∫ w, let tau := firstEntranceTime X 0 (Ioi x) w
      if tau = ⊤ then (0:ℝ) else Real.exp (-q * (((tau.untopD 0 : NNReal):ℝ))) ∂P)
      = Real.exp (-x * q^(1/alpha)) := by
  let Y : NNReal → NullMeasurableSpace Omega P → ℝ := fun t w => X t w
  let _ : IsProbabilityMeasure P.completion := ⟨show P univ = 1 from measure_univ⟩
  have hId : @Measurable (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) := fun _ hs => hs.nullMeasurableSet
  have hmap : @Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) P.completion = P := by
    ext A hA
    rw [Measure.map_apply hId hA]
    rfl
  have hY : IsRealLevyProcess P.completion Y := by
    refine ⟨fun t _ hs => ((hX.1 t) hs).nullMeasurableSet, hX.2.1, ?_, hX.2.2.2.1, hX.2.2.2.2⟩
    intro s t
    have hm (f : Omega → ℝ) (hf : Measurable f) :
        P.completion.map (fun w : NullMeasurableSpace Omega P => f w) = P.map f := by
      ext A hA
      have hfc : Measurable (fun w : NullMeasurableSpace Omega P => f w) :=
        fun _ hs => (hf hs).nullMeasurableSet
      rw [Measure.map_apply hfc hA, Measure.map_apply hf hA]
      rfl
    change P.completion.map (fun w : NullMeasurableSpace Omega P => X (s+t) w - X s w) =
      P.completion.map (fun w : NullMeasurableSpace Omega P => X t w)
    exact (hm (fun w : Omega => X (s+t) w - X s w)
      ((hX.1 (s+t)).sub (hX.1 s))).trans
      ((hX.2.2.1 s t).trans (hm (X t) (hX.1 t)).symm)
  have hYC : IsLevyKhintchineTriplet P.completion Y b sigma2 nu := by
    refine ⟨hTriplet.1, hTriplet.2.1, hTriplet.2.2.1, ?_⟩
    intro t theta
    have ht := hX.1 t
    have hm : Measurable (fun w : Omega =>
        Complex.exp (Complex.I * (↑(theta * X t w) : ℂ))) := by
      fun_prop
    have hi := integral_map hId.aemeasurable
      (show AEStronglyMeasurable (fun w : Omega =>
        Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)))
        (@Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
          (fun w => w) P.completion) from
          hm.aestronglyMeasurable)
    rw [hmap] at hi
    change (∫ w : NullMeasurableSpace Omega P,
      Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P.completion) = _
    rw [← hi]
    exact hTriplet.2.2.2 t theta
  obtain ⟨F,L,hEq,hb,hSig,hNu⟩ :=
    Kyprianou.Ch06.Bridges.spectrallyNegativeSourceToAvram
      P.completion Y b sigma2 nu hY hYC hneg
  have hpsi (r : ℝ) (hr : 0 ≤ r) : L.ψ r = r^alpha := by
    have he := (L.laplace 1 r hr).2
    have hm : Measurable (fun w : Omega => Real.exp (r * X 1 w)) :=
      measurable_const.mul (hX.1 1) |>.exp
    have hi := integral_map hId.aemeasurable
      (show AEStronglyMeasurable (fun w : Omega => Real.exp (r * X 1 w))
        (@Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
          (fun w => w) P.completion) from hmap ▸ hm.aestronglyMeasurable)
    rw [hmap] at hi
    have heq : (∫ w, Real.exp (r * L.X 1 w) ∂P.completion) =
        ∫ w : Omega, Real.exp (r * X 1 w) ∂P := by
      rw [hi]
      apply integral_congr_ae
      filter_upwards [hEq] with w hw
      change Real.exp (r * L.X 1 w) = Real.exp (r * Y 1 w)
      rw [hw 1]
    rw [heq,hStable 1 r hr] at he
    have h := Real.exp_injective he
    simpa [SpectrallyNegativeLevy.ψ] using h.symm
  have hNot : ¬ (∀ᵐ w ∂P.completion, Antitone (fun t : NNReal => L.X t w)) := by
    intro hn
    have hle : ∀ᵐ w ∂P.completion, Real.exp (1 * L.X 1 w) ≤ 1 := by
      have h0 : ∀ᵐ w : NullMeasurableSpace Omega P ∂P.completion, X 0 w = 0 := hX.2.1
      filter_upwards [hn,hEq,h0] with w hw he h0w
      apply Real.exp_le_one_iff.mpr
      have hh := hw (show (0:NNReal) ≤ 1 by norm_num)
      change L.X 1 w ≤ L.X 0 w at hh
      rw [he 0] at hh
      change L.X 1 w ≤ X 0 w at hh
      rw [h0w] at hh
      simpa using hh
    have hi := (L.laplace 1 1 zero_le_one).1
    have hbound := integral_mono_ae hi (integrable_const (1:ℝ)) hle
    rw [(L.laplace 1 1 zero_le_one).2] at hbound
    change Real.exp ((1:ℝ)*L.ψ 1) ≤ _ at hbound
    rw [hpsi 1 zero_le_one] at hbound
    simp at hbound
    norm_num at hbound
  obtain ⟨phi,hphi,hroot,hmax,hpass⟩ :=
    Kyprianou.Ch03.upwardFirstPassageLaplaceTransform P.completion F L hNot q hq
  have hr : phi = q^(1/alpha) := by
    rw [hpsi phi hphi] at hroot
    rw [← hroot,← Real.rpow_mul hphi,show alpha*(1/alpha)=1 by field_simp,Real.rpow_one]
  let tau := Kyprianou.Ch03.firstHittingTime L.X (Ioi x)
  have hfin (w : NullMeasurableSpace Omega P) (hw : tau w != ⊤) :
      tau w = (((tau w).untopD (0:NNReal) : NNReal):WithTop NNReal) := by
    cases h : tau w with
    | top => simp [h] at hw
    | coe t => rfl
  have he := hpass x hx (fun w => (tau w).untopD 0) hfin
  rw [hr] at he
  let f (w : Omega) := let t := firstEntranceTime X 0 (Ioi x) w
    if t = ⊤ then (0:ℝ) else Real.exp (-q * (((t.untopD 0 : NNReal):ℝ)))
  have hfm : AEMeasurable f P := by
    have ht := strictUpperEntranceAEMeasurable P X hX x
    let tm := ht.mk (firstEntranceTime X 0 (Ioi x))
    have hm : Measurable (fun w : Omega => if tm w = ⊤ then (0:ℝ) else
        Real.exp (-q * (((tm w).untopD 0 : NNReal):ℝ))) :=
      Measurable.ite (ht.measurable_mk (measurableSet_singleton ⊤)) measurable_const
        ((measurable_const.mul (NNReal.continuous_coe.measurable.comp
          (ht.measurable_mk.untopD 0))).exp)
    refine hm.aemeasurable.congr ?_
    filter_upwards [ht.ae_eq_mk] with w hw
    simp only [f,tm,← hw]
  have hi := integral_map hId.aemeasurable
      (show AEStronglyMeasurable f
        (@Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
          (fun w => w) P.completion) by rw [hmap]; exact hfm.aestronglyMeasurable)
  rw [hmap] at hi
  change (∫ w, f w ∂P) = _
  rw [hi]
  have hEqPass : ∀ᵐ w : NullMeasurableSpace Omega P ∂P.completion,
      firstEntranceTime X 0 (Ioi x) w = tau w := by
    filter_upwards [hEq] with w hw
    have hpath : (fun t => L.X t w) = fun t => X t w := funext hw
    have hhit := Kyprianou.Ch06.Bridges.entranceEqualsShiftedHitting L.X 0 (Ioi x) w
    unfold firstEntranceTime at hhit ⊢
    simp only [zero_add] at hhit ⊢
    have hw' : ∀ t, L.X t w = X t w := hw
    simpa only [hw'] using hhit
  have hfeq : (fun w : NullMeasurableSpace Omega P => f w) =ᵐ[P.completion]
      (fun w => if tau w = ⊤ then (0:ℝ) else Real.exp (-q*(((tau w).untopD 0 : NNReal):ℝ))) := by
    filter_upwards [hEqPass] with w hw
    change firstEntranceTime X 0 (Ioi x) w = tau w at hw
    simp only [f,hw]
  rw [integral_congr_ae hfeq]
  simpa [tau,mul_comm] using he
