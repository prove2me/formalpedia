-- Prove2me | solution 1 for Kyprianou.Ch06.snUBVLowerRegularityClockDecay
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:58:08.743435+00:00
-- url     : https://prove2.me/submissions/2e92ca54-651b-4b4a-8614-50016acaf1f8

import Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_spectrallyNegativeSourceToAvram
import Theorems.hex_45.hex_02.Thm_AvramDividend_Classical_ae_rogozin_negative_slopes_of_unbounded_variation
import Theorems.hex_ae.hex_09.Thm_AvramDividend_Classical_levy_running_infimum_joint_time_path_measurable
import Theorems.hex_3b.hex_ff.Thm_AvramDividend_Classical_levy_path_bddBelow_finite_horizon
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 AvramDividend.Classical Set ProbabilityTheory
theorem solution
    {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (psi : NNReal → Real) (Phi : NNReal → NNReal)
    (kill drift : NNReal) (ladderJump : Measure NNReal)
    (e : Omega → NNReal) (q : Real)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Set.Ioi 0) = 0)
    (hUnboundedVariation : ¬ (sigma2 = 0 ∧
      (∫⁻ y in {y : Real | |y| < 1},
        ENNReal.ofReal |y| ∂nu) < ⊤))
    (hLaplace : ∀ (t lambda : NNReal),
      (∫ omega,
        Real.exp ((lambda : Real) * X t omega) ∂P) =
          Real.exp ((t : Real) * psi lambda))
    (hRightInverse : ∀ a : NNReal,
      psi (Phi a) = (a : Real))
    (hLadderMeasure : ladderJump {0} = 0 ∧
      (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real))
        ∂ladderJump) < ⊤)
    (hLadderExponent : ∀ a : NNReal,
      (Phi a : Real) = (kill : Real) +
        (drift : Real) * (a : Real) +
        (∫⁻ y : NNReal,
          ENNReal.ofReal
            (1 - Real.exp (-(a : Real) * (y : Real)))
          ∂ladderJump).toReal)
    (hPassageTransform : ∀ (a x : NNReal),
      (∫ omega,
        if firstEntranceTime X 0 (Set.Ioi (x : Real)) omega = ⊤
        then (0 : Real)
        else Real.exp (-(a : Real) *
          (↑((firstEntranceTime X 0
             (Set.Ioi (x : Real)) omega).untopD 0) : Real)) ∂P) =
        Real.exp (-(x : Real) * (Phi a : Real)))
    (hq : 0 < q)
    (hExpMeas : Measurable e)
    (hExp : ∀ t : NNReal,
      P {omega | t < e omega} =
        ENNReal.ofReal (Real.exp (-q * (t : Real))))
    (hIndependent : ∀ (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {omega | e omega ∈ B ∧
        (∀ i : Fin k, X (times i) omega ∈ A i)} =
        P {omega | e omega ∈ B} *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    IsRegularFor P X 0 (Set.Iio 0) ∧
    Tendsto (fun theta : Real =>
      ∫ omega,
        Real.exp (theta *
          sInf ((fun s : NNReal => X s omega) ''
            Set.Icc 0 (e omega))) ∂P)
      atTop (nhds 0) := by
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
  have hneg : nu (Ici 0) = 0 := by
    have hu : Ici (0 : ℝ) = Ioi 0 ∪ {0} := by
      ext y
      simp [le_iff_lt_or_eq, eq_comm]
    rw [hu]
    apply le_antisymm _ bot_le
    calc
      nu (Ioi 0 ∪ {0}) ≤ nu (Ioi 0) + nu {0} := measure_union_le _ _
      _ = 0 := by rw [hNoPositiveJumps, hTriplet.1, add_zero]
  obtain ⟨F,L,hEq,hb,hSig,hNu⟩ :=
    Kyprianou.Ch06.Bridges.spectrallyNegativeSourceToAvram P.completion Y b sigma2 nu hY hYC hneg
  have hBV : ¬ L.BoundedVariation := by
    intro h
    apply hUnboundedVariation
    have hs : {y : ℝ | |y| < 1} =ᵐ[nu] Ioo (-1) 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hneg] with y hy
      have hy' : y < 0 := lt_of_not_ge hy
      apply propext
      change |y| < 1 ↔ -1 < y ∧ y < 0
      rw [abs_lt]
      simp [hy', hy'.trans zero_lt_one]
    refine ⟨?_, ?_⟩
    · rw [h.1, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hSig
      exact_mod_cast hSig.symm
    · rw [Measure.restrict_congr_set hs]
      simpa [hNu] using h.2
  have hsl := ae_rogozin_negative_slopes_of_unbounded_variation L hBV
  have hnear : ∀ᵐ w ∂P, ∀ δ : NNReal, 0 < δ →
      ∃ t : NNReal, 0 < t ∧ t < δ ∧ X t w < 0 := by
    change ∀ᵐ w ∂P.completion, _
    filter_upwards [hsl,hEq] with w hw hew
    intro δ hδ
    have hev : ∀ᶠ t : NNReal in nhdsWithin 0 (Ioi 0), 0 < t ∧ t < δ :=
      eventually_mem_nhdsWithin.and
        (nhdsWithin_le_nhds (eventually_lt_nhds hδ))
    obtain ⟨t,ht,hL⟩ := ((hw 0).and_eventually hev).exists
    exact ⟨t,hL.1,hL.2, by simpa [hew t, Y] using ht⟩
  have hzero : ∀ᵐ w ∂P, firstEntranceTime X 0 (Iio 0) w = 0 := by
    filter_upwards [hnear] with w hw
    apply le_antisymm _ bot_le
    by_contra! hbad
    have hlt : ∃ δ : NNReal, 0 < δ ∧
        (δ : WithTop NNReal) < firstEntranceTime X 0 (Iio 0) w := by
      by_cases ht : firstEntranceTime X 0 (Iio 0) w = ⊤
      · exact ⟨1, by norm_num, by simp [ht]⟩
      · lift firstEntranceTime X 0 (Iio 0) w to NNReal using ht with z hz
        obtain ⟨δ,hδ,hδz⟩ := exists_between (show (0 : NNReal) < z by
          change (0 : WithTop NNReal) < (z : WithTop NNReal) at hbad
          exact_mod_cast hbad)
        exact ⟨δ,hδ,by exact_mod_cast hδz⟩
    obtain ⟨δ,hδ,hδtau⟩ := hlt
    obtain ⟨t,ht,htδ,hx⟩ := hw δ hδ
    have hle : firstEntranceTime X 0 (Iio 0) w ≤ (t : WithTop NNReal) := by
      apply sInf_le
      exact ⟨t,⟨ht,by simpa using hx⟩,rfl⟩
    exact (not_lt_of_ge hle) ((show (t : WithTop NNReal) < δ by exact_mod_cast htδ).trans hδtau)
  refine ⟨?_, ?_⟩
  · unfold IsRegularFor
    have hs : {w | firstEntranceTime X 0 (Iio 0) w = 0} =ᵐ[P] univ := by
      filter_upwards [hzero] with w hw
      change (firstEntranceTime X 0 (Iio 0) w = 0) = True
      simp [hw]
    rw [measure_congr hs, measure_univ]
  let I : Omega → ℝ := fun w => sInf ((fun t : NNReal => X t w) '' Icc 0 (e w))
  have hIeq : ∀ᵐ w ∂P.completion,
      I w = sInf {y : ℝ | ∃ t : NNReal, t ≤ e w ∧ y = L.X t w} := by
    filter_upwards [hEq] with w hw
    change sInf ((fun t : NNReal => X t w) '' Icc 0 (e w)) = _
    congr 1
    ext y
    change (∃ t ∈ Icc 0 (e w), X t w = y) ↔ ∃ t : NNReal, t ≤ e w ∧ y = L.X t w
    simp only [mem_Icc, zero_le, true_and]
    exact exists_congr fun t => and_congr_right fun _ => by
      rw [hw t]
      exact eq_comm
  have hImC : AEMeasurable (fun w : NullMeasurableSpace Omega P => I w) P.completion := by
    have hm := (levy_running_infimum_joint_time_path_measurable L).comp
      ((hExpMeas.comp hId).prodMk measurable_id)
    exact hm.neg.aemeasurable.congr (by
      filter_upwards [hIeq] with w hw
      change -(-sInf {y : ℝ | ∃ t : NNReal, t ≤ e w ∧ y = L.X t w}) = I w
      rw [neg_neg]
      exact hw.symm)
  have hIm : AEMeasurable I P := by
    obtain ⟨g,hg,heq⟩ := hImC
    exact (show NullMeasurable (fun w : Omega => g w) P from hg).aemeasurable.congr heq.symm
  have hepos : ∀ᵐ w ∂P, 0 < e w := by
    apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hExpMeas)).mpr
    simpa using hExp 0
  have hIneg : ∀ᵐ w ∂P, I w < 0 := by
    change ∀ᵐ w ∂P.completion, _
    filter_upwards [hIeq,hEq,show ∀ᵐ w ∂P.completion, 0 < e w from hepos,
      show ∀ᵐ w ∂P.completion, ∀ δ : NNReal, 0 < δ →
        ∃ t : NNReal, 0 < t ∧ t < δ ∧ X t w < 0 from hnear] with w hi hw he hn
    obtain ⟨t,ht,hte,hx⟩ := hn (e w) he
    rw [hi]
    apply lt_of_le_of_lt
      (csInf_le (levy_path_bddBelow_finite_horizon L (e w) w) ⟨t,hte.le,rfl⟩)
    simpa [hw t,Y] using hx
  have hc := tendsto_integral_filter_of_dominated_convergence
    (μ := P) (F := fun θ : ℝ => fun w => Real.exp (θ * I w))
    (f := fun _ => (0 : ℝ)) (l := atTop) (fun _ => (1 : ℝ))
    (Eventually.of_forall fun θ =>
      ((aemeasurable_const.mul hIm).exp).aestronglyMeasurable)
    (Filter.eventually_atTop.2 ⟨0, fun θ hθ => by
      filter_upwards [hIneg] with w hw
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ hw.le)⟩)
    (integrable_const 1)
    (hIneg.mono fun w hw => Real.tendsto_exp_atBot.comp
      (tendsto_id.atTop_mul_const_of_neg hw))
  simpa [I] using hc
