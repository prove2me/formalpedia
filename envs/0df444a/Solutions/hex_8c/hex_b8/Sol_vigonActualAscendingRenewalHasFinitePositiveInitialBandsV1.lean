-- Prove2me | solution 1 for vigonActualAscendingRenewalHasFinitePositiveInitialBandsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:59:58.82483+00:00
-- url     : https://prove2.me/submissions/c2d85dbc-af7a-4d57-badf-e94c8afa0245

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
import Theorems.hex_55.hex_a2.Thm_noncompoundCharacteristicExponentNotZeroV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal)
    (Pi PiH Uhat : Measure Real)
    (etaUp driftUp : Real) (phiUp : Real → Real)
    (Psi : Real → Complex)
    (kappaUp kappaDown : Complex → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hXTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet
      P X b sigma2 Pi)
    (hLocalUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F X Lup)
    (hLocalDown : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F (fun t omega => -X t omega) Ldown)
    (hHTriplet : Kyprianou.Ch05.IsKilledLaplaceTriplet
      etaUp driftUp PiH phiUp)
    (hAscendingLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-theta *
          Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega) ∂P) =
      Real.exp (-(t : Real) * phiUp theta))
    (hAscendingExponent : ∀ theta : Real, 0 ≤ theta →
      kappaUp (theta : Complex) = (phiUp theta : Complex))
    (hDescendingLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-theta *
          Kyprianou.Ch06.runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) ∂P) =
      Real.exp (-(t : Real) *
        (kappaDown (theta : Complex)).re))
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * Psi theta))
    (hUpCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (Complex.I * (theta : Complex) *
            (↑(Kyprianou.Ch06.runningMaximum X
              (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaUp (-(Complex.I * (theta : Complex)))))
    (hDownCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (-(Complex.I * (theta : Complex)) *
            (↑(Kyprianou.Ch06.runningMaximum
              (fun s w => -X s w) (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaDown (Complex.I * (theta : Complex))))
    (hWienerHopfNormalization : ∀ theta : Real,
      kappaUp (-(Complex.I * (theta : Complex))) *
        kappaDown (Complex.I * (theta : Complex)) = Psi theta)
    (hDescendingPotential : ∀ B : Set Real, MeasurableSet B →
      Uhat B =
        ∫⁻ t : Real in Set.Ici 0,
          P {omega | let tau :=
              Kyprianou.Ch06.inverseLocalTime Ldown (Real.toNNReal t) omega
            tau ≠ ⊤ ∧
              Kyprianou.Ch06.runningMaximum
                (fun s w => -X s w) (tau.untopD 0) omega ∈ B}
          ∂volume)
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ r : ℝ in Set.Ici 0,
        P {w | let t := inverseLocalTime Lup r.toNNReal w
          t ≠ ⊤ ∧ runningMaximum X (t.untopD 0) w ∈ B} ∂volume) :
    ∀ x > (0 : ℝ), U (Set.Icc 0 x) ≠ 0 ∧ U (Set.Icc 0 x) ≠ ⊤ := by
  classical
  have positiveLadderExponentOfNontrivialBoundaryV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (A : NNReal → Set Ω) (H : NNReal → Ω → ℝ)
      (a : ℝ) (k : ℝ → ℂ) (ha : 0 ≤ a)
      (hNonzero : ∃ ξ, k ξ ≠ 0)
      (hHeight : ∀ t : NNReal, ∀ᵐ w ∂P, 0 ≤ H t w)
      (hReal : ∀ t : NNReal, (∫ w, if w ∈ A t then Real.exp (-H t w) else 0 ∂P) =
        Real.exp (-(t : ℝ)*a))
      (hComplex : ∀ t : NNReal, ∀ ξ : ℝ,
        (∫ w, if w ∈ A t then Complex.exp (Complex.I * (ξ : ℂ) * (H t w : ℂ)) else 0 ∂P) =
          Complex.exp (-(↑(t : ℝ) : ℂ)*k ξ)) : 0 < a := by
    by_contra hn
    have ha0 : a = 0 := le_antisymm (le_of_not_gt hn) ha
    obtain ⟨ξ,hξ⟩ := hNonzero
    apply hξ
    symm
    apply complexExponentialSemigroupParameterUniqueV1
    intro r hr
    let t := r.toNNReal
    let f (w : Ω) := if w ∈ A t then Real.exp (-H t w) else 0
    have hIf : (∫ w, f w ∂P) = 1 := by simpa [f, ha0] using hReal t
    have hf : Integrable f P := by
      by_contra h
      rw [integral_undef h] at hIf
      norm_num at hIf
    have hs : ∀ᵐ w ∂P, 0 ≤ 1 - f w := by
      filter_upwards [hHeight t] with w hw
      by_cases hA : w ∈ A t
      · simp only [f,hA, if_true, sub_nonneg]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
      · simp [f,hA]
    have hInt : (∫ w, 1-f w ∂P) = 0 := by
      rw [integral_sub (integrable_const _) hf, integral_const, hIf]
      simp
    have hh := (integral_eq_zero_iff_of_nonneg_ae hs ((integrable_const (1 : ℝ)).sub hf)).mp hInt
    have hAH : ∀ᵐ w ∂P, w ∈ A t ∧ H t w = 0 := by
      filter_upwards [hh] with w hw
      change 1-f w = 0 at hw
      by_cases hm : w ∈ A t
      · have hf1 : Real.exp (-H t w) = Real.exp 0 := by
          simp only [f,hm,if_true] at hw
          rw [Real.exp_zero]
          linarith
        exact ⟨hm, neg_eq_zero.mp (Real.exp_injective hf1)⟩
      · simp [f,hm] at hw
    have hC := hComplex t ξ
    have he : (∫ w, if w ∈ A t then Complex.exp (Complex.I * (ξ : ℂ) * (H t w : ℂ)) else 0 ∂P) = 1 := by
      calc
        _ = ∫ _w : Ω, (1 : ℂ) ∂P := by
          apply integral_congr_ae
          filter_upwards [hAH] with w hw
          simp [hw.1,hw.2]
        _ = _ := by simp
    rw [he] at hC
    simpa [t, Real.coe_toNNReal _ hr] using hC
  have probabilityThresholdSandwichForBoundedExpectationV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (f : Ω → ℝ) (B : Set Ω) (m x : ℝ) (hx : 0 < x) (hm : 0 < m)
      (hf : (∫ w, f w ∂P) = m)
      (hRange : ∀ᵐ w ∂P, 0 ≤ f w ∧ f w ≤ 1)
      (hBand : ∀ᵐ w ∂P, w ∈ B ↔ Real.exp (-x) ≤ f w) :
      ENNReal.ofReal m ≤ P B + ENNReal.ofReal (Real.exp (-x)) ∧
        P B ≤ ENNReal.ofReal (Real.exp x) * ENNReal.ofReal m := by
    classical
    have hInt : Integrable f P := by
      by_contra hn
      rw [integral_undef hn] at hf
      exact (ne_of_gt hm) hf.symm
    let g := hInt.aestronglyMeasurable.mk f
    have hgm : Measurable g := hInt.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have he : f =ᵐ[P] g := hInt.aestronglyMeasurable.ae_eq_mk
    let S := {w | Real.exp (-x) ≤ g w}
    have hS : MeasurableSet S := measurableSet_le measurable_const hgm
    have hBS : P B = P S := measure_congr (by
      filter_upwards [hBand,he] with w hw hew
      change (w ∈ B) = (Real.exp (-x) ≤ g w)
      exact propext (hew ▸ hw))
    have hI : (∫⁻ w, ENNReal.ofReal (f w) ∂P) = ENNReal.ofReal m := by
      rw [← ofReal_integral_eq_lintegral_ofReal hInt (hRange.mono fun _ h => h.1),hf]
    let c := ENNReal.ofReal (Real.exp (-x))
    have hLower : ENNReal.ofReal m ≤ P S + c := by
      rw [← hI]
      calc
        _ ≤ ∫⁻ w, S.indicator (fun _ => (1:ENNReal)) w + c ∂P := by
          apply lintegral_mono_ae
          filter_upwards [hRange,he] with w hw hew
          by_cases hs : w ∈ S
          · rw [indicator_of_mem hs]
            exact (show ENNReal.ofReal (f w) ≤ 1 by simpa using ENNReal.ofReal_le_ofReal hw.2).trans (by simp)
          · rw [indicator_of_notMem hs,zero_add]
            exact ENNReal.ofReal_le_ofReal (hew.trans_le (le_of_lt (lt_of_not_ge hs)))
        _ = _ := by
          rw [lintegral_add_left (measurable_const.indicator hS),lintegral_const]
          simp only [measure_univ,mul_one]
          congr 1
          exact lintegral_indicator_one hS
    have hUpper : P S ≤ ENNReal.ofReal (Real.exp x)*ENNReal.ofReal m := by
      have hIg : (∫⁻ w, ENNReal.ofReal (g w) ∂P) = ENNReal.ofReal m := by
        rw [← hI]
        exact lintegral_congr_ae (he.symm.mono (fun _ hw => congrArg ENNReal.ofReal hw))
      rw [← hIg,← lintegral_const_mul _ hgm.ennreal_ofReal]
      calc
        P S = ∫⁻ w, S.indicator (fun _ => (1:ENNReal)) w ∂P := (lintegral_indicator_one hS).symm
        _ ≤ _ := by
          apply lintegral_mono_ae
          filter_upwards [he] with w hew
          by_cases hs : w ∈ S
          · rw [indicator_of_mem hs]
            calc
              1 = ENNReal.ofReal (Real.exp x) * ENNReal.ofReal (Real.exp (-x)) := by
                rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]; simp
              _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hs) zero_le
          · rw [indicator_of_notMem hs]; exact zero_le
    exact ⟨hBS ▸ hLower,hBS ▸ hUpper⟩
  classical
  let τ (r : NNReal) (w : Omega) := inverseLocalTime Lup r w
  let H (r : NNReal) (w : Omega) := runningMaximum X ((τ r w).untopD 0) w
  let A (r : NNReal) := {w | τ r w ≠ ⊤}
  let Fv (r : NNReal) (w : Omega) := if w ∈ A r then Real.exp (-(H r w)) else 0
  have hH (r : NNReal) : ∀ᵐ w ∂P, 0 ≤ H r w := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w h0 hpath
    let t := (τ r w).untopD 0
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun s => X s w) (fun s => (hpath s).1) (fun s => by
        rcases (hpath s).2 with (rfl | h)
        · exact ⟨X 0 w,by simp⟩
        · exact h) t
    have hBound : BddAbove ((fun s => X s w) '' Icc 0 t) :=
      ⟨b,fun y ⟨s,hs,hy⟩ => hy ▸ hb ⟨⟨s,hs⟩,rfl⟩⟩
    change 0 ≤ runningMaximum X t w
    rw [← h0]
    exact le_csSup hBound ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
  have hF (r : NNReal) : (∫ w, Fv r w ∂P) = Real.exp (-(r:ℝ)*phiUp 1) := by
    simpa only [Fv,A,mem_setOf_eq,τ,H,ite_not,neg_one_mul] using hAscendingLaw r 1 zero_le_one
  have ha0 : 0 ≤ phiUp 1 := by
    obtain ⟨he,hd,_,_,h⟩ := hHTriplet
    rw [h 1 zero_le_one]
    have hi : 0 ≤ ∫ z in Ioi 0, 1-Real.exp (-(1:ℝ)*z) ∂PiH := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem (μ := PiH) (measurableSet_Ioi (a := (0:ℝ)))] with z hz
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by simp; exact (le_of_lt hz)))
    linarith
  have hk : ∃ ξ : ℝ, kappaUp (-(Complex.I*(ξ:ℂ))) ≠ 0 := by
    obtain ⟨ξ,hξ⟩ := noncompoundCharacteristicExponentNotZeroV1 P X hX hNonCompound Psi hPsi
    exact ⟨ξ,fun h => hξ (by rw [← hWienerHopfNormalization ξ,h,zero_mul])⟩
  have ha : 0 < phiUp 1 := positiveLadderExponentOfNontrivialBoundaryV1 P A H (phiUp 1)
    (fun ξ : ℝ => kappaUp (-(Complex.I*(ξ:ℂ)))) ha0 hk hH (fun t => by
      calc
        _ = ∫ w, Fv t w ∂P := by
          apply integral_congr_ae
          filter_upwards with w
          by_cases hw : w ∈ A t <;> simp [Fv,hw]
        _ = _ := hF t) (fun t ξ => by
      simpa only [A,mem_setOf_eq,τ,H,ite_not] using hUpCharacteristic t ξ)
  intro x hx
  let B (r : NNReal) := {w | w ∈ A r ∧ H r w ∈ Icc 0 x}
  have hSand (r : NNReal) :
      ENNReal.ofReal (Real.exp (-(r:ℝ)*phiUp 1)) ≤ P (B r)+ENNReal.ofReal (Real.exp (-x)) ∧
      P (B r) ≤ ENNReal.ofReal (Real.exp x)*ENNReal.ofReal (Real.exp (-(r:ℝ)*phiUp 1)) := by
    apply probabilityThresholdSandwichForBoundedExpectationV1 P (Fv r) (B r) _ x hx (Real.exp_pos _) (hF r)
    · filter_upwards [hH r] with w hw
      by_cases h : w ∈ A r
      · simp only [Fv,h,if_true]
        exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)⟩
      · simp [Fv,h]
    · filter_upwards [hH r] with w hw
      by_cases h : w ∈ A r
      · simp [B,Fv,h,mem_Icc,hw]
      · simp [B,Fv,h,Real.exp_pos]
  have hUB : U (Icc 0 x) = ∫⁻ r : ℝ in Ici 0, P (B r.toNNReal) ∂volume := hU _ measurableSet_Icc
  let a := phiUp 1
  let T := x/(2*a)
  have hT : 0 < T := by dsimp [T,a]; positivity
  let delta := ENNReal.ofReal (Real.exp (-x/2)) - ENNReal.ofReal (Real.exp (-x))
  have hd : 0 < delta := tsub_pos_of_lt ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
    (Real.exp_lt_exp.mpr (by linarith)))
  have hLower (r : ℝ) (hr : r ∈ Ioo 0 T) : delta ≤ P (B r.toNNReal) := by
    apply tsub_le_iff_right.mpr
    have hR := (hSand r.toNNReal).1
    rw [Real.coe_toNNReal _ hr.1.le] at hR
    apply le_trans _ hR
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hu := (lt_div_iff₀ (show 0 < 2*a from by dsimp [a]; positivity)).mp hr.2
    dsimp [a] at hu
    nlinarith
  constructor
  · apply ne_of_gt
    rw [hUB]
    calc
      0 < delta * (volume : Measure ℝ) (Ioo 0 T) :=
        ENNReal.mul_pos hd.ne' (by rw [Real.volume_Ioo,sub_zero]; exact (ENNReal.ofReal_pos.mpr hT).ne')
      _ = ∫⁻ r : ℝ in Ici 0, (Ioo (0:ℝ) T).indicator (fun _ => delta) r ∂volume := by
        rw [lintegral_indicator measurableSet_Ioo,lintegral_const,Measure.restrict_apply_univ,
          Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr (fun _ h => h.1.le)]
      _ ≤ _ := by
        apply lintegral_mono
        intro r
        by_cases hr : r ∈ Ioo 0 T
        · rw [indicator_of_mem hr]; exact hLower r hr
        · simp [indicator_of_notMem hr]
  · apply ne_of_lt
    rw [hUB]
    calc
      _ ≤ ∫⁻ r : ℝ in Ici 0, ENNReal.ofReal (Real.exp x) * ENNReal.ofReal (Real.exp (-a*r)) ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ici (a := (0:ℝ)))] with r hr
        simpa only [Real.coe_toNNReal _ (show 0 ≤ r from hr),a,neg_mul,mul_comm r (phiUp 1)] using (hSand r.toNNReal).2
      _ = ENNReal.ofReal (Real.exp x) * ENNReal.ofReal (Real.exp (-a*0)/a) := by
        rw [lintegral_const_mul _ (by fun_prop)]
        congr 1
        rw [Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a := (0:ℝ))).symm]
        exact AvramDividend.Classical.positiveLIntegral_exp_neg_mul_Ioi a 0 ha
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
