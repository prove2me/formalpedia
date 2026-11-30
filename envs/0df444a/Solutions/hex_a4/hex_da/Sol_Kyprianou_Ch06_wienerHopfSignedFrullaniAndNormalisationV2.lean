-- Prove2me | solution 1 for Kyprianou.Ch06.wienerHopfSignedFrullaniAndNormalisationV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:07:24.899049+00:00
-- url     : https://prove2.me/submissions/5c399934-a7eb-45d5-a4c8-7cfd8d12dc3c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Theorems.hex_20.hex_85.Thm_Kyprianou_Ch06_Bridges_scaleIndependentExponentialClockV2
import Theorems.hex_11.hex_88.Thm_Kyprianou_Ch06_Bridges_positiveComplexInverseClockTimeExponentV2
import Theorems.hex_90.hex_6f.Thm_Kyprianou_Ch06_Bridges_admissibleSignedFactorDampedComparisonV2
import Theorems.hex_d4.hex_a6.Thm_Kyprianou_Ch06_wienerHopfActualLadderRatiosV2
import Theorems.hex_20.hex_55.Thm_Kyprianou_Ch06_wienerHopfCanonicalEpochLawsV2
import Theorems.hex_ef.hex_e0.Thm_Kyprianou_Ch06_wienerHopfIndependentAdmissibleFactorsV2
import Theorems.hex_c6.hex_b4.Thm_Kyprianou_Ch06_Bridges_wienerHopfBoundaryProductV1
import Theorems.hex_3f.hex_05.Thm_Kyprianou_Ch06_exponentialClockRealMeasureLaw
import Theorems.hex_29.hex_41.Thm_Kyprianou_Ch06_exponentialClockComplexLaplaceTransform
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open ProbabilityTheory Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (e : Omega → NNReal) (p : Real)
    (psi : Real → Complex)
    (kappa kappaHat : Complex → Complex → Complex)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown :
      IsAdmissibleLocalTimeAtMaximum P F
        (fun t omega => -X t omega) Ldown)
    (hExpMeas : Measurable e)
    (hExp : ∀ t : NNReal,
      P {omega | t < e omega} =
        ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hExpIndependent : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {omega | e omega ∈ B ∧
        (∀ i : Fin m, X (times i) omega ∈ A i)} =
        P {omega | e omega ∈ B} *
        P {omega | ∀ i : Fin m, X (times i) omega ∈ A i})
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        Complex.exp (Complex.I *
          (↑(theta * X t omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * psi theta))
    (hKappa : ∀ (alpha beta : Complex),
      0 ≤ alpha.re → 0 ≤ beta.re → ∀ t : NNReal,
      (∫ omega,
        let tau := inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp (
          -alpha * (↑((tau.untopD 0 : NNReal) : Real) : Complex) -
          beta * (↑(runningMaximum X (tau.untopD 0) omega) : Complex))
          ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * kappa alpha beta))
    (hKappaHat : ∀ (alpha beta : Complex),
      0 ≤ alpha.re → 0 ≤ beta.re → ∀ t : NNReal,
      (∫ omega,
        let tau := inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp (
          -alpha * (↑((tau.untopD 0 : NNReal) : Real) : Complex) -
          beta * (↑(runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) : Complex))
          ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * kappaHat alpha beta))
    (hKappaHolomorphic : ∀ alpha : Complex, 0 < alpha.re →
      DifferentiableOn Complex (fun beta => kappa alpha beta)
        {beta : Complex | 0 < beta.re})
    (hKappaHatHolomorphic : ∀ alpha : Complex, 0 < alpha.re →
      DifferentiableOn Complex (fun beta => kappaHat alpha beta)
        {beta : Complex | 0 < beta.re})
    (hKappaContinuous : ContinuousOn
      (fun ab : Complex × Complex => kappa ab.1 ab.2)
      {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hKappaHatContinuous : ContinuousOn
      (fun ab : Complex × Complex => kappaHat ab.1 ab.2)
      {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re}) :
    let high : Omega → Real := fun omega =>
      runningMaximum X (e omega) omega
    let low : Omega → Real := fun omega =>
      -runningMaximum (fun t w => -X t w) (e omega) omega
    -- The compact completed graph admits an extremum even at a left limit.
    let G : Omega → NNReal := fun omega =>
      sSup {r : NNReal | r ≤ e omega ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e omega ∧
          |(u : Real) - (r : Real)| < eps ∧ high omega - eps < X u omega}
    let D : Omega → NNReal := fun omega =>
      sSup {r : NNReal | r ≤ e omega ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e omega ∧
          |(u : Real) - (r : Real)| < eps ∧ X u omega < low omega + eps}
    let positivePair : Omega → NNReal × Real := fun omega =>
      (G omega, high omega)
    let negativePair : Omega → NNReal × Real := fun omega =>
      (e omega - G omega, X (e omega) omega - high omega)
    let muPlus : Measure (NNReal × Real) :=
      Measure.map positivePair P
    let muMinus : Measure (NNReal × Real) :=
      Measure.map negativePair P
    (∃ kPos kNeg : Real, 0 < kPos ∧ 0 < kNeg ∧
       (∀ alpha beta : Complex, 0 < alpha.re → 0 ≤ beta.re →
         kappa alpha beta =
           (↑kPos : Complex) * Complex.exp (
             ∫ t in Set.Ioi (0 : Real),
               ∫ omega,
                 if 0 < X t.toNNReal omega then
                   (Complex.exp (↑(-t) : Complex) -
                     Complex.exp (
                       -(alpha * (↑t : Complex)) -
                       (beta *
                         (↑(X t.toNNReal omega) : Complex)))) /
                     (↑t : Complex)
                 else (0 : Complex) ∂P ∂volume)) ∧
       (∀ alpha beta : Complex, 0 < alpha.re → 0 ≤ beta.re →
         kappaHat alpha beta =
           (↑kNeg : Complex) * Complex.exp (
             ∫ t in Set.Ioi (0 : Real),
               ∫ omega,
                 if X t.toNNReal omega < 0 then
                   (Complex.exp (↑(-t) : Complex) -
                     Complex.exp (
                       -(alpha * (↑t : Complex)) +
                       (beta *
                         (↑(X t.toNNReal omega) : Complex)))) /
                     (↑t : Complex)
                 else (0 : Complex) ∂P ∂volume)) ∧
       (∀ r : Real, 0 < r →
         kappa (↑r : Complex) 0 * kappaHat (↑r : Complex) 0 =
           (↑(kPos * kNeg * r) : Complex)) ∧
       (∀ theta : Real,
         (↑(kPos * kNeg) : Complex) * psi theta =
           kappa 0 (-Complex.I * (↑theta : Complex)) *
             kappaHat 0 (Complex.I * (↑theta : Complex)))) := by
  classical
  dsimp only
  have pos (r : Real) (hr : 0 < r) :
      kappa (r:Complex) 0 = ((kappa (r:Complex) 0).re:Complex) ∧
      0 < (kappa (r:Complex) 0).re := by
    apply Bridges.positiveComplexInverseClockTimeExponentV2 P Lup
      (hLup.2.2.2.1.mono (fun _ hw => hw.2.1)) r hr
    intro t
    simpa using hKappa (r:Complex) 0 (by simpa using hr.le) (by simp) t
  have neg (r : Real) (hr : 0 < r) :
      kappaHat (r:Complex) 0 = ((kappaHat (r:Complex) 0).re:Complex) ∧
      0 < (kappaHat (r:Complex) 0).re := by
    apply Bridges.positiveComplexInverseClockTimeExponentV2 P Ldown
      (hLdown.2.2.2.1.mono (fun _ hw => hw.2.1)) r hr
    intro t
    simpa using hKappaHat (r:Complex) 0 (by simpa using hr.le) (by simp) t
  let kPos := (kappa 1 0).re
  let kNeg := (kappaHat 1 0).re
  have hp0 : 0 < kPos := (pos 1 one_pos).2
  have hm0 : 0 < kNeg := (neg 1 one_pos).2
  have hp1 : kappa 1 0 = (kPos:Complex) := (pos 1 one_pos).1
  have hm1 : kappaHat 1 0 = (kNeg:Complex) := (neg 1 one_pos).1
  have laws (q : Real) (hq : 0 < q) :=
    Bridges.scaleIndependentExponentialClockV2 P X e hExpMeas p hp hExp hExpIndependent q hq
  -- The factors at each rescaled clock inherit the damped comparison formula.
  have comparison (alpha beta : Complex) (ha : 0 < alpha.re) (hb : 0 ≤ beta.re) :
      (kappa alpha beta = (kPos:Complex) * Complex.exp
        (∫ t in Ioi (0:Real), ∫ w,
          if 0 < X t.toNNReal w then
            (Complex.exp (↑(-t) : Complex) -
              Complex.exp (-(alpha*(t:Complex))-(beta*(X t.toNNReal w:Complex))))/(t:Complex)
          else 0 ∂P ∂volume)) ∧
      (kappaHat alpha beta = (kNeg:Complex) * Complex.exp
        (∫ t in Ioi (0:Real), ∫ w,
          if X t.toNNReal w < 0 then
            (Complex.exp (↑(-t) : Complex) -
              Complex.exp (-(alpha*(t:Complex))+(beta*(X t.toNNReal w:Complex))))/(t:Complex)
          else 0 ∂P ∂volume)) := by
    let q := min 1 alpha.re
    have hq : 0 < q := lt_min one_pos ha
    have hq1 : q ≤ 1 := min_le_left _ _
    have hqa : q ≤ alpha.re := min_le_right _ _
    let E := fun w => (p/q).toNNReal * e w
    obtain ⟨he,hExp',hInd⟩ := laws q hq
    have hc := wienerHopfCanonicalEpochLawsV2 P X F Lup Ldown E q psi kappa kappaHat
      hq hX hNonCompound hLup hLdown he hExp' hInd hPsi hKappa hKappaHat
      hKappaHolomorphic hKappaHatHolomorphic hKappaContinuous hKappaHatContinuous
    have hf := wienerHopfIndependentAdmissibleFactorsV2 P X F Lup Ldown E q psi kappa kappaHat
      hq hX hNonCompound hLup hLdown he hExp' hInd hPsi hKappa hKappaHat
      hKappaHolomorphic hKappaHatHolomorphic hKappaContinuous hKappaHatContinuous
    have hr := wienerHopfActualLadderRatiosV2 P X F Lup Ldown E q psi kappa kappaHat
      hq hX hNonCompound hLup hLdown he hExp' hInd hPsi hKappa hKappaHat
      hKappaHolomorphic hKappaHatHolomorphic hKappaContinuous hKappaHatContinuous
    dsimp only at hc hf hr
    let H := fun w => runningMaximum X (E w) w
    let G := fun w => sSup {r : NNReal | r ≤ E w ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ E w ∧
          |(u : Real) - (r : Real)| < eps ∧ H w - eps < X u w}
    let A : Omega → NNReal × Real := fun w => (G w,H w)
    let B : Omega → NNReal × Real := fun w => (E w-G w,X (E w) w-H w)
    let mu := P.map A
    let nu := P.map B
    have hAm : AEMeasurable A P := hc.1
    have hBm : AEMeasurable B P := hc.2.1
    have hpA : IsAdmissibleWienerHopfFactor true mu := hf.1
    have hpB : IsAdmissibleWienerHopfFactor false nu := hf.2.1
    haveI : IsProbabilityMeasure mu := hpA.1
    haveI : IsProbabilityMeasure nu := hpB.1
    have hAs : ∀ᵐ z ∂mu, 0 ≤ z.2 := by
      apply (ae_iff.2)
      have hm : mu {z | 0 ≤ z.2} = 1 := by simpa using hpA.2.1
      rw [← Set.compl_setOf, measure_compl (measurableSet_le measurable_const measurable_snd) (by simp),hm,measure_univ,tsub_self]
    have hBs : ∀ᵐ z ∂nu, z.2 ≤ 0 := by
      apply (ae_iff.2)
      have hm : nu {z | z.2 ≤ 0} = 1 := by simpa using hpB.2.1
      rw [← Set.compl_setOf, measure_compl (measurableSet_le measurable_snd measurable_const) (by simp),hm,measure_univ,tsub_self]
    let f (a c : Complex) (z : NNReal × Real) :=
      Complex.exp (-a*(↑(z.1:Real):Complex)-c*(↑(|z.2|):Complex))
    have hChar (v t : Real) :
        (∫ z, Complex.exp (Complex.I*(↑(v*(z.1:Real)+t*z.2):Complex)) ∂mu) *
        (∫ z, Complex.exp (Complex.I*(↑(v*(z.1:Real)+t*z.2):Complex)) ∂nu) =
        (q:Complex)/((q:Complex)-Complex.I*(v:Complex)+psi t) := by
      rw [show mu = P.map A from rfl, show nu = P.map B from rfl,
        integral_map hAm (by fun_prop),integral_map hBm (by fun_prop)]
      exact hf.2.2.2 v t
    have hcmp := Bridges.admissibleSignedFactorDampedComparisonV2 P X q psi
      mu nu hq hX hNonCompound hPsi hpA hpB hChar
    have hLapA (a c : Complex) (ha : 0 ≤ a.re) (hc' : 0 ≤ c.re) :
        (∫ z, f a c z ∂mu) = kappa (q:Complex) 0 / kappa ((q:Complex)+a) c := by
      have heq : (∫ z, f a c z ∂mu) =
        ∫ z, Complex.exp (-a*(↑(z.1:Real):Complex)-c*(z.2:Complex)) ∂mu := by
        apply integral_congr_ae
        filter_upwards [hAs] with z hz
        simp [f,abs_of_nonneg hz]
      rw [heq,show mu = P.map A from rfl,integral_map hAm (by fun_prop)]
      exact (hr a c ha hc').2.2.1
    have hLapB (a c : Complex) (ha : 0 ≤ a.re) (hc' : 0 ≤ c.re) :
        (∫ z, f a c z ∂nu) = kappaHat (q:Complex) 0 / kappaHat ((q:Complex)+a) c := by
      have heq : (∫ z, f a c z ∂nu) =
        ∫ z, Complex.exp (-a*(↑(z.1:Real):Complex)+c*(z.2:Complex)) ∂nu := by
        apply integral_congr_ae
        filter_upwards [hBs] with z hz
        simp [f,abs_of_nonpos hz]
      rw [heq,show nu = P.map B from rfl,integral_map hBm (by fun_prop)]
      exact (hr a c ha hc').2.2.2
    let a : Complex := alpha-(q:Complex)
    let b : Complex := 1-(q:Complex)
    have har : 0 ≤ a.re := by simp [a]; linarith
    have hbr : 0 ≤ b.re := by simp [b]; linarith
    have h0 : 0 ≤ (0:Complex).re := by simp
    have haadd : (q:Complex)+a = alpha := by dsimp [a]; ring
    have hbadd : (q:Complex)+b = 1 := by dsimp [b]; ring
    have hna := hr a beta har hb
    have hnb := hr b 0 hbr h0
    rw [haadd] at hna
    rw [hbadd] at hnb
    have hP := hcmp.1 a beta b 0 har hb hbr h0
    have hN := hcmp.2 a beta b 0 har hb hbr h0
    change (∫ z, f a beta z ∂mu) * _ = ∫ z, f b 0 z ∂mu at hP
    change (∫ z, f a beta z ∂nu) * _ = ∫ z, f b 0 z ∂nu at hN
    rw [hLapA a beta har hb,hLapA b 0 hbr h0,haadd,hbadd] at hP
    rw [hLapB a beta har hb,hLapB b 0 hbr h0,haadd,hbadd] at hN
    have hqP : kappa (q:Complex) 0 ≠ 0 := by
      intro h; have hh := (pos q hq).2; rw [h] at hh; simp at hh
    have hqN : kappaHat (q:Complex) 0 ≠ 0 := by
      intro h; have hh := (neg q hq).2; rw [h] at hh; simp at hh
    -- Rewrite the two weighted kernel differences to the source Frullani integrals.
    have integrand (t y : Real) :
        (Complex.exp (-b*(t:Complex)-(0:Complex)*(↑(|y|):Complex)) -
         Complex.exp (-a*(t:Complex)-beta*(↑(|y|):Complex))) *
         Complex.exp (↑(-q*t):Complex)/(t:Complex) =
        (Complex.exp (↑(-t):Complex) -
         Complex.exp (-(alpha*(t:Complex))-beta*(↑(|y|):Complex)))/(t:Complex) := by
      rw [sub_mul,← Complex.exp_add,← Complex.exp_add]
      have h₁ : -b*(t:Complex)-(0:Complex)*(↑(|y|):Complex)+(↑(-q*t):Complex) = (↑(-t):Complex) := by
        push_cast; dsimp [b]; ring
      have h₂ : -a*(t:Complex)-beta*(↑(|y|):Complex)+(↑(-q*t):Complex) =
          -(alpha*(t:Complex))-beta*(↑(|y|):Complex) := by
        push_cast; dsimp [a]; ring
      rw [h₁,h₂]
    simp_rw [integrand] at hP hN
    have hAbsP : (∫ t in Ioi (0:Real), ∫ w,
      if 0 < X t.toNNReal w then
        (Complex.exp (↑(-t):Complex) -
         Complex.exp (-(alpha*(t:Complex))-beta*(↑(|X t.toNNReal w|):Complex)))/(t:Complex)
      else 0 ∂P ∂volume) =
      ∫ t in Ioi (0:Real), ∫ w,
      if 0 < X t.toNNReal w then
        (Complex.exp (↑(-t):Complex) -
         Complex.exp (-(alpha*(t:Complex))-beta*(X t.toNNReal w:Complex)))/(t:Complex)
      else 0 ∂P ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with t
      apply integral_congr_ae
      filter_upwards [] with w
      split_ifs with h
      · rw [abs_of_pos h]
      · rfl
    have hAbsN : (∫ t in Ioi (0:Real), ∫ w,
      if X t.toNNReal w < 0 then
        (Complex.exp (↑(-t):Complex) -
         Complex.exp (-(alpha*(t:Complex))-beta*(↑(|X t.toNNReal w|):Complex)))/(t:Complex)
      else 0 ∂P ∂volume) =
      ∫ t in Ioi (0:Real), ∫ w,
      if X t.toNNReal w < 0 then
        (Complex.exp (↑(-t):Complex) -
         Complex.exp (-(alpha*(t:Complex))+beta*(X t.toNNReal w:Complex)))/(t:Complex)
      else 0 ∂P ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with t
      apply integral_congr_ae
      filter_upwards [] with w
      split_ifs with h
      · rw [abs_of_neg h,Complex.ofReal_neg]
        congr 3
        push_cast
        ring
      · rfl
    rw [hAbsP] at hP
    rw [hAbsN] at hN
    constructor
    · field_simp [hna.1,hnb.1,hqP] at hP
      rw [← hp1]
      simpa only [mul_comm] using hP.symm
    · field_simp [hna.2.1,hnb.2.1,hqN] at hN
      rw [← hm1]
      simpa only [mul_comm] using hN.symm
  have prodLaw (q : Real) (hq : 0 < q) (r : Real) (hqr : q ≤ r) :
      kappa (r:Complex) 0 * kappaHat (r:Complex) 0 * (q:Complex) =
        kappa (q:Complex) 0 * kappaHat (q:Complex) 0 * (r:Complex) := by
    let E := fun w => (p/q).toNNReal * e w
    obtain ⟨he,hExp',hInd⟩ := laws q hq
    have hc := wienerHopfCanonicalEpochLawsV2 P X F Lup Ldown E q psi kappa kappaHat
      hq hX hNonCompound hLup hLdown he hExp' hInd hPsi hKappa hKappaHat
      hKappaHolomorphic hKappaHatHolomorphic hKappaContinuous hKappaHatContinuous
    have hf := wienerHopfIndependentAdmissibleFactorsV2 P X F Lup Ldown E q psi kappa kappaHat
      hq hX hNonCompound hLup hLdown he hExp' hInd hPsi hKappa hKappaHat
      hKappaHolomorphic hKappaHatHolomorphic hKappaContinuous hKappaHatContinuous
    have hr := wienerHopfActualLadderRatiosV2 P X F Lup Ldown E q psi kappa kappaHat
      hq hX hNonCompound hLup hLdown he hExp' hInd hPsi hKappa hKappaHat
      hKappaHolomorphic hKappaHatHolomorphic hKappaContinuous hKappaHatContinuous
    dsimp only at hc hf hr
    let H := fun w => runningMaximum X (E w) w
    let G := fun w => sSup {t : NNReal | t ≤ E w ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ E w ∧
          |(u : Real) - (t : Real)| < eps ∧ H w - eps < X u w}
    let A : Omega → NNReal × Real := fun w => (G w,H w)
    let B : Omega → NNReal × Real := fun w => (E w-G w,X (E w) w-H w)
    have hAm : AEMeasurable A P := hc.1
    have hBm : AEMeasurable B P := hc.2.1
    have hi : IndepFun A B P := by
      apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
      intro U V hU hV
      exact hf.2.2.1 U V hU hV
    let a : Complex := (r:Complex)-(q:Complex)
    have ha : 0 ≤ a.re := by simpa [a] using sub_nonneg.mpr hqr
    have hz : (q:Complex)+a = (r:Complex) := by dsimp [a]; ring
    have hrat := hr a 0 ha (by simp)
    rw [hz] at hrat
    let f : NNReal × Real → Complex := fun z => Complex.exp (-a*(↑(z.1:Real):Complex))
    have hm : Measurable f := by unfold f; fun_prop
    have hmul := hi.integral_fun_comp_mul_comp hAm hBm hm.aestronglyMeasurable hm.aestronglyMeasurable
    have hsum : (∫ w, f (A w)*f (B w) ∂P) =
      ∫ w, Complex.exp (-a*(↑(E w:Real):Complex)) ∂P := by
      apply integral_congr_ae
      filter_upwards [hc.2.2.2.1] with w hw
      have hG : G w ≤ E w := hw.1
      change Complex.exp (-a*(↑(G w:Real):Complex)) *
        Complex.exp (-a*(↑((E w-G w:NNReal):Real):Complex)) = _
      rw [← Complex.exp_add,NNReal.coe_sub hG]
      congr 1
      simp only [Complex.ofReal_sub]
      ring
    have hLA : (∫ w, f (A w) ∂P) = kappa (q:Complex) 0 / kappa (r:Complex) 0 := by
      simpa [f,A,G,H] using hrat.2.2.1
    have hLB : (∫ w, f (B w) ∂P) = kappaHat (q:Complex) 0 / kappaHat (r:Complex) 0 := by
      simpa [f,B,G,H] using hrat.2.2.2
    rw [hsum,hLA,hLB] at hmul
    let j : Real → Complex := fun t => Complex.exp (-a*(t:Complex))
    have hj : Measurable j := by unfold j; fun_prop
    have hclock : (∫ w, Complex.exp (-a*(↑(E w:Real):Complex)) ∂P) = (q:Complex)/(r:Complex) := by
      change (∫ w, j (E w:Real) ∂P) = _
      rw [← integral_map he.coe_nnreal_real.aemeasurable hj.aestronglyMeasurable,
        exponentialClockRealMeasureLaw P E he q hq hExp']
      rw [show (∫ t, j t ∂expMeasure q) = (q:Complex)/((q:Complex)+a) from
        exponentialClockComplexLaplaceTransform q hq a ha,hz]
    rw [hclock] at hmul
    have hr0 : (r:Complex) ≠ 0 := by exact_mod_cast (ne_of_gt (hq.trans_le hqr))
    field_simp [hr0,hrat.1,hrat.2.1] at hmul
    linear_combination hmul
  have prod (r : Real) (hr : 0 < r) :
      kappa (r:Complex) 0 * kappaHat (r:Complex) 0 =
        kappa 1 0 * kappaHat 1 0 * (r:Complex) := by
    rcases le_total 1 r with h | h
    · simpa using prodLaw 1 one_pos r h
    · have h' := prodLaw r hr 1 h
      simpa using h'.symm
  have intprod (q : Real) (hq : 0 < q) (theta : Real) :
      kappa (q:Complex) (-Complex.I*(theta:Complex)) *
        kappaHat (q:Complex) (Complex.I*(theta:Complex)) =
        kappa 1 0 * kappaHat 1 0 * ((q:Complex)+psi theta) := by
    let E := fun w => (p/q).toNNReal * e w
    obtain ⟨he,hExp',hInd⟩ := laws q hq
    have hf := wienerHopfIndependentAdmissibleFactorsV2 P X F Lup Ldown E q psi kappa kappaHat
      hq hX hNonCompound hLup hLdown he hExp' hInd hPsi hKappa hKappaHat
      hKappaHolomorphic hKappaHatHolomorphic hKappaContinuous hKappaHatContinuous
    have hr := wienerHopfActualLadderRatiosV2 P X F Lup Ldown E q psi kappa kappaHat
      hq hX hNonCompound hLup hLdown he hExp' hInd hPsi hKappa hKappaHat
      hKappaHolomorphic hKappaHatHolomorphic hKappaContinuous hKappaHatContinuous
    dsimp only at hf hr
    have hA := hr 0 (-Complex.I*(theta:Complex)) (by simp) (by simp [Complex.mul_re])
    have hB := hr 0 (Complex.I*(theta:Complex)) (by simp) (by simp [Complex.mul_re])
    simp only [add_zero] at hA hB
    have hc := hf.2.2.2 0 theta
    simp only [zero_mul,zero_add,sub_zero,Complex.ofReal_zero,mul_zero] at hc
    have h1 := hA.2.2.1
    have h2 := hB.2.2.2
    try simp only [zero_mul,zero_sub,zero_add,neg_neg] at h1
    try simp only [zero_mul,zero_sub,zero_add,neg_neg] at h2
    simp only [Complex.ofReal_mul] at hc
    have hc' : (kappa (q:Complex) 0 / kappa (q:Complex) (-Complex.I*(theta:Complex))) *
        (kappaHat (q:Complex) 0 / kappaHat (q:Complex) (Complex.I*(theta:Complex))) =
        (q:Complex)/((q:Complex)+psi theta) := by
      rw [← h1,← h2]
      convert hc using 2 <;> try ring
      apply integral_congr_ae
      filter_upwards [] with w
      congr 1
      push_cast
      ring
    rw [div_mul_div_comm,prod q hq] at hc'
    have hq0 : (q:Complex) ≠ 0 := by exact_mod_cast hq.ne'
    have hc0 : (q:Complex)+psi theta ≠ 0 := by
      intro hh
      rw [hh,div_zero] at hc'
      have hpq : kappa 1 0 ≠ 0 := by rw [hp1]; exact_mod_cast hp0.ne'
      have hmq : kappaHat 1 0 ≠ 0 := by rw [hm1]; exact_mod_cast hm0.ne'
      exact (div_ne_zero (mul_ne_zero (mul_ne_zero hpq hmq) hq0)
        (mul_ne_zero hA.1 hB.2.1)) hc'
    have hh := (div_eq_div_iff (mul_ne_zero hA.1 hB.2.1) hc0).mp hc'
    apply mul_left_cancel₀ hq0
    linear_combination -hh
  have hBoundary (theta : Real) :
      kappa 0 (-Complex.I * (theta:Complex)) *
        kappaHat 0 (Complex.I * (theta:Complex)) =
        kappa 1 0 * kappaHat 1 0 * psi theta := by
    apply Bridges.wienerHopfBoundaryProductV1
      (fun r => kappa (r:Complex) (-Complex.I*(theta:Complex)))
      (fun r => kappaHat (r:Complex) (Complex.I*(theta:Complex)))
      (kappa 1 0*kappaHat 1 0) (psi theta)
    · have hc : Continuous (fun r : Real => ((r:Complex),-Complex.I*(theta:Complex))) := by fun_prop
      have hs : MapsTo (fun r : Real => ((r:Complex),-Complex.I*(theta:Complex))) (Ici 0)
        {ab : Complex × Complex | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re} := by
        intro r hr; simpa [Complex.mul_re] using hr
      exact ((hKappaContinuous.comp hc.continuousOn hs) 0 (by simp)).mono Ioi_subset_Ici_self
    · have hc : Continuous (fun r : Real => ((r:Complex),Complex.I*(theta:Complex))) := by fun_prop
      have hs : MapsTo (fun r : Real => ((r:Complex),Complex.I*(theta:Complex))) (Ici 0)
        {ab : Complex × Complex | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re} := by
        intro r hr; simpa [Complex.mul_re] using hr
      exact ((hKappaHatContinuous.comp hc.continuousOn hs) 0 (by simp)).mono Ioi_subset_Ici_self
    · exact fun r hr => intprod r hr theta
  refine ⟨kPos,kNeg,hp0,hm0,fun a b ha hb => (comparison a b ha hb).1,
    fun a b ha hb => (comparison a b ha hb).2, ?_, ?_⟩
  · intro r hr
    rw [prod r hr,hp1,hm1]
    push_cast
    ring
  · intro theta
    rw [hBoundary theta,hp1,hm1]
    push_cast
    ring
