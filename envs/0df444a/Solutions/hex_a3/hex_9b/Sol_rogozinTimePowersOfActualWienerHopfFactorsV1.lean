-- Prove2me | solution 1 for rogozinTimePowersOfActualWienerHopfFactorsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:55:14.185423+00:00
-- url     : https://prove2.me/submissions/9e39d4bb-4413-461a-9e98-ee7fd1281e58

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Theorems.hex_78.hex_11.Thm_CohnElkies_integral_complexFrullaniKernel
import Mathlib
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Theorems.hex_93.hex_c1.Thm_Kyprianou_Ch06_wienerHopfFactorisationAllFourPartsV2
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

private lemma rbTimePowerCore {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (κ κhat : ℂ → ℂ → ℂ) (rho cPlus cMinus : ℝ)
    (hRho : 0 < rho ∧ rho < 1) (hcMinus : 0 < cMinus)
    (hMeas : ∀ t, Measurable (X t))
    (hPos : ∀ t : NNReal, 0 < t →
      P {w | 0 ≤ X t w} = ENNReal.ofReal rho)
    (hDown : ∀ q : ℝ, 0 < q →
      κhat (q : ℂ) 0 = (cMinus : ℂ) * Complex.exp (
        ∫ t in Ioi (0:ℝ), ∫ w, if X t.toNNReal w < 0 then
          (Complex.exp (↑(-t) : ℂ) - Complex.exp (-(q : ℂ) * (t : ℂ))) / (t : ℂ)
          else 0 ∂P))
    (hProduct : ∀ q : ℝ, 0 < q → κ (q : ℂ) 0 * κhat (q : ℂ) 0 = ↑(cPlus*cMinus*q)) :
    ∀ q : ℝ, 0 < q → κ (q : ℂ) 0 = ↑(cPlus*q^rho) ∧
      κhat (q : ℂ) 0 = ↑(cMinus*q^(1-rho)) := by
  intro q hq
  have hNeg (t : NNReal) (ht : 0 < t) : (P {w | X t w < 0}).toReal = 1-rho := by
    have he : {w | X t w < 0} = {w | 0 ≤ X t w}ᶜ := by
      ext w
      simp [not_le]
    rw [he, measure_compl (measurableSet_le measurable_const (hMeas t)) (measure_ne_top _ _),
        measure_univ, hPos t ht, ENNReal.toReal_sub_of_le, ENNReal.toReal_one,
        ENNReal.toReal_ofReal hRho.1.le]
    · simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hRho.2.le
    · exact ENNReal.one_ne_top
  let F (t : ℝ) : ℂ := (Complex.exp (↑(-t) : ℂ) -
    Complex.exp (-(q : ℂ) * (t : ℂ))) / (t : ℂ)
  have hi (t : ℝ) (ht : 0 < t) :
      (∫ w, if X t.toNNReal w < 0 then F t else 0 ∂P) = ((1-rho : ℝ) : ℂ) * F t := by
    have hM : MeasurableSet {w | X t.toNNReal w < 0} :=
      measurableSet_lt (hMeas _) measurable_const
    have hPosT : (0:NNReal) < t.toNNReal := Real.toNNReal_pos.mpr ht
    rw [show (fun w => if X t.toNNReal w < 0 then F t else 0) =
      ({w | X t.toNNReal w < 0} : Set Ω).indicator (fun _ => F t) from rfl,
      integral_indicator hM, setIntegral_const, measureReal_def, hNeg _ hPosT,
      Complex.real_smul]
  have hL : (∫ t in Ioi (0:ℝ), F t) = (Real.log q : ℂ) := by
    convert CohnElkies.integral_complexFrullaniKernel (z := (1:ℂ)) (w := (q:ℂ))
      (by simp) (by simpa using hq) using 1
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp [F, CohnElkies.complexFrullaniKernel]
    · rw [Complex.log_one, sub_zero, ← Complex.ofReal_log hq.le]
  have hOuter :
      (∫ t in Ioi (0:ℝ), ∫ w, if X t.toNNReal w < 0 then F t else 0 ∂P) =
        ((1-rho : ℝ) : ℂ) * (Real.log q : ℂ) := by
    rw [← hL, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => hi t ht)
  have hhat : κhat (q : ℂ) 0 = ↑(cMinus*q^(1-rho)) := by
    rw [hDown q hq, hOuter, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul,
      Real.rpow_def_of_pos hq]
    rw [mul_comm (1-rho)]
  refine ⟨?_,hhat⟩
  have hHatNe : κhat (q : ℂ) 0 ≠ 0 := by
    rw [hhat]
    exact_mod_cast (mul_pos hcMinus (Real.rpow_pos_of_pos hq (1-rho))).ne'
  apply mul_right_cancel₀ hHatNe
  rw [hProduct q hq, hhat, ← Complex.ofReal_mul]
  congr 1
  have hP : q ^ rho * q ^ (1-rho) = q := by
    rw [← Real.rpow_add hq, show rho+(1-rho)=1 by ring, Real.rpow_one]
  rw [show (cPlus*q^rho)*(cMinus*q^(1-rho)) = cPlus*cMinus*(q^rho*q^(1-rho)) by ring, hP]

open Kyprianou.Ch06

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
      {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (rho : Real) (hRho : 0 < rho ∧ rho < 1)
    (hPos : ∀ t : NNReal, 0 < t →
      P {w | 0 ≤ X t w} = ENNReal.ofReal rho) :
    ∃ cPlus cMinus : Real, 0 < cPlus ∧ 0 < cMinus ∧
      ∀ q : Real, 0 < q →
        kappa (q : Complex) 0 = ↑(cPlus*q^rho) ∧
        kappaHat (q : Complex) 0 = ↑(cMinus*q^(1-rho)) := by
  have hWH := wienerHopfFactorisationAllFourPartsV2 P X F Lup Ldown e p psi kappa kappaHat
    hp hX hNonCompound hLup hLdown hExpMeas hExp hExpIndependent hPsi
    hKappa hKappaHat hKappaHolomorphic hKappaHatHolomorphic hKappaContinuous hKappaHatContinuous
  obtain ⟨_,_,_,_,_,_,_,hK⟩ := hWH
  obtain ⟨cPlus,cMinus,hcPlus,hcMinus,_,hDown,hProd,_⟩ := hK
  refine ⟨cPlus,cMinus,hcPlus,hcMinus,?_⟩
  apply rbTimePowerCore P X kappa kappaHat rho cPlus cMinus hRho hcMinus hX.1 hPos _ hProd
  intro q hq
  simpa only [zero_mul,add_zero,neg_mul] using hDown (q:Complex) 0
    (by simpa using hq) (by norm_num)
