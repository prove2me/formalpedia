-- Prove2me | solution 1 for rogozinActualStableWienerHopfExtensionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:17:50.775035+00:00
-- url     : https://prove2.me/submissions/de4c697d-4845-4654-be13-756f74f597ec

import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_8e.hex_b1.Thm_noncompoundExponentialClockExtensionPreservesLevyAndLocalTimesV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_a3.hex_9b.Thm_rogozinTimePowersOfActualWienerHopfFactorsV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Theorems.hex_93.hex_c1.Thm_Kyprianou_Ch06_wienerHopfFactorisationAllFourPartsV2
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

open Kyprianou.Ch06


private def rbComplexLaw {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (k : ℂ → ℂ → ℂ) : Prop :=
    ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*k a b)


theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (Lup Ldown : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown : IsAdmissibleLocalTimeAtMaximum P F (fun s w => -X s w) Ldown)
    (psi : ℝ → ℂ)
    (hPsi : ∀ (t : NNReal) (theta : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * psi theta))
    (alpha rho : ℝ) (hRho : 0 < rho ∧ rho < 1)
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ)^(1/alpha))*X 1 w ∈ B})
    (hPos : ∀ t : NNReal, 0 < t → P {w | 0 ≤ X t w} = ENNReal.ofReal rho) :
    ∃ (ku kd : ℂ → ℂ → ℂ) (mu : Measure NNReal) (hmu : IsProbabilityMeasure mu),
      let Q := P.prod mu
      let F' (t : NNReal) := (F t).comap (Prod.fst : Omega × NNReal → Omega)
      let X' (t : NNReal) (z : Omega × NNReal) := X t z.1
      let N' (t : NNReal) (z : Omega × NNReal) := -X' t z
      let LU (t : NNReal) (z : Omega × NNReal) := Lup t z.1
      let LD (t : NNReal) (z : Omega × NNReal) := Ldown t z.1
      let e (z : Omega × NNReal) := z.2
      rbComplexLaw P X Lup ku ∧ rbComplexLaw P (fun t w => -X t w) Ldown kd ∧
      (ContinuousOn (fun ab : ℂ × ℂ => ku ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re}) ∧
      (ContinuousOn (fun ab : ℂ × ℂ => kd ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re}) ∧
      IsRealLevyProcess Q X' ∧
      IsAdmissibleLocalTimeAtMaximum Q F' X' LU ∧
      IsAdmissibleLocalTimeAtMaximum Q F' N' LD ∧
      (∀ t : NNReal, Q {z | t < e z} = ENNReal.ofReal (Real.exp (-(t:ℝ)))) ∧
      IndepFun e (fun z t => X' t z) Q ∧
      (∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
        Q {z | X' t z ∈ B} = Q {z | ((t:ℝ)^(1/alpha))*X' 1 z ∈ B}) ∧
      rbComplexLaw Q X' LU ku ∧ rbComplexLaw Q N' LD kd ∧
      ∃ cPlus cMinus : ℝ, 0 < cPlus ∧ 0 < cMinus ∧
        (∀ q : ℝ, 0 < q → ku (q:ℂ) 0 = ↑(cPlus*q^rho) ∧ kd (q:ℂ) 0 = ↑(cMinus*q^(1-rho))) ∧
        (∀ θ : ℝ, cPlus*cMinus * psi θ = ku 0 (-(Complex.I*(θ:ℂ))) * kd 0 (Complex.I*(θ:ℂ))) ∧
        (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (ku a) {b : ℂ | 0 < b.re}) ∧
        (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (kd a) {b : ℂ | 0 < b.re}) := by
  classical
  obtain ⟨ku,hKU,hCU,hDU⟩ := actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1 P F X Lup hX hLup
  let N := fun t w => -X t w
  obtain ⟨kd,hKD,hCD,hDD⟩ := actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1 P F N Ldown
    (Kyprianou.Ch07.realLevyProcessNegation P X hX) hLdown
  obtain ⟨mu,hmu,hData⟩ := noncompoundExponentialClockExtensionPreservesLevyAndLocalTimesV1
    P 1 zero_lt_one F X Lup Ldown hX hNonCompound hLup hLdown
  letI : IsProbabilityMeasure mu := hmu
  let Q := P.prod mu
  let F' (t : NNReal) := (F t).comap (Prod.fst : Omega × NNReal → Omega)
  let X' (t : NNReal) (z : Omega × NNReal) := X t z.1
  let LU (t : NNReal) (z : Omega × NNReal) := Lup t z.1
  let LD (t : NNReal) (z : Omega × NNReal) := Ldown t z.1
  let e (z : Omega × NNReal) := z.2
  obtain ⟨hX',hNC',hU',hD',he,hInd,hInt,hFub⟩ := hData
  have hCyl (D : Set Omega) : Q (Prod.fst ⁻¹' D) = P D := by
    have hEq : (Prod.fst : Omega × NNReal → Omega) ⁻¹' D = D ×ˢ (univ : Set NNReal) := by
      ext z; simp
    change (P.prod mu) (Prod.fst ⁻¹' D) = P D
    rw [hEq,Measure.prod_prod,measure_univ,mul_one]
  have hPathM : Measurable (fun w t => X t w) := measurable_pi_iff.mpr hX.1
  have hPathI : IndepFun e (fun z t => X' t z) Q := by
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro D A hD hA
    have hm : MeasurableSet ((fun w t => X t w) ⁻¹' A) := hPathM hA
    change Q ((Prod.snd ⁻¹' D) ∩ (Prod.fst ⁻¹' ((fun w t => X t w) ⁻¹' A))) = _
    have hR : (Prod.snd : Omega × NNReal → NNReal) ⁻¹' D ∩
        (Prod.fst ⁻¹' ((fun w t => X t w) ⁻¹' A)) = ((fun w t => X t w) ⁻¹' A) ×ˢ D := by
      ext z; simp [and_comm]
    have hR' : (Prod.snd : Omega × NNReal → NNReal) ⁻¹' D = (univ : Set Omega) ×ˢ D := by ext z; simp
    rw [hR,hR',show Q = P.prod mu from rfl,Measure.prod_prod,Measure.prod_prod,measure_univ,one_mul]
    rw [← show Q (Prod.fst ⁻¹' ((fun w t => X t w) ⁻¹' A)) = _ from hCyl _]
    exact mul_comm _ _
  have hStable' (t : NNReal) (ht : 0 < t) (B : Set ℝ) (hB : MeasurableSet B) :
      Q {z | X' t z ∈ B} = Q {z | ((t:ℝ)^(1/alpha))*X' 1 z ∈ B} := by
    change Q (Prod.fst ⁻¹' {w | X t w ∈ B}) =
      Q (Prod.fst ⁻¹' {w | ((t:ℝ)^(1/alpha))*X 1 w ∈ B})
    rw [hCyl,hCyl]
    exact hStable t ht B hB
  have hPos' (t : NNReal) (ht : 0 < t) : Q {z | 0 ≤ X' t z} = ENNReal.ofReal rho := by
    change Q (Prod.fst ⁻¹' {w | 0 ≤ X t w}) = _
    rw [hCyl,hPos t ht]
  have hPsi' : ∀ (t : NNReal) (theta : ℝ),
      (∫ z, Complex.exp (Complex.I * (↑(theta * X' t z) : ℂ)) ∂Q) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * psi theta) := by
    intro t theta
    exact (hInt (fun w => Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)))).trans (hPsi t theta)
  have hK' (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (r : NNReal) :
      (∫ z, let t := inverseLocalTime LU r z
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X' (t.untopD 0) z) : ℂ))) ∂Q) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*ku a b) := by
    exact (hInt (fun w => let t := inverseLocalTime Lup r w
      if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
        b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))))).trans (hKU a b ha hb r)
  have hKD' (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (r : NNReal) :
      (∫ z, let t := inverseLocalTime LD r z
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum (fun s w => -X' s w) (t.untopD 0) z) : ℂ))) ∂Q) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kd a b) := by
    exact (hInt (fun w => let t := inverseLocalTime Ldown r w
      if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
        b * (↑(runningMaximum N (t.untopD 0) w) : ℂ))))).trans (hKD a b ha hb r)
  have hKUp : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
    (∫ z, let t := inverseLocalTime LU r z
      if t = ⊤ then 0 else Complex.exp
        (-a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) -
          b * (↑(runningMaximum X' (t.untopD 0) z) : ℂ)) ∂Q) =
      Complex.exp (-(↑(r : ℝ) : ℂ)*ku a b) := by
    intro a b ha hb r
    simpa only [neg_add,neg_mul,sub_eq_add_neg] using hK' a b ha hb r
  have hKDown : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
    (∫ z, let t := inverseLocalTime LD r z
      if t = ⊤ then 0 else Complex.exp
        (-a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) -
          b * (↑(runningMaximum (fun s w => -X' s w) (t.untopD 0) z) : ℂ)) ∂Q) =
      Complex.exp (-(↑(r : ℝ) : ℂ)*kd a b) := by
    intro a b ha hb r
    simpa only [neg_add,neg_mul,sub_eq_add_neg] using hKD' a b ha hb r
  have heOne (t : NNReal) : Q {z | t < e z} = ENNReal.ofReal (Real.exp (-(t:ℝ))) := by
    simpa only [neg_mul,one_mul] using he t
  have hW := wienerHopfFactorisationAllFourPartsV2 Q X' F' LU LD e 1 psi ku kd
    zero_lt_one hX' hNC' hU' hD' measurable_snd he hInd hPsi' hKUp hKDown
    (fun a ha => hDU a ha.le) (fun a ha => hDD a ha.le) hCU hCD
  obtain ⟨_,_,_,_,_,_,_,cu0,cd0,_,_,_,_,hProd,hBound⟩ := hW
  obtain ⟨cPlus,cMinus,hcPlus,hcMinus,hPower⟩ :=
    rogozinTimePowersOfActualWienerHopfFactorsV1 Q X' F' LU LD e 1 psi ku kd
      zero_lt_one hX' hNC' hU' hD' measurable_snd he hInd hPsi' hKUp hKDown
      (fun a ha => hDU a ha.le) (fun a ha => hDD a ha.le) hCU hCD rho hRho hPos'
  have hCoe : (↑(cPlus*cMinus) : ℂ) = ↑(cu0*cd0) := by
    have h := hProd 1 zero_lt_one
    rw [(hPower 1 zero_lt_one).1,(hPower 1 zero_lt_one).2] at h
    simpa only [Real.one_rpow,mul_one,← Complex.ofReal_mul] using h
  refine ⟨ku,kd,mu,hmu,hKU,hKD,hCU,hCD,hX',hU',hD',heOne,hPathI,hStable',
    hK',hKD',cPlus,cMinus,hcPlus,hcMinus,hPower,?_,hDU,hDD⟩
  intro θ
  have h : (↑(cu0*cd0):ℂ)*psi θ = ku 0 (-(Complex.I*(θ:ℂ))) * kd 0 (Complex.I*(θ:ℂ)) := by
    simpa only [Complex.ofReal_mul,neg_mul] using hBound θ
  rw [← hCoe] at h
  simpa only [Complex.ofReal_mul] using h
