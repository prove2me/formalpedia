-- Prove2me | solution 1 for actualStableNormalizedDualHeightPowersV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:25:15.781607+00:00
-- url     : https://prove2.me/submissions/ee971841-6b00-461a-8938-762d0b87d9c6

import Theorems.hex_8f.hex_64.Thm_rogozinStableSignedRegularityAndNegativeScalingV1
import Theorems.hex_8f.hex_d8.Thm_rogozinActualStableWienerHopfExtensionV1
import Theorems.hex_e7.hex_4d.Thm_rogozinActualRealLadderExponentFromComplexV1
import Theorems.hex_1b.hex_39.Thm_rogozinActualStableHeightPowerSingleClockV1
import Theorems.hex_8b.hex_c6.Thm_rogozinNontrivialBoundaryForcesPositiveHeightConstantV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_55.hex_a2.Thm_noncompoundCharacteristicExponentNotZeroV1
import Theorems.hex_c6.hex_36.Thm_actualDualRegularLaddersNormalizeDescendingClockOnlyV1
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (Lup Ldown : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown : IsAdmissibleLocalTimeAtMaximum P F (fun t w => -X t w) Ldown)
    (hRdown : IsRegularFor P (fun t w => -X t w) 0 (Ici 0))
    (psi : ℝ → ℂ)
    (hPsi : ∀ (t : NNReal) (theta : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * psi theta))
    (alpha rho : ℝ) (ha : 0 < alpha) (hRho : 0 < rho ∧ rho < 1)
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ)^(1/alpha))*X 1 w ∈ B})
    (hPos : ∀ t : NNReal, 0 < t → P {w | 0 ≤ X t w} = ENNReal.ofReal rho)
    (c : ENNReal) (hc : 0 < c)
    (hStrict : ∀ t : NNReal, 0 < t → c ≤ P {w | 0 < X t w}) :
    let N := fun t w => -X t w
    let H (Z : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
        (k : ℂ → ℂ → ℂ) (C p : ℝ) : Prop :=
      (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
        (∫ w, let t := inverseLocalTime L r w
          if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            b * (↑(runningMaximum Z (t.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑(r : ℝ) : ℂ)*k a b)) ∧
      0 < C ∧ (∀ s : ℝ, 0 < s → (k 0 (s:ℂ)).re = C*s^p)
    ∃ (L' : NNReal → Ω → NNReal) (ku kd : ℂ → ℂ → ℂ) (Cu Cd : ℝ),
      IsAdmissibleLocalTimeAtMaximum P F N L' ∧
      H X Lup ku Cu (alpha*rho) ∧ H N L' kd Cd (alpha*(1-rho)) ∧
      (∀ θ : ℝ, ku 0 (-(Complex.I*(θ:ℂ))) * kd 0 (Complex.I*(θ:ℂ)) = psi θ) := by
  classical
  let N := fun t w => -X t w
  have hN := Kyprianou.Ch07.realLevyProcessNegation P X hX
  obtain ⟨ku,kd,mu,hmu,hKU,hKD,hCU,hCD,hX',hU',hD',heOne,hPathI,hStable',hKU',hKD',
    cp,cm,hcp,hcm,hPower,hBound,hHolU,hHolD⟩ :=
    rogozinActualStableWienerHopfExtensionV1 P F X Lup Ldown hX hNC hLup hLdown psi hPsi alpha rho hRho hStable hPos
  letI : IsProbabilityMeasure mu := hmu
  let Q := P.prod mu
  let F' (t : NNReal) := (F t).comap (Prod.fst : Ω × NNReal → Ω)
  let X' (t : NNReal) (z : Ω × NNReal) := X t z.1
  let N' (t : NNReal) (z : Ω × NNReal) := -X' t z
  let LU (t : NNReal) (z : Ω × NNReal) := Lup t z.1
  let LD (t : NNReal) (z : Ω × NNReal) := Ldown t z.1
  let e (z : Ω × NNReal) := z.2
  have hCyl (D : Set Ω) : Q (Prod.fst ⁻¹' D) = P D := by
    have hE : (Prod.fst : Ω × NNReal → Ω) ⁻¹' D = D ×ˢ (univ : Set NNReal) := by ext z; simp
    change (P.prod mu) (Prod.fst ⁻¹' D) = P D
    rw [hE,Measure.prod_prod,measure_univ,mul_one]
  have hPos' (t : NNReal) (ht : 0 < t) : Q {z | 0 ≤ X' t z} = ENNReal.ofReal rho := by
    change Q (Prod.fst ⁻¹' {w | 0 ≤ X t w}) = _
    rw [hCyl,hPos t ht]
  have hStrict' (t : NNReal) (ht : 0 < t) : c ≤ Q {z | 0 < X' t z} := by
    change c ≤ Q (Prod.fst ⁻¹' {w | 0 < X t w})
    rw [hCyl]
    exact hStrict t ht
  obtain ⟨_,_,hNS',hNSN',hStableN'⟩ := rogozinStableSignedRegularityAndNegativeScalingV1 Q X' alpha rho hX' hRho hStable' hPos' c hc hStrict'
  have hN' := Kyprianou.Ch07.realLevyProcessNegation Q X' hX'
  have hNegPath : Measurable (fun f : NNReal → ℝ => fun t => -f t) :=
    measurable_pi_iff.mpr (fun t => (measurable_pi_apply t).neg)
  have hPathIN : IndepFun e (fun z t => N' t z) Q := hPathI.comp measurable_id hNegPath
  let Kplus (a b : ℝ) := (ku (a:ℂ) (b:ℂ)).re
  let Kminus (a b : ℝ) := (kd (a:ℂ) (b:ℂ)).re
  obtain ⟨hRealU,hLimU⟩ := rogozinActualRealLadderExponentFromComplexV1 Q X' LU ku hKU' hCU
  obtain ⟨hRealD,hLimD⟩ := rogozinActualRealLadderExponentFromComplexV1 Q N' LD kd hKD' hCD
  have hTimeU (q : ℝ) (hq : 0 < q) : Kplus q 0 = cp*q^rho := by
    simpa only [Kplus,Complex.ofReal_zero,Complex.ofReal_re] using
      congrArg Complex.re (hPower q hq).1
  have hTimeD (q : ℝ) (hq : 0 < q) : Kminus q 0 = cm*q^(1-rho) := by
    simpa only [Kminus,Complex.ofReal_zero,Complex.ofReal_re] using
      congrArg Complex.re (hPower q hq).2
  have hPowU := rogozinActualStableHeightPowerSingleClockV1 Q X' F' LU Kplus alpha rho cp ha hcp hX' hStable' hNS' hU'
    hRealU hTimeU (fun b hb => hLimU b hb.le) e measurable_snd hPathI heOne
  have hPowD := rogozinActualStableHeightPowerSingleClockV1 Q N' F' LD Kminus alpha (1-rho) cm ha hcm hN' hStableN' hNSN' hD'
    hRealD hTimeD (fun b hb => hLimD b hb.le) e measurable_snd hPathIN heOne
  obtain ⟨ξ,hξ⟩ := noncompoundCharacteristicExponentNotZeroV1 P X hX hNC psi hPsi
  have hNorm : (cp:ℂ)*(cm:ℂ)*psi ξ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hcp.ne') (by exact_mod_cast hcm.ne')) hξ
  have hUK : ku 0 (-(Complex.I*(ξ:ℂ))) ≠ 0 := by
    intro hz
    apply hNorm
    rw [hBound ξ,hz,zero_mul]
  have hDK : kd 0 (-(Complex.I*((-ξ:ℝ):ℂ))) ≠ 0 := by
    intro hz
    have hz' : kd 0 (Complex.I*(ξ:ℂ)) = 0 := by simpa using hz
    apply hNorm
    rw [hBound ξ,hz',mul_zero]
  have hCplus : 0 < Kplus 0 1 := by
    simpa only [Kplus,Complex.ofReal_zero,Complex.ofReal_one] using
      rogozinNontrivialBoundaryForcesPositiveHeightConstantV1 P X Lup hX ku hKU ⟨ξ,hUK⟩
  have hCminus : 0 < Kminus 0 1 := by
    simpa only [Kminus,Complex.ofReal_zero,Complex.ofReal_one] using
      rogozinNontrivialBoundaryForcesPositiveHeightConstantV1 P N Ldown hN kd hKD ⟨-ξ,hDK⟩
  have hTUp : 0 < (ku 1 0).re := by
    have hu := hTimeU 1 one_pos
    simp only [Kplus,Complex.ofReal_one,Complex.ofReal_zero,Real.one_rpow,mul_one] at hu
    rwa [hu]
  have hTDown : 0 < (kd 1 0).re := by
    have hd := hTimeD 1 one_pos
    simp only [Kminus,Complex.ofReal_one,Complex.ofReal_zero,Real.one_rpow,mul_one] at hd
    rwa [hd]
  obtain ⟨d,hd,hLnew,hKDnew,hNormNew⟩ :=
    actualDualRegularLaddersNormalizeDescendingClockOnlyV1 P F X Lup Ldown hX hNC hLup hLdown
      hRdown psi ku kd hPsi hKU hKD
      (fun a ha => hHolU a ha.le) (fun a ha => hHolD a ha.le) hCU hCD hTUp hTDown
  let cD : ℝ := d
  have hcD : 0 < cD := by exact_mod_cast hd
  let LD' (t : NNReal) (w : Ω) := d*Ldown t w
  let kD' (a b : ℂ) := kd a b / (cD:ℂ)
  refine ⟨LD',ku,kD',Kplus 0 1,Kminus 0 1/cD,hLnew,
    ⟨hKU,hCplus,?_⟩,⟨hKDnew,div_pos hCminus hcD,?_⟩,?_⟩
  · intro s hs
    simpa only [Kplus,Complex.ofReal_zero,mul_comm] using hPowU s hs
  · intro s hs
    have hD : (kd 0 (s:ℂ)).re = Kminus 0 1 * s^(alpha*(1-rho)) := by
      simpa only [Kminus,Complex.ofReal_zero,mul_comm] using hPowD s hs
    have hRe : (kD' 0 (s:ℂ)).re = (kd 0 (s:ℂ)).re / cD := by
      dsimp only [kD']
      rw [div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re]
      simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,div_eq_mul_inv]
    rw [hRe,hD]
    ring
  · intro θ
    simpa only [neg_mul] using hNormNew θ
