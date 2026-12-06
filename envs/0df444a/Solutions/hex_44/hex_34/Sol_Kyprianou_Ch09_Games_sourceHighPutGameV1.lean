-- Prove2me | solution 1 for Kyprianou.Ch09.Games.sourceHighPutGameV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:53:20.761368+00:00
-- url     : https://prove2.me/submissions/583e5077-92f9-4de3-b27e-360cd131e034

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame
import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_ab.hex_05.Thm_Kyprianou_Ch09_Games_sourceBVExponentStrictlyExceedsMeanV1
import Theorems.hex_ee.hex_ce.Thm_Kyprianou_Ch09_Games_sourceZeroMcKeanFormulaV1
import Theorems.hex_6d.hex_da.Thm_Kyprianou_Ch09_Games_zeroDiscountPutPremiumAtStrikeV1
import Theorems.hex_7c.hex_e2.Thm_Kyprianou_Ch09_Games_highPenaltyPutSaddleFromStoppedOptionV1
import Theorems.hex_1d.hex_e6.Thm_Kyprianou_Ch09_Games_sourceBoundedGameIntegrableV1
import Theorems.hex_0f.hex_78.Thm_Kyprianou_Ch09_sourceBVPositiveDriftV1
import Theorems.hex_d8.hex_a3.Thm_Kyprianou_Ch09_McKean_mckeanActualKilledInfimum
import Theorems.hex_15.hex_9b.Thm_Kyprianou_Ch09_McKean_mckeanCandidateInfimumEnvelope
import Theorems.hex_4b.hex_90.Thm_Kyprianou_Ch09_McKean_mckeanStoppedHinge
import Theorems.hex_0e.hex_29.Thm_Kyprianou_Ch09_McKean_mckeanFiniteThresholdContact
import Theorems.hex_66.hex_75.Thm_Kyprianou_Ch09_McKean_sourceStrictBelowAdmissible
import Theorems.hex_9b.hex_d1.Thm_Kyprianou_Ch09_McKean_sourceStoppedStateJointLaw
import Theorems.hex_ef.hex_74.Thm_Kyprianou_Ch09_McKean_stoppedBoundedPayoffIntegrable
import Theorems.hex_b7.hex_eb.Thm_Kyprianou_Ch09_McKean_stoppingEnvelopeAssembly

open MeasureTheory Filter Set
open Kyprianou.Ch09.B1 Kyprianou.Ch09.Games
open scoped NNReal
set_option autoImplicit false

/-- The exact high-penalty branch of 9.14 with the original terminal-zero
contract. No assertion about the inconsistent original low branch is needed. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X S : ℝ≥0 → Ω → ℝ) (ψ W : ℝ → ℝ) (d : ℝ) (Jm : Measure ℝ) (K δ : ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S Jm)
    (hMean : Integrable (S 1) P)
    (hDrift : 0 < (∫ w, S 1 w ∂P) ∧ (∫ w, S 1 w ∂P) < d)
    (hψ : 0 < ψ 1) (hK : 0 < K) (hδ : 0 < δ) (hW : IsScale ψ 0 W) :
    let p := d - ∫ w, S 1 w ∂P
    let z := gameLowerBarrier K p (ψ 1)
    let critical := gameCriticalPenalty K p (ψ 1) W
    0 ≤ critical ∧ (critical ≤ δ →
      ∀ x : ℝ,
        penalisedPutGame P F X K δ x = putGameCandidate K (ψ 1) z x W ∧
        PutGameSaddle P F X K δ x
          (fun w => firstStrictBelow (fun t ξ => x + X t ξ) z w) (fun _ => ⊤)) := by
  intro p z critical
  let E := Unit
  let ν : Measure E := Measure.dirac ()
  let e : E → WithTop ℝ≥0 := fun _ => ⊤
  haveI : IsProbabilityMeasure ν := Measure.dirac.isProbabilityMeasure
  have he : AEMeasurable e ν := aemeasurable_const
  have hD : McKeanDomain P ν X 0 e :=
    ⟨Or.inl ⟨rfl,ae_of_all _ fun _ => rfl⟩, Or.inr ⟨rfl,
      (Kyprianou.Ch09.sourceBVPositiveDriftV1 P F X S ψ d Jm hX hBV hMean hDrift.2).1⟩⟩
  let m := killedInfimumMoment P ν X e
  let V := mckeanPutFormula P ν X e K
  obtain ⟨hmExact,hVExact⟩ := sourceZeroMcKeanFormulaV1 P ν F X S ψ W d Jm K
    hX hBV hMean hDrift.2 hψ hW hK
  have hZ : Real.log (K*m) = z := by
    change Real.log (K * killedInfimumMoment P ν X e) = Real.log (K*p/ψ 1)
    rw [hmExact,mul_div_assoc]
  obtain ⟨hI,hIn⟩ := Kyprianou.Ch09.McKean.mckeanActualKilledInfimum P ν F X e 0 K
    hX he hK hD
  obtain ⟨hm,_,hVC,hMaj,hTouch,_⟩ := Kyprianou.Ch09.McKean.mckeanCandidateInfimumEnvelope
    (P.prod ν) (fun u : Ω × E => pathInfAt X (e u.2) u.1) hI hIn K hK
  change 0 < m at hm
  change Continuous V at hVC
  change (∀ y, putGain K y ≤ V y ∧ V y ≤ K) at hMaj
  change (∀ y, y ≤ Real.log (K*m) → V y = putGain K y) at hTouch
  have hVBound (y : ℝ) : 0 ≤ V y ∧ V y ≤ K :=
    ⟨(le_max_right _ _).trans (hMaj y).1,(hMaj y).2⟩
  have hHinge (y : ℝ) : Integrable (fun u : Ω × E =>
      max (K*m-Real.exp (y+pathInfAt X (e u.2) u.1)) 0) (P.prod ν) := by
    have hE : AEMeasurable (fun u : Ω × E => Real.exp (y+pathInfAt X (e u.2) u.1)) (P.prod ν) :=
      Real.measurable_exp.comp_aemeasurable
        ((aemeasurable_const : AEMeasurable (fun _ : Ω × E => y) (P.prod ν)).add hI)
    have hJ : AEMeasurable (fun u : Ω × E => max (K*m-Real.exp (y+pathInfAt X (e u.2) u.1)) 0)
        (P.prod ν) :=
      ((aemeasurable_const : AEMeasurable (fun _ : Ω × E => K*m) (P.prod ν)).sub hE).max
        aemeasurable_const
    refine (integrable_const (K*m)).mono' hJ.aestronglyMeasurable ?_
    exact ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ (Real.exp_nonneg _)) (mul_nonneg hK.le hm.le)
  have hA : Antitone V := by
    intro x y hxy
    apply div_le_div_of_nonneg_right _ hm.le
    apply integral_mono (hHinge y) (hHinge x)
    intro u
    exact max_le_max (sub_le_sub_left (Real.exp_le_exp.mpr (add_le_add_left hxy _)) _) le_rfl
  have hp : 0 < p := sub_pos.mpr hDrift.2
  have hPr : p < ψ 1 := sourceBVExponentStrictlyExceedsMeanV1 P X S ψ d Jm hBV hMean hDrift.1
  have hAC : Antitone (fun x => putGameCandidate K (ψ 1) z x W) := hVExact ▸ hA
  obtain ⟨hCrit,hPremium⟩ := zeroDiscountPutPremiumAtStrikeV1 K p (ψ 1) W ψ hK hp hPr.le hW hAC
  refine ⟨hCrit,fun hδc x => ?_⟩
  have hG : Measurable (putGain K) := (measurable_const.sub Real.measurable_exp).max measurable_const
  have hGBound (y : ℝ) : 0 ≤ putGain K y ∧ putGain K y ≤ K :=
    ⟨le_max_right _ _,max_le (sub_le_self _ (Real.exp_nonneg _)) hK.le⟩
  let τ := fun w => firstStrictBelow (fun t ξ => x + X t ξ) z w
  have hτ := Kyprianou.Ch09.McKean.sourceStrictBelowAdmissible P F X hX x z
  have hC := Kyprianou.Ch09.McKean.mckeanFiniteThresholdContact P ν F X e 0 K hX he hK hD x
  dsimp only at hC
  rw [show Real.log (K * killedInfimumMoment P ν X e) = z from hZ] at hC
  have hContact : ∀ᵐ w ∂P, ∀ t : ℝ≥0, τ w = ↑t → V (x+X t w) = putGain K (x+X t w) :=
    hC.mono fun w hw t ht => hTouch _ (by rw [hZ]; exact hw t ht)
  have hC' := Kyprianou.Ch09.McKean.mckeanStoppedHinge P ν F X e 0 K hX he hK hD x
  dsimp only at hC'
  rw [show Real.log (K * killedInfimumMoment P ν X e) = z from hZ] at hC'
  have hInt (J : ℝ → ℝ) (hJ : Measurable J) (hb : ∀ y, 0 ≤ J y ∧ J y ≤ K)
      (ρ : Ω → WithTop ℝ≥0) (hρ : AdmissibleStop F ρ) :
      Integrable (stoppedGain X J 0 x (fun _ => 0) ρ) P := by
    obtain ⟨hρm,hU,_,_⟩ := Kyprianou.Ch09.McKean.sourceStoppedStateJointLaw P F X hX ρ hρ
    exact Kyprianou.Ch09.McKean.stoppedBoundedPayoffIntegrable
      P X J 0 x K le_rfl hJ hb ρ hρm (measurable_snd.comp hU)
  have hEq : stoppedGain X (putGain K) 0 x (fun _ => 0) τ =ᵐ[P]
      stoppedGain X V 0 x (fun _ => 0) τ := by
    filter_upwards [hContact] with w hw
    cases ht : τ w using WithTop.recTopCoe with
    | top => simp [stoppedGain,ht]
    | coe t => simp [stoppedGain,ht,hw t ht]
  have hOpt := (Kyprianou.Ch09.McKean.stoppingEnvelopeAssembly P F X (putGain K) V 0 x
    (fun y => (hMaj y).1) (hInt (putGain K) hG hGBound) (hInt V hVC.measurable hVBound)
    hC'.1 τ hτ hEq (hC'.2 τ hτ (ae_of_all _ fun _ => le_rfl))).1
  have hHi (y : ℝ) : V y ≤ putGain K y + δ := by
    rw [show V y = putGameCandidate K (ψ 1) z y W from congrFun hVExact y]
    exact (hPremium y).trans (add_le_add_right hδc _)
  obtain ⟨hVal,hSad⟩ := highPenaltyPutSaddleFromStoppedOptionV1 P F X K δ x V τ hτ (hVBound x).1
    hOpt hK.le hHi hContact
    (fun ρ hρ hle => ⟨hInt V hVC.measurable hVBound ρ hρ,hC'.2 ρ hρ (ae_of_all _ hle)⟩)
    (fun σ hσ => sourceBoundedGameIntegrableV1 P F X hX (putGain K)
      (fun y => putGain K y + δ) 0 x (K+δ) 0 δ le_rfl hG (hG.add measurable_const)
      (fun y => ⟨(hGBound y).1,(hGBound y).2.trans (le_add_of_nonneg_right hδ.le)⟩)
      (fun y => ⟨add_nonneg (hGBound y).1 hδ.le,add_le_add_left (hGBound y).2 _⟩) τ σ hτ hσ)
  exact ⟨hVal.trans (congrFun hVExact x),hSad⟩
