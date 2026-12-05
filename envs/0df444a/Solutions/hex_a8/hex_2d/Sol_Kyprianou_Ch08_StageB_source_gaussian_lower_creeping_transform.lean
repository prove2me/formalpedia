-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_gaussian_lower_creeping_transform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:20:45.789281+00:00
-- url     : https://prove2.me/submissions/6609af1e-587e-4f23-b9b6-81c100496c87

import Definitions.hex_74.hex_95.Def_Kyprianou_Ch08_Exercise86_v3
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_dc.hex_60.Thm_Kyprianou_Ch08_StageB_source_spectrally_negative_real_levy_version
import Theorems.hex_97.hex_04.Thm_Kyprianou_Ch08_StageB_source_filtered_avram_exact_triplet
import Theorems.hex_88.hex_aa.Thm_Kyprianou_Ch08_StageB_source_result81_levy_root_domain
import Theorems.hex_fe.hex_5c.Thm_Kyprianou_Ch08_StageB_gaussian_source_common_product_actual_drawdown_ratios
import Theorems.hex_c5.hex_0b.Thm_Kyprianou_Ch06_real_levy_triplet_left_limits_on_independent_product
import Theorems.hex_a3.hex_9a.Thm_realLevyTripletAndLeftVersionPreservedByCompletionV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Theorems.hex_38.hex_13.Thm_Kyprianou_Ch06_WorkerA_positiveRegularityGaussian
import Theorems.hex_52.hex_47.Thm_Kyprianou_Ch06_compoundPoissonOpenUpperEntranceIsIrregularV1
import Theorems.hex_69.hex_0b.Thm_Kyprianou_Ch07_gaussianComponentUpwardCreeping
import Theorems.hex_c7.hex_51.Thm_Kyprianou_Ch07_upwardCreepingLadderDrift
import Theorems.hex_e8.hex_63.Thm_completedNaturalFiltrationNullCompleteAndActualCoordinatesAdaptedV1
import Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
import Theorems.hex_23.hex_25.Thm_realLevyRunningMaximumPathwiseControlsV1
import Theorems.hex_e7.hex_4d.Thm_rogozinActualRealLadderExponentFromComplexV1
import Theorems.hex_a2.hex_ad.Thm_Kyprianou_Ch08_StageB_actual_clock_killed_creeping_renewal
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1
import Theorems.hex_f8.hex_5b.Thm_Kyprianou_Ch08_StageB_source_normalized_ladder_drift_gaussian_half
import Theorems.hex_53.hex_ce.Thm_Kyprianou_Ch08_StageB_source_normalized_descending_factor_of_calendar_drawdown_ratio
import Theorems.hex_c6.hex_da.Thm_Kyprianou_Ch08_StageB_real_drawdown_ratio_from_completed_common_product
import Theorems.hex_e5.hex_56.Thm_Kyprianou_Ch08_StageB_lower_passage_contact_preserved_on_completed_calendar_product
import Theorems.hex_a2.hex_0c.Thm_Kyprianou_Ch08_StageB_source_gaussian_lower_origin_contact_mass_one

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch06 Kyprianou.Ch05

theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (hσ : 0 < D.gaussianCoefficient ^ 2) :
    let p := fun a : ℝ => (P {ω | postPassageValue D.X
      (tauMinus D.X (-a) ω) ω = some (-a)}).toReal
    ContinuousOn p (Ici 0) ∧
      ∀ β : ℝ, Phi ψ 0 < β →
        IntegrableOn (fun a : ℝ => Real.exp (-β * a) * p a) (Ioi 0) ∧
        (∫ a in Ioi (0 : ℝ), Real.exp (-β * a) * p a ∂volume) =
          (D.gaussianCoefficient ^ 2 / 2) * ((β - Phi ψ 0) / ψ β) := by
  obtain ⟨X, hpX, hX, hXT⟩ := source_spectrally_negative_real_levy_version P D ψ hψ
  obtain ⟨F₀, A, hpA, _, _, _, hAψ⟩ := source_filtered_avram_exact_triplet P D ψ hψ
  let v := D.triplet.gaussianVariance
  let b := D.triplet.drift
  let ν := D.triplet.levyMeasure
  have hv : 0 < v := by exact_mod_cast (D.gaussianVarianceMatch ▸ hσ)
  have hXA : ∀ᵐ w ∂P, ∀ t, X t w = A.X t w := by
    filter_upwards [hpX, hpA] with w hw ha t using (hw t).trans (ha t).symm
  let XL : ℝ≥0 → Ω → ℝ := fun t w =>
    if ht : 0 < t then (A.leftLim w t ht).choose else 0
  have hXL : Kyprianou.Ch05.IsLeftLimitVersion P X XL := by
    filter_upwards [hXA] with w hw t ht
    rw [show XL t w = (A.leftLim w t ht).choose from dif_pos ht]
    exact (A.leftLim w t ht).choose_spec.congr' (Filter.Eventually.of_forall fun u => (hw u).symm)
  obtain ⟨F, L, k, hNat, hLoc, hCk, hCon, hDiff, hRat⟩ :=
    gaussian_source_common_product_actual_drawdown_ratios P X XL b v ν hX hXT hXL hv
  haveI hE : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let Q := P.prod (expMeasure 1)
  let C := NullMeasurableSpace (Ω × ℝ) Q
  let R : Measure C := Q.completion
  let Y : ℝ≥0 → C → ℝ := fun t z => X t z.1
  let Z : ℝ≥0 → C → ℝ := fun t z => -Y t z
  haveI hR : IsProbabilityMeasure R := ⟨(Measure.completion_apply Q univ).trans measure_univ⟩
  obtain ⟨hPX, hPT, hPL⟩ := real_levy_triplet_left_limits_on_independent_product
    P (expMeasure 1) X XL b v ν hX hXT hXL
  obtain ⟨hY, hYT, _⟩ := realLevyTripletAndLeftVersionPreservedByCompletionV1
    Q (fun t z => X t z.1) (fun t z => XL t z.1) b v ν hPX hPT hPL
  have hZ : IsRealLevyProcess R Z := Kyprianou.Ch07.realLevyProcessNegation R Y hY
  have hZT : IsLevyKhintchineTriplet R Z (-b) v (ν.map fun z : ℝ => -z) :=
    (realLevyTripletReflectedV1 R Y b v ν hYT).1
  have hGReg := Kyprianou.Ch06.WorkerA.positiveRegularityGaussian
    R Z hZ (-b) v (ν.map fun z : ℝ => -z) hZT hv
  have hNC : ¬ IsCompoundPoissonProcess R Z := by
    intro hCP
    have hi := compoundPoissonOpenUpperEntranceIsIrregularV1 R Z hZ hCP
    change R {z | firstEntranceTime Z 0 (Ioi 0) z = 0} = 1 at hGReg
    change R {z | firstEntranceTime Z 0 (Ioi 0) z = 0} = 0 at hi
    exact one_ne_zero (hGReg.symm.trans hi)
  have hCreeps := Kyprianou.Ch07.gaussianComponentUpwardCreeping R Z (-b) v
    (ν.map fun z : ℝ => -z) hZ hNC hZT hv
  have hKK (a β : ℂ) (ha : 0 ≤ a.re) (hβ : 0 ≤ β.re) (r : ℝ≥0) :
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then (0 : ℂ) else Complex.exp (-
          (a * (↑(((t.untopD 0) : ℝ≥0) : ℝ) : ℂ) +
            β * (↑(runningMaximum Z (t.untopD 0) w) : ℂ))) ∂ R) =
      Complex.exp (-(↑(r : ℝ) : ℂ) * k a β) := by
    simpa only [Z, Y, neg_add_rev, neg_mul, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      hCk a β ha hβ r
  obtain ⟨d₀, hd₀, hslope⟩ :=
    ((Kyprianou.Ch07.upwardCreepingLadderDrift R Z (fun t => F t) L k hZ hNC hLoc
      hCk) 1 zero_lt_one).mp hCreeps
  obtain ⟨hNull, hAd⟩ := completedNaturalFiltrationNullCompleteAndActualCoordinatesAdaptedV1
    R Y hY F hNat
  have hInd (s : ℝ≥0) (n : ℕ) (ts : Fin n → ℝ≥0) (Bs : Fin n → Set ℝ) (B : Set C)
      (hm : ∀ i, MeasurableSet (Bs i)) (hB : MeasurableSet[F s] B) :
      R {w | w ∈ B ∧ ∀ i, Z (s + ts i) w - Z s w ∈ Bs i} =
        R B * R {w | ∀ i, Z (ts i) w ∈ Bs i} := by
    have h := completedNaturalFiltrationFutureRectanglesV1 R F Y hY hNat s n ts
      (fun i => (fun y : ℝ => -y) ⁻¹' Bs i) B
      (fun i => (hm i).preimage (by fun_prop)) hB
    simpa only [Z, mem_preimage, neg_sub_neg, neg_sub] using h
  let κ (β : ℝ) := (k 0 (β : ℂ)).re
  obtain ⟨hReal, hLim⟩ := rogozinActualRealLadderExponentFromComplexV1 R Z L k hKK hCon
  have hKreal (z : ℝ) (hz : 0 ≤ z) :
      (∫ w, let t := inverseLocalTime L 1 w
        if t = ⊤ then (0 : ℝ) else Real.exp (-z * runningMaximum Z (t.untopD 0) w) ∂ R) =
        Real.exp (-κ z) := by
    simpa [κ] using hReal 0 z le_rfl hz 1
  obtain ⟨η, d, Pi, hTrip, hRenew⟩ := actual_clock_killed_creeping_renewal R Z (fun t => F t) L
    hZ hLoc hNull (fun t => (hAd t).neg) hInd κ hKreal
    ((realLevyRunningMaximumPathwiseControlsV1 R Z hZ).mono fun _ hw => hw.2.2.2.1)
  have heq : d = d₀ := tendsto_nhds_unique
    (killedLaplaceExponentSlopeLimitV1 η d Pi κ hTrip) hslope
  have hd := heq ▸ hd₀
  have hPos (x : ℝ) (hx : 0 < x) : 0 < κ x := by
    rw [hTrip.2.2.2.2 x hx.le]
    have hJ : 0 ≤ ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-x * y)) ∂Pi := by
      apply integral_nonneg_of_ae
      filter_upwards [self_mem_ae_restrict (μ := Pi) measurableSet_Ioi] with y hy
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (by have hy' : 0 < y := hy; nlinarith))
    linarith [hTrip.1, mul_pos hd hx]
  have hAnti : ¬ ∀ᵐ w ∂P, Antitone (fun t => A.X t w) := by
    intro h
    apply D.excludesNegativeSubordinator
    filter_upwards [hpA, h] with w hw hmono
    intro s t hst
    exact (hw t).symm.trans_le ((hmono hst).trans_eq (hw s))
  have hDom₀ := (source_result81_levy_root_domain A hAnti).2
  have hPhi (q : ℝ) : Phi A.ψ q = Phi ψ q := by
    unfold Phi RightRootSet
    congr 1
    ext x
    show (0 ≤ x ∧ A.ψ x = q) ↔ (0 ≤ x ∧ ψ x = q)
    exact ⟨fun h => ⟨h.1, (hAψ x h.1).symm.trans h.2⟩,
      fun h => ⟨h.1, (hAψ x h.1).trans h.2⟩⟩
  have hDom (q : ℝ) (hq : 0 ≤ q) : IsScaleTransformDomainBridge ψ q := by
    refine ⟨(hW q hq).1, fun x hx => ?_⟩
    simpa only [hPhi, hAψ x hx] using (hDom₀ q hq).2 x hx
  have hphi0 : 0 ≤ Phi ψ 0 := (hW 0 le_rfl).1.2.1.1
  obtain ⟨c, hc, hNorm⟩ := source_normalized_descending_factor_of_calendar_drawdown_ratio
    P A ψ hAψ hDom k (fun q hq => hDiff q (by simpa using hq.le))
    (fun x hx => hLim x hx.le) (fun x hx => hPos x (hphi0.trans_lt hx))
    (fun q hq x hx _ => by
      obtain ⟨hnz, hr⟩ := hRat q x hq hx.le
      exact real_drawdown_ratio_from_completed_common_product P A X hXA
        q x hq (k q 0) (k q x) hnz hr)
  have hQuot := (source_normalized_ladder_drift_gaussian_half P D ψ hψ
    η d c Pi κ hc hTrip hNorm).2
  obtain ⟨hCont, hRight, hInt⟩ := hRenew hd
  let p : ℝ → ℝ := fun a => (P {w | postPassageValue D.X (tauMinus D.X (-a) w) w = some (-a)}).toReal
  have hp (a : ℝ) : p a = creepingProbability R Z (fun _ => (⊤ : WithTop ℝ≥0)) a :=
    lower_passage_contact_preserved_on_completed_calendar_product P D.X X hpX a
  have hZero : p 0 = 1 := by
    simpa only [p, neg_zero] using source_gaussian_lower_origin_contact_mass_one P D ψ hψ hσ
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases (show 0 ≤ a from ha).eq_or_lt with he | ha'
    · subst a
      rw [← continuousWithinAt_sdiff_self]
      have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext y; simp [lt_iff_le_and_ne, ne_comm]
      rw [hset]
      change Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 (p 0))
      rw [hZero]
      exact hRight.congr' (Filter.Eventually.of_forall fun a => (hp a).symm)
    · apply ContinuousAt.continuousWithinAt
      exact ((hCont.congr (fun a _ => hp a)).continuousAt (Ioi_mem_nhds ha'))
  · intro β hβ
    obtain ⟨hI, hL⟩ := hInt β (hphi0.trans_lt hβ)
    change IntegrableOn (fun a : ℝ => Real.exp (-β * a) * p a) (Ioi 0) ∧
      (∫ a in Ioi (0 : ℝ), Real.exp (-β * a) * p a ∂volume) = _
    simp_rw [hp]
    exact ⟨hI, hL.trans (hQuot β hβ)⟩
