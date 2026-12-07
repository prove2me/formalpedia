-- Prove2me | solution 1 for Kyprianou.Ch07.unitBandFriendlyBoundsFromCompensatedFactorisationV1
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-06T15:10:46.163057+00:00
-- url     : https://prove2.me/submissions/65515862-d814-475f-9134-61d497eadb71

import Mathlib
import Theorems.hex_9d.hex_1e.Thm_AvramDividend_Classical_gaussian_levy_positive_restrict_sigmaFinite
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

theorem solution (Pi ν μ : Measure ℝ) (e : NNReal)
    (hSupp : Pi (Icc (-1) 1)ᶜ = 0)
    (hZero : Pi {0} = 0)
    (hSq : (∫⁻ z, ENNReal.ofReal (z^2) ∂Pi) < ⊤)
    (hνm : (∫⁻ z in Ioi 0, ENNReal.ofReal z ∂ν) < ⊤)
    (hμm : (∫⁻ z in Ioi 0, ENNReal.ofReal z ∂μ) < ⊤)
    (hInt : ∀ θ : ℝ, Integrable
      (fun z : ℝ => Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ))-1-((θ:ℂ)*Complex.I)*(z:ℂ)) Pi)
    (hWH : ∀ θ : ℝ, let c := (θ:ℂ)*Complex.I
      (∫ z in Ioi 0, Complex.exp (c*(z:ℂ))-1 ∂ν) *
        (((e:ℝ):ℂ)*c - ∫ z in Ioi 0, Complex.exp (-c*(z:ℂ))-1 ∂μ) =
        ∫ z, Complex.exp (c*(z:ℂ))-1-c*(z:ℂ) ∂Pi)
    (hFriendly : ∀ (V W A B : Measure ℝ)
      [SFinite V] [SFinite W] [SFinite A] [SFinite B],
      V (Iic 0) = 0 → W (Iic 0) = 0 → A (Iic 0) = 0 → B (Iic 0) = 0 →
      (∫⁻ z, ENNReal.ofReal (max z 0) ∂V) < ⊤ →
      (∫⁻ z, ENNReal.ofReal (max z 0) ∂W) < ⊤ →
      (∫⁻ z, ENNReal.ofReal ((max z 0)^2) ∂A) < ⊤ →
      (∫⁻ z, ENNReal.ofReal ((max z 0)^2) ∂B) < ⊤ →
      ∀ (a : NNReal),
      (∀ θ : ℝ, let c := (θ:ℂ)*Complex.I
      (∫ z, Complex.exp (c*(z:ℂ))-1 ∂V) *
        (((a:ℝ):ℂ)*c - ∫ z, Complex.exp (-c*(z:ℂ))-1 ∂W) =
        (∫ z, Complex.exp (c*(z:ℂ))-1-c*(z:ℂ) ∂A) +
        (∫ z, Complex.exp (-c*(z:ℂ))-1+c*(z:ℂ) ∂B)) →
      ∀ x : ℝ, 0 < x →
        (∫⁻ u in Ioi 0, V (Ioi (x+u))*W (Ioi u) ∂volume) ≤
          (∫⁻ z, ENNReal.ofReal (z-x) ∂A) ∧
        (∫⁻ z, ENNReal.ofReal (z-x) ∂B) =
          (∫⁻ u in Ioi 0, V (Ioi u)*W (Ioi (x+u)) ∂volume)) :
    ∀ x : ℝ, 0 < x →
        (∫⁻ u in Ioi 0, ν (Ioi (x+u))*μ (Ioi u) ∂volume) ≤
          (∫⁻ t in Ioc 0 1, ENNReal.ofReal t ∂Pi) ∧
        (∫⁻ z in Ioo (-1) 0, ENNReal.ofReal (-z-x) ∂Pi) ≤
          (∫⁻ u in Ioi 0, ν (Ioi u)*μ (Ioi (x+u)) ∂volume) := by
  intro x hx
  set V : Measure ℝ := ν.restrict (Ioi 0) with hVdef
  set W : Measure ℝ := μ.restrict (Ioi 0) with hWdef
  set A : Measure ℝ := Pi.restrict (Ioc 0 1) with hAdef
  set B : Measure ℝ := (Pi.map (fun z : ℝ => -z)).restrict (Ioc 0 1) with hBdef
  rw [hVdef] at hνm
  rw [hWdef] at hμm
  rw [hVdef, hWdef] at hWH
  -- elementary set identifications
  have hneg_Ioc : (fun z : ℝ => -z) ⁻¹' Ioc (0:ℝ) 1 = Ico (-1) 0 := by
    ext z
    simp only [mem_preimage, mem_Ioc, mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hneg_Iio : (fun z : ℝ => -z) ⁻¹' Ioi (0:ℝ) = Iio 0 := by
    ext z
    simp only [mem_preimage, mem_Ioi, mem_Iio]
    constructor <;> intro h <;> linarith
  have hIic_Ioi : (Iic (0:ℝ) ∩ Ioi 0 : Set ℝ) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨h1, h2⟩
    simp only [mem_Iic] at h1
    simp only [mem_Ioi] at h2
    linarith
  have hIic_Ioc : (Iic (0:ℝ) ∩ Ioc 0 1 : Set ℝ) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨h1, h2⟩
    simp only [mem_Iic] at h1
    simp only [mem_Ioc] at h2
    linarith
  have hmem_min_le (z : ℝ) (hz : 0 < z) : min 1 (z^2) ≤ z := by
    by_cases h1 : z ≤ 1
    · calc min 1 (z^2) ≤ z^2 := min_le_right _ _
        _ ≤ z := by nlinarith
    · have h1' : 1 < z := not_le.mp h1
      calc min 1 (z^2) ≤ 1 := min_le_left _ _
        _ ≤ z := le_of_lt h1'
  -- the Levy measure condition for ν and μ
  have hlevy_ν : (∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (min 1 (z^2)) ∂ν) < ⊤ := by
    apply lt_of_le_of_lt _ hνm
    apply setLIntegral_mono (g := fun z => ENNReal.ofReal z) ENNReal.measurable_ofReal
    intro z hz
    exact ENNReal.ofReal_le_ofReal (hmem_min_le z hz)
  have hlevy_μ : (∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (min 1 (z^2)) ∂μ) < ⊤ := by
    apply lt_of_le_of_lt _ hμm
    apply setLIntegral_mono (g := fun z => ENNReal.ofReal z) ENNReal.measurable_ofReal
    intro z hz
    exact ENNReal.ofReal_le_ofReal (hmem_min_le z hz)
  have hlevy_Pi : (∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (min 1 (z^2)) ∂Pi) < ⊤ := by
    refine lt_of_le_of_lt ?_ hSq
    calc (∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (min 1 (z^2)) ∂Pi)
        ≤ ∫⁻ z, ENNReal.ofReal (min 1 (z^2)) ∂Pi :=
          setLIntegral_le_lintegral (μ := Pi) (Ioi 0) (fun z => ENNReal.ofReal (min 1 (z^2)))
      _ ≤ ∫⁻ z, ENNReal.ofReal (z^2) ∂Pi :=
          lintegral_mono (μ := Pi) (f := fun z => ENNReal.ofReal (min 1 (z^2)))
            (g := fun z => ENNReal.ofReal (z^2)) fun z => ENNReal.ofReal_le_ofReal (min_le_right _ _)
  have hlevy_Pineg : (∫⁻ z in Ioi (0:ℝ),
      ENNReal.ofReal (min 1 (z^2)) ∂(Pi.map (fun z : ℝ => -z))) < ⊤ := by
    rw [setLIntegral_map (f := fun z : ℝ => ENNReal.ofReal (min 1 (z^2))) measurableSet_Ioi
      (ENNReal.measurable_ofReal.comp (by measurability)) measurable_neg, hneg_Iio]
    calc (∫⁻ z in Iio (0:ℝ), ENNReal.ofReal (min 1 ((-z)^2)) ∂Pi)
        = ∫⁻ z in Iio (0:ℝ), ENNReal.ofReal (min 1 (z^2)) ∂Pi := by
          apply setLIntegral_congr_fun measurableSet_Iio
          intro z hz
          simp only [neg_sq]
      _ ≤ ∫⁻ z, ENNReal.ofReal (min 1 (z^2)) ∂Pi :=
          setLIntegral_le_lintegral (μ := Pi) (Iio 0) (fun z => ENNReal.ofReal (min 1 (z^2)))
      _ ≤ ∫⁻ z, ENNReal.ofReal (z^2) ∂Pi :=
          lintegral_mono (μ := Pi) (f := fun z => ENNReal.ofReal (min 1 (z^2)))
            (g := fun z => ENNReal.ofReal (z^2)) fun z => ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ < ⊤ := hSq
  -- sigma-finiteness instances
  haveI hSigPi : SigmaFinite (Pi.restrict (Ioi 0)) :=
    AvramDividend.Classical.gaussian_levy_positive_restrict_sigmaFinite Pi hlevy_Pi
  haveI hSigPineg : SigmaFinite ((Pi.map (fun z : ℝ => -z)).restrict (Ioi 0)) :=
    AvramDividend.Classical.gaussian_levy_positive_restrict_sigmaFinite _ hlevy_Pineg
  haveI hSigV : SigmaFinite V := by
    rw [hVdef]
    exact AvramDividend.Classical.gaussian_levy_positive_restrict_sigmaFinite ν hlevy_ν
  haveI hSigW : SigmaFinite W := by
    rw [hWdef]
    exact AvramDividend.Classical.gaussian_levy_positive_restrict_sigmaFinite μ hlevy_μ
  haveI hSigA : SigmaFinite A := by
    rw [hAdef]
    exact Measure.sigmaFinite_of_le (Pi.restrict (Ioi 0))
      (Measure.restrict_mono_set Pi (fun z hz => hz.1))
  haveI hSigB : SigmaFinite B := by
    rw [hBdef]
    exact Measure.sigmaFinite_of_le ((Pi.map (fun z : ℝ => -z)).restrict (Ioi 0))
      (Measure.restrict_mono_set (Pi.map (fun z : ℝ => -z)) (fun z hz => hz.1))
  haveI : SFinite V := inferInstance
  haveI : SFinite W := inferInstance
  haveI : SFinite A := inferInstance
  haveI : SFinite B := inferInstance
  -- support at zero
  have hV0 : V (Iic 0) = 0 := by
    rw [hVdef, Measure.restrict_apply measurableSet_Iic, hIic_Ioi]
    simp
  have hW0 : W (Iic 0) = 0 := by
    rw [hWdef, Measure.restrict_apply measurableSet_Iic, hIic_Ioi]
    simp
  have hA0 : A (Iic 0) = 0 := by
    rw [hAdef, Measure.restrict_apply measurableSet_Iic, hIic_Ioc]
    simp
  have hB0 : B (Iic 0) = 0 := by
    rw [hBdef, Measure.restrict_apply measurableSet_Iic, hIic_Ioc]
    rw [Measure.map_apply measurable_neg MeasurableSet.empty]
    simp
  -- first moment conditions
  have hVfin : (∫⁻ z, ENNReal.ofReal (max z 0) ∂V) < ⊤ := by
    rw [hVdef]
    have hEq : (∫⁻ z, ENNReal.ofReal (max z 0) ∂(ν.restrict (Ioi 0)))
        = ∫⁻ z in Ioi 0, ENNReal.ofReal z ∂ν := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro z hz
      simp only [mem_Ioi] at hz
      simp only [max_eq_left (le_of_lt hz)]
    rw [hEq]
    exact hνm
  have hWfin : (∫⁻ z, ENNReal.ofReal (max z 0) ∂W) < ⊤ := by
    rw [hWdef]
    have hEq : (∫⁻ z, ENNReal.ofReal (max z 0) ∂(μ.restrict (Ioi 0)))
        = ∫⁻ z in Ioi 0, ENNReal.ofReal z ∂μ := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro z hz
      simp only [mem_Ioi] at hz
      simp only [max_eq_left (le_of_lt hz)]
    rw [hEq]
    exact hμm
  have hAfin : (∫⁻ z, ENNReal.ofReal ((max z 0)^2) ∂A) < ⊤ := by
    rw [hAdef]
    have hEq : (∫⁻ z, ENNReal.ofReal ((max z 0)^2) ∂(Pi.restrict (Ioc 0 1)))
        = ∫⁻ z in Ioc 0 1, ENNReal.ofReal (z^2) ∂Pi := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro z hz
      simp only [max_eq_left (le_of_lt hz.1)]
    rw [hEq]
    exact lt_of_le_of_lt
      (setLIntegral_le_lintegral (μ := Pi) (Ioc (0:ℝ) 1) (fun z => ENNReal.ofReal (z^2))) hSq
  have hBfin : (∫⁻ z, ENNReal.ofReal ((max z 0)^2) ∂B) < ⊤ := by
    rw [hBdef]
    have hEq : (∫⁻ z, ENNReal.ofReal ((max z 0)^2) ∂((Pi.map (fun z : ℝ => -z)).restrict (Ioc 0 1)))
        = ∫⁻ z in Ioc 0 1, ENNReal.ofReal (z^2) ∂(Pi.map (fun z : ℝ => -z)) := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro z hz
      simp only [max_eq_left (le_of_lt hz.1)]
    rw [hEq]
    calc (∫⁻ z in Ioc (0:ℝ) 1, ENNReal.ofReal (z^2) ∂(Pi.map (fun z : ℝ => -z)))
        = ∫⁻ z in (fun z : ℝ => -z) ⁻¹' Ioc (0:ℝ) 1, ENNReal.ofReal ((-z)^2) ∂Pi :=
          setLIntegral_map (f := fun z : ℝ => ENNReal.ofReal (z^2)) measurableSet_Ioc
            (ENNReal.measurable_ofReal.comp (by measurability)) measurable_neg
      _ = ∫⁻ z in Ico (-1) 0, ENNReal.ofReal ((-z)^2) ∂Pi := by rw [hneg_Ioc]
      _ = ∫⁻ z in Ico (-1) 0, ENNReal.ofReal (z^2) ∂Pi := by simp_rw [neg_sq]
      _ ≤ ∫⁻ z, ENNReal.ofReal (z^2) ∂Pi :=
          setLIntegral_le_lintegral (μ := Pi) (Ico (-1:ℝ) 0) (fun z => ENNReal.ofReal (z^2))
      _ < ⊤ := hSq
  -- Wiener-Hopf equation for the truncated measures
  have hWH' : ∀ θ : ℝ, let c := (θ:ℂ)*Complex.I
      (∫ z, Complex.exp (c*(z:ℂ))-1 ∂V) *
        (((e:ℝ):ℂ)*c - ∫ z, Complex.exp (-c*(z:ℂ))-1 ∂W) =
        (∫ z, Complex.exp (c*(z:ℂ))-1-c*(z:ℂ) ∂A) +
        (∫ z, Complex.exp (-c*(z:ℂ))-1+c*(z:ℂ) ∂B) := by
    intro θ
    dsimp only
    have hθ := hWH θ
    dsimp only at hθ
    have hBcalc : (∫ z, Complex.exp (-((θ:ℂ)*Complex.I)*(z:ℂ))-1+((θ:ℂ)*Complex.I)*(z:ℂ) ∂B)
        = ∫ z in Ico (-1) 0, Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ))-1-((θ:ℂ)*Complex.I)*(z:ℂ) ∂Pi := by
      rw [hBdef]
      show (∫ z in Ioc (0:ℝ) 1,
          Complex.exp (-((θ:ℂ)*Complex.I)*(z:ℂ))-1+((θ:ℂ)*Complex.I)*(z:ℂ) ∂(Pi.map (fun z : ℝ => -z))) = _
      rw [setIntegral_map (f := fun z : ℝ =>
          Complex.exp (-((θ:ℂ)*Complex.I)*(z:ℂ))-1+((θ:ℂ)*Complex.I)*(z:ℂ)) measurableSet_Ioc
        (by fun_prop : Continuous fun z : ℝ =>
          Complex.exp (-((θ:ℂ)*Complex.I)*(z:ℂ))-1+((θ:ℂ)*Complex.I)*(z:ℂ)).aestronglyMeasurable
        measurable_neg.aemeasurable]
      rw [hneg_Ioc]
      apply setIntegral_congr_fun measurableSet_Ico
      intro z hz
      simp only [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
      ring
    have hAcalc : (∫ z, Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ))-1-((θ:ℂ)*Complex.I)*(z:ℂ) ∂A)
        = ∫ z in Ioc 0 1, Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ))-1-((θ:ℂ)*Complex.I)*(z:ℂ) ∂Pi := by
      rw [hAdef]
    have hf0 : (fun z : ℝ => Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ))-1-((θ:ℂ)*Complex.I)*(z:ℂ)) 0 = 0 := by
      simp
    have hsplit : (∫ z, Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ))-1-((θ:ℂ)*Complex.I)*(z:ℂ) ∂Pi)
        = (∫ z in Ioc 0 1, Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ))-1-((θ:ℂ)*Complex.I)*(z:ℂ) ∂Pi)
        + (∫ z in Ico (-1) 0, Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ))-1-((θ:ℂ)*Complex.I)*(z:ℂ) ∂Pi) := by
      have hf : Integrable
          (fun z : ℝ => Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ))-1-((θ:ℂ)*Complex.I)*(z:ℂ)) Pi := hInt θ
      have hsupp_ae : ∀ᵐ z ∂Pi, z ∈ Icc (-1:ℝ) 1 := by
        rw [ae_iff]
        exact hSupp
      rw [integral_eq_setIntegral hsupp_ae]
      rw [show Icc (-1:ℝ) 1 = (Ioc 0 1 ∪ Ico (-1) 0) ∪ {0} from by
        ext z
        simp only [mem_Icc, mem_union, mem_Ioc, mem_Ico, mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          rcases lt_trichotomy z 0 with h | h | h
          · left; right; exact ⟨h1, h⟩
          · right; exact h
          · left; left; exact ⟨h, h2⟩
        · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl)
          · exact ⟨by linarith, h2⟩
          · exact ⟨h1, by linarith⟩
          · norm_num]
      rw [integral_union_eq_left_of_forall (measurableSet_singleton 0)]
      · rw [setIntegral_union (by
          rw [disjoint_left]
          intro y hy1 hy2
          exact absurd hy2.2 (not_lt.mpr (le_of_lt hy1.1))) measurableSet_Ico
          hf.integrableOn hf.integrableOn]
      · intro z hz
        rw [mem_singleton_iff] at hz
        rw [hz]
        exact hf0
    calc (∫ z, Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ))-1 ∂V) *
          (((e:ℝ):ℂ)*((θ:ℂ)*Complex.I) - ∫ z, Complex.exp (-((θ:ℂ)*Complex.I)*(z:ℂ))-1 ∂W)
        = (∫ z in Ioi 0, Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ))-1 ∂ν) *
          (((e:ℝ):ℂ)*((θ:ℂ)*Complex.I) -
            ∫ z in Ioi 0, Complex.exp (-((θ:ℂ)*Complex.I)*(z:ℂ))-1 ∂μ) := by
            rw [hVdef, hWdef]
      _ = ∫ z, Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ))-1-((θ:ℂ)*Complex.I)*(z:ℂ) ∂Pi := hθ
      _ = (∫ z in Ioc 0 1, Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ))-1-((θ:ℂ)*Complex.I)*(z:ℂ) ∂Pi)
        + (∫ z in Ico (-1) 0, Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ))-1-((θ:ℂ)*Complex.I)*(z:ℂ) ∂Pi) := hsplit
      _ = (∫ z, Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ))-1-((θ:ℂ)*Complex.I)*(z:ℂ) ∂A)
        + (∫ z, Complex.exp (-((θ:ℂ)*Complex.I)*(z:ℂ))-1+((θ:ℂ)*Complex.I)*(z:ℂ) ∂B) := by
          rw [hAcalc, hBcalc]
  -- apply the abstract friendly bound
  obtain ⟨hmain, hdual⟩ :=
    hFriendly V W A B hV0 hW0 hA0 hB0 hVfin hWfin hAfin hBfin e hWH' x hx
  constructor
  · have hconv : (∫⁻ u in Ioi 0, ν (Ioi (x+u))*μ (Ioi u) ∂volume)
        = ∫⁻ u in Ioi 0, V (Ioi (x+u))*W (Ioi u) ∂volume := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hu0 : (0:ℝ) < u := hu
      have hxu : (0:ℝ) < x + u := by linarith
      have h1 : (ν.restrict (Ioi 0)) (Ioi (x+u)) = ν (Ioi (x+u)) := by
        rw [Measure.restrict_apply measurableSet_Ioi]
        congr 1
        exact inter_eq_left.mpr (fun z hz => by
          have hz' : x + u < z := hz
          show (0:ℝ) < z
          linarith)
      have h2 : (μ.restrict (Ioi 0)) (Ioi u) = μ (Ioi u) := by
        rw [Measure.restrict_apply measurableSet_Ioi]
        congr 1
        exact inter_eq_left.mpr (fun z hz => by
          have hz' : u < z := hz
          show (0:ℝ) < z
          linarith)
      show ν (Ioi (x+u))*μ (Ioi u)
        = (ν.restrict (Ioi 0)) (Ioi (x+u))*(μ.restrict (Ioi 0)) (Ioi u)
      rw [h1, h2]
    calc (∫⁻ u in Ioi 0, ν (Ioi (x+u))*μ (Ioi u) ∂volume)
        = ∫⁻ u in Ioi 0, V (Ioi (x+u))*W (Ioi u) ∂volume := hconv
      _ ≤ ∫⁻ z, ENNReal.ofReal (z-x) ∂A := hmain
      _ ≤ ∫⁻ z, ENNReal.ofReal z ∂A :=
          lintegral_mono (μ := A) (f := fun z => ENNReal.ofReal (z-x))
            (g := fun z => ENNReal.ofReal z) fun z => ENNReal.ofReal_le_ofReal (by linarith)
      _ = ∫⁻ t in Ioc 0 1, ENNReal.ofReal t ∂Pi := by rw [hAdef]
  · have hBint : (∫⁻ z, ENNReal.ofReal (z-x) ∂B)
        = ∫⁻ z in Ico (-1) 0, ENNReal.ofReal (-z-x) ∂Pi := by
      rw [hBdef]
      show (∫⁻ z in Ioc (0:ℝ) 1, ENNReal.ofReal (z-x) ∂(Pi.map (fun z : ℝ => -z))) = _
      rw [setLIntegral_map (f := fun z : ℝ => ENNReal.ofReal (z - x)) measurableSet_Ioc
        (ENNReal.measurable_ofReal.comp (measurable_id.sub measurable_const)) measurable_neg]
      rw [hneg_Ioc]
    have hconv : (∫⁻ u in Ioi 0, V (Ioi u)*W (Ioi (x+u)) ∂volume)
        = ∫⁻ u in Ioi 0, ν (Ioi u)*μ (Ioi (x+u)) ∂volume := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hu0 : (0:ℝ) < u := hu
      have hxu : (0:ℝ) < x + u := by linarith
      have h1 : (ν.restrict (Ioi 0)) (Ioi u) = ν (Ioi u) := by
        rw [Measure.restrict_apply measurableSet_Ioi]
        congr 1
        exact inter_eq_left.mpr (fun z hz => by
          have hz' : u < z := hz
          show (0:ℝ) < z
          linarith)
      have h2 : (μ.restrict (Ioi 0)) (Ioi (x+u)) = μ (Ioi (x+u)) := by
        rw [Measure.restrict_apply measurableSet_Ioi]
        congr 1
        exact inter_eq_left.mpr (fun z hz => by
          have hz' : x + u < z := hz
          show (0:ℝ) < z
          linarith)
      show (ν.restrict (Ioi 0)) (Ioi u)*(μ.restrict (Ioi 0)) (Ioi (x+u))
        = ν (Ioi u)*μ (Ioi (x+u))
      rw [h1, h2]
    calc (∫⁻ z in Ioo (-1) 0, ENNReal.ofReal (-z-x) ∂Pi)
        ≤ ∫⁻ z in Ico (-1) 0, ENNReal.ofReal (-z-x) ∂Pi :=
          lintegral_mono_set (s := Ioo (-1:ℝ) 0) (t := Ico (-1:ℝ) 0)
            (fun z hz => ⟨le_of_lt hz.1, hz.2⟩)
      _ = ∫⁻ z, ENNReal.ofReal (z-x) ∂B := hBint.symm
      _ = ∫⁻ u in Ioi 0, V (Ioi u)*W (Ioi (x+u)) ∂volume := hdual
      _ = ∫⁻ u in Ioi 0, ν (Ioi u)*μ (Ioi (x+u)) ∂volume := hconv
