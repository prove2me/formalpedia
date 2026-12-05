-- Prove2me | solution 1 for Kyprianou.Ch07.centeredUnitBoundedNoCreepFriendlyIdentitiesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T09:14:23.929481+00:00
-- url     : https://prove2.me/submissions/ae0c6a66-f296-45e3-aba8-d8f8132fccb5

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Theorems.hex_c3.hex_04.Thm_Kyprianou_Ch07_centeredBandDriftlessSpectralProductV1
import Theorems.hex_23.hex_20.Thm_Kyprianou_Ch07_integratedFriendlyBoundsFromSpectralProductV1

open MeasureTheory Filter Set Kyprianou.Ch05 Kyprianou.Ch06 Kyprianou.Ch07
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem sigmaFiniteOfPositiveFiniteWeight (M : Measure ℝ) (f : ℝ → ENNReal)
    (hm : Measurable f) (h0 : ∀ᵐ x ∂M, f x ≠ 0) (ht : ∀ᵐ x ∂M, f x ≠ ⊤)
    (hi : (∫⁻ x, f x ∂M) < ⊤) : SigmaFinite M := by
  letI := isFiniteMeasure_withDensity hi.ne
  have he : ∀ᵐ x ∂M.withDensity f, (f x)⁻¹ ≠ ⊤ :=
    (withDensity_absolutelyContinuous M f).ae_le (h0.mono fun _ hz => ENNReal.inv_ne_top.mpr hz)
  rw [← withDensity_inv_same hm h0 ht]
  exact SigmaFinite.withDensity_of_ne_top he

private theorem bandMeasureSplit (Pi : Measure ℝ) (h0 : Pi {0} = 0)
    (hsupp : Pi (Icc (-1) 1)ᶜ = 0) :
    Pi.restrict (Ioc (0:ℝ) 1) + Pi.restrict (Ico (-1:ℝ) 0) = Pi := by
  let A := Ioc (0:ℝ) 1
  let B := Ico (-1:ℝ) 0
  have hPart : A ∪ B = (Icc (-1:ℝ) 1) ∩ ({0} : Set ℝ)ᶜ := by
    ext z
    change (0 < z ∧ z ≤ 1) ∨ (-1 ≤ z ∧ z < 0) ↔ (-1 ≤ z ∧ z ≤ 1) ∧ z ≠ 0
    constructor
    · rintro (⟨hz,hu⟩ | ⟨hl,hz⟩)
      · exact ⟨⟨by linarith,hu⟩,ne_of_gt hz⟩
      · exact ⟨⟨hl,by linarith⟩,ne_of_lt hz⟩
    · rintro ⟨⟨hl,hu⟩,hz⟩
      rcases lt_or_gt_of_ne hz with hn | hp
      · exact Or.inr ⟨hl,hn⟩
      · exact Or.inl ⟨hp,hu⟩
  have hab : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha.1.le) hb.2
  have hAll : Pi.restrict (Icc (-1:ℝ) 1) = Pi := by
    simpa only [Measure.restrict_eq_zero.mpr hsupp, add_zero] using
      Measure.restrict_add_restrict_compl (μ := Pi) (measurableSet_Icc :
        MeasurableSet (Icc (-1:ℝ) 1))
  have hNo0 : Pi.restrict ({0} : Set ℝ)ᶜ = Pi := by
    simpa only [Measure.restrict_eq_zero.mpr h0, zero_add] using
      Measure.restrict_add_restrict_compl (μ := Pi) (measurableSet_singleton (0:ℝ))
  change Pi.restrict A + Pi.restrict B = Pi
  rw [← Measure.restrict_union hab (measurableSet_Ico : MeasurableSet B), hPart,
    ← Measure.restrict_restrict measurableSet_Icc, hNo0, hAll]

private theorem firstMomAndFinite (M : Measure ℝ) (hM : M (Iic 0) = 0)
    (mM : (∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal z ∂M) < ⊤) :
    (∫⁻ z, ENNReal.ofReal (max z 0) ∂M) < ⊤ ∧ SigmaFinite M := by
  have hpos : ∀ᵐ z ∂M, 0 < z := by
    rw [ae_iff]
    simpa only [not_lt,Iic] using hM
  have hm : Measurable (fun z : ℝ => ENNReal.ofReal (max z 0)) := by fun_prop
  have hi : (∫⁻ z, ENNReal.ofReal (max z 0) ∂M) < ⊤ := by
    have hR : M.restrict (Ioi (0:ℝ)) = M := Measure.restrict_eq_self_of_ae_mem hpos
    rw [← hR]
    apply lt_of_eq_of_lt _ mM
    apply lintegral_congr_ae
    exact (ae_restrict_mem measurableSet_Ioi).mono fun z hz => by
      change ENNReal.ofReal (max z 0) = ENNReal.ofReal z
      rw [max_eq_left (le_of_lt hz)]
  refine ⟨hi,sigmaFiniteOfPositiveFiniteWeight M _ hm ?_ (ae_of_all _ fun _ =>
    ENNReal.ofReal_ne_top) hi⟩
  exact hpos.mono fun z hz => (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le hz (le_max_left _ _))).ne'

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (_hNC : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b 0 Pi)
    (hUV : ¬ ((∫⁻ x : ℝ in {x | |x| < 1}, ENNReal.ofReal |x| ∂Pi) < ⊤))
    (hSupport : Pi (Icc (-1) 1)ᶜ = 0)
    (hMeanInt : Integrable (X 1) P) (hMean : (∫ w, X 1 w ∂P) = 0)
    (hNoCreep : ¬ (0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1)) :
    ∃ (muUp muDown : Measure ℝ), ∀ x : ℝ, 0 < x →
        (∫⁻ u : ℝ in Ioi 0, muUp (Ioi (x+u)) * muDown (Ioi u) ∂volume)
          ≤ (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi) ∧
        (∫⁻ z : ℝ in Ioo (-1) 0, ENNReal.ofReal (-z-x) ∂Pi)
          ≤ (∫⁻ u : ℝ in Ioi 0, muUp (Ioi u) * muDown (Ioi (x+u)) ∂volume) := by
  obtain ⟨ν,μ,e,hν,hμ,mν,mμ,hPi2,hWH⟩ :=
    centeredBandDriftlessSpectralProductV1 P X b Pi hX hTriplet hUV hSupport hMeanInt hMean hNoCreep
  obtain ⟨fν,sν⟩ := firstMomAndFinite ν hν mν
  obtain ⟨fμ,sμ⟩ := firstMomAndFinite μ hμ mμ
  letI : SigmaFinite ν := sν
  letI : SigmaFinite μ := sμ
  have hPi0 := hTriplet.1
  have hNZ : ∀ᵐ z ∂Pi, z ≠ 0 := by
    rw [ae_iff]
    simpa using hPi0
  letI : SigmaFinite Pi := sigmaFiniteOfPositiveFiniteWeight Pi
    (fun z => ENNReal.ofReal (z^2)) (by fun_prop)
    (hNZ.mono fun _ hz => (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hz)).ne')
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top) hPi2
  let A := Pi.restrict (Ioc (0:ℝ) 1)
  let B₀ := Pi.restrict (Ico (-1:ℝ) 0)
  let B := B₀.map (fun z : ℝ => -z)
  letI : SigmaFinite A := inferInstanceAs (SigmaFinite (Pi.restrict (Ioc (0:ℝ) 1)))
  letI : SigmaFinite B₀ := inferInstanceAs (SigmaFinite (Pi.restrict (Ico (-1:ℝ) 0)))
  letI : SigmaFinite B := (MeasurableEquiv.neg ℝ).sigmaFinite_map
  have hA' : ∀ᵐ z ∂A, 0 < z :=
    (ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1))).mono fun _ hz => hz.1
  have hB₀' : ∀ᵐ z ∂B₀, z < 0 :=
    (ae_restrict_mem (measurableSet_Ico : MeasurableSet (Ico (-1:ℝ) 0))).mono fun _ hz => hz.2
  have hA : A (Iic 0) = 0 := by simpa only [not_lt,Iic] using ae_iff.mp hA'
  have hB : B (Iic 0) = 0 := by
    change (B₀.map (fun z : ℝ => -z)) (Iic 0) = 0
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    have he : (fun z : ℝ => -z) ⁻¹' Iic 0 = {z : ℝ | ¬ z < 0} := by
      ext z
      change -z ≤ 0 ↔ ¬ z < 0
      simp [not_lt]
    rw [he]
    exact ae_iff.mp hB₀' 
  have hAi : (∫⁻ z, ENNReal.ofReal ((max z 0)^2) ∂A) < ⊤ := by
    calc
      _ = ∫⁻ z, ENNReal.ofReal (z^2) ∂A :=
        lintegral_congr_ae (hA'.mono fun z hz => by rw [max_eq_left hz.le])
      _ ≤ ∫⁻ z, ENNReal.ofReal (z^2) ∂Pi := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
      _ < ⊤ := hPi2
  have hBi : (∫⁻ z, ENNReal.ofReal ((max z 0)^2) ∂B) < ⊤ := by
    change (∫⁻ z, ENNReal.ofReal ((max z 0)^2) ∂B₀.map (fun z : ℝ => -z)) < ⊤
    rw [lintegral_map (by fun_prop) measurable_neg]
    calc
      _ = ∫⁻ z, ENNReal.ofReal (z^2) ∂B₀ := lintegral_congr_ae
        (hB₀'.mono fun z hz => by rw [max_eq_left (neg_nonneg.mpr hz.le),neg_sq])
      _ ≤ ∫⁻ z, ENNReal.ofReal (z^2) ∂Pi := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
      _ < ⊤ := hPi2
  have rν : ν.restrict (Ioi (0:ℝ)) = ν := by
    have h : ∀ᵐ z ∂ν, 0 < z := ae_iff.mpr (by simpa only [not_lt,Iic] using hν)
    exact Measure.restrict_eq_self_of_ae_mem h
  have rμ : μ.restrict (Ioi (0:ℝ)) = μ := by
    have h : ∀ᵐ z ∂μ, 0 < z := ae_iff.mpr (by simpa only [not_lt,Iic] using hμ)
    exact Measure.restrict_eq_self_of_ae_mem h
  have hb := integratedFriendlyBoundsFromSpectralProductV1 ν μ A B e
    hν hμ hA hB fν fμ hAi hBi
  have hready := hb (by
    intro θ
    let c := (θ:ℂ)*Complex.I
    let K (z : ℝ) := Complex.exp (c*(z:ℂ))-1-c*(z:ℂ)
    obtain ⟨hi,heq⟩ := hWH θ
    rw [rν,rμ] at heq
    have hsum : (∫ z, K z ∂Pi) = (∫ z, K z ∂A) + ∫ z, K z ∂B₀ :=
      calc
        _ = ∫ z, K z ∂(A+B₀) := by rw [show A+B₀ = Pi from bandMeasureSplit Pi hPi0 hSupport]
        _ = _ := integral_add_measure (show Integrable K Pi from hi).restrict hi.restrict
    have hFlip : (∫ z, (Complex.exp (-c*(z:ℂ))-1+c*(z:ℂ)) ∂B) = ∫ z, K z ∂B₀ := by
      have hf : StronglyMeasurable (fun z : ℝ =>
        Complex.exp (-c*(z:ℂ))-1+c*(z:ℂ)) :=
        (show Measurable (fun z : ℝ => Complex.exp (-c*(z:ℂ))-1+c*(z:ℂ)) by fun_prop).stronglyMeasurable
      change (∫ z, (Complex.exp (-c*(z:ℂ))-1+c*(z:ℂ)) ∂B₀.map (fun z : ℝ => -z)) = _
      rw [integral_map_of_stronglyMeasurable measurable_neg hf]
      simp only [K,Complex.ofReal_neg,mul_neg,neg_mul,neg_neg,sub_eq_add_neg]
    change _ = -((∫ z, K z ∂A) + (∫ z, (Complex.exp (-c*(z:ℂ))-1+c*(z:ℂ)) ∂B))
    rw [hFlip,← hsum]
    exact heq)
  refine ⟨ν,μ,fun x hx => ?_⟩
  obtain ⟨hp,hn⟩ := hready x hx
  refine ⟨hp.trans (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (sub_le_self z hx.le)),?_⟩
  rw [← hn]
  change _ ≤ ∫⁻ z, ENNReal.ofReal (z-x) ∂B₀.map (fun z : ℝ => -z)
  rw [lintegral_map (by fun_prop) measurable_neg]
  exact lintegral_mono_set fun _ hz => ⟨hz.1.le,hz.2⟩
