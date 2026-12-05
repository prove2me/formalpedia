-- Prove2me | solution 1 for Kyprianou.Ch07.unitBoundedInverseVigonDriftMomentComparisonV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T09:56:31.051695+00:00
-- url     : https://prove2.me/submissions/9f3b3823-a9e4-48c2-ab30-2f90580eada9

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Theorems.hex_74.hex_10.Thm_Kyprianou_Ch07_inverseVigonTruncatedHeightMomentBandComparisonV1
import Theorems.hex_56.hex_39.Thm_Kyprianou_Ch07_zeroKilledRenewalBandsComparableToTruncatedMomentV1
import Theorems.hex_ad.hex_99.Thm_Kyprianou_Ch07_killedHeightLaplaceExponentTruncatedMomentBoundsV1
open MeasureTheory Set Filter
open Kyprianou.Ch07
open scoped ENNReal NNReal
set_option autoImplicit false
set_option linter.style.haveILetI false


private theorem sigmaFiniteOfPositiveFiniteWeight (M : Measure ℝ) (f : ℝ → ENNReal)
    (hm : Measurable f) (h0 : ∀ᵐ x ∂M, f x ≠ 0) (ht : ∀ᵐ x ∂M, f x ≠ ⊤)
    (hi : (∫⁻ x, f x ∂M) < ⊤) : SigmaFinite M := by
  letI := isFiniteMeasure_withDensity hi.ne
  have he : ∀ᵐ x ∂M.withDensity f, (f x)⁻¹ ≠ ⊤ :=
    (withDensity_absolutelyContinuous M f).ae_le (h0.mono fun _ hz => ENNReal.inv_ne_top.mpr hz)
  rw [← withDensity_inv_same hm h0 ht]
  exact SigmaFinite.withDensity_of_ne_top he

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

theorem _root_.solution (Pi PiH μ U : Measure ℝ) [SFinite Pi]
    (d e : ℝ) (φ χ : ℝ → ℝ)
    (hT : Kyprianou.Ch05.IsKilledLaplaceTriplet 0 d PiH φ)
    (hTD : Kyprianou.Ch05.IsKilledLaplaceTriplet 0 e μ χ)
    (hMom : (∫⁻ z in Ioi 0, ENNReal.ofReal z ∂PiH) < ⊤)
    (hMomD : (∫⁻ z in Ioi 0, ENNReal.ofReal z ∂μ) < ⊤)
    (hPos : ∀ q : ℝ, 0 < q → 0 < χ q)
    (hUS : U (Iio 0) = 0)
    (hLap : ∀ q : ℝ, 0 < q → (∫⁻ z, ENNReal.ofReal (Real.exp (-q*z)) ∂U) =
      (ENNReal.ofReal (χ q))⁻¹)
    (hS : Pi (Ioi 1) = 0)
    (hV : ∀ u : ℝ, 0 < u →
      PiH (Ioi u) = ∫⁻ z in Ici 0, Pi (Ioi (u+z)) ∂U) :
    let A (x : ℝ) := d + ∫ z in Ioi 0, min (max x 0) z ∂PiH
    let B (x : ℝ) := e + ∫ z in Ioi 0, min (max x 0) z ∂μ
    ∀ x : ℝ, 0 ≤ x →
      let J := ∫⁻ t in Ioc 0 1, ENNReal.ofReal (t*min x t/B t) ∂Pi
      ENNReal.ofReal d + ENNReal.ofReal ((1/2-Real.exp (-1))/4)*J ≤ ENNReal.ofReal (A x) ∧
      ENNReal.ofReal (A x) ≤ ENNReal.ofReal d + ENNReal.ofReal (2*Real.exp 1)*J := by
  classical
  let A (x : ℝ) := d + ∫ z in Ioi 0, min (max x 0) z ∂PiH
  let B (x : ℝ) := e + ∫ z in Ioi 0, min (max x 0) z ∂μ
  have hHit (M : Measure ℝ) (hMom : (∫⁻ z in Ioi 0, ENNReal.ofReal z ∂M) < ⊤)
      (x : ℝ) : Integrable (fun z : ℝ => min (max x 0) z) (M.restrict (Ioi 0)) := by
    refine ⟨(show Measurable (fun z : ℝ => min (max x 0) z) by fun_prop).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal ?_).2 ?_⟩
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun z hz =>
        le_min (le_max_right _ _) (le_of_lt hz)
    · apply lt_of_le_of_lt (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (min_le_right _ _)) hMom
  have hBmono : Monotone B := by
    intro x y hxy
    apply add_le_add_right
    apply integral_mono (hHit μ hMomD _) (hHit μ hMomD _)
    intro z
    exact min_le_min (max_le_max_right _ hxy) le_rfl
  have hBpos (r : ℝ) (hr : 0 < r) : 0 < B r := by
    have h := (killedHeightLaplaceExponentTruncatedMomentBoundsV1 e μ χ hTD r⁻¹
      (inv_pos.mpr hr)).2.1
    simp only [inv_inv] at h
    have h' : 0 < r⁻¹ * B r := (hPos _ (inv_pos.mpr hr)).trans_le
      (by simpa only [B,max_eq_left hr.le] using h)
    rcases mul_pos_iff.mp h' with h | h
    · exact h.2
    · exact False.elim ((not_lt_of_ge (inv_nonneg.mpr hr.le)) h.1)
  have hBands (r : ℝ) (hr : 0 < r) :=
    zeroKilledRenewalBandsComparableToTruncatedMomentV1 U μ e χ hTD hUS hLap
      (fun z hz => by simpa [B,max_eq_left hz.le] using hBpos z hz) r hr
  letI : SigmaFinite PiH := (firstMomAndFinite PiH hT.2.2.1 hMom).2
  letI : SigmaFinite U := sigmaFiniteOfPositiveFiniteWeight U
    (fun z => ENNReal.ofReal (Real.exp (-1*z))) (by fun_prop)
    (ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top) (by
      rw [hLap 1 zero_lt_one]
      exact (ENNReal.inv_lt_top).2 (ENNReal.ofReal_pos.mpr (hPos 1 zero_lt_one)))
  dsimp only
  intro x hx
  have hComp := inverseVigonTruncatedHeightMomentBandComparisonV1 Pi PiH U B
    (1/2-Real.exp (-1)) (2*Real.exp 1) x (by
      have he : (2:ℝ) < Real.exp 1 := by
        have hh := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
        norm_num at hh ⊢
        exact hh
      rw [Real.exp_neg]
      exact sub_nonneg.mpr (by have hh := (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num : (0:ℝ) < 2)).mpr he; norm_num at hh ⊢; exact hh.le))
    (by positivity) hx
    (fun r => if hr : 0 < r then (hBands r hr).1 else by simp [Ico_eq_empty_of_le (le_of_not_gt hr)])
    hBmono hBpos (fun r hr => by
      have h := (hBands r hr).2
      simpa only [B,max_eq_left hr.le,div_eq_mul_inv,mul_assoc] using h) hV
  dsimp only at hComp
  have hRest : Pi.restrict (Ioc (0:ℝ) 1) = Pi.restrict (Ioi 0) := by
    have hAE : ∀ᵐ z ∂Pi, z ∉ Ioi (1:ℝ) := by rw [ae_iff]; simpa [Ioi] using hS
    apply Measure.restrict_congr_set
    filter_upwards [hAE] with z hz
    exact propext ⟨fun h => h.1, fun h => ⟨h,le_of_not_gt hz⟩⟩
  rw [← hRest] at hComp
  have hAE : ∀ᵐ z ∂PiH, z ∈ Ioi (0:ℝ) := by
    rw [ae_iff]
    simpa [Iic] using hT.2.2.1
  have hPH : PiH.restrict (Ioi (0:ℝ)) = PiH := Measure.restrict_eq_self_of_ae_mem hAE
  have hNon : 0 ≤ᵐ[PiH.restrict (Ioi (0:ℝ))] fun z => min x z :=
    (ae_restrict_mem measurableSet_Ioi).mono fun z hz => le_min hx hz.le
  have hInt : Integrable (fun z : ℝ => min x z) (PiH.restrict (Ioi 0)) := by
    simpa only [max_eq_left hx] using hHit PiH hMom x
  have hForm :
      ENNReal.ofReal (A x) = ENNReal.ofReal d +
        ∫⁻ z : ℝ, ENNReal.ofReal (min x z) ∂PiH := by
    unfold A
    rw [max_eq_left hx, ENNReal.ofReal_add hT.2.1 (integral_nonneg_of_ae hNon),
      ofReal_integral_eq_lintegral_ofReal hInt hNon, hPH]
  change ENNReal.ofReal d + _ ≤ ENNReal.ofReal (A x) ∧ ENNReal.ofReal (A x) ≤ _
  rw [hForm]
  exact ⟨add_le_add_right hComp.1 _, add_le_add_right hComp.2 _⟩
