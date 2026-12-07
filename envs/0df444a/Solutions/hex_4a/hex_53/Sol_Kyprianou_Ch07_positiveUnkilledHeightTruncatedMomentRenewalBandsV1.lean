-- Prove2me | solution 1 for Kyprianou.Ch07.positiveUnkilledHeightTruncatedMomentRenewalBandsV1
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-06T12:22:45.730705+00:00
-- url     : https://prove2.me/submissions/95d5cb84-d038-466f-94df-942211f2c92c

import Mathlib
import Theorems.hex_56.hex_39.Thm_Kyprianou_Ch07_zeroKilledRenewalBandsComparableToTruncatedMomentV1
import Theorems.hex_ad.hex_99.Thm_Kyprianou_Ch07_killedHeightLaplaceExponentTruncatedMomentBoundsV1
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (U ν : Measure ℝ) (d : ℝ) (φ : ℝ → ℝ)
    (hT : Kyprianou.Ch05.IsKilledLaplaceTriplet 0 d ν φ)
    (hMom : (∫⁻ z in Ioi 0, ENNReal.ofReal z ∂ν) < ⊤)
    (hPos : ∀ q : ℝ, 0 < q → 0 < φ q)
    (hUS : U (Iio 0) = 0)
    (hLap : ∀ q : ℝ, 0 < q → (∫⁻ z, ENNReal.ofReal (Real.exp (-q*z)) ∂U) =
      (ENNReal.ofReal (φ q))⁻¹) :
    let A (r : ℝ) := d + ∫ z in Ioi 0, min (max r 0) z ∂ν
    Monotone A ∧ (∀ r : ℝ, 0 ≤ r → d ≤ A r) ∧
    (∀ r : ℝ, 0 < r → 0 < A r) ∧
    (∀ r : ℝ, U (Ico 0 r) < ⊤) ∧
    SigmaFinite U ∧
    (∀ r : ℝ, 0 < r →
      (1/2-Real.exp (-1))*r/A r ≤ U.real (Ico 0 r) ∧
      U.real (Ico 0 r) ≤ (2*Real.exp 1)*r/A r) ∧
    (∀ r : ℝ, 0 ≤ r →
      ENNReal.ofReal (A r) = ENNReal.ofReal d +
        ∫⁻ z in Ioi 0, ENNReal.ofReal (min r z) ∂ν) := by
  classical
  have hd : 0 ≤ d := hT.2.1
  -- Integrability of the identity on the positive half-line.
  have hInt_z : Integrable (fun z : ℝ => z) (ν.restrict (Ioi (0:ℝ))) := by
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (f := fun z : ℝ => z)]
    · simpa only using hMom
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using le_of_lt hz
  -- Integrability of `min c z` for `0 ≤ c`.
  have hInt_min : ∀ c : ℝ, 0 ≤ c →
      Integrable (fun z : ℝ => min c z) (ν.restrict (Ioi (0:ℝ))) := by
    intro c hc
    refine Integrable.mono (f := fun z : ℝ => min c z) (g := fun z : ℝ => z) hInt_z
      (measurable_const.min measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 ≤ z := le_of_lt hz
    have hcz : 0 ≤ min c z := le_min hc hz0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hcz, abs_of_nonneg hz0]
    exact min_le_right c z
  -- Nonnegativity of `min r z` on `Ioi 0` for `r ≥ 0`.
  have hnn : ∀ r : ℝ, 0 ≤ r →
      0 ≤ᵐ[ν.restrict (Ioi (0:ℝ))] (fun z : ℝ => min r z) := by
    intro r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact le_min hr (le_of_lt hz)
  -- Monotonicity in `r`.
  have hA_mono : Monotone (fun r : ℝ => d + ∫ z in Ioi (0:ℝ), min (max r 0) z ∂ν) := by
    intro r r' hrr
    refine add_le_add_right ?_ d
    refine integral_mono_of_nonneg (hnn (max r 0) (le_max_right r 0))
      (hInt_min (max r' 0) (le_max_right r' 0)) ?_
    filter_upwards with z
    exact min_le_min (max_le_max_right 0 hrr) le_rfl
  -- Lower bound by `d`.
  have hA_ge_d : ∀ r : ℝ, 0 ≤ r →
      d ≤ d + ∫ z in Ioi (0:ℝ), min (max r 0) z ∂ν := by
    intro r _
    exact le_add_of_nonneg_right (integral_nonneg_of_ae (hnn (max r 0) (le_max_right r 0)))
  -- Positivity for `r > 0`, via the truncated-moment bounds on `φ`.
  have hA_pos : ∀ r : ℝ, 0 < r →
      0 < d + ∫ z in Ioi (0:ℝ), min (max r 0) z ∂ν := by
    intro r hr
    have hq : 0 < (1:ℝ)/r := by positivity
    have h := Kyprianou.Ch07.killedHeightLaplaceExponentTruncatedMomentBoundsV1 d ν φ hT
      (1/r) hq
    dsimp only at h
    have hle : φ (1/r) ≤ (1/r) * (d + ∫ z in Ioi (0:ℝ), min r z ∂ν) := by
      simpa only [div_eq_mul_inv, one_mul, inv_inv] using h.2.1
    have hφpos : 0 < φ (1/r) := hPos (1/r) hq
    have hmul : r * φ (1/r) ≤
        r * ((1/r) * (d + ∫ z in Ioi (0:ℝ), min r z ∂ν)) :=
      mul_le_mul_of_nonneg_left hle hr.le
    have hkey : r * ((1/r) * (d + ∫ z in Ioi (0:ℝ), min r z ∂ν)) =
        (d + ∫ z in Ioi (0:ℝ), min r z ∂ν) := by
      field_simp
    rw [hkey] at hmul
    have hpos2 : 0 < r * φ (1/r) := mul_pos hr hφpos
    rw [max_eq_left hr.le]
    linarith
  -- The hypothesis `hApos` of the two-sided renewal-band theorem.
  have hApos : ∀ r : ℝ, 0 < r → 0 < d + ∫ z in Ioi (0:ℝ), min r z ∂ν := by
    intro r hr
    have h := hA_pos r hr
    rwa [max_eq_left hr.le] at h
  -- Two-sided renewal-band theorem (black box).
  have hT1 : ∀ x : ℝ, 0 < x →
      U (Ico 0 x) < ⊤ ∧
        (1/2 - Real.exp (-1)) * (x / (d + ∫ z in Ioi (0:ℝ), min x z ∂ν)) ≤
          U.real (Ico 0 x) ∧
        U.real (Ico 0 x) ≤
          (2 * Real.exp 1) * (x / (d + ∫ z in Ioi (0:ℝ), min x z ∂ν)) := by
    intro x hx
    simpa only using
      Kyprianou.Ch07.zeroKilledRenewalBandsComparableToTruncatedMomentV1 U ν d φ hT hUS
        hLap hApos x hx
  -- Finiteness of the renewal measure on bounded windows.
  have hU_fin : ∀ r : ℝ, U (Ico 0 r) < ⊤ := by
    intro r
    rcases lt_trichotomy r 0 with hr | hr | hr
    · rw [Ico_eq_empty_of_le (le_of_lt hr)]
      simp
    · subst hr
      rw [Ico_eq_empty_of_le le_rfl]
      simp
    · exact (hT1 r hr).1
  -- Sigma-finiteness of `U`.
  have hSigma : SigmaFinite U := by
    rw [sigmaFinite_iff]
    refine ⟨{ set := fun n : ℕ => Iio (0:ℝ) ∪ Ico (0:ℝ) ((n:ℝ)+1)
              set_mem := fun n => Set.mem_univ _
              finite := fun n => ?_
              spanning := ?_ }⟩
    · refine lt_of_le_of_lt (measure_union_le (Iio (0:ℝ)) (Ico (0:ℝ) ((n:ℝ)+1))) ?_
      simpa [hUS] using hU_fin ((n:ℝ)+1)
    · rw [eq_univ_iff_forall]
      intro x
      simp only [Set.mem_iUnion]
      rcases lt_or_ge x 0 with hx | hx
      · exact ⟨0, Or.inl hx⟩
      · exact ⟨⌊x⌋₊, Or.inr ⟨hx, by
          have := Nat.lt_floor_add_one x; linarith⟩⟩
  -- Two-sided bounds on `U.real (Ico 0 r)`.
  have hBounds : ∀ r : ℝ, 0 < r →
      (1/2-Real.exp (-1))*r/(d + ∫ z in Ioi (0:ℝ), min (max r 0) z ∂ν) ≤
        U.real (Ico 0 r) ∧
      U.real (Ico 0 r) ≤
        (2*Real.exp 1)*r/(d + ∫ z in Ioi (0:ℝ), min (max r 0) z ∂ν) := by
    intro r hr
    have h := hT1 r hr
    have hAeq : (d + ∫ z in Ioi (0:ℝ), min (max r 0) z ∂ν) =
        (d + ∫ z in Ioi (0:ℝ), min r z ∂ν) := by
      rw [max_eq_left hr.le]
    refine ⟨?_, ?_⟩
    · rw [mul_div_assoc, hAeq]
      exact h.2.1
    · rw [mul_div_assoc, hAeq]
      exact h.2.2
  -- Passing `ofReal` through the integral.
  have hOfReal : ∀ r : ℝ, 0 ≤ r →
      ENNReal.ofReal (d + ∫ z in Ioi (0:ℝ), min (max r 0) z ∂ν) = ENNReal.ofReal d +
        ∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (min r z) ∂ν := by
    intro r hr
    rw [max_eq_left hr]
    rw [ENNReal.ofReal_add hd (integral_nonneg_of_ae (hnn r hr))]
    congr 1
    exact ofReal_integral_eq_lintegral_ofReal (hInt_min r hr) (hnn r hr)
  dsimp only
  exact ⟨hA_mono, hA_ge_d, hA_pos, hU_fin, hSigma, hBounds, hOfReal⟩
