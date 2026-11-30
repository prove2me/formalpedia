-- Prove2me | solution 1 for CohnElkies.upperNegativeContour_shortDamping_le_gamma
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:37:28.839589+00:00
-- url     : https://prove2.me/submissions/6a60d97f-fe5b-4410-81a8-98508866b534

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
import Theorems.hex_3e.hex_77.Thm_CohnElkies_upperGammaMeasureDensity_pos
import Theorems.hex_3f.hex_ac.Thm_CohnElkies_upperGammaDampingIntegrand_integrable
import Theorems.hex_f6.hex_6c.Thm_CohnElkies_upperNegativeContour_shortMeasure_pointwise

set_option autoImplicit true
open CohnElkies
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace CohnElkies
theorem _root_.solution
    {ε ℓ κ η : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hℓ : 0 < ℓ) (hκ : 1 ≤ κ)
    (hη : 0 < η) (hκη : κ + η ≤ 3)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a)
    (T : ℝ) :
    upperShortShellDamping ε ℓ (-κ - 1) T ≤
      (1 - 4 * ε) * upperGammaDamping ℓ η T := by
  let a₀ : ℝ := shortCutoff ε
  let A : ℝ := shortEndpoint ε
  have ha₀ : 0 < a₀ := by
    try dsimp [a₀, shortCutoff]
    positivity
  have hfactor : 0 ≤ 1 - 4 * ε := by linarith
  have hsubset : Ioc a₀ A ⊆ Ioi (0 : ℝ) := by
    intro a ha
    exact ha₀.trans ha.1
  have hgamma := upperGammaDampingIntegrand_integrable hℓ hη T
  have hgammaOn : IntegrableOn
      (upperGammaDampingIntegrand ℓ η T) (Ioc a₀ A) :=
    hgamma.mono_set hsubset
  have hscaledOn : IntegrableOn
      (fun a : ℝ => (1 - 4 * ε) *
        upperGammaDampingIntegrand ℓ η T a)
      (Ioc a₀ A) :=
    hgammaOn.const_mul (1 - 4 * ε)
  have hs := shortShellDensity_intervalIntegrable hε horder
  have hcosh : Continuous
      (fun a : ℝ => Real.cosh (κ * a)) := by
    fun_prop
  have hosc : Continuous
      (fun a : ℝ => 1 - Real.cos (a * T)) := by
    fun_prop
  have hshortInterval : IntervalIntegrable
      (fun a : ℝ =>
        ℓ * (-shortShellDensity ε a) *
          Real.cosh (κ * a) *
            (1 - Real.cos (a * T)))
      volume a₀ A := by
    have hneg : IntervalIntegrable
        (fun a : ℝ => -shortShellDensity ε a)
        volume a₀ A := by
      simpa [a₀, A, Pi.neg_apply] using! hs.neg
    exact ((hneg.const_mul ℓ).mul_continuousOn
      hcosh.continuousOn).mul_continuousOn
        hosc.continuousOn
  have hshortOn : IntegrableOn
      (fun a : ℝ =>
        ℓ * (-shortShellDensity ε a) *
          Real.cosh (κ * a) *
            (1 - Real.cos (a * T))) (Ioc a₀ A) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (show a₀ ≤ A by exact horder)).mp hshortInterval
  have hpoint (a : ℝ) (ha : a ∈ Ioc a₀ A) :
      ℓ * (-shortShellDensity ε a) *
          Real.cosh (κ * a) *
            (1 - Real.cos (a * T)) ≤
        (1 - 4 * ε) *
          upperGammaDampingIntegrand ℓ η T a := by
    have hcomparison :=
      upperNegativeContour_shortMeasure_pointwise
        hε hεsmall hℓ hκ hη hκη
        (ha₀.trans ha.1)
        (hmargin a ⟨ha.1.le, ha.2⟩)
    have hoscNonneg : 0 ≤ 1 - Real.cos (a * T) :=
      sub_nonneg.mpr (Real.cos_le_one _)
    have hmul :=
      mul_le_mul_of_nonneg_right hcomparison hoscNonneg
    simpa [upperGammaDampingIntegrand, mul_assoc,
      mul_left_comm, mul_comm] using! hmul
  have hmono := setIntegral_mono_on
    hshortOn hscaledOn measurableSet_Ioc hpoint
  have hnonnegative :
      0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        upperGammaDampingIntegrand ℓ η T := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi]
      with a ha
    unfold upperGammaDampingIntegrand
    exact mul_nonneg
      (sub_nonneg.mpr (Real.cos_le_one _))
      (upperGammaMeasureDensity_pos hℓ ha).le
  have haesubset :
      Ioc a₀ A ≤ᶠ[ae (volume : Measure ℝ)] Ioi 0 :=
    Filter.Eventually.of_forall fun a ha => hsubset ha
  have hrestrict :=
    setIntegral_mono_set hgamma hnonnegative haesubset
  have hscaleRestrict :=
    mul_le_mul_of_nonneg_left hrestrict hfactor
  have hshortEq :
      upperShortShellDamping ε ℓ (-κ - 1) T =
        ∫ a : ℝ in Ioc a₀ A,
          ℓ * (-shortShellDensity ε a) *
            Real.cosh (κ * a) *
              (1 - Real.cos (a * T)) := by
    unfold upperShortShellDamping
    rw [show 1 + (-κ - 1) = -κ by ring,
      ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le horder]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro a ha
    change
      ℓ * ((-shortShellDensity ε a) *
        Real.cosh ((-κ) * a) *
          (1 - Real.cos (a * T))) =
        ℓ * (-shortShellDensity ε a) *
          Real.cosh (κ * a) *
            (1 - Real.cos (a * T))
    rw [show (-κ) * a = -(κ * a) by ring,
      Real.cosh_neg]
    ring
  calc
    upperShortShellDamping ε ℓ (-κ - 1) T =
        ∫ a : ℝ in Ioc a₀ A,
          ℓ * (-shortShellDensity ε a) *
            Real.cosh (κ * a) *
              (1 - Real.cos (a * T)) := hshortEq
    _ ≤ ∫ a : ℝ in Ioc a₀ A,
          (1 - 4 * ε) *
            upperGammaDampingIntegrand ℓ η T a := hmono
    _ = (1 - 4 * ε) *
          ∫ a : ℝ in Ioc a₀ A,
            upperGammaDampingIntegrand ℓ η T a := by
      rw [integral_const_mul]
    _ ≤ (1 - 4 * ε) *
          ∫ a : ℝ in Ioi 0,
            upperGammaDampingIntegrand ℓ η T a :=
      hscaleRestrict
    _ = (1 - 4 * ε) * upperGammaDamping ℓ η T := by
      rfl
end CohnElkies
