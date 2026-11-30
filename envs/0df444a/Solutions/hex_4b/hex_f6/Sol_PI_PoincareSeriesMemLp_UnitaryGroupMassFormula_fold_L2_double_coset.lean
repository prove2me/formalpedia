-- Prove2me | solution 1 for PI.PoincareSeriesMemLp.UnitaryGroupMassFormula.fold_L2_double_coset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:06:25.153429+00:00
-- url     : https://prove2.me/submissions/f0ed7975-c64e-46ac-a859-155f4cca4018

import Mathlib
import Definitions.hex_88.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_FoldBound
import Definitions.hex_2f.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareSeriesSquareIntegrable
import Definitions.hex_3d.hex_f2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FoldUnfold
import Definitions.hex_64.hex_6f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FoldMult
import Definitions.hex_ed.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoincareSeriesMeasurability_FoldL2DoubleCoset
import Theorems.hex_b5.hex_2c.Thm_PI_PoincareSeriesMemLp_UnitaryGroupMassFormula_measurable_poinc
import Theorems.hex_de.hex_ac.Thm_Formalism_L2_SG_FoldBound_foldBound_holds
import Theorems.hex_83.hex_7e.Thm_lintegralTransversalSum
import Theorems.hex_34.hex_d6.Thm_overlapMultiplicityProperties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open PI PI.PoincareSeriesMemLp PI.PoincareSeriesMemLp.UnitaryGroupMassFormula
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable
namespace PI.PoincareSeriesMemLp.UnitaryGroupMassFormula
theorem _root_.solution (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] : PoincareSeriesMemLp G μ := by
  intro Γ S hΓ hSΓ Ω hΩ h1 a Ph hdat F hF hI D hD FΓ hFΓ
  obtain ⟨hPh, hinv, hrep⟩ := hdat
  have hcΓ : Countable Γ :=
    (TopologicalSpace.separableSpace_iff_countable (α := Γ)).mp inferInstance
  have hcD : Countable D := by
    have hinj : Function.Injective (fun d : D => (⟨d.1, hD.1 d.2⟩ : Γ)) := by
      intro d e h
      exact Subtype.ext (by simpa using congrArg Subtype.val h)
    exact hinj.countable
  obtain ⟨hm1, hmtop, hminv, hmmeas⟩ := overlapMultiplicityProperties G Γ hΓ Ω hΩ h1

  have hqI : quotientLIntegral μ F Ph ≤ multiplicityLIntegral μ Γ Ω F Ph := by
    unfold quotientLIntegral multiplicityLIntegral
    exact lintegral_mono fun y => le_mul_of_one_le_left (by simp) (hm1 y)
  have hq : quotientLIntegral μ F Ph < ⊤ := lt_of_le_of_lt hqI hI

  have hT : ∀ x : G, ∑' δ : D, ‖Ph ((δ : G) * x)‖ₑ ≤ (a : ℝ≥0∞) * mult Γ Ω x * quotientLIntegral μ F Ph :=
    fun x => foldBound_holds G μ Γ S hΓ hSΓ Ω hΩ.measurableSet a Ph hPh hinv hrep F hF D hD x
  have hTfin : ∀ x : G, ∑' δ : D, ‖Ph ((δ : G) * x)‖ₑ ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hmtop x).ne) hq.ne) (hT x)
  set g : G → ℝ≥0∞ := fun y => mult Γ Ω y * ‖Ph y‖ₑ with hgdef
  have hpt : ∀ x : G, ‖poinc D Ph x‖ₑ ^ 2
      ≤ (a : ℝ≥0∞) * quotientLIntegral μ F Ph * ∑' δ : D, g ((δ : G) * x) := by
    intro x
    have hP : ‖poinc D Ph x‖ₑ ≤ ∑' δ : D, ‖Ph ((δ : G) * x)‖ₑ := enorm_tsum_le_tsum_enorm
    have hg : ∑' δ : D, g ((δ : G) * x) = mult Γ Ω x * ∑' δ : D, ‖Ph ((δ : G) * x)‖ₑ := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun δ => ?_
      simp only [hgdef]
      rw [hminv δ (hD.1 δ.2) x]
    rw [hg, pow_two]
    calc ‖poinc D Ph x‖ₑ * ‖poinc D Ph x‖ₑ
        ≤ (∑' δ : D, ‖Ph ((δ : G) * x)‖ₑ) * ∑' δ : D, ‖Ph ((δ : G) * x)‖ₑ := mul_le_mul' hP hP
      _ ≤ (∑' δ : D, ‖Ph ((δ : G) * x)‖ₑ) * ((a : ℝ≥0∞) * mult Γ Ω x * quotientLIntegral μ F Ph) :=
          mul_le_mul' le_rfl (hT x)
      _ = (a : ℝ≥0∞) * quotientLIntegral μ F Ph * (mult Γ Ω x * ∑' δ : D, ‖Ph ((δ : G) * x)‖ₑ) := by ring

  have hgm : Measurable g := hmmeas.mul hPh.enorm
  have hginv : ∀ s ∈ S, ∀ y : G, g (s * y) = g y := by
    intro s hs y
    simp only [hgdef]
    rw [hminv s (hSΓ hs) y, hinv s hs y]
  have hunf : (∫⁻ x in FΓ, ∑' δ : D, g ((δ : G) * x) ∂μ) = multiplicityLIntegral μ Γ Ω F Ph :=
    lintegralTransversalSum G μ Γ S hSΓ F hF FΓ hFΓ D hD g hgm hginv
  have hbound : (∫⁻ x in FΓ, ‖poinc D Ph x‖ₑ ^ 2 ∂μ)
      ≤ (a : ℝ≥0∞) * quotientLIntegral μ F Ph * multiplicityLIntegral μ Γ Ω F Ph := by
    calc (∫⁻ x in FΓ, ‖poinc D Ph x‖ₑ ^ 2 ∂μ)
        ≤ ∫⁻ x in FΓ, (a : ℝ≥0∞) * quotientLIntegral μ F Ph * ∑' δ : D, g ((δ : G) * x) ∂μ :=
          lintegral_mono hpt
      _ = (a : ℝ≥0∞) * quotientLIntegral μ F Ph * ∫⁻ x in FΓ, ∑' δ : D, g ((δ : G) * x) ∂μ :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top hq.ne)
      _ = (a : ℝ≥0∞) * quotientLIntegral μ F Ph * multiplicityLIntegral μ Γ Ω F Ph := by rw [hunf]

  have hlast : (a : ℝ≥0∞) * quotientLIntegral μ F Ph * multiplicityLIntegral μ Γ Ω F Ph
      ≤ (a : ℝ≥0∞) * multiplicityLIntegral μ Γ Ω F Ph ^ 2 := by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl hqI) le_rfl

  have hfin : (a : ℝ≥0∞) * quotientLIntegral μ F Ph * multiplicityLIntegral μ Γ Ω F Ph < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hq) hI
  have hPm : Measurable (poinc D Ph) := measurable_poinc D Ph hPh hTfin
  refine ⟨⟨hPm.aestronglyMeasurable, ?_⟩, hbound, hlast⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  have h2 : ∀ x, ‖poinc D Ph x‖ₑ ^ ((2 : ℝ≥0∞).toReal) = ‖poinc D Ph x‖ₑ ^ 2 := by
    intro x
    rw [ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast]
    norm_num
  simp_rw [h2]
  exact lt_of_le_of_lt hbound hfin
end PI.PoincareSeriesMemLp.UnitaryGroupMassFormula
