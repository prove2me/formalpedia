-- Prove2me | solution 1 for GlobalTheory.Amp.SchurBound.lintegral_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:00:55.592806+00:00
-- url     : https://prove2.me/submissions/043622f5-6e91-4c69-bd1d-373334dd8e1a

import Mathlib
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_bd.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MaximalCompactIsCompact
import Definitions.hex_cf.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarOnBesselSubgroupProdMapStatement
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_c7.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralHilbertSchmidtNormSqBesselAmplitudeLeStatement
import Definitions.hex_b9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelSchurOfFormalDegreeDensityStatement
import Definitions.hex_ad.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselDoubleCosetMeasureBigCellEqStatement
import Definitions.hex_41.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableHsNormSqAmplitudeBesselUnitaryStatement
import Definitions.hex_e7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDataBothAmplitudeSidesStatement
import Definitions.hex_96.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeSizeConsequencesOfWordIndependentHypsStatement
import Definitions.hex_fa.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableBcWeight
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_34.Thm_GlobalTheory_TubeDeriv_Jet_congr
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_Tube_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.SchurBound
namespace GlobalTheory.Amp.SchurBound
theorem _root_.solution {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (w : X → ℝ)
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (φ : X → Y) (S : Set Y) (F : Y → ℝ) (a : ℝ) (ha : 0 < a)
    (hφ : AEMeasurable φ (μ.withDensity fun x => ENNReal.ofReal (w x)))
    (hS : (ENNReal.ofReal a • (μ.withDensity fun x => ENNReal.ofReal (w x)).map φ) Sᶜ = 0)
    (hF : Measurable (S.indicator F)) :
    ∫⁻ y, ENNReal.ofReal (F y) ∂(ENNReal.ofReal a • (μ.withDensity fun x => ENNReal.ofReal (w x)).map φ) =
      ENNReal.ofReal a * ∫⁻ x, ENNReal.ofReal (w x * F (φ x)) ∂μ := by
  have ha' : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hdm : Measurable fun x => ENNReal.ofReal (w x) := ENNReal.measurable_ofReal.comp hw
  have hg : Measurable fun y => ENNReal.ofReal (S.indicator F y) := ENNReal.measurable_ofReal.comp hF
  have h1 : ((μ.withDensity fun x => ENNReal.ofReal (w x)).map φ) Sᶜ = 0 := by
    rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hS
    exact hS.resolve_left ha'
  have h2 : ∀ᵐ y ∂((μ.withDensity fun x => ENNReal.ofReal (w x)).map φ), y ∈ S := by
    rw [ae_iff]
    exact h1
  have h3 : ∀ᵐ x ∂(μ.withDensity fun x => ENNReal.ofReal (w x)), φ x ∈ S := by
    rw [ae_iff]
    exact nonpos_iff_eq_zero.mp ((Measure.le_map_apply hφ Sᶜ).trans h1.le)
  have h4 : ∀ᵐ x ∂μ, ENNReal.ofReal (w x) ≠ 0 → φ x ∈ S := (ae_withDensity_iff hdm).mp h3
  rw [lintegral_smul_measure]
  congr 1
  calc ∫⁻ y, ENNReal.ofReal (F y) ∂((μ.withDensity fun x => ENNReal.ofReal (w x)).map φ)
      = ∫⁻ y, ENNReal.ofReal (S.indicator F y) ∂((μ.withDensity fun x => ENNReal.ofReal (w x)).map φ) := by
        refine lintegral_congr_ae ?_
        filter_upwards [h2] with y hy
        rw [Set.indicator_of_mem hy]
    _ = ∫⁻ x, ENNReal.ofReal (S.indicator F (φ x)) ∂(μ.withDensity fun x => ENNReal.ofReal (w x)) :=
        lintegral_map' hg.aemeasurable hφ
    _ = ∫⁻ x, ENNReal.ofReal (w x) * ENNReal.ofReal (S.indicator F (φ x)) ∂μ :=
        lintegral_withDensity_eq_lintegral_mul₀' hdm.aemeasurable (hg.comp_aemeasurable hφ)
    _ = ∫⁻ x, ENNReal.ofReal (w x * F (φ x)) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [h4] with x hx
        rw [ENNReal.ofReal_mul (hw0 x)]
        by_cases h0 : ENNReal.ofReal (w x) = 0
        · rw [h0, zero_mul, zero_mul]
        · rw [Set.indicator_of_mem (hx h0)]
end GlobalTheory.Amp.SchurBound
