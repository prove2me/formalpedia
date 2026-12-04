-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_WmSysEquiv_addEquivAddHaarChar_eq_of_preimage_bb1b029ed37f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:53:50.298813+00:00
-- url     : https://prove2.me/submissions/7d5fb166-cc18-4801-bc00-23dd950c1a69

import Mathlib
import Definitions.hex_f5.hex_37.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_WmSysObjects
import Definitions.hex_99.hex_fa.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_ExistsInverseFontaineElementMemFilNegOne
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.WmSysEquiv
open MeasureTheory Measure Topology Filter Set
open scoped NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
variable {G : Type*} [AddGroup G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalAddGroup G] [LocallyCompactSpace G]
namespace GroundTheory.Heights₂.Theta.WmSysEquiv
theorem _root_.solution (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]
    (φ : G ≃ₜ+ G) {S : Set G} {c : ℝ≥0} (h0 : μ (φ ⁻¹' S) ≠ 0) (htop : μ (φ ⁻¹' S) ≠ ∞)
    (h : (c : ℝ≥0∞) * μ (φ ⁻¹' S) = μ S) : addEquivAddHaarChar φ = c := by
  have h1 := addEquivAddHaarChar_smul_preimage μ (X := S) φ
  rw [ENNReal.smul_def, smul_eq_mul] at h1
  exact ENNReal.coe_injective ((ENNReal.mul_left_inj h0 htop).1 (h1.trans h.symm))
end GroundTheory.Heights₂.Theta.WmSysEquiv
