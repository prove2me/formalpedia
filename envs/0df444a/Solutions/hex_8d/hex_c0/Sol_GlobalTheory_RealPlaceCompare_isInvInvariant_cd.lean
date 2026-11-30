-- Prove2me | solution 1 for GlobalTheory.RealPlaceCompare.isInvInvariant_cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:47:47.740445+00:00
-- url     : https://prove2.me/submissions/2167f4d9-36c4-49db-9f69-f0194ab6e297

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExpStatement
import Definitions.hex_62.hex_87.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPointStatement
import Definitions.hex_1b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadricStatement
import Definitions.hex_3c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversionHaarSymmFormStatement
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Theorems.hex_9c.hex_51.Thm_GlobalTheory_UpqTopology_upq_lcsc
import Theorems.hex_dd.hex_f1.Thm_GlobalTheory_UpqUnimodular_isMulRightInvariant_of_isHaarMeasure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealPlaceCompare
open MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.RealPlaceCompare
theorem _root_.solution (c : CDHaar) (P Q : ℕ) : (c.cd P Q).IsInvInvariant := by
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := GlobalTheory.UpqTopology.upq_lcsc P Q
  set μ := c.cd P Q
  haveI : μ.IsHaarMeasure := c.haar P Q
  haveI := GlobalTheory.UpqUnimodular.isMulRightInvariant_of_isHaarMeasure P Q μ (c.haar P Q)
  have e : μ.inv = Measure.haarScalarFactor μ.inv μ • μ := Measure.isMulLeftInvariant_eq_smul _ _
  set k := Measure.haarScalarFactor μ.inv μ
  have e2 : μ = (k * k) • μ := by
    conv_lhs => rw [← Measure.inv_inv μ, e]
    rw [Measure.inv, Measure.map_smul, ← Measure.inv, e, smul_smul]
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : UpqT P Q)
  have hpos : μ K ≠ 0 := (Measure.measure_pos_of_mem_nhds μ hK1).ne'
  have hfin : μ K ≠ ⊤ := hK.measure_lt_top.ne
  have e3 : ((k * k : NNReal) : ℝ≥0∞) * μ K = 1 * μ K := by
    rw [one_mul]; conv_rhs => rw [e2]
    rfl
  have e4 : k * k = 1 := by exact_mod_cast (ENNReal.mul_left_inj hpos hfin).1 e3
  have e5 : k = 1 := by
    have : (k : ℝ) * k = 1 := by exact_mod_cast e4
    have h7 : (k : ℝ) = 1 := by nlinarith [k.coe_nonneg]
    exact_mod_cast h7
  exact ⟨by rw [e, e5, one_smul]⟩
end GlobalTheory.RealPlaceCompare
