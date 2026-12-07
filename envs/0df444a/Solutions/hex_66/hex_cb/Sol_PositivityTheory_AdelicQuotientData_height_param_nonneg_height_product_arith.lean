-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.height_param_nonneg.height_product_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:12:04.190921+00:00
-- url     : https://prove2.me/submissions/4ec2fb0f-9c86-4751-9b66-c2a30895f4ce

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_70.hex_a1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_HeightParamNonneg
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.height_param_nonneg
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
omit [NumberField E] [IsTotallyComplex E]
namespace PositivityTheory.AdelicQuotientData.height_param_nonneg
theorem _root_.solution {H H' P Dx Dxr A F Ta Tb : ℝ} (hH : H ≤ P * H') (hP : P ≤ A * Ta) (hH0 : 0 ≤ H')
    (hDxr0 : 0 ≤ Dxr) (hDxr : Dxr ≤ 1 + Dx) (hDx : Dx ≤ F * Tb) (hA : 0 ≤ A) (hTa : 0 ≤ Ta) (hF : 0 ≤ F)
    (hTb : 1 ≤ Tb) : H * Dxr ≤ A * (1 + F) * (Ta * Tb) * H' := by
  have h3 : 0 ≤ A * Ta * H' := mul_nonneg (mul_nonneg hA hTa) hH0
  calc H * Dxr ≤ (P * H') * Dxr := mul_le_mul_of_nonneg_right hH hDxr0
    _ ≤ (A * Ta * H') * (1 + Dx) := mul_le_mul (mul_le_mul_of_nonneg_right hP hH0) hDxr hDxr0 h3
    _ ≤ (A * Ta * H') * ((1 + F) * Tb) := by
        refine mul_le_mul_of_nonneg_left ?_ h3
        nlinarith
    _ = A * (1 + F) * (Ta * Tb) * H' := by ring
end PositivityTheory.AdelicQuotientData.height_param_nonneg
