-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.height_param_nonneg.infinite_place_prod_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:07:21.416945+00:00
-- url     : https://prove2.me/submissions/a07d0197-1dc3-4972-904e-e618ea70a5f7

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_70.hex_a1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_HeightParamNonneg
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
namespace PositivityTheory.AdelicQuotientData.height_param_nonneg
theorem _root_.solution (L T : ℝ) (hL : 0 ≤ L) (hLT : L ≤ T) :
    (∏ w : InfinitePlace E, (√k * (k * L)) ^ w.mult) ≤
      (√k * k) ^ (2 * Fintype.card (InfinitePlace E)) * T ^ (2 * Fintype.card (InfinitePlace E)) := by
  have e : (∏ w : InfinitePlace E, (√k * (k * L)) ^ w.mult) = ((√k * (k * L)) ^ 2) ^ Fintype.card (InfinitePlace E) := by
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun w _ => by rw [IsTotallyComplex.mult_eq]
  rw [e]
  generalize Fintype.card (InfinitePlace E) = d
  rw [← mul_pow, ← pow_mul, ← mul_assoc]
  gcongr
end PositivityTheory.AdelicQuotientData.height_param_nonneg
