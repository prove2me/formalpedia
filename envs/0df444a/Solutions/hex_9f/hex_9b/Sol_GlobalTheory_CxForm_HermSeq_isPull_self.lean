-- Prove2me | solution 1 for GlobalTheory.CxForm.HermSeq.isPull_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:19:25.181346+00:00
-- url     : https://prove2.me/submissions/1d2453ef-21b4-4cd3-8e62-b1d7b96b9bc1

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_9a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqSucc
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame
open GlobalTheory.GoodMetric (coordVec chernPoly)
open scoped ContDiff ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.CxForm
open GlobalTheory.CxForm.HermSeq
variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {n n' r s : ℕ} {A : HolAtlas M n} {A' : HolAtlas M' n'}
namespace GlobalTheory.CxForm.HermSeq
theorem _root_.solution (T : HermSeq A r s) : T.IsPull T id :=
  ⟨T.g, T.holo, fun a b y ha hb => ⟨T.tri a b y ⟨ha, hb⟩, fun a' h => T.g_mul a' a b y ⟨⟨h, ha⟩, hb⟩,
    fun b' h => T.g_mul a b b' y ⟨⟨ha, hb⟩, h⟩, T.trans a b y ⟨ha, hb⟩⟩⟩
end GlobalTheory.CxForm.HermSeq
