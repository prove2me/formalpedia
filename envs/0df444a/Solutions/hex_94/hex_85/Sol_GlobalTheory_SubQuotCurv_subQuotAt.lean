-- Prove2me | solution 1 for GlobalTheory.SubQuotCurv.subQuotAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:41:25.99612+00:00
-- url     : https://prove2.me/submissions/413a585c-eeb4-4169-8e29-8e858d219abc

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionBlocksHermitianFrameStatement
import Definitions.hex_16.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleCurvatureFormulaStatement
import Definitions.hex_73.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleCurvatureFormulaStatement
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingTorsionPointsStatement
import Definitions.hex_6c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureQuotientSubBlockStatement
import Definitions.hex_d2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarExtensionFormZeroStatement
import Definitions.hex_17.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovDelHolExtensionZeroStatement
import Definitions.hex_69.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcExtensionTraceChernFormsStatement
import Definitions.hex_99.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceNonnegOfPosFrameStatement
import Definitions.hex_34.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceWedgeSelfEqZeroStatement
import Definitions.hex_91.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubBundleCurvatureRankOneStatement
import Definitions.hex_ed.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTwoDdcExtTraceStatement
import Definitions.hex_69.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientCurvatureStatement
import Theorems.hex_29.hex_26.Thm_GlobalTheory_SubQuotCurv_connBlocks
import Theorems.hex_6b.hex_02.Thm_GlobalTheory_SubQuotCurv_gaussS
import Theorems.hex_e7.hex_39.Thm_GlobalTheory_SubQuotCurv_gaussQ
import Theorems.hex_32.hex_00.Thm_GlobalTheory_SubQuotCurv_formTypes_secondForm
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_46.hex_aa.Thm_GlobalTheory_HermFrame_form_secondForm
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
open GlobalTheory GlobalTheory.SubQuotCurv
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
  {U : Set V} {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : V}
namespace GlobalTheory.SubQuotCurv
theorem _root_.solution (h : IsHermFrame U H) (hs : ∀ x ∈ U, IsUnit (subGram (H x)).det) (hz : z ∈ U) :
    SubQuotAt H z :=
  ⟨fun ξ _ => ⟨eq_conn_of_compatible (h.isUnit z hz),
      fun e => e ▸ conn_transpose_mul (h.isUnit z hz) ξ⟩,
    formTypes_secondForm h hs hz, fun ξ s q => form_secondForm (h.herm z hz) (hs z hz) ξ s q,
    connBlocks h hs hz, gaussS h hs hz, gaussQ h hs hz⟩
end GlobalTheory.SubQuotCurv
