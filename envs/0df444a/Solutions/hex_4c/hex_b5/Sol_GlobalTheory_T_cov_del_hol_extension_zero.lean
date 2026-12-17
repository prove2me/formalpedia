-- Prove2me | solution 1 for GlobalTheory.T.cov_del_hol_extension_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:43:51.224598+00:00
-- url     : https://prove2.me/submissions/c757b75e-61c3-4b1d-bc16-460dd8975dc0

import Mathlib
import Definitions.hex_3f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovDelHolExtensionZero
import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_17.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovDelHolExtensionZeroStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_4f.hex_a3.Thm_GlobalTheory_SubQuotDelHol_covDelHol_extFormAdj_eq_zero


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l] {U : Set V} {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : V} (h : IsHermFrame U H) (hs : ∀ x ∈ U, IsUnit (subGram (H x)).det) (hz : z ∈ U) (ξ₁ ξ₂ : V), covDelHol (gramS H) (gramQ H) (extFormAdj H) z ξ₁ ξ₂ = 0 := by
  first | exact @GlobalTheory.SubQuotDelHol.covDelHol_extFormAdj_eq_zero | exact GlobalTheory.SubQuotDelHol.covDelHol_extFormAdj_eq_zero | (intros; apply GlobalTheory.SubQuotDelHol.covDelHol_extFormAdj_eq_zero <;> assumption)
end _root_.GlobalTheory.T
