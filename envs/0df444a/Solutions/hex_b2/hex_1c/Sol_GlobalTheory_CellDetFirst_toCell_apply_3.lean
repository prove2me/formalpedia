-- Prove2me | solution 3 for GlobalTheory.CellDetFirst.toCell_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:55:27.732438+00:00
-- url     : https://prove2.me/submissions/004449c4-b37d-4e8b-b482-82fe64a78646

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_58.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GeometricLemmaCellOneBlockSwapEquiv
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Definitions.hex_7c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRelParabColEq
import Definitions.hex_71.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepSigmaApplyQuotientStatement
import Definitions.hex_fa.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTwoBlockEquiv
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.CellDetFirst
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution {χ₁ χ₂ : kˣ →* ℂˣ} (hχ₂ : IsSmoothChar χ₂) (u v : ℕ)
    (φ : IndSp (two (stdSum (rfl : u + v = u + v))) (rhoL (k := k) χ₁ χ₂ u v)) (x) :
    (toCell hχ₂ u v φ).1.1 x = toFun χ₁ χ₂ u v φ x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold toCell; try unfold toFun; first | rfl | simp_all | ring | omega | grind | aesop)
