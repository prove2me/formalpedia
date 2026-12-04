-- Prove2me | solution 1 for GlobalTheory.BrCompare.fockB_rowE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:58:28.226708+00:00
-- url     : https://prove2.me/submissions/ab24b0db-a589-4671-87ac-3b1f0f78d57f

import Mathlib
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_13.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TracePowApply
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Definitions.hex_74.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaPhiBranchOperator
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Theorems.hex_d5.hex_e7.Thm_GlobalTheory_BrCompare_fockB_symm
import Theorems.hex_03.hex_12.Thm_GlobalTheory_BrCompare_fockB_X_mul
import Theorems.hex_c4.hex_b3.Thm_Formalism_L2_DIV_fockBL_apply
import Theorems.hex_4e.hex_f4.Thm_GlobalTheory_Mem_GelfCheck_rowE_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck
noncomputable section
open GlobalTheory GlobalTheory.BrCompare
variable {K : Type} [Field K]
namespace GlobalTheory.BrCompare
theorem _root_.solution {r m : ℕ} (a b : Fin r) (f g : MvPolynomial (Fin r × Fin m) K) :
    fockB (rowE K r m a b f) g = fockB f (rowE K r m b a g) := by
  rw [rowE_apply, rowE_apply, ← fockBL_apply, ← fockBL_apply, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [fockBL_apply, fockBL_apply, fockB_X_mul, fockB_symm f, fockB_X_mul, fockB_symm]
end GlobalTheory.BrCompare
