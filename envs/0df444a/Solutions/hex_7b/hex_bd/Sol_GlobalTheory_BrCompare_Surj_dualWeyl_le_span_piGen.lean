-- Prove2me | solution 1 for GlobalTheory.BrCompare.Surj.dualWeyl_le_span_piGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:52:14.722729+00:00
-- url     : https://prove2.me/submissions/5110a3b9-a125-4249-b074-b246913f3353

import Mathlib
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_69.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylSpannedByInterlacing
import Theorems.hex_cd.hex_84.Thm_GlobalTheory_BrCompare_Surj_rowAct_piGen_mem
import Theorems.hex_61.hex_ae.Thm_GlobalTheory_BrCompare_Surj_hw_eq_piGen
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_39.hex_33.Thm_GlobalTheory_OrbitSpan_dualWeyl_le_span_orbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck GlobalTheory.BrCompare
noncomputable section
open GlobalTheory GlobalTheory.BrCompare GlobalTheory.BrCompare.Surj
open GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators
variable {K : Type} [Field K]
namespace GlobalTheory.BrCompare.Surj
theorem _root_.solution (K : Type) [Field K] [CharZero K] (n : ℕ) (lam : DomWeight (n + 1))
    (sg : DomWeight n) (h : Interlace lam sg) (he : EqualLast lam sg) :
    dualWeyl K n n sg.natW ≤ Submodule.span K (Set.range (piGen K lam sg)) := by
  refine (GlobalTheory.OrbitSpan.dualWeyl_le_span_orbit K le_rfl sg.natW (Formalism.L2.Col.natW_anti sg)).trans ?_
  rw [Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  beta_reduce
  rw [hw_eq_piGen h he]
  exact rowAct_piGen_mem lam sg _ _
end GlobalTheory.BrCompare.Surj
