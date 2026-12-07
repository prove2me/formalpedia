-- Prove2me | solution 1 for GlobalTheory.T.finite_productOfLocalFunctionsUnitary_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:29:34.193671+00:00
-- url     : https://prove2.me/submissions/c3951e3f-3fe1-49fc-846e-3ba7cc557bd1

import Mathlib
import Definitions.hex_89.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProductOfLocalFunctionsUnitaryNeZero
import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPtHomApply
import Definitions.hex_af.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorTestFamilyPreservesLevelForms
import Definitions.hex_02.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointLocalComponentMemLocalUn
import Definitions.hex_66.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProductOfLocalFunctionsUnitaryNeZeroStatement
import Theorems.hex_09.hex_0b.Thm_GlobalTheory_BCT_finite_globFn_ne_zero
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (n : ℕ) (S : Set (Pl E)) (K' : ∀ w : Pl E, Subgroup (UL n w)), IsLevelFam (fun w : Pl E => MonoidHom.id (UL n w)) (KL n) K' → ∀ f : ∀ w : Pl E, UL n w → ℂ, IsTest (KL n) K' f → {q : finU E n ⧸ globLev S K' | globFn S f q.out ≠ 0}.Finite := by
  first | exact @GlobalTheory.BCT.finite_globFn_ne_zero | exact GlobalTheory.BCT.finite_globFn_ne_zero | (intros; apply GlobalTheory.BCT.finite_globFn_ne_zero <;> assumption)
end _root_.GlobalTheory.T
