-- Prove2me | solution 1 for GlobalTheory.T.restrictScalarsMatrixOfBasis_hom_injective_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:52:07.217319+00:00
-- url     : https://prove2.me/submissions/d95be181-76ab-4228-a6ec-ded28f44a968

import Mathlib
import Definitions.hex_a5.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RestrictScalarsMatrixOfBasisHomInjectiveIsUnit
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_b7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RestrictScalarsMatrixOfBasisHomInjectiveIsUnitStatement
import Theorems.hex_ff.hex_20.Thm_GlobalTheory_ClassFin_res_one_mul_injective_isUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R A β κ : Type) [CommRing R] [CommRing A] [Algebra R A] [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] (b : Module.Basis β R A), res b (1 : Matrix κ κ A) = 1 ∧ (∀ g h : Matrix κ κ A, res b (g * h) = res b g * res b h) ∧ Function.Injective (fun g : Matrix κ κ A => res b g) ∧ ∀ g : Matrix κ κ A, IsUnit (res b g).det → IsUnit g := by
  first | exact @GlobalTheory.ClassFin.res_one_mul_injective_isUnit | exact GlobalTheory.ClassFin.res_one_mul_injective_isUnit | (intros; apply GlobalTheory.ClassFin.res_one_mul_injective_isUnit <;> assumption)
end _root_.GlobalTheory.T
