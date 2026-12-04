-- Prove2me | solution 1 for GlobalTheory.T.hasSeriesVector_mul_of_parahoricBlockCharVector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:00:03.175146+00:00
-- url     : https://prove2.me/submissions/b27aade6-7cea-4872-b2f9-944ba183568e

import Mathlib
import Definitions.hex_8d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSeriesVectorMulOfParahoricBlockCharVector
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemChainVecsDet
import Definitions.hex_79.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSeriesVectorMulOfParahoricBlockCharVectorStatement
import Theorems.hex_56.hex_64.Thm_GlobalTheory_SerSys_ParVec_has_mul_of_isParVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp GlobalTheory.SerSys GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (S : Sys g) (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) ℚ_[g]) V) (a b : ℕ) (χ : (ZMod g)ˣ →* ℂˣ) (h f : (ZMod g)[X]) (v : V), n = a + b → CharIn S χ b h → IsParVec π a b χ v → actTop π a b (S.e a f) v ≠ 0 → Has S π (f * h) := by
  first | exact @GlobalTheory.SerSys.ParVec.has_mul_of_isParVec | exact GlobalTheory.SerSys.ParVec.has_mul_of_isParVec | (intros; apply GlobalTheory.SerSys.ParVec.has_mul_of_isParVec <;> assumption)
end _root_.GlobalTheory.T
