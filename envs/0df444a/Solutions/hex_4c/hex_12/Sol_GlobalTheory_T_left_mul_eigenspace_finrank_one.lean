-- Prove2me | solution 1 for GlobalTheory.T.left_mul_eigenspace_finrank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:18:01.213971+00:00
-- url     : https://prove2.me/submissions/7a4c7429-703d-4f9f-bc93-fc19179970e7

import Mathlib
import Definitions.hex_8c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulEigenspaceFinrankOne
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_f0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulEigenspaceFinrankOneStatement
import Theorems.hex_dd.hex_27.Thm_GlobalTheory_RegEigen_eig_leftMulMatrix_finrank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (R Λ : Type) [CommRing R] [CommRing Λ] [Algebra R Λ] (n : ℕ) (b : Module.Basis (Fin n) R Λ) (φ : R →+* O) (τ : Λ →+* O), τ.comp (algebraMap R Λ) = φ → Module.finrank C (eig C (fun a : Λ => ((Algebra.leftMulMatrix b a).transpose).map φ) τ) = 1 := by
  first | exact @GlobalTheory.RegEigen.eig_leftMulMatrix_finrank | exact GlobalTheory.RegEigen.eig_leftMulMatrix_finrank | (intros; apply GlobalTheory.RegEigen.eig_leftMulMatrix_finrank <;> assumption)
end _root_.GlobalTheory.T
