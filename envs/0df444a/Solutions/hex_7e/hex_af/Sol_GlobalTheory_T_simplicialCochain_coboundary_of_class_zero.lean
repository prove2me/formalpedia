-- Prove2me | solution 1 for GlobalTheory.T.simplicialCochain_coboundary_of_class_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:01:46.255007+00:00
-- url     : https://prove2.me/submissions/d98b3138-d2d2-4fe8-aee9-58b1f7b6e1b8

import Mathlib
import Definitions.hex_13.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainCoboundaryOfClassZero
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
import Definitions.hex_da.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainCoboundaryOfClassZeroStatement
import Theorems.hex_19.hex_63.Thm_GlobalTheory_CechOne_cobd_of_isCls_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC GlobalTheory.CechOne
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R) (E : Spc) (s : (free R).obj (E.obj (op ⦋1⦌)) ⟶ F), IsCls s (0 : H R E F ((1 : ℕ) : ℤ)) → ∃ t : (free R).obj (E.obj (op ⦋0⦌)) ⟶ F, s = cobd t := by
  first | (exact @GlobalTheory.CechOne.cobd_of_isCls_zero) | (exact GlobalTheory.CechOne.cobd_of_isCls_zero) | (intros; apply GlobalTheory.CechOne.cobd_of_isCls_zero  <;> assumption)
end _root_.GlobalTheory.T
