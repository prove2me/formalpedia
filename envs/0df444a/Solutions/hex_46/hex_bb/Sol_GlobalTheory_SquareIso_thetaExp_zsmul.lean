-- Prove2me | solution 1 for GlobalTheory.SquareIso.thetaExp_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:45:58.56618+00:00
-- url     : https://prove2.me/submissions/e26aec37-dad8-4874-9328-4cb38d85e52c

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_08.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobalStatement
import Definitions.hex_d6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationLocalFactorSystemStatement
import Definitions.hex_33.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareIsomorphism
import Theorems.hex_1a.hex_0f.Thm_GlobalTheory_FlatKernel_flatL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FlatKernel.flatL_apply



set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SquareIso
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.SquareIso
theorem _root_.solution (τ : Matrix (Fin g) (Fin g) ℂ) (n : ℤ) (l : Fl g) (z : Fin g → ℂ) :
    thetaExp τ (n • l) (n • z) = (n : ℂ) ^ 2 * thetaExp τ l z := by
  have h1 : (fun i => (((n • l) (Sum.inl i) : ℝ) : ℂ)) = (n : ℂ) • fun i => (l (Sum.inl i) : ℂ) := by
    ext i; simp
  have h2 : n • z = (n : ℂ) • z := by ext i; simp
  simp only [thetaExp, h1, h2, Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring
end GlobalTheory.SquareIso
