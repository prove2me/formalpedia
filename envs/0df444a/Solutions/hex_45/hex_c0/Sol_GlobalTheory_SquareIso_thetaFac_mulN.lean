-- Prove2me | solution 1 for GlobalTheory.SquareIso.thetaFac_mulN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:58:00.635666+00:00
-- url     : https://prove2.me/submissions/586a4826-8762-4004-8a7c-88994a68a839

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_08.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobalStatement
import Definitions.hex_d6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationLocalFactorSystemStatement
import Definitions.hex_33.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareIsomorphism
import Theorems.hex_46.hex_bb.Thm_GlobalTheory_SquareIso_thetaExp_zsmul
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
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (n : ℤ) (l : Fl g) (P : Pt E g) :
    thetaFac τ (n • l) (mulN n P) = thetaFac τ l P ^ (n.natAbs ^ 2) := by
  have hN : ((n.natAbs ^ 2 : ℕ) : ℂ) = (n : ℂ) ^ 2 := by
    have h := Int.natAbs_sq n
    have : ((n.natAbs : ℤ) : ℂ) ^ 2 = (n : ℂ) ^ 2 := by exact_mod_cast h
    push_cast
    simpa using this
  simp only [thetaFac, mulN, thetaExp_zsmul, ← Complex.exp_nat_mul, hN]
  ring_nf
end GlobalTheory.SquareIso
