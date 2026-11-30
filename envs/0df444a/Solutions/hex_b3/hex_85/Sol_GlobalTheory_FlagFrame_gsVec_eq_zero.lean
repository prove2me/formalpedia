-- Prove2me | solution 1 for GlobalTheory.FlagFrame.gsVec_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:02:37.24555+00:00
-- url     : https://prove2.me/submissions/8482c489-62cd-499e-a984-4c0e484bb11f

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlagFrame
variable {n : ℕ}
namespace GlobalTheory.FlagFrame
theorem _root_.solution (K : Matrix (Fin n) (Fin n) ℂ) {i b : Fin n} (hb : i < b) :
    gsVec K i b = 0 := by
  simp only [gsVec, mulVec, dotProduct]
  refine Finset.sum_eq_zero fun c _ => ?_
  have : stepIdx i c ≠ b := by
    rcases c with c | c
    · intro e; have := congrArg Fin.val e; simp [stepIdx] at this; omega
    · intro e; exact hb.ne e
  simp [stepIncl, this]
end GlobalTheory.FlagFrame
