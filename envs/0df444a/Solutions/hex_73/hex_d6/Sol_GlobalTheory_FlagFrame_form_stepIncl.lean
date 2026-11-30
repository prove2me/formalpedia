-- Prove2me | solution 1 for GlobalTheory.FlagFrame.form_stepIncl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:14:05.423143+00:00
-- url     : https://prove2.me/submissions/1b14ab87-f75f-4a1e-b8c6-b8eae605811d

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists
import Theorems.hex_43.hex_01.Thm_GlobalTheory_FlagFrame_stepIncl_gram
import Theorems.hex_66.hex_92.Thm_GlobalTheory_HermFrame_form_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlagFrame
variable {n : ℕ}
namespace GlobalTheory.FlagFrame
theorem _root_.solution (i : Fin n) (K : Matrix (Fin n) (Fin n) ℂ) (u w : Fin i ⊕ Unit → ℂ) :
    form K (stepIncl i *ᵥ u) (stepIncl i *ᵥ w) = form (stepGram K i) u w := by
  rw [form_mulVec, stepIncl_gram]; rfl
end GlobalTheory.FlagFrame
