-- Prove2me | solution 1 for GlobalTheory.FlagFrame.form_gsVec_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:34:08.917429+00:00
-- url     : https://prove2.me/submissions/8436fe70-ae93-492a-9ccd-e6f5645e3e38

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists
import Theorems.hex_73.hex_d6.Thm_GlobalTheory_FlagFrame_form_stepIncl
import Theorems.hex_0e.hex_b6.Thm_GlobalTheory_FlagFrame_isUnit_subGram_stepGram
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_form_orthLift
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
theorem _root_.solution {K : Matrix (Fin n) (Fin n) ℂ} (h : K.PosDef) (i : Fin n) :
    form K (gsVec K i) (gsVec K i) = gradedGram K i () () := by
  rw [gsVec, form_stepIncl, form_orthLift (isUnit_subGram_stepGram h i), gradedGram]
  simp [form_eq_sum]
end GlobalTheory.FlagFrame
