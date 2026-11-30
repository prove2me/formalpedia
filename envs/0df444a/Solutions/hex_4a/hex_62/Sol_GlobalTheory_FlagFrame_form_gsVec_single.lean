-- Prove2me | solution 1 for GlobalTheory.FlagFrame.form_gsVec_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:32:59.017325+00:00
-- url     : https://prove2.me/submissions/7ece182a-ce15-4348-9799-97128c142412

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists
import Theorems.hex_73.hex_d6.Thm_GlobalTheory_FlagFrame_form_stepIncl
import Theorems.hex_0e.hex_b6.Thm_GlobalTheory_FlagFrame_isUnit_subGram_stepGram
import Theorems.hex_82.hex_af.Thm_GlobalTheory_FlagFrame_stepIncl_single
import Theorems.hex_0d.hex_99.Thm_GlobalTheory_HermFrame_form_orthLift_incl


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
theorem _root_.solution {K : Matrix (Fin n) (Fin n) ℂ} (h : K.PosDef) {i j : Fin n}
    (hj : j < i) : form K (gsVec K i) (Pi.single j 1) = 0 := by
  have : Pi.single j (1 : ℂ) = stepIncl i *ᵥ (incl (Fin i) Unit *ᵥ Pi.single ⟨j, hj⟩ 1) := by
    rw [stepIncl_single]; rfl
  rw [this, gsVec, form_stepIncl, form_orthLift_incl (isUnit_subGram_stepGram h i)]
end GlobalTheory.FlagFrame
