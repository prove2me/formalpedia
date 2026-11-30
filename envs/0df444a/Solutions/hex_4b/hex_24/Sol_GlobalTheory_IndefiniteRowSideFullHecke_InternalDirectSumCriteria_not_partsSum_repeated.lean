-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria.not_partsSum_repeated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:07:00.518159+00:00
-- url     : https://prove2.me/submissions/85db8e6e-923c-49b0-bbe0-3978e27fe52b

import Mathlib
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_32.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InternalDirectSumOfParts
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
open Formalism.BasicNotions
universe u v
namespace GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
theorem _root_.solution (R : Ranks) :
    ¬ PartsSum R (fun _ => ℂ) (fun _ (_ : Bool) => (⊤ : Submodule ℂ ℂ)) := by
  intro h
  have h1 := (h 1 le_rfl (by have := R.two_le_m; omega)).1
  rw [iSupIndep_pair (i := true) (j := false) (by simp) (by intro k; cases k <;> simp)] at h1
  simp at h1
end GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
