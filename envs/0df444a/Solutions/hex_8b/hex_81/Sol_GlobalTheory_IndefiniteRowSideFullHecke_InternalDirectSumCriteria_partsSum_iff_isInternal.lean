-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria.partsSum_iff_isInternal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:07:09.971493+00:00
-- url     : https://prove2.me/submissions/b44db918-38ec-4427-ab2b-009ad37afca7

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
theorem _root_.solution (R : Ranks) {FT : Type u} [DecidableEq FT] (M : ℕ → Type v)
    [∀ j, AddCommGroup (M j)] [∀ j, Module ℂ (M j)] (part : ∀ j, FT → Submodule ℂ (M j)) :
    PartsSum R M part ↔ ∀ j : ℕ, 1 ≤ j → j ≤ R.m → DirectSum.IsInternal (part j) := by
  simp only [PartsSum, DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
end GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
