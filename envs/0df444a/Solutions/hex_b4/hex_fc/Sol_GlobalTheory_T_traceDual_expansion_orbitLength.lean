-- Prove2me | solution 1 for GlobalTheory.T.traceDual_expansion_orbitLength
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:19:42.077593+00:00
-- url     : https://prove2.me/submissions/c11ebaae-aaaf-42cd-b0a1-1d20a87eb21b

import Mathlib
import Definitions.hex_31.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceDualExpansionOrbitLength
import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceDualExpansionOrbitLengthStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_ea.hex_b1.Thm_GlobalTheory_KerStd_HypCoord_trDual_expand


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (σ : MaximalUnramifiedExtension p →+* MaximalUnramifiedExtension p) (om oms : Fin (nP D p / 2) → MaximalUnramifiedExtension p), TrDual (nP D p) σ om oms → ∀ s t : ZMod (nP D p), s.val % 2 = t.val % 2 → ∑ k, σ^[s.val] (om k) * σ^[t.val] (oms k) = if s = t then 1 else 0 := by
  first | exact @GlobalTheory.KerStd.HypCoord.trDual_expand | exact GlobalTheory.KerStd.HypCoord.trDual_expand | (intros; apply GlobalTheory.KerStd.HypCoord.trDual_expand <;> assumption)
end _root_.GlobalTheory.T
