-- Prove2me | solution 1 for GlobalTheory.HCChar.IsCartanSub.eq_cent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:38:22.232218+00:00
-- url     : https://prove2.me/submissions/473dcfdf-e4f7-4f50-8eb6-b4ca010eb1d6

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Theorems.hex_7a.hex_de.Thm_GlobalTheory_HCChar_IsCartanSub_le_cent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.Orb GlobalTheory.OpTrace
open GlobalTheory.AutomorphicL2Unitary (descend LeftInv mk measurable_mk)
open Formalism.REAL (UJ KG muK Jm)
open Formalism.QuantumDeterminants (IsHCParam IsCRepOn)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsDS UJset)
open GlobalTheory.FlagMeas (IsIsoFlag flagM)
open GlobalTheory.RealInd (IsIrrAdm IsIndModel IndModule Flag groupRep indFun leviOne mats)
open scoped ENNReal NNReal Topology
noncomputable section
open GlobalTheory GlobalTheory.HCChar
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.HCChar
namespace IsCartanSub
theorem _root_.solution {T : Subgroup (UJ ε)} (h : IsCartanSub T) {t : UJ ε} (ht : t ∈ T)
    (hr : IsRegSS (ujMat ε t)) : T = cent t := by
  refine le_antisymm (h.le_cent ht) ?_
  obtain ⟨s, hs, rfl⟩ := h
  exact IsCartanSub.le_cent ⟨t, hr, rfl⟩ (mem_cent.2 (mem_cent.1 ht).symm)
end IsCartanSub
end GlobalTheory.HCChar
