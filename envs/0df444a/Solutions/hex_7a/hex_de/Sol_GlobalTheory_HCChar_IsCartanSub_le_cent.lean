-- Prove2me | solution 1 for GlobalTheory.HCChar.IsCartanSub.le_cent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:23:07.501023+00:00
-- url     : https://prove2.me/submissions/59238e6b-83b8-4bda-8079-93b0910a96b1

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Theorems.hex_a3.hex_6e.Thm_GlobalTheory_Orb_isMulCommutative_cent_realUJ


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
theorem _root_.solution {T : Subgroup (UJ ε)} (h : IsCartanSub T) {t : UJ ε} (ht : t ∈ T) : T ≤ cent t := by
  obtain ⟨s, hs, rfl⟩ := h
  exact fun u hu => mem_cent.2 (congrArg Subtype.val
    ((isMulCommutative_cent_realUJ hs).is_comm.comm ⟨u, hu⟩ ⟨t, ht⟩))
end IsCartanSub
end GlobalTheory.HCChar
