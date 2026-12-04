-- Prove2me | solution 1 for GlobalTheory.HCChar.IsCartanSub.isMulRightInvariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:17:40.271414+00:00
-- url     : https://prove2.me/submissions/af848c44-856d-4200-8b51-3844782fcd2a

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Theorems.hex_a3.hex_6e.Thm_GlobalTheory_Orb_isMulCommutative_cent_realUJ
import Theorems.hex_91.hex_e3.Thm_GlobalTheory_Orb_isMulRightInvariant_cent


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
theorem _root_.solution {T : Subgroup (UJ ε)} (h : IsCartanSub T) (dt : Measure T)
    [dt.IsMulLeftInvariant] : dt.IsMulRightInvariant := by
  obtain ⟨s, hs, rfl⟩ := h
  exact isMulRightInvariant_cent (isMulCommutative_cent_realUJ hs) dt
end IsCartanSub
end GlobalTheory.HCChar
