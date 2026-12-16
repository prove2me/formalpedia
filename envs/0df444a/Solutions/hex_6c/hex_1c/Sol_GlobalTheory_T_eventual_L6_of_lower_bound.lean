-- Prove2me | solution 1 for GlobalTheory.T.eventual_L6_of_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:57:28.720484+00:00
-- url     : https://prove2.me/submissions/e13aa609-f497-47dd-a397-8ed14f3064bc

import Mathlib
import Definitions.hex_46.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualL6OfLowerBound
import Definitions.hex_1c.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RowSideOfCompatibleThetaPair
import Definitions.hex_4d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualL6OfLowerBoundStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_a3.hex_f9.Thm_GlobalTheory_Fc_Ind_eventual_L6_of_lower_scalar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Fc GlobalTheory.Fc.Ind GlobalTheory.BigTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.BigTop.LamLow → ∀ (𝒜 : FamClass) (σ : RawSel Part 𝒜), (∀ (eps : ℝ) (Fm : FamP eps), 𝒜 Fm → GlobalTheory.EX.DQ.Duty7 Fm) → EvW PRows 𝒜 σ → EvWC (fun _ => True) L6 𝒜 σ := by
  first | exact @GlobalTheory.Fc.Ind.eventual_L6_of_lower_scalar | exact GlobalTheory.Fc.Ind.eventual_L6_of_lower_scalar | (intros; apply GlobalTheory.Fc.Ind.eventual_L6_of_lower_scalar <;> assumption)
end _root_.GlobalTheory.T
