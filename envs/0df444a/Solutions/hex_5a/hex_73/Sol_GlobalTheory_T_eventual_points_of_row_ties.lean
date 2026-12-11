-- Prove2me | solution 1 for GlobalTheory.T.eventual_points_of_row_ties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-11T04:59:09.585423+00:00
-- url     : https://prove2.me/submissions/28859fff-c859-4b9d-9178-bd008cbb12a4

import Mathlib
import Definitions.hex_d8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualPointsOfRowTies
import Definitions.hex_1c.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RowSideOfCompatibleThetaPair
import Definitions.hex_09.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualPointsOfRowTiesStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_83.hex_f1.Thm_GlobalTheory_Fc_Ind_evWC_onPt_of_guarded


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
theorem _root_.solution : ∀ (prem : ∀ {eps : ℝ}, FamP eps → Prop) (G : PtP) (T : ℝ → ℝ → PtP), (Closed FamHyp fun Fm CH => prem Fm → ∃ C0 : ℝ, 0 ≤ C0 ∧ EvPt Fm fun x hx i p => G _ (objAt Fm x hx i) _ p → ∀ C, C0 ≤ C → T C CH _ (objAt Fm x hx i) _ p) → ∀ (𝒜 : FamClass) (σ : RawSel Part 𝒜), (∀ (eps : ℝ) (Fm : FamP eps), 𝒜 Fm → GlobalTheory.EX.DQ.Duty7 Fm) → EvW PRows 𝒜 σ → EvW (onPt G) 𝒜 σ → EvWC prem (fun C CH => onPt (T C CH)) 𝒜 σ := by
  first | exact @GlobalTheory.Fc.Ind.evWC_onPt_of_guarded | exact GlobalTheory.Fc.Ind.evWC_onPt_of_guarded | (intros; apply GlobalTheory.Fc.Ind.evWC_onPt_of_guarded <;> assumption)
end _root_.GlobalTheory.T
