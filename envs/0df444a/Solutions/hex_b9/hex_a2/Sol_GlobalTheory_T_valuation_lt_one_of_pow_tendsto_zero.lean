-- Prove2me | solution 1 for GlobalTheory.T.valuation_lt_one_of_pow_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:09:45.401789+00:00
-- url     : https://prove2.me/submissions/4997905b-026f-48ea-bd5d-c356147fba5b

import Mathlib
import Definitions.hex_8b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfPowTendstoZero
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_73.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfPowTendstoZeroStatement
import Theorems.hex_0c.hex_46.Thm_GlobalTheory_CompanionTheory_Val_valuation_lt_one_of_tendsto_pow_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ∀ t : kˣ, Filter.Tendsto (fun n : ℕ => (t : k) ^ n) Filter.atTop (nhds 0) → ValuativeRel.valuation k (t : k) < 1 := by
  first | exact @GlobalTheory.CompanionTheory.Val.valuation_lt_one_of_tendsto_pow_zero | exact GlobalTheory.CompanionTheory.Val.valuation_lt_one_of_tendsto_pow_zero | (intros; apply GlobalTheory.CompanionTheory.Val.valuation_lt_one_of_tendsto_pow_zero <;> assumption)
end _root_.GlobalTheory.T
