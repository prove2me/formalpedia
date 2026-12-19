-- Prove2me | solution 1 for UpperTheory.Cb.Mark.pair_sim_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T17:28:14.879521+00:00
-- url     : https://prove2.me/submissions/a539bd87-a2b2-4022-bb48-09b45ccf16be

import Mathlib
import Definitions.hex_cf.hex_c7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MarkWeightedFixedPointEqDefinitePairOdd
import Definitions.hex_89.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSummandEqTermOfAOne
import Definitions.hex_d8.hex_45.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ComplexCountRegularMarkedPoints
import Theorems.hex_1e.hex_71.Thm_Formalism_MainNotions_BridgeLemma_LocGen_self
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.RootSumWeights GlobalTheory.CxUnfold
open scoped TensorProduct Classical
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Mark
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p} {v : InfinitePlace G.F} {β : G.Cˣ}
open GlobalTheory.LKCx.Regroup
namespace UpperTheory.Cb.Mark
theorem _root_.solution (ha : G.a = 1) (P : Pair G) {μ : ℂ} (h : P.Mark μ) : 0 < ((P.c : ℚˣ) : ℚ) :=
  cent_sim_pos p G P μ ha h _ P.self.2
end UpperTheory.Cb.Mark
