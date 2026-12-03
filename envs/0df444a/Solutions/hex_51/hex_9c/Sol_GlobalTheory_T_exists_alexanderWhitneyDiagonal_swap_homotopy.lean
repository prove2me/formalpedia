-- Prove2me | solution 1 for GlobalTheory.T.exists_alexanderWhitneyDiagonal_swap_homotopy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T02:27:19.375123+00:00
-- url     : https://prove2.me/submissions/ddd59da6-0e3e-4ed4-8c96-8596890dc643

import Mathlib
import Definitions.hex_b1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopy
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Theorems.hex_12.hex_91.Thm_GlobalTheory_EtC_pr_aw_wa_homotopy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∃ h : ∀ N, Pr N →₀ ℤ, (∀ N, Pr.Deg (N + 1) (h N)) ∧ Pr.d 0 (h 0) = Pr.aw 0 - Pr.wa 0 ∧ ∀ N, Pr.d (N + 1) (h (N + 1)) + Pr.bd (h N) = Pr.aw (N + 1) - Pr.wa (N + 1) := by
  first | exact @GlobalTheory.EtC.pr_aw_wa_homotopy | exact GlobalTheory.EtC.pr_aw_wa_homotopy | (intros; apply GlobalTheory.EtC.pr_aw_wa_homotopy <;> assumption)
end _root_.GlobalTheory.T
