-- Prove2me | solution 1 for GlobalTheory.T.flag_degree_vandermonde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:36:03.322808+00:00
-- url     : https://prove2.me/submissions/b43c8397-8bf2-45a4-b4c7-779481151a28

import Mathlib
import Definitions.hex_6d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeVandermonde
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeVandermondeStatement
import Theorems.hex_26.hex_a3.Thm_GlobalTheory_FlagHook_Degree_flagDeg_eq_and_product


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (u : ι → Fin N → ℝ), flagDeg ι N u = ((dimFl ι N).factorial : ℝ) * ∏ τ, eval (u τ) (detE (rho N))) ∧ ∀ (N : ℕ) (v : Fin N → ℝ), eval v (detE (rho N)) = (∏ a : Fin N, ∏ b ∈ Ioi a, (v a - v b)) / ∏ m ∈ range N, (m.factorial : ℝ) := by
  first | exact @GlobalTheory.FlagHook.Degree.flagDeg_eq_and_product | exact GlobalTheory.FlagHook.Degree.flagDeg_eq_and_product | (intros; apply GlobalTheory.FlagHook.Degree.flagDeg_eq_and_product <;> assumption)
end _root_.GlobalTheory.T
