-- Prove2me | solution 1 for GlobalTheory.FlagPoly.flagDeg_eq_pos_mul_delPol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:31:42.450559+00:00
-- url     : https://prove2.me/submissions/2f87ad35-0747-4c1b-9ab4-4bccf782cf67

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_29.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeFormulaStatement
import Definitions.hex_f1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqDiscriminantMultiple
import Theorems.hex_b0.hex_92.Thm_GlobalTheory_FlagPoly_weylProd_eq_mul_ev_delPol
import Theorems.hex_e8.hex_ab.Thm_GlobalTheory_T_flag_degree_formula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly
namespace GlobalTheory.FlagPoly
theorem _root_.solution :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ), ∃ c : ℝ, 0 < c ∧
      ∀ lam : ι → Fin N → ℝ, flagDeg ι N lam = c * ev lam (delPol ι N) := by
  intro ι _ _ N
  refine ⟨(Nat.factorial (dimFl ι N) : ℝ) *
    (∏ _τ : ι, ∏ i : Fin N, ∏ k : Fin N, if i < k then ((k : ℝ) - (i : ℝ))⁻¹ else 1), ?_, fun lam => ?_⟩
  · refine mul_pos (by exact_mod_cast Nat.factorial_pos _) ?_
    refine Finset.prod_pos fun τ _ => Finset.prod_pos fun i _ => Finset.prod_pos fun k _ => ?_
    split_ifs with h
    · have h' : ((i : ℕ) : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast h
      exact inv_pos.mpr (sub_pos.mpr h')
    · exact one_pos
  · rw [GlobalTheory.T.flag_degree_formula ι N lam, weylProd_eq_mul_ev_delPol, mul_assoc]
end GlobalTheory.FlagPoly
