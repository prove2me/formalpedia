-- Prove2me | solution 1 for GlobalTheory.T.polynomial_reduction_mod_elementary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:17:28.566862+00:00
-- url     : https://prove2.me/submissions/3fffd0cc-3d14-4f7d-a160-266264eaa5ed

import Mathlib
import Definitions.hex_a8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialReductionModElementary
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_1a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialReductionModElementaryStatement
import Theorems.hex_0d.hex_8a.Thm_GlobalTheory_ArtinSpan_artin_monomials_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N : ℕ) (P : MvPolynomial (Fin N) ℝ), ∃ R ∈ Submodule.span ℝ {M : MvPolynomial (Fin N) ℝ | ∃ m : Fin N →₀ ℕ, (∀ i, m i ≤ (i : ℕ)) ∧ M = monomial m 1}, P - R ∈ Ideal.span ((fun k => esymm (Fin N) ℝ k) '' Set.Icc 1 N) := by
  first | exact @GlobalTheory.ArtinSpan.artin_monomials_span | exact GlobalTheory.ArtinSpan.artin_monomials_span | (intros; apply GlobalTheory.ArtinSpan.artin_monomials_span <;> assumption)
end _root_.GlobalTheory.T
