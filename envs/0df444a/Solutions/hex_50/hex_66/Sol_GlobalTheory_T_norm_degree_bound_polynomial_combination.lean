-- Prove2me | solution 1 for GlobalTheory.T.norm_degree_bound_polynomial_combination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:28:21.692038+00:00
-- url     : https://prove2.me/submissions/325e2cac-1c19-4bc8-97c1-8cd6e21e9507

import Mathlib
import Definitions.hex_47.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormDegreeBoundPolynomialCombination
import Definitions.hex_d7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormDegreeBoundPolynomialCombinationStatement
import Theorems.hex_20.hex_dc.Thm_GlobalTheory_NormDegree_natDegree_norm_of_coord_degree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k A : Type) [Field k] [Infinite k] [CommRing A] [IsDomain A] [Algebra k[X] A] (n : ℕ) (b : Module.Basis (Fin n) k[X] A), ∃ (c : ℕ) (lam : Fin n → k),
 (∀ (d : ℕ) (p : Fin n → k[X]), (∀ i, (p i).natDegree ≤ d) → (Algebra.norm k[X] (∑ i, p i • b i)).natDegree ≤ n * d + c) ∧
 (∀ (d : ℕ) (p : Fin n → k[X]), (∀ i, (p i).degree < d) → (∑ i, (C (lam i) * X ^ d + p i) • b i) ≠ 0 ∧ (Algebra.norm k[X] (∑ i, (C (lam i) * X ^ d + p i) • b i)).natDegree = n * d + c) := by
  first | exact @GlobalTheory.NormDegree.natDegree_norm_of_coord_degree | exact GlobalTheory.NormDegree.natDegree_norm_of_coord_degree | (intros; apply GlobalTheory.NormDegree.natDegree_norm_of_coord_degree <;> assumption)
end _root_.GlobalTheory.T
