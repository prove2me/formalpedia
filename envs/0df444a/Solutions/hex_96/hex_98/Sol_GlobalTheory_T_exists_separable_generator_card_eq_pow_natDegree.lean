-- Prove2me | solution 1 for GlobalTheory.T.exists_separable_generator_card_eq_pow_natDegree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:23:29.045453+00:00
-- url     : https://prove2.me/submissions/89e2d014-dc2a-4e67-9ab4-26ca3ebe5d84

import Mathlib
import Definitions.hex_b7.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFieldExistsGeneratorMinpoly
import Mathlib
import Definitions.hex_1a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFieldExistsGeneratorMinpolyStatement
import Theorems.hex_13.hex_0f.Thm_GlobalTheory_finiteField_exists_generator_minpoly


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Field K] [Finite K] [Algebra (ZMod l) K], ∃ (a : K) (p : (ZMod l)[X]), p.Monic ∧ Irreducible p ∧ aeval a p = 0 ∧ aeval a (derivative p) ≠ 0 ∧ (∀ y : K, ∃ q : (ZMod l)[X], aeval a q = y) ∧ Nat.card K = l ^ p.natDegree := by
  first | exact @GlobalTheory.finiteField_exists_generator_minpoly | exact GlobalTheory.finiteField_exists_generator_minpoly | (intros; apply GlobalTheory.finiteField_exists_generator_minpoly <;> assumption)
end _root_.GlobalTheory.T
