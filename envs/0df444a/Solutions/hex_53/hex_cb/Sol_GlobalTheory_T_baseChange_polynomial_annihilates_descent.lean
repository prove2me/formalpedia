-- Prove2me | solution 1 for GlobalTheory.T.baseChange_polynomial_annihilates_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:21:10.294024+00:00
-- url     : https://prove2.me/submissions/09dcfea5-f075-4b93-be79-b6a6a55e957d

import Mathlib
import Definitions.hex_35.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangePolynomialAnnihilatesDescent
import Mathlib
import Definitions.hex_a7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangePolynomialAnnihilatesDescentStatement
import Theorems.hex_18.hex_d3.Thm_GlobalTheory_baseChange_polynomial_kills_descent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ks L0 KB WK ι : Type) [Field Ks] [Field L0] [Field KB] [Algebra Ks L0] [Algebra Ks KB] [AddCommGroup WK]
    [Module Ks WK] (rd : L0 →+* KB), (∀ a : Ks, rd (algebraMap Ks L0 a) = algebraMap Ks KB a) →
    ∀ (T0 : Module.End Ks WK) (s : Finset ι) (ρ : ι → Module.End Ks WK) (a : ι → L0) (q : L0[X]),
    (∀ z ∈ LinearMap.range (∑ g ∈ s, a g • LinearMap.baseChange L0 (ρ g)),
      Polynomial.aeval (LinearMap.baseChange L0 T0) q z = 0) →
    ∀ y ∈ LinearMap.range (∑ g ∈ s, rd (a g) • LinearMap.baseChange KB (ρ g)),
      Polynomial.aeval (LinearMap.baseChange KB T0) (q.map rd) y = 0 := by
  first | exact @GlobalTheory.baseChange_polynomial_kills_descent | exact GlobalTheory.baseChange_polynomial_kills_descent | (intros; apply GlobalTheory.baseChange_polynomial_kills_descent <;> assumption)
end _root_.GlobalTheory.T
