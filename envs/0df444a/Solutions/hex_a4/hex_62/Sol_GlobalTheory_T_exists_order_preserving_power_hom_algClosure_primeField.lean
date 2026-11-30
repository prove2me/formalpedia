-- Prove2me | solution 1 for GlobalTheory.T.exists_order_preserving_power_hom_algClosure_primeField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:49:15.353942+00:00
-- url     : https://prove2.me/submissions/c82465dd-1510-44fc-a9aa-be3fa1961fcf

import Mathlib
import Definitions.hex_a7.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOrderPreservingPowerHomAlgClosurePrimeFiel
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_67.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOrderPreservingPowerHomAlgClosurePrimeFielStatement
import Theorems.hex_79.hex_91.Thm_GlobalTheory_PowAut_exists_powHom_fbar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (M n : ℕ), 0 < M → n.Coprime M → ∃ θ : Formalism.CyclotomicNorms.Fbar g →* Formalism.CyclotomicNorms.Fbar g, Function.Injective θ ∧ (∀ x, orderOf (θ x) = orderOf x) ∧ ∀ x, x ^ M = 1 → θ x = x ^ n := by
  first | exact @GlobalTheory.PowAut.exists_powHom_fbar | exact GlobalTheory.PowAut.exists_powHom_fbar | (intros; apply GlobalTheory.PowAut.exists_powHom_fbar <;> assumption)
end _root_.GlobalTheory.T
