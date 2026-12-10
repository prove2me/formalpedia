-- Prove2me | solution 1 for GlobalTheory.WeylBasis.weyl_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T13:48:29.569878+00:00
-- url     : https://prove2.me/submissions/0c9b171e-99c6-4c44-b609-9590630bf5b3

import Mathlib
import Definitions.hex_1d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamGApply
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_ab.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralWeylBasisSpanningAllRings
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
import Theorems.hex_7c.hex_cc.Thm_GlobalTheory_FiniteClasses_finite_range
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_WeilDeligne_IsSmooth_finite_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism.GradedWeylDivisibility MvPolynomial
open GlobalTheory GlobalTheory.WeylBasis
namespace GlobalTheory.WeylBasis
theorem _root_.solution (n : ℕ) (ν : Fin n → ℕ) (hν : Antitone ν) : Module.Finite ℤ (weyl ℤ n n le_rfl ν) := by
  obtain ⟨c, hc, -⟩ := sSBasis ℤ n n ν
  have : Finite (ssIdx n n ν) := (sSIdxFinite n n ν).to_subtype
  have : Module.Finite ℤ (dualWeyl ℤ n n ν) := by
    rw [← hc.2.1]
    exact Module.Finite.span_of_finite ℤ (Set.finite_range c)
  exact Module.Finite.of_injective (Submodule.inclusion (weylLeDual ℤ n n le_rfl ν hν))
    (Submodule.inclusion_injective _)
end GlobalTheory.WeylBasis
