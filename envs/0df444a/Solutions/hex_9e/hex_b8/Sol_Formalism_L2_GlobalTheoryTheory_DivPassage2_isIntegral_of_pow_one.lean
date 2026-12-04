-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.isIntegral_of_pow_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:01:45.556619+00:00
-- url     : https://prove2.me/submissions/c12493c9-5779-47b7-ac66-de56764d0e07

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
variable {K : Type} [Field K] {Γ : Type} [Group Γ] [Finite Γ]
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution {R : Type} [CommRing R] [Algebra ℤ R] {x : R} {n : ℕ} (hn : 0 < n) (h : x ^ n = 1) :
    IsIntegral ℤ x := by
  apply IsIntegral.of_pow hn
  rw [h]; exact isIntegral_one
end Formalism.L2.GlobalTheoryTheory.DivPassage2
