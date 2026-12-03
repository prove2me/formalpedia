-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.unit_aux
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:25:08.459829+00:00
-- url     : https://prove2.me/submissions/c5fdefa5-e7d0-4226-b94f-a6fd0360c302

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
variable {K : Type} [Field K] {Γ : Type} [Group Γ] [Finite Γ] {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution (a b : Kˣ) : (a : K) * (((a * b)⁻¹ : Kˣ) : K) = ((b⁻¹ : Kˣ) : K) := by
  have e : (a : K) * (((a * b)⁻¹ : Kˣ) : K) = ((a * (a * b)⁻¹ : Kˣ) : K) := (Units.val_mul _ _).symm
  rw [e, mul_inv_rev, ← mul_assoc, mul_comm a, mul_assoc, mul_inv_cancel, mul_one]
end Formalism.L2.GlobalTheoryTheory.DivPassage2
