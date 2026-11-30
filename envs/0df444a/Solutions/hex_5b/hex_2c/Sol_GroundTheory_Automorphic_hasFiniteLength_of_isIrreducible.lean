-- Prove2me | solution 1 for GroundTheory.Automorphic.hasFiniteLength_of_isIrreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T10:49:19.407005+00:00
-- url     : https://prove2.me/submissions/1d53bf47-078b-4495-b63c-9f3fb366da85

import Mathlib
import Definitions.hex_64.hex_f3.Def_GroundTheory_AutomorphicForms_FiniteLengthLattice
import Theorems.hex_64.hex_02.Thm_GroundTheory_Automorphic_hasFiniteLength_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Function
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {ρ : Representation ℂ G V}
namespace GroundTheory.Automorphic
theorem _root_.solution [ρ.IsIrreducible] : HasFiniteLength ρ := by
  classical
  have : Finite (Subrepresentation ρ) := Finite.of_equiv _ IsSimpleOrder.equivBool.symm
  rw [hasFiniteLength_iff]
  exact ⟨Finite.to_wellFoundedLT, Finite.to_wellFoundedGT⟩
end GroundTheory.Automorphic
