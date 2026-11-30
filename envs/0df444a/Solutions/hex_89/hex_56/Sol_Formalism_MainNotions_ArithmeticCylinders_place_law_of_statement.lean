-- Prove2me | solution 1 for Formalism.MainNotions.ArithmeticCylinders.place_law_of_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:14:26.340212+00:00
-- url     : https://prove2.me/submissions/a3716c41-82a7-4839-8ee2-877a86001d03

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders
open Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial Filter Topology
open scoped ComplexOrder
variable (D : D7)
variable {D}
variable (D)
variable {D}
namespace Formalism.MainNotions.ArithmeticCylinders
theorem _root_.solution (A : AllRows D) (hL : ConclusionL D) (hg : ∀ k, 2 * D.R.r ≤ D.host.g k)
    (hV : ∀ k v, ∃ ψ₀ : AddChar (ZMod (D.host.g k)) ℂ, ψ₀ ≠ 1 ∧
      (A.eVec k v = eUk D k ψ₀ ∨ A.eVec k v = eJk D k ψ₀)) :
    PlaceLawIdempotents A 6 := by
  intro k v
  obtain ⟨ψ₀, hψ, h | h⟩ := hV k v
  · have h1 := (hL k ψ₀ hψ (hg k)).1
    rw [h]
    exact h1
  · have h2 := (hL k ψ₀ hψ (hg k)).2
    rw [h]
    exact h2
end Formalism.MainNotions.ArithmeticCylinders
