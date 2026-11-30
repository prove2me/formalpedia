-- Prove2me | solution 1 for CoverDenseAlt.le_of_nil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:42:40.991704+00:00
-- url     : https://prove2.me/submissions/1e18788a-e186-4207-acd6-59050db58fd0

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_3c.hex_20.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_TopLePreimageOfEpsFibreSndComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CoverDenseAlt
variable {Z : Scheme.{0}} {A A' : Type} [CommRing A] [CommRing A']
namespace CoverDenseAlt
theorem _root_.solution (φ : A →+* A') (hs : Function.Surjective φ) (hn : ∀ a, φ a = 0 → IsNilpotent a)
    {z : Sp A ⟶ Z} {V : Z.Opens} (h : ⊤ ≤ (spMap φ ≫ z) ⁻¹ᵁ V) : ⊤ ≤ z ⁻¹ᵁ V := by
  intro p _
  have : p ∈ Set.range (PrimeSpectrum.comap φ) := by
    have e : Set.range (PrimeSpectrum.comap φ) = Set.univ :=
      (range_comap_of_surjective _ _ hs).trans ((PrimeSpectrum.zeroLocus_eq_univ_iff _).2
        (fun a ha => mem_nilradical.2 (hn a ha)))
    exact e.ge (Set.mem_univ (α := PrimeSpectrum A) p)
  obtain ⟨q, rfl⟩ := this
  exact h (Set.mem_univ q)
end CoverDenseAlt
