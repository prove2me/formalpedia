-- Prove2me | solution 1 for GlobalTheory.T.lattice_eq_of_codim_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:41:31.351941+00:00
-- url     : https://prove2.me/submissions/4425a239-7abb-4c7c-93e2-3c1065d3610a

import Mathlib
import Definitions.hex_f0.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEqOfCodimOneEq
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_27.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEqOfCodimOneEqStatement
import Theorems.hex_47.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_lat_agree_of_height_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) [IsLocallyNoetherian X], IsCptGen ξ → ∀ (T : Set (Cpt ξ)), (∀ p ∈ T, ∀ q : Cpt ξ, q.1 ⤳ p.1 → q ∈ T) → (∀ p ∈ T, IsIntegrallyClosed (X.presheaf.stalk p.1)) → ∀ (E : Type) [AddCommGroup E] [Module Ω E] (L L' : Lat ξ E) (r : ℕ) (V : Submodule Ω E), L.IsVBOn T r V → L'.IsVBOn T r V → (∀ p ∈ T, ringKrullDim (X.presheaf.stalk p.1) = 1 → L p = L' p) → ∀ p ∈ T, L p = L' p := by
  first | exact @GlobalTheory.CompanionTheory.Ar.lat_agree_of_height_one | exact GlobalTheory.CompanionTheory.Ar.lat_agree_of_height_one | (intros; apply GlobalTheory.CompanionTheory.Ar.lat_agree_of_height_one <;> assumption)
end _root_.GlobalTheory.T
