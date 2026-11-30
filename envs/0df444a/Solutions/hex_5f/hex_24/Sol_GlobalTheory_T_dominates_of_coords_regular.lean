-- Prove2me | solution 1 for GlobalTheory.T.dominates_of_coords_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:43:09.968379+00:00
-- url     : https://prove2.me/submissions/f5b56a55-9816-4f1e-9523-9158df067778

import Mathlib
import Definitions.hex_28.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegular
import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_69.hex_06.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegularStatement
import Theorems.hex_8d.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_exists_dominating_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (o : Type) [CommRing o] [Algebra o Ω] (κ : Type) [Finite κ] (x : κ → Ω) (X' : Scheme.{0}) (Ω' : Type) [Field Ω'] (ξ' : Spec (CommRingCat.of Ω') ⟶ X') (i : Ω →+* Ω'), CoordTie o ξ x → IsCptGen ξ' → (∀ q : X', genPt ξ' ⤳ q) → (∀ (r : o) (p' : Cpt ξ'), i (algebraMap o Ω r) ∈ regAt ξ' p') → (∀ p' : Cpt ξ', ∃ c, InChart ξ' (fun k => i (x k)) c p') → ∃ f : X' ⟶ X, Dominates ξ' ξ f i ∧ ∀ (p' : Cpt ξ') (c : κ) (h : genPt ξ ⤳ f p'.1), InChart ξ x c ⟨f p'.1, h⟩ ↔ InChart ξ' (fun k => i (x k)) c p' := by
  first | exact @GlobalTheory.CompanionTheory.Ar.CoordMap.exists_dominating_map | exact GlobalTheory.CompanionTheory.Ar.CoordMap.exists_dominating_map | (intros; apply GlobalTheory.CompanionTheory.Ar.CoordMap.exists_dominating_map <;> assumption)
end _root_.GlobalTheory.T
