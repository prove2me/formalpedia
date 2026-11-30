-- Prove2me | solution 1 for GlobalTheory.T.lattice_vector_bundle_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:42:01.460549+00:00
-- url     : https://prove2.me/submissions/a871751c-f2b3-4bc2-aa71-a08a61b2288a

import Mathlib
import Definitions.hex_a7.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeVectorBundlePullback
import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_44.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeVectorBundlePullbackStatement
import Theorems.hex_12.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_LatPull_isVBOn_pull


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
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type) [AddCommGroup E] [Module Ω E] (X' : Scheme.{0}) (Ω' : Type) [Field Ω'] (ξ' : Spec (CommRingCat.of Ω') ⟶ X') (f : X' ⟶ X) (i : Ω →+* Ω') (E' : Type) [AddCommGroup E'] [Module Ω' E'] (j : E →+ E') (L : Lat ξ E) (T : Set (Cpt ξ)) (r : ℕ) (V : Submodule Ω E), Dominates ξ' ξ f i → (∀ (a : Ω) e, j (a • e) = i a • j e) → (∀ (n : ℕ) (b : Fin n → E), LinearIndependent Ω b → LinearIndependent Ω' fun k => j (b k)) → L.IsVBOn T r V → (L.pull ξ' f j).IsVBOn {p' | ∃ h : genPt ξ ⤳ f p'.1, (⟨f p'.1, h⟩ : Cpt ξ) ∈ T} r (Submodule.span Ω' (j '' V)) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.LatPull.isVBOn_pull | exact GlobalTheory.CompanionTheory.Ar.LatPull.isVBOn_pull | (intros; apply GlobalTheory.CompanionTheory.Ar.LatPull.isVBOn_pull <;> assumption)
end _root_.GlobalTheory.T
