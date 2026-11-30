-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordBase.coordTie_reindex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:02:39.544896+00:00
-- url     : https://prove2.me/submissions/d4d9c5c5-3b44-4d15-a417-184bf89bab5a

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_37.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordOverIntOfFiniteOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordBase
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {o : Type} [CommRing o] [Algebra o Ω] {κ M : Type} {x : κ → Ω} {w : M → Ω} {m₀ : M}
namespace GlobalTheory.CompanionTheory.Ar.CoordBase
theorem _root_.solution {J J' : Type} (e : J' ≃ J) {y : J → Ω} (h : CoordTie ℤ ξ y) :
    CoordTie ℤ ξ (fun j => y (e j)) := by
  have hI : ∀ (c : J') (p : Cpt ξ), InChart ξ (fun j => y (e j)) c p ↔ InChart ξ y (e c) p :=
    fun c p => ⟨fun ⟨h0, h1⟩ => ⟨h0, fun j => by simpa using h1 (e.symm j)⟩,
      fun ⟨h0, h1⟩ => ⟨h0, fun j => h1 _⟩⟩
  refine ⟨h.gen, fun p => ?_, fun c hc => ?_, fun c hc a => ?_⟩
  · obtain ⟨c, hc⟩ := h.cover p
    exact ⟨e.symm c, (hI _ _).2 (by simpa using hc)⟩
  · obtain ⟨U, hU, hm⟩ := h.affine (e c) hc
    exact ⟨U, hU, fun q => (hm q).trans (exists_congr fun _ => (hI _ _).symm)⟩
  · have hr : (Set.range fun j => y (e j) / y (e c)) = Set.range fun j => y j / y (e c) :=
      e.surjective.range_comp (fun j => y j / y (e c))
    rw [hr, h.ring (e c) hc a]
    exact forall_congr' fun p => imp_congr (hI _ _).symm Iff.rfl
end GlobalTheory.CompanionTheory.Ar.CoordBase
