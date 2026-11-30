-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordBase.mem_regAt_of_inChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:29:48.599468+00:00
-- url     : https://prove2.me/submissions/8bd607bf-22d0-4b84-a271-da3d0d6af966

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
theorem _root_.solution (hT : CoordTie o ξ x) (hwo : ∀ m, w m ∈ (algebraMap o Ω).range) {c : κ}
    {p : Cpt ξ} (hp : InChart ξ x c p) (m : M) : w m ∈ regAt ξ p := by
  obtain ⟨r, hr⟩ := hwo m
  refine (hT.ring c hp.1 _).1 ?_ p hp
  rw [← hr]
  exact Subalgebra.algebraMap_mem _ r
end GlobalTheory.CompanionTheory.Ar.CoordBase
