-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordBase.inChart_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:02:45.692801+00:00
-- url     : https://prove2.me/submissions/246fb83f-6897-41e2-869d-9a39d714029e

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_37.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordOverIntOfFiniteOrder
import Theorems.hex_7d.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_CoordBase_mem_regAt_gen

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
variable {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.CoordBase
theorem _root_.solution (hT : CoordTie o ξ x) {c : κ} (hc : x c ≠ 0) :
    InChart ξ x c ⟨genPt ξ, specializes_rfl⟩ :=
  ⟨hc, fun _ => mem_regAt_gen hT.gen _⟩
end GlobalTheory.CompanionTheory.Ar.CoordBase
