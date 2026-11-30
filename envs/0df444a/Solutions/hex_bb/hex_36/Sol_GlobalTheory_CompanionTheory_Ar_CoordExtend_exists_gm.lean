-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordExtend.exists_gm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:15:13.056953+00:00
-- url     : https://prove2.me/submissions/7daf273c-71d5-4821-b211-41ceafbd766e

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.CoordExtend
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.CoordExtend
theorem _root_.solution {ξ : Spec (CommRingCat.of Ω) ⟶ X} {p : X} {h : genPt ξ ⤳ p} {a : Ω}
    (ha : a ∈ regAt ξ ⟨p, h⟩) : ∃ s : X.presheaf.stalk p, gm ξ h s = a :=
  RingHom.mem_range.1 ha
end GlobalTheory.CompanionTheory.Ar.CoordExtend
