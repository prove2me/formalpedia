-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.stairPf.loc_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:33:35.637188+00:00
-- url     : https://prove2.me/submissions/29630136-e299-4076-963a-82286a014558

import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf
import Definitions.hex_fd.hex_a2.Def_Development_EtaleCohomology_TateTwists_TensorVanishing_TensZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.stairPf
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.stairPf
theorem _root_.solution {U : Scheme.{0}} {P Q : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (h : Loc U P)
    (hPQ : ∀ V g, P V g → Q V g) : Loc U Q := by
  obtain ⟨S, hS, hP⟩ := h; exact ⟨S, hS, fun V g hg => hPQ V g (hP V g hg)⟩
end LateralTheory.EtaleFoundations.stairPf
