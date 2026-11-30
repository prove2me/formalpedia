-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.columnPf.loc_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:00.600542+00:00
-- url     : https://prove2.me/submissions/a6b82154-583f-488b-96e9-89c027812a04

import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf
import Definitions.hex_fd.hex_f8.Def_Development_EtaleCohomology_TateTwists_columnPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.columnPf
namespace LateralTheory.EtaleFoundations.columnPf
theorem _root_.solution {U : Scheme.{0}} {P Q : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (h : Loc U P) (hPQ : ∀ V g, P V g → Q V g) :
    Loc U Q := by
  obtain ⟨S, hS, hP⟩ := h
  exact ⟨S, hS, fun V g hg => hPQ V g (hP V g hg)⟩
end LateralTheory.EtaleFoundations.columnPf
