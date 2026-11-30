-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.PurRedPf.Hs.pullS_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:40:50.983822+00:00
-- url     : https://prove2.me/submissions/6092e474-a014-4d5c-b0cc-b82af9cce81d

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_bf.hex_ff.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurRedPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open LateralTheory.CohomologicalPurity.PurRedPf
open PurPf
namespace LateralTheory.CohomologicalPurity.PurRedPf
namespace Hs
theorem _root_.solution (q r : ℕ) {P' P : Arrow Spc} (φ : P' ⟶ P) (n i : ℤ) (x : Hs q P n i) :
    Hs.pull r φ n i (redS q r P n i x) = redS q r P' n i (Hs.pull q φ n i x) := by
  apply Subtype.ext
  change pull _ (dbl.map φ) (tw r i) n (red q r _ n i x.1) = red q r _ n i (pull _ (dbl.map φ) (tw q i) n x.1)
  rw [GlobalTheory.EtC.pull_red]
end Hs
end LateralTheory.CohomologicalPurity.PurRedPf
