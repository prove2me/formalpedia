-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.GysinPf.fgt_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:29:46.988116+00:00
-- url     : https://prove2.me/submissions/d25a22c6-a899-4385-a78c-a0029eee37d5

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_d7.hex_86.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGysinPf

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
open LateralTheory.CohomologicalPurity.GysinPf
namespace LateralTheory.CohomologicalPurity.GysinPf
theorem _root_.solution {Q q : ℕ} {P : Arrow Spc} (n i : ℤ) (x : Hs Q P n i) (y : Hs q P n i)
    (h : y.1 = red Q q _ n i x.1) : Hs.fgt q P n i y = red Q q _ n i (Hs.fgt Q P n i x) := by
  change pull _ (dbl.inl P) _ n y.1 = red Q q _ n i (pull _ (dbl.inl P) _ n x.1)
  rw [h, pull_red]
end LateralTheory.CohomologicalPurity.GysinPf
