-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.GysinPf.castHs_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:29:37.326042+00:00
-- url     : https://prove2.me/submissions/f1aa0aeb-505a-4d49-8b4e-457ee1edf52c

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
theorem _root_.solution {q : ℕ} {P' P : Arrow Spc} (φ : P' ⟶ P) {a b : ℤ} (i : ℤ) (h : a = b) (x : Hs q P a i) :
    Hs.pull q φ b i (castHs i h x) = castHs i h (Hs.pull q φ a i x) := by
  subst h; rfl
end LateralTheory.CohomologicalPurity.GysinPf
