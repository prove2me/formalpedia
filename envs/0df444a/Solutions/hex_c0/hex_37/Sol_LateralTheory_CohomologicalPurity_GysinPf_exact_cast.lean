-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.GysinPf.exact_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:29:45.756887+00:00
-- url     : https://prove2.me/submissions/d2669f1d-cc87-4582-b9c2-669a7abb51cc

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
theorem _root_.solution {q : ℕ} {P : Arrow Spc} {a b : ℤ} (i : ℤ) (h : a = b) {M : Type*} [AddCommGroup M]
    (f : M →+ Hs q P a i) (hf : Function.Exact f (Hs.fgt q P a i)) :
    Function.Exact ((castHs i h).comp f) (Hs.fgt q P b i) := by
  subst h; exact hf
end LateralTheory.CohomologicalPurity.GysinPf
