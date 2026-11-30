-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.ExactPf.mk_eq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:44:37.806776+00:00
-- url     : https://prove2.me/submissions/f4eaac38-34d1-4f17-a7e0-0d614711f51f

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_a0.hex_f9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExactPf
import Theorems.hex_31.hex_96.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_zero_iff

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd LateralTheory.CohomologicalPurity.Bd.ExactPf
variable {R : Type} [CommRing R] {A B D I : Cx R}
namespace LateralTheory.CohomologicalPurity.Bd.ExactPf
theorem _root_.solution {K L : Cx R} {n : ℤ} (m : ℤ) (hm : m + 1 = n) (x y : Cocycle K L n) (e : Cochain K L m)
    (he : x.1 - y.1 = δ m n e) : CohomologyClass.mk x = CohomologyClass.mk y := by
  rw [← sub_eq_zero, ← CohomologyClass.mk_sub, zero_iff m hm]
  exact ⟨e, by rw [Cocycle.coe_sub, he]⟩
end LateralTheory.CohomologicalPurity.Bd.ExactPf
