-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.SumCut.HKSumPf.comp_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:51:07.417106+00:00
-- url     : https://prove2.me/submissions/cd139bf8-1a21-48ae-8a74-0aa9e1e1b3c4

import Definitions.hex_1e.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSumPf
import Definitions.hex_b6.hex_0c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHKSumPf
import Theorems.hex_2e.hex_7d.Thm_LateralTheory_CohomologicalPurity_TubeCut_SumCut_HKSumPf_glue_v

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.SumCut LateralTheory.CohomologicalPurity.TubeCut.SumCut.HKSumPf
variable {R : Type} [CommRing R] {A : Type} {K : A → Cx R} {c : Cofan K}
variable {L : Cx R} {n : ℤ}
namespace LateralTheory.CohomologicalPurity.TubeCut.SumCut.HKSumPf
theorem _root_.solution (hc : IsColimit c) (y : ∀ a, Cochain (K a) L n) (a : A) :
    (Cochain.ofHom (c.inj a)).comp (glue hc y) (zero_add n) = y a := by
  ext p q hpq
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, glue_v]
end LateralTheory.CohomologicalPurity.TubeCut.SumCut.HKSumPf
