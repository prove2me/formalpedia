-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.LeafHKSplit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:59:50.299836+00:00
-- url     : https://prove2.me/submissions/887d3859-1a79-4569-905c-8ef71ba85d89

import Definitions.hex_8a.hex_6c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelPf
import Definitions.hex_a4.hex_61.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHKSplitPf
import Theorems.hex_2d.hex_02.Thm_LateralTheory_CohomologicalPurity_TubeCut_hsInj
import Theorems.hex_54.hex_62.Thm_LateralTheory_CohomologicalPurity_TubeCut_hsExact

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution : LeafHKSplit := by
  intro R _ F n A B D f l r s hpo hrs p hl hr
  have hc := hsCok f l r hpo p hl hr
  exact ⟨hsInj hrs hr hc n, fun x hx => hsExact hrs hr hc n x hx⟩
end LateralTheory.CohomologicalPurity.TubeCut
