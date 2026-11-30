-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.exc_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:25.449433+00:00
-- url     : https://prove2.me/submissions/d9a35c65-bbdb-4ab1-a755-b794b696d6a5

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_2c.hex_7d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocHenPf
import Theorems.hex_fb.hex_ff.Thm_LateralTheory_CohomologicalPurity_TubeCut_hs_pull_id
import Theorems.hex_6e.hex_82.Thm_LateralTheory_CohomologicalPurity_TubeCut_hs_pull_comp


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
theorem _root_.solution (q : ℕ) {P' P : Arrow Spc} (e : P' ≅ P) : Exc q e.hom := fun n i =>
  Function.bijective_iff_has_inverse.2 ⟨Hs.pull q e.inv n i,
    fun x => by rw [← hs_pull_comp, e.inv_hom_id, hs_pull_id],
    fun x => by rw [← hs_pull_comp, e.hom_inv_id, hs_pull_id]⟩
end LateralTheory.CohomologicalPurity.TubeCut
