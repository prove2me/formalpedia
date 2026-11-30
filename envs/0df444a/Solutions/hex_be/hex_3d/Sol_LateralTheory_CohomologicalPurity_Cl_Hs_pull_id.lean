-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.Hs_pull_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:11.241034+00:00
-- url     : https://prove2.me/submissions/02df4534-196c-4348-a6a1-a601998d8f1b

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
import Theorems.hex_b6.hex_c6.Thm_LateralTheory_CohomologicalPurity_Cl_opnMap_id
import Theorems.hex_57.hex_00.Thm_LateralTheory_CohomologicalPurity_Cl_dbl_id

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution (q : ℕ) {X : Scheme.{0}} (U : X.Opens) (h) (n i : ℤ) (c : Hs q (opn U) n i) :
    Hs.pull q (opnMap (𝟙 X) U U h) n i c = c := by
  apply Subtype.ext
  rw [opnMap_id]
  change pull _ (dbl.map _) _ n c.1 = c.1
  rw [dbl_id, pull_id]
end LateralTheory.CohomologicalPurity.Cl
