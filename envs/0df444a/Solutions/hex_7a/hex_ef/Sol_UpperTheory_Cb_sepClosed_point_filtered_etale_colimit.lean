-- Prove2me | solution 1 for UpperTheory.Cb.sepClosed_point_filtered_etale_colimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:02:17.56026+00:00
-- url     : https://prove2.me/submissions/df79868c-c7bd-4c1b-b261-2549bd8b630a

import Mathlib
import Definitions.hex_31.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSysPf
import Definitions.hex_01.hex_00.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_SepClosedPointFilteredEtaleColimit
import Theorems.hex_c0.hex_ef.Thm_UpperTheory_Cb_FilteredPoints_sys
import Theorems.hex_b6.hex_db.Thm_UpperTheory_Cb_FilteredPoints_closure_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
namespace UpperTheory.Cb
theorem _root_.solution :
    LateralTheory.E.LeafSHSysPf.LeafRingSys := by
  intro R p
  refine UpperTheory.Cb.FilteredPoints.sys R p (AlgebraicClosure p.asIdeal.ResidueField) ?_
  rw [IsScalarTower.algebraMap_eq R p.asIdeal.ResidueField (AlgebraicClosure p.asIdeal.ResidueField),
    RingHom.ker_comp_of_injective _ (UpperTheory.Cb.FilteredPoints.closure_inj _)]
  exact Ideal.ker_algebraMap_residueField p.asIdeal
end UpperTheory.Cb
