-- Prove2me | solution 1 for LateralTheory.Fix.EtaleCochainSemilinearMapCompCompatible.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T16:57:32.358156+00:00
-- url     : https://prove2.me/submissions/7fdadfc7-46fc-482e-8b98-49c34893ac5c

import Definitions.hex_33.hex_b2.Def_Development_EtaleCohomology_TateTwists_EtaleSemilinearCohomologyOperationImageSpecOfHyp
import Definitions.hex_93.hex_89.Def_Development_EtaleCohomology_TateTwists_EtaleCohomologyEvaluationConnectingHom
import Definitions.hex_f4.hex_eb.Def_Development_EtaleCohomology_TateTwists_Imports
import Theorems.hex_91.hex_d0.Thm_LateralTheory_EtaleFoundations_etale_cohomology_operation_comp_of_image_spec
import Theorems.hex_2f.hex_44.Thm_LateralTheory_EtaleFoundations_etale_semilinear_cohomology_operation_image_spec_of_hyp
import Theorems.hex_c0.hex_10.Thm_LateralTheory_Fin_EtaleCochainSemilinearMapOnClasses_intersectionNumber_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace LateralTheory.Fix.EtaleCochainSemilinearMapCompCompatible
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleCochainSemilinearMapCompCompatible :=
  LateralTheory.EtaleFoundations.etale_cohomology_operation_comp_of_image_spec
    (LateralTheory.EtaleFoundations.etale_semilinear_cohomology_operation_image_spec_of_hyp (by
      have h := LateralTheory.Fin.EtaleCochainSemilinearMapOnClasses.intersectionNumber_baseChange
      unfold LateralTheory.EtaleFoundations.EtaleCochainSemilinearMapOnClasses at h
      exact h))
end LateralTheory.Fix.EtaleCochainSemilinearMapCompCompatible
