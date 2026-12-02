-- Prove2me | solution 1 for sc_reference_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:43:41.74298+00:00
-- url     : https://prove2.me/submissions/f9472320-19c8-4e98-a933-4fe1795dc13c

import Mathlib
import Definitions.hex_08.hex_b7.Def_Formalism_PeriodIntegrals_ScRefExists
import Definitions.hex_ea.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_TargetOfWframe
import Definitions.hex_09.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_WFrameOf
import Definitions.hex_4e.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_PrincipalIdealRingAtPrime
import Definitions.hex_7f.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_WeilBasisExistence
import Definitions.hex_97.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScRefExists
import Theorems.hex_51.hex_f0.Thm_PI_ScRefExists_ApP_principal_ideal_ring_at_prime
import Theorems.hex_70.hex_ca.Thm_PI_ScRefExists_Top_target_of_wframe
import Theorems.hex_da.hex_33.Thm_PI_ScRefExists_WB_weil_basis_existence
import Theorems.hex_40.hex_68.Thm_PI_ScRefExists_WF_wFrame_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.ScRefExists.Target :=
  PI.ScRefExists.Top.target_of_wframe
    (PI.ScRefExists.WF.wFrame_of PI.ScRefExists.ApP.principal_ideal_ring_at_prime PI.ScRefExists.WB.weil_basis_existence)
