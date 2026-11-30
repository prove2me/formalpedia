-- Prove2me | solution 1 for support_vector_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:04:12.533257+00:00
-- url     : https://prove2.me/submissions/37e9abc2-fd8a-4013-961e-fc90fb896279

import Mathlib
import Definitions.hex_aa.hex_e4.Def_Formalism_PeriodIntegrals_SupportParts
import Definitions.hex_e6.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_Development
import Definitions.hex_8b.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_ModKUnitMul
import Definitions.hex_e7.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_ExistsMulOfRangeLe
import Definitions.hex_36.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_Blocks
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
import Definitions.hex_a0.hex_5e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SupportDatum
import Theorems.hex_2d.hex_ce.Thm_PI_SupportDatumW_cokernel_determinant
import Theorems.hex_34.hex_24.Thm_PI_SupportDatumW_determinant_form_identity
import Theorems.hex_dc.hex_33.Thm_PI_SupportDatumW_locStep_of
import Theorems.hex_59.hex_af.Thm_PI_SupportDatumW_supportVecAll_of
import Theorems.hex_30.hex_de.Thm_PI_SupportDatumW_topNe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.SupportParts.SupportVecAll :=
  PI.SupportDatumW.supportVecAll_of
    (fun D δ M p _ T T' w w' hk c hw hw' =>
      PI.SupportDatumW.locStep_of PI.SupportDatumW.cokernel_determinant PI.SupportDatumW.determinant_form_identity
        PI.SupportDatumW.topNe D δ M p T T' w w' hk c hw hw')
    PI.SupportDatumW.topNe
