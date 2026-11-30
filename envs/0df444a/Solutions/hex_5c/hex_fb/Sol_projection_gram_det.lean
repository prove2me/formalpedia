-- Prove2me | solution 1 for projection_gram_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:27:46.370235+00:00
-- url     : https://prove2.me/submissions/2ec8e1b1-1f0b-4f36-8be1-82ffedd06f2d

import Mathlib
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_95.hex_dd.Def_Formalism_PeriodIntegrals_IdxCalc
import Definitions.hex_06.hex_ca.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvProjA
import Definitions.hex_0f.hex_68.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvIdxCalc
import Definitions.hex_de.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionGramMatrices_DvProjGramOf
import Definitions.hex_90.hex_3c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvProjGram
import Theorems.hex_dc.hex_8c.Thm_PI_Dv_ProjGramW_dvProjGram_of
import Theorems.hex_d4.hex_25.Thm_division_index_calc
import Theorems.hex_d6.hex_a9.Thm_projection_sandwich


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.Dv.gram_det_kernel_base_level := PI.Dv.ProjGramW.dvProjGram_of projection_sandwich division_index_calc
