-- Prove2me | solution 1 for volume_unipotent_all_cm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:42:59.745704+00:00
-- url     : https://prove2.me/submissions/2b0740c2-97f7-46ed-ac68-3e6734b1d872

import Mathlib
import Definitions.hex_36.hex_54.Def_Formalism_PeriodIntegrals_VolSemiDirect
import Definitions.hex_ff.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_VolumeUnipotentOfModulusOne
import Definitions.hex_e7.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjContAll
import Definitions.hex_ab.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjRat
import Definitions.hex_ea.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_HasStableRangeOne
import Definitions.hex_90.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_OrthogonalInvarianceOfStableRankOne
import Definitions.hex_70.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_CoordW
import Definitions.hex_2a.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_CoordAll
import Definitions.hex_ee.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModOne
import Definitions.hex_3d.hex_e3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_VolSemiDirect
import Theorems.hex_82.hex_b9.Thm_PI_VolSemiDirect_W_Cj_unipotent_modulus_of_stable_rank_one
import Theorems.hex_9f.hex_f7.Thm_PI_VolSemiDirect_W_Md_heisenberg_coordinates_holds
import Theorems.hex_61.hex_de.Thm_PI_VolSemiDirect_W_Md_modOne_of
import Theorems.hex_d8.hex_88.Thm_PI_VolSemiDirect_W_Md_wMod_of
import Theorems.hex_61.hex_59.Thm_PI_VolSemiDirect_W_SR_stable_rank_one_adeles
import Theorems.hex_1e.hex_96.Thm_PI_VolSemiDirect_W_projection_preserves_rational
import Theorems.hex_dd.hex_7d.Thm_PI_VolSemiDirect_W_representation_continuous
import Theorems.hex_00.hex_7a.Thm_PI_VolSemiDirect_W_volume_unipotent_of_modulus_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.VolSemiDirect.VolumeUnipotentAllCM :=
  PI.VolSemiDirect.W.volume_unipotent_of_modulus_one
    (PI.VolSemiDirect.W.Md.modOne_of PI.VolSemiDirect.W.Md.heisenberg_coordinates_holds
      (PI.VolSemiDirect.W.Md.wMod_of
        (PI.VolSemiDirect.W.Cj.unipotent_modulus_of_stable_rank_one PI.VolSemiDirect.W.SR.stable_rank_one_adeles)))
    PI.VolSemiDirect.W.representation_continuous PI.VolSemiDirect.W.projection_preserves_rational
