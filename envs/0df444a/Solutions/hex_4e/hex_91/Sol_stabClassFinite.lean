-- Prove2me | solution 1 for stabClassFinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:24:03.46515+00:00
-- url     : https://prove2.me/submissions/ba2c8a59-8da3-468e-af14-036c6f3a791d

import Definitions.hex_c3.hex_8f.Def_Formalism_PeriodIntegrals_InHHClassFin
import Definitions.hex_62.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_Development
import Definitions.hex_0e.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_ClassSetFinIdx
import Definitions.hex_93.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_OneMemKg
import Definitions.hex_ea.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_SigConj
import Definitions.hex_6f.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_HformSumRight
import Definitions.hex_47.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_FrHformSumLeft
import Definitions.hex_67.hex_68.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_CTFromBlocks
import Definitions.hex_6a.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_RtUnitaryOf
import Definitions.hex_52.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_LevelStep
import Definitions.hex_e8.hex_cc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_InHHClassFin
import Theorems.hex_3c.hex_12.Thm_Formalism_UG_Final_SigConj
import Theorems.hex_56.hex_6a.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_classSet_finIdx
import Theorems.hex_ef.hex_15.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_classSet_map
import Theorems.hex_94.hex_26.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_classSet_mono
import Theorems.hex_96.hex_89.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_frameExists
import Theorems.hex_e6.hex_ca.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_frameGram
import Theorems.hex_b1.hex_e4.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_frameIso
import Theorems.hex_1f.hex_c5.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_frameRat
import Theorems.hex_78.hex_a3.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_kgNhd
import Theorems.hex_27.hex_10.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_levelStep
import Theorems.hex_3d.hex_8b.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_sigConj
import Theorems.hex_9d.hex_b6.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_stabClassFinite_of_steps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.InHHClassFin.StabClassFinite :=
  PI.UnitaryGroupMassFormula.InHHClassFin.stabClassFinite_of_steps
    (fun _ _ Γ K K' h => PI.UnitaryGroupMassFormula.InHHClassFin.classSet_mono Γ K K' h)
    (fun _ _ Γ K K' h hi => PI.UnitaryGroupMassFormula.InHHClassFin.classSet_finIdx Γ K K' h hi)
    (fun _ _ _ _ Φ Γ K => PI.UnitaryGroupMassFormula.InHHClassFin.classSet_map Φ Γ K)
    PI.UnitaryGroupMassFormula.InHHClassFin.kgNhd PI.UnitaryGroupMassFormula.InHHClassFin.sigConj PI.UnitaryGroupMassFormula.InHHClassFin.frameExists
    PI.UnitaryGroupMassFormula.InHHClassFin.frameIso PI.UnitaryGroupMassFormula.InHHClassFin.frameGram PI.UnitaryGroupMassFormula.InHHClassFin.frameRat
    PI.UnitaryGroupMassFormula.InHHClassFin.levelStep
