-- Prove2me | solution 1 for chi_n_bilinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:53:57.054083+00:00
-- url     : https://prove2.me/submissions/330c2643-f110-4a0e-834c-fb885ab9c6e4

import Definitions.hex_de.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterNormMatrixInverse_FmatMulInv
import Definitions.hex_c8.hex_14.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NormChiNBi
import Theorems.hex_e9.hex_c0.Thm_PIW_NormChiNBi_chiNBi_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) : Formalism.L2.SG.NormCut.ChiNBi X :=
  PIW.NormChiNBi.chiNBi_holds X
