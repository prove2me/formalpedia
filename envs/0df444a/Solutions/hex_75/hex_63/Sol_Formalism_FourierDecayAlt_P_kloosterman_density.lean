-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.kloosterman_density
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:29:34.501951+00:00
-- url     : https://prove2.me/submissions/b080c462-e997-4c6b-a9b8-d6f26e3dddbd

import Definitions.hex_a6.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensityOfParts
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Definitions.hex_09.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwoDiagonalZeroSize
import Definitions.hex_4d.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensity
import Theorems.hex_b4.hex_43.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_kloosterman_density_of_parts
import Theorems.hex_d8.hex_88.Thm_Formalism_FourierDecayAlt_P_PBJ_block_orbital_integral_multiple
import Theorems.hex_18.hex_33.Thm_Formalism_FourierDecayAlt_P_PBJ_freeze_last_entry
import Theorems.hex_b1.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBJ_fubini_head_last_part
import Theorems.hex_1a.hex_3b.Thm_Formalism_FourierDecayAlt_P_PBJ_long_orbital_integral_multiple


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.KB.KloostDens :=
  PBJ.Asm.kloosterman_density_of_parts PBJ.fubini_head_last_part PBJ.freeze_last_entry PBJ.long_orbital_integral_multiple PBJ.block_orbital_integral_multiple
end Formalism.FourierDecayAlt.P
