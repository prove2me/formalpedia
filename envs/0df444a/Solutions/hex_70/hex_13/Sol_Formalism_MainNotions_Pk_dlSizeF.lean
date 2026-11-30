-- Prove2me | solution 1 for Formalism.MainNotions.Pk.dlSizeF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:37:00.333672+00:00
-- url     : https://prove2.me/submissions/ad0d6e9b-37c7-454d-9322-097f0c4d163f

import Definitions.hex_eb.hex_1e.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLc
import Definitions.hex_24.hex_fe.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLe
import Definitions.hex_1c.hex_59.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLf
import Definitions.hex_59.hex_b0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLn
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ed.hex_3f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVi
import Definitions.hex_e5.hex_95.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVq
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_8c.hex_5c.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ExcSplitOfGMod
import Definitions.hex_52.hex_21.Def_Formalism_SharpRestriction_SmoothDesignExistence_LatticeIndexTer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.Pk
theorem _root_.solution : J.DlSize Fm :=
  ⟨Fm.x1 + 1, fun x hx i => (Fm.sizes x (lt_of_lt_of_le (lt_add_one _) hx) i).2.2.2.2.2.2.1.2.2.2.2.2.1⟩
end Formalism.MainNotions.Pk
