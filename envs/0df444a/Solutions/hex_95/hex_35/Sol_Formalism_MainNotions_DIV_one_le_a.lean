-- Prove2me | solution 1 for Formalism.MainNotions.DIV.one_le_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:01:27.824657+00:00
-- url     : https://prove2.me/submissions/be07cf04-8ecb-4b18-9b08-caa389ead5f1

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_61.hex_72.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_DivisionAdmissibleFamilyOfData
import Theorems.hex_98.hex_02.Thm_Formalism_MainNotions_DIV_one_le_b
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.DIV
theorem _root_.solution : 1 ≤ L.sc.a := by
  unfold Scale.a
  have h1 : 1 ≤ L.sc.x := L.sc.one_lt_alt.le
  have h2 := one_le_b L
  nlinarith
end Formalism.MainNotions.DIV
