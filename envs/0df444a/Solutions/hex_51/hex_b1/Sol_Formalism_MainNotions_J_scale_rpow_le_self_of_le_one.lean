-- Prove2me | solution 1 for Formalism.MainNotions.J.scale_rpow_le_self_of_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:12:11.863654+00:00
-- url     : https://prove2.me/submissions/5222ce55-c867-43f5-9707-3c1d5f378a12

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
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
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
namespace Formalism.MainNotions.J
theorem _root_.solution (s : Scale) {c : ℝ} (hc : c ≤ 1) : s.x ^ c ≤ s.x := by
  calc s.x ^ c ≤ s.x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le s.one_lt_alt.le hc
    _ = s.x := Real.rpow_one _
end Formalism.MainNotions.J
