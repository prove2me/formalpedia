-- Prove2me | solution 1 for Formalism.MainNotions.J.log_d_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:58:44.351009+00:00
-- url     : https://prove2.me/submissions/0f9c7f21-c6a7-4b45-9de3-48c5d5929bcb

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Theorems.hex_51.hex_b1.Thm_Formalism_MainNotions_J_scale_rpow_le_self_of_le_one
import Theorems.hex_37.hex_6b.Thm_Formalism_MainNotions_J_x_le_Xpp
import Theorems.hex_a4.hex_87.Thm_Formalism_MainNotions_J_th_bounds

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
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.J
theorem _root_.solution (hQD : SizeQD L) : Real.log (D.host.d : ℝ) ≤ L.sc.X'' D.R.n := by
  unfold SizeQD at hQD
  calc Real.log (D.host.d : ℝ) ≤ L.sc.x ^ (L.sc.eps / 5 + szTh L) := hQD.2.2.2.2.1
    _ ≤ L.sc.x := scale_rpow_le_self_of_le_one L.sc (th_bounds L).2.2.1
    _ ≤ L.sc.X'' D.R.n := x_le_Xpp L.sc D.R
end Formalism.MainNotions.J
