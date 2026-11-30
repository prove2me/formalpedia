-- Prove2me | solution 1 for Formalism.MainNotions.J.one_le_Xp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:51:39.688628+00:00
-- url     : https://prove2.me/submissions/2025e84c-d502-4072-9fef-4db1a8527015

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe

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
theorem _root_.solution (s : Scale) : 1 ≤ s.X' := by
  unfold Scale.X'
  exact Real.one_le_exp (Real.rpow_nonneg (by linarith [s.one_lt_alt]) _)
end Formalism.MainNotions.J
