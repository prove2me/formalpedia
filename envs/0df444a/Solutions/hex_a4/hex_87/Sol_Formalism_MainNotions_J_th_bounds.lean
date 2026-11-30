-- Prove2me | solution 1 for Formalism.MainNotions.J.th_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:11:27.766859+00:00
-- url     : https://prove2.me/submissions/a310e36f-ed90-400f-892b-40b395136c3e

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
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.J
theorem _root_.solution : 0 < szTh L ∧ szTh L + L.sc.eps ≤ 1 ∧ L.sc.eps / 5 + szTh L ≤ 1 ∧
    2 + 8 * L.sc.eps + szTh L ≤ 3 ∧ L.sc.eps / 4 ≤ 1 ∧ L.sc.eps / 4 ≤ L.sc.eps / 3 := by
  have h1 := L.sc.eps_pos
  have h2 := L.sc.eps_lt
  unfold szTh
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
end Formalism.MainNotions.J
