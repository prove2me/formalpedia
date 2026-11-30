-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.two_le_half_rootDiscr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:20:20.200409+00:00
-- url     : https://prove2.me/submissions/daacd37b-2ef8-4927-a949-08812500be76

import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Theorems.hex_3f.hex_6f.Thm_Formalism_BasicNotions_factRd
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_0a.hex_d8.Thm_Formalism_HC_Frame_two_pow_dvd_ord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) : 2 ≤ D.host.v := by
  unfold Host.v
  have h := (factRd D.R D.host).2.2
  have h0 : 0 ≤ D.host.rdE := le_trans (by positivity) (factRd D.R D.host).1
  have he : 2 ≤ D.R.e := D.host.two_le_e
  have hn : 4 ≤ D.R.n := by
    have h1 : 2 ^ D.R.e ≤ D.R.ord := Nat.le_of_dvd D.R.ord_pos D.R.two_pow_dvd_ord
    have h2 : 2 ^ 2 ≤ 2 ^ D.R.e := Nat.pow_le_pow_right (by norm_num) he
    show 4 ≤ D.R.ord
    omega
  have hf : (8 : ℝ) ≤ D.R.f := by
    have : 8 ≤ D.R.f := by
      show 8 ≤ 2 * D.R.n
      omega
    exact_mod_cast this
  have h4 : (4 : ℝ) ≤ D.host.rdE := by
    by_contra hlt
    push Not at hlt
    nlinarith
  linarith
end Formalism.MainNotions.flipTwoThree
