-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.T0.theta_le_msup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:04:14.734003+00:00
-- url     : https://prove2.me/submissions/63888bf4-31d5-4771-90cb-14da9e89b100

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Theorems.hex_be.hex_2e.Thm_Formalism_MainNotions_Gaps_T0_theta_first_le
import Theorems.hex_8c.hex_bd.Thm_Formalism_MainNotions_Gaps_T0_theta_second_le
import Theorems.hex_74.hex_87.Thm_Formalism_MainNotions_Gaps_T0_theta_third_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.T0
theorem _root_.solution (X : PJ D B P j) (S : Scal B) {ka wL wF : WeightFamilies.Wt D j} {T nP nW : ℕ}
    (h2 : H2 X S ka wL wF) (hF : IsF' ka wL wF T nP) (hL : wL.n = nW) (hn : ka.n = nP + T * nW)
    (hD : WeightFamilies.dimY D j ≤ T) : X.Theta S ka wL wF T ≤ X.Msup ka := by
  unfold PJ.Theta
  exact sup_le (sup_le (theta_first_le X S h2.1 h2.2.1 hF hL hn)
    (theta_second_le X S h2.1 h2.2.2.1 hF hL hn hD)) (theta_third_le X S h2.2.2.2)
end Formalism.MainNotions.Gaps.T0
