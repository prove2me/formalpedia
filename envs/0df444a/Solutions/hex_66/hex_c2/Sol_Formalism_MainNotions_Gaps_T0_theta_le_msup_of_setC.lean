-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.T0.theta_le_msup_of_setC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:17:46.166159+00:00
-- url     : https://prove2.me/submissions/f359e6af-3d52-444c-a3ad-c59a04f653c1

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Theorems.hex_b5.hex_28.Thm_Formalism_MainNotions_Gaps_T0_theta_le_msup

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
theorem _root_.solution {large₂ : SizeData₂ D} (X : PJ D B P j) (S : Scal B) {CK C1 A1 : ℝ}
    {ka wL wF : WeightFamilies.Wt D j} {T nP nW : ℕ} {h0 : ℝ} (h2 : H2 X S ka wL wF)
    (hC : SetC large₂ X CK C1 A1 ka wL wF T nP nW h0) : X.Theta S ka wL wF T ≤ X.Msup ka := by
  obtain ⟨c0, -, -, -, -, -, -, -, -, -, -, -, -, c13, c14, c15, -, -, c18, -⟩ := hC
  exact theta_le_msup X S h2 c15 c14.1 (c0.trans c13) c18
end Formalism.MainNotions.Gaps.T0
