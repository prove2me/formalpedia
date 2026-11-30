-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.T0.theta_first_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:54:29.914144+00:00
-- url     : https://prove2.me/submissions/f123ddaa-d702-4cc5-a51d-796435a315a3

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Theorems.hex_39.hex_56.Thm_Formalism_MainNotions_Gaps_T0_emb_pow_mul_le
import Theorems.hex_54.hex_19.Thm_Formalism_MainNotions_Gaps_T0_wt_first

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
    (hW : X.WWc S.sW wL ≤ B.Mlat j wL) (hT : X.Thc S.sF wF ≤ B.Mlat j wF)
    (hF : IsF' ka wL wF T nP) (hL : wL.n = nW) (hn : ka.n = nP + T * nW) :
    X.emb wL (X.WWc S.sW wL) ^ T * X.emb wF (X.Thc S.sF wF) ≤ X.Msup ka := by
  have h := emb_pow_mul_le X wL wF T hW hT
  rwa [wt_first hF hL hn] at h
end Formalism.MainNotions.Gaps.T0
