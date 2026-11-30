-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.T0.mlat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:59:12.425592+00:00
-- url     : https://prove2.me/submissions/2ca1c2f2-f361-4255-9936-5f0e5dc6115a

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC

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
theorem _root_.solution (X : PJ D B P j) (w w' : WeightFamilies.Wt D j) {F : B.Cusp j w} {G : B.Cusp j w'}
    (hF : F ∈ B.Mlat j w) (hG : G ∈ B.Mlat j w') :
    ∃ H ∈ B.Mlat j (wadd w w'), X.inc w F * X.inc w' G = X.inc (wadd w w') H := by
  obtain ⟨H, hH⟩ := X.inc_mul w w' F G
  refine ⟨H, (X.Mlat_eq _ H).2 fun la y => ?_, hH⟩
  rw [← hH, X.vAt_mul]
  exact add_nonneg ((X.Mlat_eq w F).1 hF la y) ((X.Mlat_eq w' G).1 hG la y)
end Formalism.MainNotions.Gaps.T0
