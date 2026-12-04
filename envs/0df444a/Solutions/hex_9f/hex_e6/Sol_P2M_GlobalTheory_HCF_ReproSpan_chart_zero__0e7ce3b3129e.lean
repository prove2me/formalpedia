-- Prove2me | solution 1 for P2M_GlobalTheory_HCF_ReproSpan_chart_zero__0e7ce3b3129e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:03:32.600798+00:00
-- url     : https://prove2.me/submissions/62a11552-51c1-412f-b914-9eaf92bcc8bc

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_dd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReproducingIdentityExtendsHarishChandraSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.HCF GlobalTheory.HCF.ReproSpan
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.HCF.ReproSpan
theorem _root_.solution (g : GA E a) (x : Lie E a) : chart (0 : GA E a → ℂ) g x = 0 := by
  unfold chart; split_ifs <;> rfl
end GlobalTheory.HCF.ReproSpan
