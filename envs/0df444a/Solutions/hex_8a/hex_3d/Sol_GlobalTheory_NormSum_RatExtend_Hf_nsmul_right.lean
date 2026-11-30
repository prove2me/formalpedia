-- Prove2me | solution 1 for GlobalTheory.NormSum.RatExtend.Hf_nsmul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:03:27.965133+00:00
-- url     : https://prove2.me/submissions/fc048f7c-f300-4336-bbab-944e24795f12

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaLatticePointMemThetaLatticeOfAdelic
import Definitions.hex_cf.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OmEqPullOfVacuum
import Theorems.hex_7f.hex_b2.Thm_GlobalTheory_NormSum_RatExtend_Hf_conj
import Theorems.hex_56.hex_96.Thm_GlobalTheory_NormSum_RatExtend_Hf_nsmul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.RatExtend
variable {D : D7}
variable {T : Tor D} {N N' : ℕ}
namespace GlobalTheory.NormSum.RatExtend
theorem _root_.solution (n : ℕ) (x w : VC D N N') : Hf D T x (n • w) = n * Hf D T x w := by
  rw [Hf_conj, Hf_nsmul_left, map_mul, ← Hf_conj, map_natCast]
end GlobalTheory.NormSum.RatExtend
