-- Prove2me | solution 1 for Formalism.L2.SG.NonRelPf.nexp_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:55:49.797803+00:00
-- url     : https://prove2.me/submissions/563ed2ee-f8aa-47df-8cb8-48ba3d0c22fb

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_87.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_LiePowRPerp
import Theorems.hex_37.hex_83.Thm_Formalism_L2_SG_NonRelPf_qsmul_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NonRelPf
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
attribute [local instance] qMod
variable {F : FlagG S r T} {Y : Module.End E S.V} (s : E)
namespace Formalism.L2.SG.NonRelPf
theorem _root_.solution (hY : Y ∈ F.LieN) (x : S.V) :
    nexp Y s x = ∑ i ∈ Finset.range (2 * r + 1), (algebraMap ℚ E (i.factorial : ℚ)⁻¹ * s ^ i) • (Y ^ i) x := by
  unfold nexp
  rw [IsNilpotent.exp_eq_sum (sY_nilp s hY), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [qsmul_apply, smul_pow, LinearMap.smul_apply, mul_smul]
end Formalism.L2.SG.NonRelPf
