-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.inverse_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:12:25.07047+00:00
-- url     : https://prove2.me/submissions/1ef357e1-e593-4693-9846-14848c735f39

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {K R : Type} [Field K] [CommRing R] [Algebra K R] (b : K) (hb : b ≠ 0) :
    Ring.inverse (algebraMap K R b) = algebraMap K R b⁻¹ := by
  have hu : IsUnit (algebraMap K R b) := (IsUnit.mk0 b hb).map (algebraMap K R)
  have h1 : algebraMap K R b * algebraMap K R b⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hb, map_one]
  calc Ring.inverse (algebraMap K R b)
      = Ring.inverse (algebraMap K R b) * (algebraMap K R b * algebraMap K R b⁻¹) := by rw [h1, mul_one]
    _ = algebraMap K R b⁻¹ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
end Formalism.MainNotions.BridgeLemma
