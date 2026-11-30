-- Prove2me | solution 1 for GlobalTheory.RowThetaParam.lpChar_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:42:55.429052+00:00
-- url     : https://prove2.me/submissions/7afc2809-5178-40e4-ae25-6f5ccb0364f6

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowParamOfThetaLiftBaseChange
import Theorems.hex_71.hex_d3.Thm_GlobalTheory_RowThetaParam_lpSum_zero_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.RowThetaParam
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
namespace GlobalTheory.RowThetaParam
theorem _root_.solution (hLP : SumRepresentations.At.TieLP N A)
    (hC : ∀ w (a b c : A.LP w), A.lpSum a c = A.lpSum b c → a = b) {w : PlE H} (χ : A.LP w)
    (hχ : A.lpDim χ = 1) : A.lpChar (A.lpZero w) χ = A.lpZero w := by
  have h1 := (hLP w (A.lpZero w) (A.lpZero w) χ χ 0 hχ hχ).1
  rw [A.lpSum_zero] at h1
  symm
  apply hC w _ _ (A.lpChar (A.lpZero w) χ)
  rw [lpSum_zero_left, ← h1]
end GlobalTheory.RowThetaParam
