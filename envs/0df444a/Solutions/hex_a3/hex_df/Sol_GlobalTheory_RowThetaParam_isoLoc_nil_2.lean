-- Prove2me | solution 2 for GlobalTheory.RowThetaParam.isoLoc_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:43:52.508068+00:00
-- url     : https://prove2.me/submissions/6188322d-be9a-4bfe-bcd4-0c0096e98a80

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowParamOfThetaLiftBaseChange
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
theorem solution (w : PlE H) : isoLoc N A [] w = A.lpZero w := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
