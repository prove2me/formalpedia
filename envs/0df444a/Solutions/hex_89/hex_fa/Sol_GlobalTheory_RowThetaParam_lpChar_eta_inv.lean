-- Prove2me | solution 1 for GlobalTheory.RowThetaParam.lpChar_eta_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:04:12.801268+00:00
-- url     : https://prove2.me/submissions/57707c72-7b76-4ad0-81d6-7a7021b66e80

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowParamOfThetaLiftBaseChange
import Theorems.hex_48.hex_31.Thm_GlobalTheory_RowThetaParam_eta_pair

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
theorem _root_.solution (hLP : SumRepresentations.At.TieLP N A) {w : PlE H} (a : A.LP w) :
    A.lpChar (A.lpChar a (A.locG A.etaT w)) (A.locG A.etaTinv w) = a ∧
    A.lpChar (A.lpChar a (A.locG A.etaTinv w)) (A.locG A.etaT w) = a := by
  have d1 := A.locG_dim A.etaT w
  have d2 := A.locG_dim A.etaTinv w
  constructor
  · rw [(hLP w a a _ _ 0 d1 d2).2.2.2.1, (eta_pair N A w).1, (hLP w a a _ _ 0 d1 d2).2.2.2.2.1]
  · rw [(hLP w a a _ _ 0 d2 d1).2.2.2.1, (eta_pair N A w).2, (hLP w a a _ _ 0 d2 d1).2.2.2.2.1]
end GlobalTheory.RowThetaParam
