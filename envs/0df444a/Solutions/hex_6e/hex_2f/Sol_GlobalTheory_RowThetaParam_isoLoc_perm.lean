-- Prove2me | solution 1 for GlobalTheory.RowThetaParam.isoLoc_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:54:16.800143+00:00
-- url     : https://prove2.me/submissions/63e083fa-2b5e-4842-8141-e21687464a28

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowParamOfThetaLiftBaseChange
import Theorems.hex_16.hex_6d.Thm_GlobalTheory_RowThetaParam_isoLoc_cons
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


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
theorem _root_.solution {L L' : List (Part A.CG)} (h : L.Perm L') (w : PlE H) :
    isoLoc N A L w = isoLoc N A L' w := by
  induction h with
  | nil => rfl
  | cons p _ ih => rw [isoLoc_cons, isoLoc_cons, ih]
  | swap p q L =>
    rw [isoLoc_cons, isoLoc_cons, isoLoc_cons, isoLoc_cons, ← A.lpSum_assoc, ← A.lpSum_assoc,
      A.lpSum_comm (spehLoc N A q w)]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]
end GlobalTheory.RowThetaParam
