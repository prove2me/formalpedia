-- Prove2me | solution 1 for UpperTheory.GalS.cuspA_of_ab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:02:14.522271+00:00
-- url     : https://prove2.me/submissions/d9d02fae-92e9-4f55-8772-9aea94627c4d

import Definitions.hex_43.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_WeightsConj
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Definitions.hex_d1.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_CuspAOfAb
import Definitions.hex_53.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenPeriodOfLocalGlobal
import Definitions.hex_b4.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_InePolOfUnr
import Theorems.hex_6c.hex_07.Thm_UpperTheory_GalN_cuspA_of_ab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N
open GlobalTheory GlobalTheory.WeilDeligne
open UpperTheory UpperTheory.GalS
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace UpperTheory.GalS
theorem _root_.solution (T : GlobalTheory.RowTie.WDTie N A) {w : PlE H} {x y : A.LP w} (h1 : A.lpDim y ≠ 1)
    (h : UpperTheory.GalN.Ab (T.e w x) (T.e w y)) : UpperTheory.GalN.CuspA N A x y := UpperTheory.GalN.cuspA_of_ab T h1 h
end UpperTheory.GalS
