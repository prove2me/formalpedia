-- Prove2me | solution 1 for UpperTheory.GalS.RelW.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:15:29.78484+00:00
-- url     : https://prove2.me/submissions/f51c22c0-4c1b-4c74-979b-e8905f8294df

import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_f3.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_Transported
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Theorems.hex_3b.hex_0e.Thm_UpperTheory_GalS_nc_sum
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_a1.hex_bc.Thm_UpperTheory_GalN_RelW_eq_of_unr
import Theorems.hex_e7.hex_0a.Thm_UpperTheory_GalN_RelW_mono
import Theorems.hex_8f.hex_5c.Thm_UpperTheory_GalN_exists_inv_unr
import Theorems.hex_32.hex_17.Thm_UpperTheory_Lit_Car_eq_pow_of_mul
import Theorems.hex_15.hex_e0.Thm_UpperTheory_Lit_Car_inePol_char_unr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalS
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At
open UpperTheory.Lit.Car (eq_pow_of_mul inePol_char_unr)
open UpperTheory.GalN (RelA CuspA exists_inv_unr)
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}
namespace UpperTheory.GalS
namespace RelW
theorem _root_.solution (hLP : TieLP N A) {w : PlE H} {x y x' y' : A.LP w} (h : RelW N A x y) (h' : RelW N A x' y') :
    RelW N A (A.lpSum x x') (A.lpSum y y') := by
  refine ⟨by rw [A.lpDim_sum, A.lpDim_sum, h.dim, h'.dim],
    fun k => by rw [h.eq_of_unr ((A.unr_sum _ _).1 k).1, h'.eq_of_unr ((A.unr_sum _ _).1 k).2], fun T σ hσ => ?_,
    fun T => ?_⟩
  all_goals obtain ⟨t1, t2⟩ := nc_sum hLP _ _ T
  · rw [A.inePol_sum, A.inePol_sum, h.ine t1 σ hσ, h'.ine t2 σ hσ]
  · exact (A.monomial_sum_iff _ _).2 ⟨h.mono t1, h'.mono t2⟩
end RelW
end UpperTheory.GalS
