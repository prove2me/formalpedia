-- Prove2me | solution 1 for UpperTheory.GalS.RelW.char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:10:41.695886+00:00
-- url     : https://prove2.me/submissions/a714fb53-ceed-4f41-8de2-1fc0eb25ef6f

import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_f3.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_Transported
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Theorems.hex_c6.hex_5a.Thm_UpperTheory_GalS_nc_char
import Theorems.hex_56.hex_ce.Thm_UpperTheory_GalS_unr_of_char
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
theorem _root_.solution (hLP : TieLP N A) {w : PlE H} {x y : A.LP w} (h : RelW N A x y) (k : A.LP w) (hk : A.lpDim k = 1)
    (hu : A.unr k) : RelW N A (A.lpChar x k) (A.lpChar y k) :=
  ⟨by rw [A.lpDim_char _ _ hk, A.lpDim_char _ _ hk, h.dim], fun m => by rw [h.eq_of_unr (unr_of_char hLP hk hu m)],
    fun T σ hσ => by
      rw [inePol_char_unr hLP _ _ hk hu σ hσ, inePol_char_unr hLP _ _ hk hu σ hσ, h.ine ((nc_char hLP _ _ hk hu).1 T) σ hσ],
    fun T => (A.monomial_char_iff _ _ hk).2 (h.mono ((nc_char hLP _ _ hk hu).1 T))⟩
end RelW
end UpperTheory.GalS
