-- Prove2me | solution 1 for UpperTheory.GalS.sqf_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:32:39.11448+00:00
-- url     : https://prove2.me/submissions/c4ff767e-b49d-4286-8640-ec11b8b9e4bb

import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_f3.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_Transported
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Theorems.hex_16.hex_64.Thm_UpperTheory_GalS_inePol_monic
import Theorems.hex_8f.hex_5c.Thm_UpperTheory_GalN_exists_inv_unr
import Theorems.hex_77.hex_74.Thm_UpperTheory_GalS_thr_anti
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
theorem _root_.solution (hLP : TieLP N A) {w : PlE H} (y y' : A.LP w) (h : Sqf N A (A.lpSum y y')) : Sqf N A y ∧ Sqf N A y' := by
  have e : ∀ γ, TameGenAt (N.plOm.1 w) γ → ∀ z, (A.inePol (A.lpSum y y') γ).rootMultiplicity z =
      (A.inePol y γ).rootMultiplicity z + (A.inePol y' γ).rootMultiplicity z := fun γ hγ z => by
    rw [A.inePol_sum, rootMultiplicity_mul (mul_ne_zero (inePol_monic hLP y γ hγ.1).1.ne_zero (inePol_monic hLP y' γ hγ.1).1.ne_zero)]
  have t1 := thr_anti w (Nat.le_add_right (A.lpDim y) (A.lpDim y'))
  have t2 := thr_anti w (Nat.le_add_left (A.lpDim y') (A.lpDim y))
  exact ⟨fun γ hγ z hz => h γ hγ z (by rw [e γ hγ, A.lpDim_sum]; omega),
    fun γ hγ z hz => h γ hγ z (by rw [e γ hγ, A.lpDim_sum]; omega)⟩
end UpperTheory.GalS
