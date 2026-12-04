-- Prove2me | solution 1 for UpperTheory.GalS.RelW.tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:10:19.068938+00:00
-- url     : https://prove2.me/submissions/f250152f-6fa4-4419-8f9c-2b2c092aa593

import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_f3.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_Transported
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Theorems.hex_6b.hex_6a.Thm_UpperTheory_GalS_nc_tw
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
theorem _root_.solution {w : PlE H} {x y : A.LP w} (h : RelW N A x y) (s : ℝ) : RelW N A (A.lpTw x s) (A.lpTw y s) :=
  ⟨by rw [A.lpDim_tw, A.lpDim_tw, h.dim], fun k => by rw [h.eq_of_unr ((A.unr_tw _ _).1 k)],
    fun T σ hσ => by rw [A.inePol_tw _ _ σ hσ, A.inePol_tw _ _ σ hσ, h.ine ((nc_tw _ _).1 T) σ hσ],
    fun T => (A.monomial_twist_iff _ _).2 (h.mono ((nc_tw _ _).1 T))⟩
end RelW
end UpperTheory.GalS
