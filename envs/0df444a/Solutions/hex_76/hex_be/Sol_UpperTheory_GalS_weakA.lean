-- Prove2me | solution 1 for UpperTheory.GalS.weakA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:44:10.539154+00:00
-- url     : https://prove2.me/submissions/691c211e-942d-4dc6-b77e-aa1cc9ea9ed9

import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_f3.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_Transported
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Theorems.hex_0f.hex_35.Thm_UpperTheory_GalS_RelW_of_eq
import Theorems.hex_fd.hex_63.Thm_UpperTheory_GalN_CuspA_of_eq
import Theorems.hex_93.hex_0f.Thm_UpperTheory_GalN_RelA_of_eq
import Theorems.hex_5f.hex_23.Thm_UpperTheory_GalN_RelW_of_eq
import Theorems.hex_8f.hex_5c.Thm_UpperTheory_GalN_exists_inv_unr
import Theorems.hex_a4.hex_42.Thm_UpperTheory_Lit_Car_Cusp_of_eq
import Theorems.hex_d9.hex_95.Thm_UpperTheory_Lit_Car_RelA_of_eq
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
variable (N A)
variable {N A}
namespace UpperTheory.GalS
theorem _root_.solution (h : exists_galois_rep_local_global_compatible N A) : AutomorphicGaloisAdmissible N A := fun i =>
  ⟨fun a ha π hc hr => by
    obtain ⟨ρ, c, s, o, u⟩ := (h i).1 a ha π hc hr
    refine ⟨ρ, c, s, fun w hw => RelW.of_eq (o w hw).1,
      fun w hw _ => ⟨(u w hw).1, (u w hw).2.1, CuspA.of_eq (u w hw).2.2⟩, fun _ w => ?_⟩
    by_cases hw : w ∈ placesOver H.E (N.l i)
    · exact (u w hw).2.2
    · exact (o w hw).1, (h i).2⟩
end UpperTheory.GalS
