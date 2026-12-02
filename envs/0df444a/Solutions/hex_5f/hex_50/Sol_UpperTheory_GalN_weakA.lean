-- Prove2me | solution 1 for UpperTheory.GalN.weakA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:37:35.401918+00:00
-- url     : https://prove2.me/submissions/6ac18c8d-a090-4f1e-8e97-243260523dbf

import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Theorems.hex_93.hex_0f.Thm_UpperTheory_GalN_RelA_of_eq
import Theorems.hex_5f.hex_23.Thm_UpperTheory_GalN_RelW_of_eq
import Theorems.hex_fd.hex_63.Thm_UpperTheory_GalN_CuspA_of_eq
import Theorems.hex_a4.hex_42.Thm_UpperTheory_Lit_Car_Cusp_of_eq
import Theorems.hex_d9.hex_95.Thm_UpperTheory_Lit_Car_RelA_of_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At UpperTheory.Lit.Car
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}
variable (N A)
variable {N A}
namespace UpperTheory.GalN
theorem _root_.solution (h : exists_galois_rep_local_global_compatible N A) : AutomorphicGaloisAdmissible N A := fun i =>
  ⟨fun a ha π hc hr => by
    obtain ⟨ρ, c, s, o, u⟩ := (h i).1 a ha π hc hr
    exact ⟨ρ, c, s, fun w hw => RelW.of_eq (o w hw).1,
      fun w hw => ⟨(u w hw).1, (u w hw).2.1, CuspA.of_eq (u w hw).2.2⟩⟩, (h i).2⟩
end UpperTheory.GalN
