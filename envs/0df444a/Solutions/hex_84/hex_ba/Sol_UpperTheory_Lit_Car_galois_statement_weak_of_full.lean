-- Prove2me | solution 1 for UpperTheory.Lit.Car.galois_statement_weak_of_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:44:54.811462+00:00
-- url     : https://prove2.me/submissions/97f1677f-2a37-4e66-ab41-a46efa80e985

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
import Theorems.hex_d9.hex_95.Thm_UpperTheory_Lit_Car_RelA_of_eq
import Theorems.hex_a4.hex_42.Thm_UpperTheory_Lit_Car_Cusp_of_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Car
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}
variable (N A)
namespace UpperTheory.Lit.Car
theorem _root_.solution (h : exists_galois_rep_local_global_compatible N A) : GaloisRepresentationsWeak N A := fun i =>
  ⟨fun a ha π hc hr => by
    obtain ⟨ρ, c, s, o, u⟩ := (h i).1 a ha π hc hr
    exact ⟨ρ, c, s, o, fun w hw => ⟨(u w hw).1, (u w hw).2.1, Cusp.of_eq (u w hw).2.2⟩⟩, (h i).2⟩
end UpperTheory.Lit.Car
