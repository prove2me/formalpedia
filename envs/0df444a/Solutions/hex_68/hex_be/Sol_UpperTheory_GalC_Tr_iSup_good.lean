-- Prove2me | solution 1 for UpperTheory.GalC.Tr.iSup_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:05:09.260366+00:00
-- url     : https://prove2.me/submissions/dd58a755-f2fd-4609-b189-9a14c2c70e1f

import Definitions.hex_63.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_OptInEqSome
import Definitions.hex_40.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_InCongruenceModuleJeReCutTOfRestrict
import Definitions.hex_eb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsGiveDimensionStatement
import Definitions.hex_ab.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_Tie0CutOfTie0
import Theorems.hex_85.hex_40.Thm_UpperTheory_GalC_Tr_zg_iff
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Tr
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.NRows
variable {D : D7} {c : CutD D}
namespace UpperTheory.GalC.Tr
theorem _root_.solution (hc : c.Good) (i : (cut D c).nd.Loc) {α : Type} [CompleteLattice α] (F : D.nd.X i.1 → α) :
    ⨆ x ∈ ZgoodN (cut D c).nd (cut D c).naut i, F x.1 = ⨆ x ∈ ZgoodN D.nd D.naut i.1, F x :=
  le_antisymm (iSup₂_le fun x hx => le_iSup₂_of_le (f := fun x _ => F x) x.1 ((zg_iff i x).1 hx) le_rfl)
    (iSup₂_le fun x hx => le_iSup₂_of_le (f := fun (x : (cut D c).nd.X i) _ => F x.1)
      ⟨x, hc.good i.1 x ((D.Zgood_tie i.1 x).2 hx)⟩ ((zg_iff i _).2 hx) le_rfl)
end UpperTheory.GalC.Tr
