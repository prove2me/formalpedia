-- Prove2me | solution 1 for UpperTheory.GalC.Tr.eigC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:54:58.382583+00:00
-- url     : https://prove2.me/submissions/337ae85d-1701-4c01-a676-2a8a5ef3fce7

import Definitions.hex_63.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_OptInEqSome
import Definitions.hex_40.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_InCongruenceModuleJeReCutTOfRestrict
import Definitions.hex_eb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsGiveDimensionStatement
import Definitions.hex_ab.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_Tie0CutOfTie0
import Theorems.hex_38.hex_1a.Thm_UpperTheory_GalC_Tr_ptV_iff
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
theorem _root_.solution (i : (cut D c).nd.Loc) (x : (cut D c).nd.X i) :
    eigC (cut D c).nd (cut D c).naut i x = eigC D.nd D.naut i.1 x.1 := by
  have e : {P | (cut D c).naut.ptV i P = some x} = {P | D.naut.ptV i.1 P = some x.1} := Set.ext fun P => ptV_iff i P x
  unfold eigC
  rw [e]; rfl
end UpperTheory.GalC.Tr
