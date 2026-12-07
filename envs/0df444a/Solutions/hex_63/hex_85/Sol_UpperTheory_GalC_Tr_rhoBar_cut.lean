-- Prove2me | solution 1 for UpperTheory.GalC.Tr.rhoBar_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:20:13.330826+00:00
-- url     : https://prove2.me/submissions/0ba45430-7413-4c1c-8b32-4ce41566ac7c

import Definitions.hex_63.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_OptInEqSome
import Definitions.hex_40.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_InCongruenceModuleJeReCutTOfRestrict
import Definitions.hex_eb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsGiveDimensionStatement
import Definitions.hex_ab.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_Tie0CutOfTie0
import Theorems.hex_97.hex_88.Thm_UpperTheory_GalC_Tr_hg_of
import Theorems.hex_3d.hex_97.Thm_UpperTheory_GalC_Tr_rhoBar_iff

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
theorem _root_.solution (h : ResidualIrreducibleRankR D) : ResidualIrreducibleRankR (cut D c) := fun i hg rb hrb => h i.1 (hg_of hg) rb ((rhoBar_iff i rb).1 hrb)
end UpperTheory.GalC.Tr
