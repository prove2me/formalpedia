-- Prove2me | solution 2 for GlobalTheory.T.centralActsOnHeckeEigenspace_of_typeSections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:55:28.852815+00:00
-- url     : https://prove2.me/submissions/5cd42f34-8c05-463c-bd0a-8e0ef92b8385

import Mathlib
import Definitions.hex_f8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralActsOnHeckeEigenspaceOfTypeSections
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_63.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralActsOnHeckeEigenspaceOfTypeSectionsStatement
import Theorems.hex_25.hex_c3.Thm_GlobalTheory_PendOf_EigSpanProof_main
import Theorems.hex_09.hex_8b.Thm_GlobalTheory_PendOf_PrTypeProof_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (P : PairedCharacterCondition.Pend D), (∀ i, Nonempty (Sec D i)) → OnMtPreservesTypeV D → EigSpan P := by
  first | exact @GlobalTheory.PendOf.EigSpanProof.main | exact GlobalTheory.PendOf.EigSpanProof.main | (intros; apply GlobalTheory.PendOf.EigSpanProof.main <;> assumption)
end _root_.GlobalTheory.T
