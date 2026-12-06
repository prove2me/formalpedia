-- Prove2me | solution 2 for GlobalTheory.T.nonempty_localised_forms_type_section_hecke
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:58:49.603168+00:00
-- url     : https://prove2.me/submissions/6f51c1f1-6ad3-4570-b303-6cf8640a8073

import Mathlib
import Definitions.hex_9c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLocalisedFormsTypeSectionHecke
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLocalisedFormsTypeSectionHeckeStatement
import Theorems.hex_0f.hex_a4.Thm_GlobalTheory_PendOf_SecProof_main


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
theorem _root_.solution : ∀ (D : D7) (M : MtFam D) (i : D.nd.Loc), HeckeTied D M → HeckeRational D M → AVTied D M → GlobalTheory.EtaJoin.SplitUnif D → GlobalTheory.EtaJoin.HeckeScalar M i → Nonempty (Sec D i) := by
  first | exact @GlobalTheory.PendOf.SecProof.main | exact GlobalTheory.PendOf.SecProof.main | (intros; apply GlobalTheory.PendOf.SecProof.main <;> assumption)
end _root_.GlobalTheory.T
