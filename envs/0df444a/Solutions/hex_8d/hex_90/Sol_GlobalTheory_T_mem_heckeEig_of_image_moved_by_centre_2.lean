-- Prove2me | solution 2 for GlobalTheory.T.mem_heckeEig_of_image_moved_by_centre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T23:25:58.786242+00:00
-- url     : https://prove2.me/submissions/3fe7627a-7266-41f4-a7b0-b19f3678c7ce

import Mathlib
import Definitions.hex_e8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemHeckeEigOfImageMovedByCentre
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_2d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemHeckeEigOfImageMovedByCentreStatement
import Theorems.hex_66.hex_e8.Thm_GlobalTheory_PendOf_CenEig_main
import Theorems.hex_09.hex_8b.Thm_GlobalTheory_PendOf_PrTypeProof_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf Formalism.MainNotions.PairedCharacterCondition
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc) (S : Sec D i), OnMtPreservesTypeV D → ∀ (c : MonoidAlgebra ℂ (G0g D.nd)) (x : D.nd.X i) (u w : TensorProduct (D.nd.O i) (KK D.nd i) (D.nd.Mt i)), u ∈ heckeEig (D.nd.T i) (D.nd.act i) x → S.Φ w = D.ntypes.onMt (D.nd.mu i) (D.nd.j i) c (S.Φ u) → w ∈ heckeEig (D.nd.T i) (D.nd.act i) x := by
  first | exact @GlobalTheory.PendOf.CenEig.main | exact GlobalTheory.PendOf.CenEig.main | (intros; apply GlobalTheory.PendOf.CenEig.main <;> assumption)
end _root_.GlobalTheory.T
