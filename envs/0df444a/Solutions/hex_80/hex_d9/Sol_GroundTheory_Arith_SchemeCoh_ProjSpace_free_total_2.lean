-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.ProjSpace.free_total
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:36:22.593347+00:00
-- url     : https://prove2.me/submissions/e56c39a7-65c2-4292-bfee-da5e17d6f0b7

import Mathlib
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_9b.hex_13.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux
import Theorems.hex_3b.hex_51.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_freeSheaf_hom_ext
import Theorems.hex_75.hex_72.Thm_P2M_GroundTheory_Arith_SchemeCoh_ProjSpace__P__P_f7d9fe6d7e75

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution {I : Type u} [Fintype I] [DecidableEq I] :
    ∑ i, πP (A := A) (n := n) i ≫ ιP i = 𝟙 (freeP A n I) := by
  refine freeSheaf_hom_ext _ _ fun j => ?_
  rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single j]
  · rw [← Category.assoc, ιP_πP, if_pos rfl, Category.id_comp]
  · intro b _ hb
    rw [← Category.assoc, ιP_πP, if_neg (Ne.symm hb), zero_comp]
  · intro h
    exact absurd (Finset.mem_univ j) h
end GroundTheory.Arith.SchemeCoh.ProjSpace
