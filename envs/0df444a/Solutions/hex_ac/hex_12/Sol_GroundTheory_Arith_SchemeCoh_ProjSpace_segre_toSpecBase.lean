-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.segre_toSpecBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:13:21.687489+00:00
-- url     : https://prove2.me/submissions/d0c65074-ec64-4523-8070-f23bcbe0ae1e

import Mathlib
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Definitions.hex_b9.hex_e0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SegreGlue
import Theorems.hex_7d.hex_6d.Thm_P2M_GroundTheory_Arith_SchemeCoh_ProjSpace___segre_b65f13013ca9
import Theorems.hex_40.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_fromOfGlobalSections_toSpecBase
import Theorems.hex_33.hex_75.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_hom_ext
import Theorems.hex_4a.hex_6b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_eq_fromOfGlobalSections_of_preimage_eq_top
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable (A : Type u) [CommRing A] (n m : ℕ)
variable {n m}
variable {A}
variable (A)
variable (n m)
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution :
    segre A n m ≫ toSpecBase A (n * m + n + m) =
      pullback.fst (toSpecBase A n) (toSpecBase A m) ≫ toSpecBase A n := by
  refine (segreCover A n m).hom_ext _ _ fun c => ?_
  change (segreOpen A c.1 c.2).ι ≫ _ = (segreOpen A c.1 c.2).ι ≫ _
  have htop : ((segreOpen A c.1 c.2).ι ≫ pullback.fst (toSpecBase A n) (toSpecBase A m)) ⁻¹ᵁ
      Proj.basicOpen (grading A n) (X c.1) = ⊤ :=
    top_unique (top_le_preimage_ι_comp _ _ inf_le_left)
  rw [← Category.assoc, ι_segre, segreLocal, fromOfGlobalSections_toSpecBase, ← Category.assoc,
    eq_fromOfGlobalSections_of_preimage_eq_top _ c.1 htop, fromOfGlobalSections_toSpecBase]
  congr 3
  ext r
  simp [segreRing]
end GroundTheory.Arith.SchemeCoh.ProjSpace
