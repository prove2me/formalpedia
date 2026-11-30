-- Prove2me | solution 1 for GlobalTheory.PrimVan.subsingleton_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:41:28.393412+00:00
-- url     : https://prove2.me/submissions/66239edc-2d94-4c9d-8d59-b92deceee549

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_df.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CechHOneVanishesOnOpenOfIsAffineOpen
import Definitions.hex_90.hex_94.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKerIffMinors
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinAffineCover
import Theorems.hex_eb.hex_da.Thm_GlobalTheory_PrimVan_nontrivial_sec_of_lbIso
import Theorems.hex_0a.hex_dc.Thm_GlobalTheory_PrimVan_nontrivial_sec_pull
import Theorems.hex_50.hex_7d.Thm_GlobalTheory_PrimVan_lbIso_pull_inv
import Theorems.hex_c1.hex_a8.Thm_GlobalTheory_PrimVan_isIntegral_left
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_c0.hex_1c.Thm_GlobalTheory_TrivLocus_triv_iff
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw GlobalTheory.PrimNorm
noncomputable section
open GlobalTheory GlobalTheory.PrimVan
variable {X Y Y' : Scheme.{0}}
variable {K : Type} [Field K] {B : Over (Spec (CommRingCat.of K))} [GrpObj B] [IsCommMonObj B]
  {M : LB B.left}
namespace GlobalTheory.PrimVan
theorem _root_.solution (hB : IsAbelianScheme B) (hM : M.IsLB) (hu : ∃ u : LB.Gen (abelian₂ B M), u.IsGen)
    (hn : ¬ Triv M) : Subsingleton (LB.Sec M) := by
  have := isIntegral_left hB
  have := hB.proper
  refine not_nontrivial_iff_subsingleton.1 fun h => hn ?_
  have hi : IsIso (𝟙 B : B ⟶ B)⁻¹ := by
    have e : (𝟙 B : B ⟶ B)⁻¹ ≫ (𝟙 B : B ⟶ B)⁻¹ = 𝟙 B := by
      rw [GrpObj.comp_inv, Category.comp_id, inv_inv]
    exact ⟨_, e, e⟩
  have : IsIso (𝟙 B : B ⟶ B)⁻¹.left := inferInstanceAs (IsIso ((Over.forget _).map (𝟙 B : B ⟶ B)⁻¹))
  exact (TrivLocus.triv_iff (isField_of_universallyClosed K B.hom) M hM.cover).2
    ⟨h, nontrivial_sec_of_lbIso (LB.isLB_pull hM _) (isLB_pw hM _) (lbIso_pull_inv hM hu)
      (nontrivial_sec_pull M _ h)⟩
end GlobalTheory.PrimVan
