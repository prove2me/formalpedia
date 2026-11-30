-- Prove2me | solution 1 for GlobalTheory.PrimVan.lbIso_pull_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:27:59.671514+00:00
-- url     : https://prove2.me/submissions/c75186fc-816d-4cb9-85e9-5907ea2f2b8c

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_df.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CechHOneVanishesOnOpenOfIsAffineOpen
import Definitions.hex_90.hex_94.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKerIffMinors
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinAffineCover
import Theorems.hex_3a.hex_50.Thm_GlobalTheory_PrimVan_ptCls_mul
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_ae.hex_64.Thm_GlobalTheory_PrimNorm_lbIso_iff
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution (hM : M.IsLB) (hu : ∃ u : LB.Gen (abelian₂ B M), u.IsGen) :
    LBIso (M.pull (𝟙 B : B ⟶ B)⁻¹.left) (pw M (-1)) := by
  refine LBIso.chartPull (chartPullId _) (chartInv M) ((lbIso_iff hM _ _ _ _).2 ?_)
  obtain ⟨h, h1⟩ := ptCls_mul hM hu (𝟙 B : B ⟶ B)⁻¹ (𝟙 B)
  rw [inv_mul_cancel, h1] at h
  rw [Fintype.prod_unique, Fintype.prod_unique, zpow_one, zpow_neg_one]
  exact eq_inv_of_mul_eq_one_left h.symm
end GlobalTheory.PrimVan
