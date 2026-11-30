-- Prove2me | solution 1 for PositivityTheory.HtPt.Rf.down_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:53:21.730146+00:00
-- url     : https://prove2.me/submissions/5eef06e4-ff08-4af5-ba13-ab635f9d9ecc

import Definitions.hex_3f.hex_b3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RfTors
import Definitions.hex_b2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FiniteAlgebraSplitLocal
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_ef.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartFH
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_ab.hex_00.Def_ReciprocityTheory_DualLattices_LengthDegreeAbelianVariety
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_11.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_GenericFiberCubeInclusion
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_b5.hex_41.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_IsEigBasisIff
import Definitions.hex_10.hex_fd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsLocalHomOfFinite
import Theorems.hex_30.hex_ab.Thm_PositivityTheory_HtPt_Rf_down_left
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_d3.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_left
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Be2 GlobalTheory.ChF
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.GR
open ReciprocityTheory.ChartRestriction.G.Chart (spMap_left spMap_id)
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rf
variable {R₀ O : Type} [CommRing R₀] [CommRing O] [Algebra R₀ O]
  {G : Over (Spec (CommRingCat.of R₀))} [GrpObj G]
  {G' : Over (Spec (CommRingCat.of O))} [GrpObj G'] {ψ : G'.left ⟶ G.left}
variable (h : Geo.Tor.IsGrpPullback G' G (Spec.map (CommRingCat.ofHom (algebraMap R₀ O))) ψ)
  {S : Type} [CommRing S] [Algebra O S] [Algebra R₀ S] [IsScalarTower R₀ O S]
namespace PositivityTheory.HtPt.Rf
theorem _root_.solution (x y : sp (R₀ := O) S ⟶ G') : down h (x * y) = down h x * down h y := by
  have hw : ∀ z : sp (R₀ := O) S ⟶ G', (z.left ≫ ψ) ≫ G.hom =
      (Over.mk ((sp (R₀ := O) S).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R₀ O)))).hom := by
    intro z
    change (z.left ≫ ψ) ≫ G.hom = (sp (R₀ := O) S).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R₀ O))
    rw [Category.assoc, h.1.w, ← Category.assoc, Over.w z]
  let e : sp (R₀ := R₀) S ⟶ Over.mk ((sp (R₀ := O) S).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R₀ O))) :=
    Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ (sp (R₀ := O) S).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R₀ O)) = _
      rw [Category.id_comp]
      exact sp_hom_comp (R₀ := R₀) (O := O) S)
  have hd : ∀ z, down h z = e ≫ Over.homMk (z.left ≫ ψ) (hw z) := by
    intro z
    apply Over.OverMorphism.ext
    simp [e, down_left]
  rw [hd, hd, hd, ← MonObj.comp_mul]
  congr 1
  apply Over.OverMorphism.ext
  exact (h.2 _ x y (Over.homMk (x.left ≫ ψ) (hw x)) (Over.homMk (y.left ≫ ψ) (hw y)) rfl rfl).symm
end PositivityTheory.HtPt.Rf
