-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.RegC.bcA_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:56:52.881078+00:00
-- url     : https://prove2.me/submissions/bd1a634c-1b83-406d-b4a4-db2240df9035

import Definitions.hex_f2.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamEqZero
import Definitions.hex_39.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsFamRep
import Definitions.hex_8c.hex_25.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_RepsXSt
import Definitions.hex_7d.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_RegUnifC
import Theorems.hex_58.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_RegC_bcA_fst
import Theorems.hex_19.hex_f5.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_RegC_bcA_snd
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_78.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_trF_eq
import Theorems.hex_fe.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_fst
import Theorems.hex_09.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_pr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.RegC
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.UUA
open ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation
variable {R : Type} [CommRing R] [IsDomain R] (F : Type) [Field F] [Algebra (FractionRing R) F]
variable (D : DegPre R)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.RegC
theorem _root_.solution (mu : D.X) : bcA F D ≫ DegPre.trF D (FractionRing R) mu = DegPre.trF D F mu ≫ bcA F D := by
  rw [trF_eq, trF_eq]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, tr_fst, bcA_fst, Category.assoc, bcA_fst, ← Category.assoc, tr_fst]
  · rw [Category.assoc, tr_pr, MonObj.comp_mul, bcA_snd, ← Category.assoc, bcA_fst, Category.assoc, comp_cP,
      Category.assoc, bcA_snd, tr_pr]
end ReciprocityTheory.ChartRestriction.G.PullbackSections.RegC
