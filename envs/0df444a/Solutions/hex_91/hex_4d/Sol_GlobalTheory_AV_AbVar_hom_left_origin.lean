-- Prove2me | solution 1 for GlobalTheory.AV.AbVar.hom_left_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:33:28.547416+00:00
-- url     : https://prove2.me/submissions/9d168d96-d3a3-435e-b736-f52476c2d359

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_cf.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAmpleSectionsVanishingOriginSeparatingStatement
import Definitions.hex_8c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApplyNeOriginStatement
import Definitions.hex_e7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPullbackAmpleVanishingOrigin
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c1.hex_72.Thm_GlobalTheory_ThetaFn_IsPullConst_origin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar
namespace GlobalTheory.AV.AbVar
theorem _root_.solution {K : Type} [Field K] {A B : AbVar K} (f : A ⟶ B) : f.hom.left A.origin = B.origin := by
  have e : (1 : Over.mk (𝟙 (Sp K)) ⟶ A.X) ≫ f.hom = 1 := by
    rw [CategoryTheory.Hom.one_def, CategoryTheory.Hom.one_def, Category.assoc, IsMonHom.one_hom]
  unfold origin
  rw [← e, Over.comp_left]
  rfl
end GlobalTheory.AV.AbVar
