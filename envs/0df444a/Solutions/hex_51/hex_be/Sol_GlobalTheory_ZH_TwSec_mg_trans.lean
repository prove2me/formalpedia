-- Prove2me | solution 1 for GlobalTheory.ZH.TwSec.mg_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:35:58.595779+00:00
-- url     : https://prove2.me/submissions/5ceff81a-bba2-41f6-853f-00eb4b9a622a

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TwSec
variable {S Z : Scheme.{0}} (E : SplitExt S)
variable {E}
variable (E)
variable {E} {G : Over S} [GrpObj G] (D : E.GtDatum G)
namespace GlobalTheory.ZH.TwSec
theorem _root_.solution (χ : E.X) (z : G.left) (j j' : E.ChartIdx) (h : D.q.left z ∈ E.chart j)
    (h' : D.q.left z ∈ E.chart j') : mg D χ z j' = cb E χ D.q.left z j j' * mg D χ z j := by
  rw [mg, mg, cb, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hm : D.q.left ((𝟙 G.left : G.left ⟶ G.left) z) ∈ E.chart j ⊓ E.chart j' := ⟨h, h'⟩
  have e := congrArg (gm (𝟙 _) z (D.q.left ⁻¹ᵁ (E.chart j ⊓ E.chart j'))) (D.trans j j' k)
  have e' := (gm_res (𝟙 _) z _ hm _).symm.trans (e.trans ((map_mul _ _ _).trans (congrArg₂ (· * ·)
    ((gm_pull (𝟙 _) D.q.left z _ hm _).trans (gm_res (𝟙 _ ≫ D.q.left) z _ hm _)) (gm_res (𝟙 _) z _ hm _))))
  rw [e', mul_zpow, Category.id_comp]
end GlobalTheory.ZH.TwSec
