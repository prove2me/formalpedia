-- Prove2me | solution 1 for GlobalTheory.CechPic.cls_linComb_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:55:03.51459+00:00
-- url     : https://prove2.me/submissions/b03d73c4-9d5c-4d89-88d6-912b8d5dc7b2

import Mathlib
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.CechPic
theorem _root_.solution {L : LB X} (hL : L.IsLB) {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (ε ε' : K → ℤ) :
    cls _ (LB.isLB_linComb hL φ (ε + ε')) = cls _ (LB.isLB_linComb hL φ ε) + cls _ (LB.isLB_linComb hL φ ε') := by
  have h := isLB_tens (LB.isLB_linComb hL φ ε) (LB.isLB_linComb hL φ ε')
  refine (cls_eq_iff _ h).2 (iso_of_chart h ⟨fun j => (j, j), fun _ _ h => ⟨h, h⟩, ?_⟩)
  intro y p q hp hq
  refine (gm_linComb L φ (ε + ε') (𝟙 Y) y p q hp hq).trans (Eq.symm ((gm_tens (LB.LinComb L φ ε) (LB.LinComb L φ ε') (𝟙 Y) y
    (p, p) (q, q) ⟨hp, hp⟩ ⟨hq, hq⟩).trans ((congrArg₂ (· * ·) (gm_linComb L φ ε (𝟙 Y) y p q hp hq)
      (gm_linComb L φ ε' (𝟙 Y) y p q hp hq)).trans ?_)))
  simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
end GlobalTheory.CechPic
