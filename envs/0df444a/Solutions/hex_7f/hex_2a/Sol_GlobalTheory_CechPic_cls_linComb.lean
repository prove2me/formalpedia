-- Prove2me | solution 1 for GlobalTheory.CechPic.cls_linComb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:07:01.677733+00:00
-- url     : https://prove2.me/submissions/8bc59478-8e81-42b6-9b68-c4acc1abf7d2

import Mathlib
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Theorems.hex_5a.hex_62.Thm_GlobalTheory_CechPic_cls_linComb_add
import Theorems.hex_e4.hex_78.Thm_GlobalTheory_CechPic_cls_linComb_single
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
theorem _root_.solution {L : LB X} (hL : L.IsLB) {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (ε : K → ℤ)
    (h : (LB.LinComb L φ ε).IsLB) : cls _ h = ∑ k, ε k • pull (φ k) (cls L hL) := by
  classical
  let F : (K → ℤ) →+ Pic Y := AddMonoidHom.mk' (fun ε => cls _ (LB.isLB_linComb hL φ ε)) (cls_linComb_add hL φ)
  have e : ε = ∑ k, ε k • (Pi.single k 1 : K → ℤ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  show F ε = _
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, ← e]
  exact congrArg _ (cls_linComb_single hL φ k)
end GlobalTheory.CechPic
