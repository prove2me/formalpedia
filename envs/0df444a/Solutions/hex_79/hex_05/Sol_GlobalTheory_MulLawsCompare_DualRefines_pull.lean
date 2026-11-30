-- Prove2me | solution 1 for GlobalTheory.MulLawsCompare.DualRefines.pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:49:22.422408+00:00
-- url     : https://prove2.me/submissions/250e3568-1734-4b13-9d4b-7a130282d2f0

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c4.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_MultiplicationEtaleTorsion
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_e7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NatCastNeZeroOfIsUnit
import Theorems.hex_34.hex_7d.Thm_GlobalTheory_MulLawsCompare_res_res
import Theorems.hex_c5.hex_0b.Thm_GlobalTheory_MulLawsCompare_pullU_res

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MulLawsCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationEtaleTorsion
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.MulLawsCompare
namespace DualRefines
theorem _root_.solution {Y Z : Scheme.{0}} {M' M : LB Y} (h : DualRefines M' M) (f : Z ⟶ Y) :
    DualRefines (M'.pull f) (M.pull f) := by
  obtain ⟨e, hU, hg⟩ := h
  refine ⟨fun j k => e (j k), fun j y hy => Set.mem_iInter.2 fun k =>
    hU _ (Set.mem_iInter.1 hy k), fun i j => ?_⟩
  simp only [LB.pull, LB.LinComb, Finset.univ_unique, Finset.prod_singleton, zpow_one, hg, map_inv, res_res]
  congr 1
  erw [pullU_res, res_res]
  rfl
end DualRefines
end GlobalTheory.MulLawsCompare
