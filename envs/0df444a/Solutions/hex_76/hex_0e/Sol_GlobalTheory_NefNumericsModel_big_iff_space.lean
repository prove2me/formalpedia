-- Prove2me | solution 1 for GlobalTheory.NefNumericsModel.big_iff_space
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:21:40.54568+00:00
-- url     : https://prove2.me/submissions/048c75d9-28e8-4ab6-9294-75266cb19d82

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_68.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LbH0EqChiStructureModuleOfKrullDimZero_eee0851dcddfa887
import Theorems.hex_67.hex_87.Thm_GlobalTheory_NefNumericsModel_selfIntersection_O1
import Theorems.hex_42.hex_70.Thm_GlobalTheory_ProjSpace_triv_nef_not_big
import Theorems.hex_77.hex_98.Thm_GlobalTheory_cls_triv
import Theorems.hex_ae.hex_1b.Thm_GlobalTheory_interNum_eq_zero_of_cls_eq_zero
import Theorems.hex_7a.hex_ba.Thm_GlobalTheory_topSelf_def
import Theorems.hex_7b.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_triv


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter Asymptotics
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.NefNumericsModel
open ProjSpace
variable (k : Type) [Field k]
namespace GlobalTheory.NefNumericsModel
theorem _root_.solution (N : ℕ) :
    (IsBig k (O1 k N) ↔ 0 < topSelfIntersection k (O1 k N) N) ∧
    (IsBig k (LB.triv (PSpace k (N + 1))) ↔ 0 < topSelfIntersection k (LB.triv (PSpace k (N + 1))) (N + 1)) := by
  refine ⟨iff_of_true (isBig_twistingSheaf k N) (by rw [selfIntersection_O1 k N]; exact one_pos),
    iff_of_false (triv_nef_not_big k N).2.2 ?_⟩
  rw [topSelf_def, interNum_eq_zero_of_cls_eq_zero k _
    (L := fun _ : Fin (N + 1) => LB.triv (PSpace k (N + 1))) (fun _ => LB.isLB_triv _) 0 (cls_triv _)]
  exact lt_irrefl 0
end GlobalTheory.NefNumericsModel
