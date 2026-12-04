-- Prove2me | solution 1 for GlobalTheory.NefNumericsModel.product_nonneg_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:21:03.700402+00:00
-- url     : https://prove2.me/submissions/edfd3812-0a77-461e-9063-0ae446bde3e4

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_68.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LbH0EqChiStructureModuleOfKrullDimZero_eee0851dcddfa887
import Theorems.hex_d3.hex_e8.Thm_GlobalTheory_NefNumericsModel_lbH0_eq_chi_structureModule_of_krullDim_zero
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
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
variable {k : Type} [Field k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)]
namespace GlobalTheory.NefNumericsModel
theorem _root_.solution (hp : IsProjOver (strHom k X)) (hD : topologicalKrullDim X = (0 : ℕ))
    (N : Fin 0 → LB X) : 0 ≤ interNum k (structureModule X) N := by
  rw [interNum_of_isEmpty, ← lbH0_eq_chi_structureModule_of_krullDim_zero hp hD (LB.isLB_triv X)]
  exact Int.natCast_nonneg _
end GlobalTheory.NefNumericsModel
