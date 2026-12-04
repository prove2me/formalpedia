-- Prove2me | solution 1 for GlobalTheory.AbLaw.LbSheafModel.noChart_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:58:21.039743+00:00
-- url     : https://prove2.me/submissions/52a46973-d9ef-4c11-9be3-c3f7363ac6f5

import Mathlib
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Theorems.hex_c0.hex_d3.Thm_GlobalTheory_AbLaw_LbSheafModel_triv_noChart
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.LbSheafModel
open GlobalTheory.LB
variable {X X' : Scheme.{0}}
namespace GlobalTheory.AbLaw.LbSheafModel
theorem _root_.solution [IsEmpty X] :
    (noChart X).IsLB ∧ Nonempty (lbSheaf (noChart X) ≅ unitMod X) :=
  have h : (noChart X).IsLB :=
    ⟨TopologicalSpace.Opens.ext (Set.ext fun x => isEmptyElim x), fun i => i.elim, fun i => i.elim⟩
  ⟨h, (lbSheaf.triv_iff h).1 triv_noChart⟩
end GlobalTheory.AbLaw.LbSheafModel
