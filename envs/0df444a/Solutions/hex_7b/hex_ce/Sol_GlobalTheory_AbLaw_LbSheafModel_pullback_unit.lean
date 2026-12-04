-- Prove2me | solution 1 for GlobalTheory.AbLaw.LbSheafModel.pullback_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:52:28.633014+00:00
-- url     : https://prove2.me/submissions/89bf250d-fa93-437e-a968-ac1f3d024884

import Mathlib
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Theorems.hex_4b.hex_ba.Thm_GlobalTheory_AbLaw_lbSheaf_triv_pull_iff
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
theorem _root_.solution (π : X' ⟶ X) :
    Nonempty ((Scheme.Modules.pullback π).obj (unitMod X) ≅ unitMod X') := by
  obtain ⟨e⟩ := (lbSheaf.triv_pull_iff (Inh.trivLB_isLB X) π).1
    ⟨⟨fun _ => 1⟩, fun i j => by rw [map_one, map_one, Inh.linComb_triv_g, _root_.one_mul]⟩
  exact ⟨(Scheme.Modules.pullback π).mapIso (trivIso X) ≪≫ e⟩
end GlobalTheory.AbLaw.LbSheafModel
