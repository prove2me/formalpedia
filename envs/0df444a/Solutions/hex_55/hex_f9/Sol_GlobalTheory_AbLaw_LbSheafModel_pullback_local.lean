-- Prove2me | solution 1 for GlobalTheory.AbLaw.LbSheafModel.pullback_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:49:54.019173+00:00
-- url     : https://prove2.me/submissions/ff3d23f3-b4a2-4b64-8fbb-5014b34fdcb9

import Mathlib
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Theorems.hex_4b.hex_ba.Thm_GlobalTheory_AbLaw_lbSheaf_triv_pull_iff
import Theorems.hex_db.hex_b7.Thm_GlobalTheory_LB_subsingleton_pic_iff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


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
theorem _root_.solution {M : LB X} (hM : M.IsLB) (R : Type) [CommRing R] [IsLocalRing R]
    (π : Spec (CommRingCat.of R) ⟶ X) :
    Nonempty ((Scheme.Modules.pullback π).obj (lbSheaf M) ≅ unitMod _) :=
  (lbSheaf.triv_pull_iff hM π).1
    ((subsingleton_pic_iff R).1 inferInstance _ (LB.isLB_pull hM π))
end GlobalTheory.AbLaw.LbSheafModel
