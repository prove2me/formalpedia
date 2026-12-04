-- Prove2me | solution 1 for GlobalTheory.AbLaw.LbSheafModel.coord_secEquivHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:58:15.691931+00:00
-- url     : https://prove2.me/submissions/42b347d3-2a84-4ae3-a899-72c2d45ae756

import Mathlib
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Theorems.hex_da.hex_47.Thm_GlobalTheory_LB_coord_homOfSec_app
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
theorem _root_.solution {M M' : LB X} (hM : M.IsLB) (hM' : M'.IsLB) (w : LB.Sec (LB.div M' M))
    {V O : X.Opens} (s : SecOn M V) (p : M'.ι) (q : M.ι) (hp : O ≤ V ⊓ M'.U p)
    (hq : O ≤ V ⊓ M.U q) (h : O ≤ M'.U p ⊓ M.U q) :
    rs X hp (coord ((lbSheaf.secEquivHom hM hM' w).app V s) p) =
      rs X h (w.f (p, q)) * rs X hq (coord s q) :=
  coord_homOfSec_app hM hM' w s p q hp hq h
end GlobalTheory.AbLaw.LbSheafModel
