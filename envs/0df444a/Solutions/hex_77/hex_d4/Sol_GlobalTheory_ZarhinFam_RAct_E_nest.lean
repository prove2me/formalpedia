-- Prove2me | solution 1 for GlobalTheory.ZarhinFam.RAct.E_nest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T21:41:19.1649+00:00
-- url     : https://prove2.me/submissions/a61049e6-e369-4513-b1dc-4478a443cb14

import Definitions.hex_46.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOK
import Definitions.hex_ff.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinOrderIsRingActionOnProduct
import Theorems.hex_bf.hex_53.Thm_GlobalTheory_ZarhinFam_RAct_E_add
import Theorems.hex_b9.hex_97.Thm_GlobalTheory_ZarhinFam_RAct_E_zsmul
import Theorems.hex_e7.hex_a1.Thm_GlobalTheory_ZarhinFam_RAct_E_sum
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
noncomputable section
open GlobalTheory GlobalTheory.ZarhinFam GlobalTheory.ZarhinFam.RAct
variable {M M' : Type*} [CommGroup M] [CommGroup M']
namespace GlobalTheory.ZarhinFam.RAct
theorem _root_.solution (x y : Fin 4 → M) (a b c e : Fin 4 → Fin 4 → ℤ) (gm dl : Fin 4 → ℤ) :
    E (fun j => E x y (a j) (b j)) (fun j => E x y (c j) (e j)) gm dl =
      E x y (∑ j, (gm j • a j + dl j • c j)) (∑ j, (gm j • b j + dl j • e j)) := by
  rw [E_sum]
  exact Finset.prod_congr rfl fun j _ => by rw [E_add, E_zsmul, E_zsmul]
end GlobalTheory.ZarhinFam.RAct
