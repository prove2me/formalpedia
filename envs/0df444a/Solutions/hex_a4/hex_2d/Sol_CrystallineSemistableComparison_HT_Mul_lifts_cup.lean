-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.Mul.lifts_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:47:05.402629+00:00
-- url     : https://prove2.me/submissions/4f3d832e-215a-4ea7-b0ba-1399945dd4f3

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_c4.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedSubVal
import Definitions.hex_c4.hex_3c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_PowZeroSmul
import Theorems.hex_43.hex_0a.Thm_CrystallineSemistableComparison_HT_Mul_rS_cup
import Theorems.hex_5e.hex_9a.Thm_CrystallineSemistableComparison_HT_Mul_cup_smul
import Theorems.hex_b7.hex_e0.Thm_CrystallineSemistableComparison_HT_Mul_red_cup
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb Mul
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {Y : CB l K} {m : ℕ} (L : Lv Y m) (M : Model l K)
open CrystallineSemistableComparison.HT.Mul
namespace CrystallineSemistableComparison.HT.Mul
theorem _root_.solution {r r' s i j : ℕ} (h : r + r' = s) (x : Y.Fam M r i) (y : Y.Fam M r' j) (e e' : ℕ) (z : HG (L.QA M) r i)
    (z' : HG (L.QA M) r' j) (hz : L.Lifts e z x) (hz' : L.Lifts e' z' y) :
    L.Lifts (e + e') (cupG (L.QA M) h z z') (CB.cupS h x y) := fun n =>
  (red_cup (L.QA M) ((l : L.A) ^ n) h z z').trans
    ((congrArg₂ ((okm (L.QA M) ((l : L.A) ^ n) h).pair.cup rfl) (hz n) (hz' n)).trans
      ((cup_smul _ _ _ _ _ _).trans
        (congrArg₂ (fun (a : L.A) (v : HGm (L.QA M) ((l : L.A) ^ n) s (i + j)) => a • v) (pow_add _ _ _).symm
          (rS_cup L M h n x y).symm)))
end CrystallineSemistableComparison.HT.Mul
