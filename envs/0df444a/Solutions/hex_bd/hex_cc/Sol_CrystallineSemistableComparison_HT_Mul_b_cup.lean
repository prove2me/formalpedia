-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.Mul.b_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T17:47:13.471811+00:00
-- url     : https://prove2.me/submissions/7956d661-e692-4ace-916b-83415818859b

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_c4.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedSubVal
import Definitions.hex_c4.hex_3c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_PowZeroSmul
import Theorems.hex_cb.hex_5d.Thm_CrystallineSemistableComparison_HT_Mul_sq_cup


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
theorem _root_.solution {r r' s i j : ℕ} (h : r + r' = s) (z : HG (L.QA M) r i) (z' : HG (L.QA M) r' j) :
    L.bG M s (i + j) (cupG (L.QA M) h z z') = cupG (L.QB M) h (L.bG M r i z) (L.bG M r' j z') :=
  sq_cup ((L.nmB M).smor _ _ (L.nmB_mem M)) (grOkQ (L.QA M) h) (grOkQ (L.QB M) h) _ _ _ _ _ _ rfl z z'
end CrystallineSemistableComparison.HT.Mul
