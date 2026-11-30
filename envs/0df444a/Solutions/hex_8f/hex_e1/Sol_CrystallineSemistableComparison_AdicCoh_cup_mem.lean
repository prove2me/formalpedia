-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicCoh.cup_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:29:34.64346+00:00
-- url     : https://prove2.me/submissions/cbce2c6c-a8c0-43f5-bcbc-fbdc3dd9dd9c

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Definitions.hex_b8.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_CupCastRight
import Theorems.hex_2e.hex_e9.Thm_CrystallineSemistableComparison_AdicCoh_red_cast
import Theorems.hex_fc.hex_2e.Thm_CrystallineSemistableComparison_AdicCoh_neZero_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicCoh
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.AdicCoh
theorem _root_.solution (hI : ZIn) (E : Spc) {n m i j n' i' : ℤ} (h1 : n + m = n') (h2 : i + j = i') (x : Hl l E n i) (y : Hl l E m j) :
    (fun k => ((cup (l ^ k) (x.1 k) (y.1 k)).cast h1 h2 : HtL l k E n' i')) ∈ HlSub l E n' i' := by
  intro k
  have := neZero_pow l (k + 1)
  have h := (hI.a11 (l ^ (k + 1)) (l ^ k) (pow_dvd_pow l (Nat.le_succ k)) E).1 (x.1 (k + 1)) (y.1 (k + 1))
  change red _ _ _ _ _ ((cup _ _ _).cast _ _) = (cup _ _ _).cast _ _
  rw [red_cast, h, x.2 k, y.2 k]
end CrystallineSemistableComparison.AdicCoh
