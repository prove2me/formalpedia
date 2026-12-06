-- Prove2me | solution 2 for CrystallineSemistableComparison.HT.Mul.cupG_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T17:47:39.075655+00:00
-- url     : https://prove2.me/submissions/6a501fb5-0359-4b9c-8f4c-6abdca93fba8

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_c4.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedSubVal
import Definitions.hex_c4.hex_3c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_PowZeroSmul
import Theorems.hex_5e.hex_9a.Thm_CrystallineSemistableComparison_HT_Mul_cup_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L)) {r r' s i j : ℕ} (h : r + r' = s) (c : b.R) (e e' : ℕ)
    (w : HG Q r i) (w' : HG Q r' j) : c ^ (e + e') • cupG Q h w w' = cupG Q h (c ^ e • w) (c ^ e' • w') := by
  rw [pow_add]
  exact (cup_smul _ _ _ _ _ _).symm
end CrystallineSemistableComparison.HT.Mul
