-- Prove2me | solution 1 for CrystallineSemistableComparison.B.pdPow_eq_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:15:22.954735+00:00
-- url     : https://prove2.me/submissions/9da17f2f-76d0-46c8-88c6-450c1627fdbc

import Mathlib
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistable
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees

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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.B
variable {O : Type} [CommRing O]
attribute [instance] Lift.ring
attribute [instance] RootExt.ring RootExt.alg
variable {b : Base} (L : b.Fun)
variable {Λ : Type} [CommRing Λ] (c : Λ →+* b.R)
namespace CrystallineSemistableComparison.B
theorem _root_.solution (T : Thick L) (r : ℕ) : T.pdPow r = GlobalTheory.PDA.fil T.δ r := rfl
end CrystallineSemistableComparison.B
