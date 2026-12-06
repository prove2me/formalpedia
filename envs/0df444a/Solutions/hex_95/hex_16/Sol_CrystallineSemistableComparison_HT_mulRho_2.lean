-- Prove2me | solution 2 for CrystallineSemistableComparison.HT.mulRho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:26:17.93263+00:00
-- url     : https://prove2.me/submissions/476dddd4-a296-44d7-918e-102963c569b6

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_c4.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedSubVal
import Definitions.hex_c4.hex_3c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_PowZeroSmul
import Theorems.hex_5f.hex_6e.Thm_CrystallineSemistableComparison_HT_Mul_rho_sh
import Theorems.hex_fa.hex_a9.Thm_CrystallineSemistableComparison_HT_Mul_rho_cup
import Theorems.hex_a5.hex_77.Thm_CrystallineSemistableComparison_HT_Mul_rho_one
import Theorems.hex_2f.hex_e6.Thm_CrystallineSemistableComparison_HT_Mul_mu_sh
import Theorems.hex_bd.hex_07.Thm_CrystallineSemistableComparison_HT_Mul_mu_cup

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
variable (l K)
namespace CrystallineSemistableComparison.HT
theorem _root_.solution : MulRho l K where
  sh L M _ _ _ k h x w hr := rho_sh L M k h x w hr
  sh_μ L M _ _ _ k h a ha y := mu_sh L.γB M.q (L.QB M) L.tB_mem k h a ha y
  cup L M _ _ _ _ _ h x y w w' hr hr' := rho_cup L M h x y w w' hr hr'
  cup_μ L M _ _ _ _ _ _ _ _ h ha h1 h2 y y' := mu_cup L.γB M.q (L.QB M) L.tB_mem h ha h1 h2 y y'
  one L M := rho_one L M
end CrystallineSemistableComparison.HT
