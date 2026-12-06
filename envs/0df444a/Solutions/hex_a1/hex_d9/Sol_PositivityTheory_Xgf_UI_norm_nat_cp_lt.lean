-- Prove2me | solution 1 for PositivityTheory.Xgf.UI.norm_nat_cp_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:42:04.536485+00:00
-- url     : https://prove2.me/submissions/80fd9608-cb6e-4b16-8386-c53f9c9d7807

import Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian
import Definitions.hex_0e.hex_a6.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NIdeal
import Definitions.hex_77.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementF
import Definitions.hex_25.hex_35.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_PadicIntegralIffDenominator
import Theorems.hex_45.hex_da.Thm_PositivityTheory_Xgf_UI_norm_p_cp_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl Polynomial
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf
open PositivityTheory.Xgf.UI
variable {p : Nat.Primes}
namespace PositivityTheory.Xgf.UI
theorem _root_.solution (n : ℕ) (hn : (p : ℕ) ∣ n) : ‖(n : ℂ_[p])‖ < 1 := by
  obtain ⟨m, rfl⟩ := hn
  rw [Nat.cast_mul, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ m)) norm_p_cp_lt
end PositivityTheory.Xgf.UI
