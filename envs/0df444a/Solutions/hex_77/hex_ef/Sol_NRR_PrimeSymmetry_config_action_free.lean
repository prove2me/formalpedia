-- Prove2me | solution 1 for NRR.PrimeSymmetry.config_action_free
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:37:25.068308+00:00
-- url     : https://prove2.me/submissions/f452a5a5-518d-42a1-b788-341e1ff37581

import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_3c.hex_e5.Def_NRR_PrimeModel_Actions
import Theorems.hex_e4.hex_09.Thm_NRR_PrimeSymmetry_config_smul_eq_self_imp

set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
open NRR.PrimeSymmetry
namespace NRR.PrimeSymmetry
theorem _root_.solution :
    ∀ {g : PrimeSymmetry hp} {s : Config p}, g • s = s → g = 1 := by
  intro g s h
  exact config_smul_eq_self_imp g s h
end NRR.PrimeSymmetry
