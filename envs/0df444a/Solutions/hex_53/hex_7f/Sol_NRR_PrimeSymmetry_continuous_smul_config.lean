-- Prove2me | solution 1 for NRR.PrimeSymmetry.continuous_smul_config
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:37:14.552843+00:00
-- url     : https://prove2.me/submissions/058992a1-8bfa-479f-9e12-c3b910acc923

import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_3c.hex_e5.Def_NRR_PrimeModel_Actions
import Theorems.hex_c1.hex_6d.Thm_NRR_Config_continuous_relabel
import Theorems.hex_f8.hex_23.Thm_NRR_ZeroSum_continuous_relabel


set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
open NRR.PrimeSymmetry
namespace NRR.PrimeSymmetry
theorem _root_.solution (g : PrimeSymmetry hp) :
    Continuous fun s : Config p => g • s :=
  Config.continuous_relabel (PrimeSymmetry.toPerm hp g)
end NRR.PrimeSymmetry
