-- Prove2me | solution 1 for NRR.PrimeSymmetry.continuous_smul_zeroSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:37:24.131599+00:00
-- url     : https://prove2.me/submissions/1d738c19-ef09-4719-ad88-4b203cf36f6c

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
    Continuous fun v : ZeroSum p => g • v :=
  ZeroSum.continuous_relabel (PrimeSymmetry.toPerm hp g)
end NRR.PrimeSymmetry
