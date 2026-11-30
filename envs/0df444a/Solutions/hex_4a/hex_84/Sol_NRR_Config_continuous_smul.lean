-- Prove2me | solution 1 for NRR.Config.continuous_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:39:11.564268+00:00
-- url     : https://prove2.me/submissions/71e5a72a-0181-4ced-99b0-670b8dc2deb7

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Theorems.hex_c1.hex_6d.Thm_NRR_Config_continuous_relabel

set_option autoImplicit true
open NRR
open NRR
open NRR.Config
namespace NRR.Config
theorem _root_.solution (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Continuous (fun p : Config n => σ • p) := continuous_relabel σ
end NRR.Config
