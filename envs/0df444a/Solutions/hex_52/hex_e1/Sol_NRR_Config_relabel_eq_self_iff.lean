-- Prove2me | solution 1 for NRR.Config.relabel_eq_self_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:11:01.165432+00:00
-- url     : https://prove2.me/submissions/692c6804-9bbc-4927-9430-f3dab3962b8b

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Theorems.hex_64.hex_5b.Thm_NRR_Config_relabel_eq_self_imp

set_option autoImplicit true
open NRR
open NRR
open NRR.Config
namespace NRR.Config
theorem _root_.solution {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Config n) :
    Config.relabel σ s = s ↔ σ = 1 := by
  constructor
  · exact relabel_eq_self_imp σ s
  · rintro rfl
    exact relabel_one s
end NRR.Config
