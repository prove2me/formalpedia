-- Prove2me | solution 1 for Scott1982.InfoSys.LamEnt_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:24:28.990327+00:00
-- url     : https://prove2.me/submissions/dc662692-b6e8-4fa2-8d0f-37d35e2c1036

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
import Theorems.hex_48.hex_2b.Thm_Scott1982_InfoSys_LamEntN_of_mem

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution {u : Finset (RawLamToken α)} {t : RawLamToken α}
    (hu : LamCon A u) (ht : t ∈ u) : LamEnt A u t := by
  rcases hu with ⟨n, hu⟩
  exact ⟨n, LamEntN_of_mem A hu ht⟩
end Scott1982.InfoSys
