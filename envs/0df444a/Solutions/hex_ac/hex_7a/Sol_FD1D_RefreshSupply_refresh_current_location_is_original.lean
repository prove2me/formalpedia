-- Prove2me | solution 1 for FD1D.RefreshSupply.refresh_current_location_is_original
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:27:04.853662+00:00
-- url     : https://prove2.me/submissions/1cef71eb-cb8b-400f-8103-b26f90d7835b

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
import Theorems.hex_4d.hex_37.Thm_FD1D_refreshAssignment_current_is_original

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.RefreshSupply
namespace FD1D.RefreshSupply
theorem _root_.solution {L m k : ℕ}
    (initial replenishment : RefreshSupply L m) (hk : k < m) :
    (initial.refresh replenishment k).location ⟨k, hk⟩ =
      initial.location ⟨k, hk⟩ := by
  exact refreshAssignment_current_is_original
    initial.location replenishment.location hk
end FD1D.RefreshSupply
