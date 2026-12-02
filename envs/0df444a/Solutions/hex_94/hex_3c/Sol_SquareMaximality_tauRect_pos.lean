-- Prove2me | solution 1 for SquareMaximality.tauRect_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:01:36.427773+00:00
-- url     : https://prove2.me/submissions/3daa5c9f-e235-43ce-9851-72762c8ec622

import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
import Theorems.hex_38.hex_1d.Thm_SquareMaximality_standardRectangle_connected
import Theorems.hex_18.hex_17.Thm_SquareMaximality_tauRect_eq
import Theorems.hex_43.hex_ea.Thm_SquareMaximality_tau_pos_iff_connected


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph
namespace SquareMaximality
theorem _root_.solution {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    0 < tauRect r s := by
  rw [tauRect_eq]
  exact (tau_pos_iff_connected _).mpr (standardRectangle_connected hr hs)
end SquareMaximality
