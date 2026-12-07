-- Prove2me | solution 2 for Aggmetrics.DataStream.sel_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:51:55.687461+00:00
-- url     : https://prove2.me/submissions/caca6def-d5cd-4702-9d11-367e8d34a542

import Definitions.hex_4d.hex_e4.Def_Aggmetrics_Basic
import Definitions.hex_54.hex_8e.Def_Aggmetrics_DataStreamTemporal
set_option autoImplicit true
open Finset Matrix
open Aggmetrics Aggmetrics.DataStream
theorem solution {m : ℕ} (j l : Fin m) : sel j 1 l = if l = j then 0 else 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
