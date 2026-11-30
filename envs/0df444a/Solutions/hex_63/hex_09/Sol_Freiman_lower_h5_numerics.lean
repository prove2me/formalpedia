-- Prove2me | solution 1 for Freiman.lower_h5_numerics
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T15:06:57.415075+00:00
-- url     : https://prove2.me/submissions/1df54924-31a6-4f94-9117-20d3250c488d

import Theorems.hex_11.hex_e3.Thm_Freiman_lower_h5_finite_transfer
import Theorems.hex_83.hex_95.Thm_Freiman_lower_h5_record_exclusion
import Theorems.hex_98.hex_42.Thm_Freiman_lower_h5_bindings
import Theorems.hex_08.hex_2a.Thm_Freiman_lower_h5_witnesses
import Definitions.hex_c6.hex_38.Def_Freiman_lowerH5Verification
import Definitions.hex_72.hex_33.Def_Freiman_lowerInitialEntry
import Mathlib.Tactic

open Freiman
theorem solution : ∀ c ∈ lowerH5Cases, lowerH5Numeric c := by
  exact lower_h5_finite_transfer lower_h5_record_exclusion lower_h5_bindings lower_h5_witnesses
