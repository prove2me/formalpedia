-- Prove2me | solution 1 for Nikodym.Scaffold.energyConst_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:53:29.627938+00:00
-- url     : https://prove2.me/submissions/f527cc21-df5d-421f-bb1d-abd7d5ee066e

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
import Theorems.hex_b5.hex_2c.Thm_Nikodym_Scaffold_digitConst_pos

set_option autoImplicit true
open Finset Real
open Nikodym
open Nikodym.Scaffold
namespace Nikodym.Scaffold
theorem _root_.solution {n k : ℕ} {K₀ : ℝ} (hK₀ : 0 < K₀) (hn : 1 ≤ n) :
    0 < energyConst n k K₀ := by
  have := digitConst_pos (k := k) hK₀ hn
  unfold energyConst
  positivity
end Nikodym.Scaffold
