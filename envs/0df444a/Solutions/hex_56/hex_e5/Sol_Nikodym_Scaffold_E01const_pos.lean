-- Prove2me | solution 1 for Nikodym.Scaffold.E01const_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:02:40.296303+00:00
-- url     : https://prove2.me/submissions/e4012158-fe03-4c02-aff8-b5216a6f1ac9

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
import Theorems.hex_7d.hex_ac.Thm_Nikodym_Scaffold_energyConst_pos
import Theorems.hex_c9.hex_ae.Thm_Nikodym_Scaffold_traceConst_pos

set_option autoImplicit true
open Finset Real
open Nikodym
open Nikodym.Scaffold
namespace Nikodym.Scaffold
theorem _root_.solution {n k : ℕ} {K₀ : ℝ} (hK₀ : 0 < K₀) (hn : 1 ≤ n) : 0 < E01const n k K₀ := by
  have := traceConst_pos hK₀ hn
  have := energyConst_pos (k := k) hK₀ hn
  unfold E01const
  positivity
end Nikodym.Scaffold
