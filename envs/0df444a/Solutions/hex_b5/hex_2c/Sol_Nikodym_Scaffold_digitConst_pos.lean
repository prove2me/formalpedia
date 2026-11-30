-- Prove2me | solution 1 for Nikodym.Scaffold.digitConst_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:45:22.213133+00:00
-- url     : https://prove2.me/submissions/5f4467f8-9f18-4d3f-8898-ab11e02d5cc7

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
import Theorems.hex_4f.hex_5f.Thm_P2M_Nikodym_Scaffold_rho_pos__69af7f89fa90

set_option autoImplicit true
open Finset Real
open Nikodym
open Nikodym.Scaffold
namespace Nikodym.Scaffold
theorem _root_.solution {n k : ℕ} {K₀ : ℝ} (hK₀ : 0 < K₀) (hn : 1 ≤ n) :
    0 < digitConst n k K₀ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.succ_le_iff.mp hn)
  have := rho_pos' hn k
  unfold digitConst
  positivity
end Nikodym.Scaffold
