-- Prove2me | solution 1 for BN.turanFactor_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:20:24.965509+00:00
-- url     : https://prove2.me/submissions/5aafc2b2-5e5b-435d-a500-58db51e408aa

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Theorems.hex_da.hex_22.Thm_BN_SimpleGraph_one_le_cliqueNum

set_option autoImplicit true
open BN
variable {V : Type*}
namespace BN
theorem _root_.solution (G : SimpleGraph V) [Finite V] [Nonempty V] :
    0 ≤ turanFactor G := by
  have hω : 1 ≤ (G.cliqueNum : ℝ) := by
    exact_mod_cast SimpleGraph.one_le_cliqueNum G
  have hωpos : 0 < (G.cliqueNum : ℝ) :=
    zero_lt_one.trans_le hω
  have hinv : (G.cliqueNum : ℝ)⁻¹ ≤ 1 :=
    (inv_le_one₀ hωpos).2 hω
  simpa [turanFactor, one_div] using sub_nonneg.mpr hinv
end BN
