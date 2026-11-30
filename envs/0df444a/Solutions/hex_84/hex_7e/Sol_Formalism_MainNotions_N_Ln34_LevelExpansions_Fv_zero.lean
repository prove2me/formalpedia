-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.Fv_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:11:12.640899+00:00
-- url     : https://prove2.me/submissions/7422a011-11c0-4f99-bc07-e0131eb194b9

import Mathlib
import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open PowerSeries Finset
variable {LL V : Type*} [Field LL] [AddCommGroup V] [Module LL V] {ι : Type*} [Fintype ι]
variable {F : ℤ → Submodule LL V} {h : ℤ} {A : ι → PowerSeries LL} {v : ι → V}
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
theorem _root_.solution {N k : ℕ} (hk : k < N) {z : V} (hz : z ∈ Fv LL V ((N : ℤ) - k)) : z = 0 := by
  have hp : (0 : ℤ) < (N : ℤ) - (k : ℤ) := by omega
  unfold Fv at hz
  rw [if_pos hp, Submodule.mem_bot] at hz
  exact hz
end Formalism.MainNotions.N.Ln34.LevelExpansions
