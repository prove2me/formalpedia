-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.Gd_Fv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:16:35.646174+00:00
-- url     : https://prove2.me/submissions/19e48b6b-c66e-4b23-a647-832b05a6e644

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
theorem _root_.solution {N : ℕ} (H : ∀ i < N, ∑ j, coeff i (A j) • v j = 0) : Gd (Fv LL V) N A v := by
  intro i
  by_cases hi : i < N
  · rw [H i hi]
    exact Submodule.zero_mem _
  · have hn : ¬ (0 : ℤ) < (N : ℤ) - (i : ℤ) := by omega
    unfold Fv
    rw [if_neg hn]
    exact Submodule.mem_top
end Formalism.MainNotions.N.Ln34.LevelExpansions
