-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:26.748985+00:00
-- url     : https://prove2.me/submissions/958b6971-0894-4a83-8357-124ba29f6c61

import Mathlib
import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
import Theorems.hex_42.hex_6b.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Gd_mul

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
namespace Gd
theorem _root_.solution (hF : Antitone F) {u : PowerSeries LL} (hu : IsUnit u)
    (H : Gd F h (fun j => u * A j) v) : Gd F h A v := by
  intro i
  have := Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.mul hF H (↑hu.unit⁻¹ : PowerSeries LL) i
  simpa only [← mul_assoc, hu.val_inv_mul, one_mul] using this
end Gd
end Formalism.MainNotions.N.Ln34.LevelExpansions
