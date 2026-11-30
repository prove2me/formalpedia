-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.wall_gen_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:53:47.83748+00:00
-- url     : https://prove2.me/submissions/38b98d0e-5543-49cf-b2a2-abeb80352fd3

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
import Theorems.hex_db.hex_37.Thm_GlobalTheory_Chamber_DampedCone_wt_inner
import Theorems.hex_6d.hex_12.Thm_GlobalTheory_Chamber_DampedCone_wt_mem
import Theorems.hex_91.hex_fa.Thm_GlobalTheory_Chamber_DampedCone_rt_inner
import Theorems.hex_36.hex_39.Thm_GlobalTheory_Chamber_DampedCone_rt_mem
import Theorems.hex_c4.hex_25.Thm_GlobalTheory_Chamber_DampedCone_rt_inner_wt_zero
import Theorems.hex_8f.hex_8f.Thm_GlobalTheory_Chamber_DampedCone_subset_erase
import Theorems.hex_67.hex_b0.Thm_GlobalTheory_Chamber_vecSpan_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
variable {P S R : Finset (SV k)}
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution (hSP : S ⊆ P) (hRS : R ⊆ S) : ∀ i j, i ≠ j → ⟪wall P S R i, gen P S R j⟫_ℝ = 0 := by
  rintro (⟨u, hu⟩ | ⟨u, hu⟩) (⟨v, hv⟩ | ⟨v, hv⟩) hij
  · exact rt_inner_wt_zero (subset_erase hSP hu)
      (mem_erase.2 ⟨fun (e : v = u) => hij (by subst e; rfl), (mem_sdiff.1 hv).1⟩)
  · exact rt_inner u (vecSpan_mono (subset_erase hSP hu) (rt_mem (mem_sdiff.1 hv).1))
  · exact (real_inner_comm _ _).trans (wt_inner v (wt_mem hRS (mem_sdiff.1 hu).1))
  · exact (real_inner_comm _ _).trans (rt_inner_wt_zero (subset_erase hRS hv)
      (mem_erase.2 ⟨fun (e : u = v) => hij (by subst e; rfl), (mem_sdiff.1 hu).1⟩))
end GlobalTheory.Chamber.DampedCone
