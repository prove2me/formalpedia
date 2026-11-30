-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZetaHighest.card_below
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T07:37:26.9074+00:00
-- url     : https://prove2.me/submissions/506cec34-eed1-41df-a1ff-cdf06a465ad0

import Mathlib
import Definitions.hex_4b.hex_9a.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_CapelliDeterminantBlockProduct
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_e8.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BlkStrictMono
import Theorems.hex_fb.hex_1d.Thm_GlobalTheory_CompanionTheory_ZetaHighest_blk_strictMono
import Theorems.hex_54.hex_55.Thm_GlobalTheory_CompanionTheory_ZetaHighest_blk_mem
import Theorems.hex_1f.hex_28.Thm_GlobalTheory_CompanionTheory_ZetaHighest_blk_surj
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.DSIC.lift_apply



set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZetaHighest
open CompanionTheory.D.DSIC Formalism.REAL
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.ZetaHighest
theorem _root_.solution (ε : Fin n → Bool) (s : Bool) (i : Fin (nb ε s)) :
    (univ.filter fun b => b < blk ε s i ∧ ε b = ε (blk ε s i)).card = i := by
  rw [← Fin.card_Iio i]
  symm
  refine Finset.card_bij (fun j _ => blk ε s j) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_univ, true_and, blk_mem, and_true]
    exact blk_strictMono ε s (Finset.mem_Iio.1 hj)
  · intro i _ j _ h; exact (blk_strictMono ε s).injective h
  · intro a ha
    have ha' := (Finset.mem_filter.1 ha).2
    obtain ⟨j, hj⟩ := blk_surj ε s a (ha'.2.trans (blk_mem ε s i))
    refine ⟨j, Finset.mem_Iio.2 ?_, hj⟩
    rw [← (blk_strictMono ε s).lt_iff_lt, hj]
    exact ha'.1
end GlobalTheory.CompanionTheory.ZetaHighest
