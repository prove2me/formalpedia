-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KMajSum.summable_integers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:03:53.865358+00:00
-- url     : https://prove2.me/submissions/de0d1584-9c5d-4839-841b-15514089a3cf

import Mathlib
import Definitions.hex_09.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeHeightSeries
import Theorems.hex_6b.hex_38.Thm_GlobalTheory_CompanionTheory_KMajSum_place_nonneg
import Theorems.hex_c6.hex_fd.Thm_GlobalTheory_CompanionTheory_KMajSum_infinitePlace_eq
import Theorems.hex_6c.hex_d0.Thm_GlobalTheory_CompanionTheory_KMajSum_norm_mixedEmbedding_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KMajSum
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.KMajSum
theorem _root_.solution (h2 : Module.finrank ℚ K = 2) (hc : IsTotallyComplex K)
    (w : InfinitePlace K) {s : ℝ} (hs : 2 < s) :
    Summable fun a : 𝓞 K => ((1 + w (a : K)) ^ s)⁻¹ := by
  have hs0 : 0 < s := by linarith
  have hfr : Module.finrank ℤ (mixedEmbedding.integerLattice K) = 2 := by
    rw [ZLattice.rank ℝ, mixedEmbedding.finrank, h2]
  have h0 := ZLattice.summable_norm_rpow (mixedEmbedding.integerLattice K) (-s)
    (by rw [hfr]; push_cast; linarith)
  have h1 : Summable fun z : mixedEmbedding.integerLattice K => ((1 + ‖z‖) ^ s)⁻¹ := by
    have hz : Summable fun z : mixedEmbedding.integerLattice K =>
        (if z = 0 then (1 : ℝ) else 0) := by
      apply summable_of_ne_finset_zero (s := {0})
      intro z hz
      have : z ≠ 0 := by simpa using hz
      simp [this]
    refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_) (h0.add hz)
    have hr : 0 ≤ ‖z‖ ^ (-s) := Real.rpow_nonneg (norm_nonneg _) _
    by_cases hz0 : z = 0
    · subst hz0
      simp only [if_true]
      have h00 : ‖(0 : mixedEmbedding.integerLattice K)‖ = 0 := norm_zero
      rw [h00]
      simp only [add_zero, Real.one_rpow, inv_one]
      linarith [Real.rpow_nonneg (le_refl (0 : ℝ)) (-s)]
    · simp only [hz0, if_false, add_zero]
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      rw [Real.rpow_neg hpos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hpos s)
        (Real.rpow_le_rpow hpos.le (by linarith) hs0.le)
  let ι : 𝓞 K → mixedEmbedding.integerLattice K := fun a => ⟨mixedEmbedding K (a : K), ⟨a, rfl⟩⟩
  have hι : Function.Injective ι := by
    intro a b hab
    have h := congrArg Subtype.val hab
    exact RingOfIntegers.coe_injective (mixedEmbedding_injective K h)
  refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) (h1.comp_injective hι)
  · have := place_nonneg w (a : K)
    positivity
  · have hw := place_nonneg w (a : K)
    have hle : ‖ι a‖ ≤ w (a : K) :=
      norm_mixedEmbedding_le (fun v => infinitePlace_eq h2 hc v w) (a : K)
    have hn : 0 ≤ ‖ι a‖ := norm_nonneg _
    simp only [Function.comp]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) s)
      (Real.rpow_le_rpow (by linarith) (by linarith) hs0.le)
end GlobalTheory.CompanionTheory.KMajSum
