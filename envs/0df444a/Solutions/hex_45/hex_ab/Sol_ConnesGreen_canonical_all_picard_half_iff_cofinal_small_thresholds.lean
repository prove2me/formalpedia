-- Prove2me | solution 1 for ConnesGreen.canonical_all_picard_half_iff_cofinal_small_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @waitingintime
-- created : 2026-10-09T04:51:32.83371+00:00
-- url     : https://prove2.me/submissions/0c26da71-b9f6-4677-965b-2ad9591de51c

import Definitions.hex_cd.hex_a5.Def_ConnesGreen_sharp_certificate_threshold
import Theorems.hex_56.hex_82.Thm_ConnesGreen_canonical_selected_form_ge_overlap_shift
import Theorems.hex_7a.hex_c3.Thm_ConnesGreen_testVectorFamily_dense
import Theorems.hex_4f.hex_e9.Thm_ConnesGreen_actual_physical_test_norm
import Theorems.hex_82.hex_46.Thm_ConnesGreen_canonical_actor_test_norms_window_independent
import Theorems.hex_64.hex_cc.Thm_ConnesGreen_canonical_threshold_window_mono
import Theorems.hex_1b.hex_c2.Thm_ConnesGreen_canonical_picard_half_iff_threshold_zero
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ContinuousLinearMap Set Filter
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
open WeilDefect WeilDefect.ConnesNative ConnesGreen WeilDefect.MarkerStability
namespace ConnesGreen
theorem arithmeticOverlapShift_nonnegative (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ arithmeticOverlapShift R := by
  have hs : 0 ≤ Real.sinh R-R := sub_nonneg.mpr (Real.self_le_sinh_iff.mpr hR)
  unfold arithmeticOverlapShift primeOverlapEnergyCost
  apply add_nonneg (add_nonneg (by positivity) (le_min (by positivity) (by positivity)))
  exact Finset.sum_nonneg (fun n hn => by positivity)
private theorem score_le_of_bound (t : ℝ) (ht : 0 < t) (S : Finset CriticalZeros)
    (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ x : Physical t, -a * ‖x‖ ^ 2 ≤
      ‖(canonicalPositiveSynthesis t ht).adjoint x‖ ^ 2 -
        ‖(canonicalSelectedSynthesis t ht S).adjoint x‖ ^ 2) (x : Physical t) :
    (‖(canonicalSelectedSynthesis t ht S).adjoint x‖ ^ 2 -
      ‖(canonicalPositiveSynthesis t ht).adjoint x‖ ^ 2) / ‖x‖ ^ 2 ≤ a := by
  by_cases hx : x = 0
  · simpa [hx] using ha
  · apply (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mpr
    have hb := h x
    linarith
private theorem scores_bdd (t : ℝ) (ht : 0 < t) (S : Finset CriticalZeros) :
    BddAbove (Set.range (fun x : Physical t =>
      (‖(canonicalSelectedSynthesis t ht S).adjoint x‖ ^ 2 -
        ‖(canonicalPositiveSynthesis t ht).adjoint x‖ ^ 2) / ‖x‖ ^ 2)) := by
  refine ⟨arithmeticOverlapShift t, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact score_le_of_bound t ht S _ (arithmeticOverlapShift_nonnegative t ht.le)
    (fun x => by simpa only using
      canonical_selected_form_ge_overlap_shift t t ht le_rfl S x) x
theorem canonicalCertificateThreshold_nonnegative (t : ℝ) (ht : 0 < t)
    (S : Finset CriticalZeros) : 0 ≤ canonicalCertificateThreshold t ht S := by
  apply le_csSup (scores_bdd t ht S)
  exact ⟨0, by simp⟩
theorem canonical_selected_form_ge_sharp_threshold (t : ℝ) (ht : 0 < t)
    (S : Finset CriticalZeros) (x : Physical t) :
    -canonicalCertificateThreshold t ht S * ‖x‖ ^ 2 ≤
      ‖(canonicalPositiveSynthesis t ht).adjoint x‖ ^ 2 -
        ‖(canonicalSelectedSynthesis t ht S).adjoint x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · have hs := le_csSup (scores_bdd t ht S) (Set.mem_range_self x)
    have hb := (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mp hs
    change _ ≤ canonicalCertificateThreshold t ht S * ‖x‖ ^ 2 at hb
    linarith
theorem canonical_threshold_le_iff_supported_tests (t : ℝ) (ht : 0 < t)
    (S : Finset CriticalZeros) (a : ℝ) (ha : 0 ≤ a) :
    canonicalCertificateThreshold t ht S ≤ a ↔
    ∀ g : ℝ → ℂ, SupportedTest t g →
      -a * physicalTestEnergy g ≤
        ‖(canonicalPositiveSynthesis t ht).adjoint (sourceEmbed t (problemOneL g))‖ ^ 2 -
          ‖(canonicalSelectedSynthesis t ht S).adjoint (sourceEmbed t (problemOneL g))‖ ^ 2 := by
  constructor
  · intro h g hg
    have hs := canonical_selected_form_ge_sharp_threshold t ht S
      (sourceEmbed t (problemOneL g))
    have he := actual_physical_test_norm t ht g hg
    change ‖sourceEmbed t (problemOneL g)‖ ^ 2 = physicalTestEnergy g at he
    have hm := mul_le_mul_of_nonneg_right h (sq_nonneg ‖sourceEmbed t (problemOneL g)‖)
    rw [← he]
    linarith
  · intro h
    have hb (x : Physical t) : -a * ‖x‖ ^ 2 ≤
        ‖(canonicalPositiveSynthesis t ht).adjoint x‖ ^ 2 -
          ‖(canonicalSelectedSynthesis t ht S).adjoint x‖ ^ 2 := by
      refine (testVectorFamily_dense t ht).induction_on (p := fun x =>
        -a * ‖x‖ ^ 2 ≤ ‖(canonicalPositiveSynthesis t ht).adjoint x‖ ^ 2 -
          ‖(canonicalSelectedSynthesis t ht S).adjoint x‖ ^ 2) x ?_ ?_
      · exact isClosed_le (continuous_const.mul (continuous_norm.pow 2))
          (((canonicalPositiveSynthesis t ht).adjoint.continuous.norm.pow 2).sub
            ((canonicalSelectedSynthesis t ht S).adjoint.continuous.norm.pow 2))
      · intro g
        have he := actual_physical_test_norm t ht g.1 g.2
        change ‖sourceEmbed t (problemOneL g.1)‖ ^ 2 = physicalTestEnergy g.1 at he
        change -a * ‖sourceEmbed t (problemOneL g.1)‖ ^ 2 ≤ _
        rw [he]
        exact h g.1 g.2
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x, rfl⟩
    by_cases hx : x = 0
    · simpa [hx] using ha
    · apply (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mpr
      have h := hb x
      linarith
end ConnesGreen
namespace ConnesGreen
theorem canonical_all_thresholds_zero_iff_cofinal_small_thresholds
    (S : Finset CriticalZeros) :
    (∀ t : ℝ, ∀ ht : 0 < t, canonicalCertificateThreshold t ht S = 0) ↔
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ,
      ∃ T : ℝ, ∃ hT : 0 < T, B < T ∧ canonicalCertificateThreshold T hT S < ε) := by
  constructor
  · intro h ε hε B
    let T := max B 0 + 1
    have hT : 0 < T := by dsimp [T]; linarith [le_max_right B 0]
    refine ⟨T, hT, ?_, ?_⟩
    · dsimp [T]
      linarith [le_max_left B 0]
    · simpa [h T hT] using hε
  · intro h t ht
    apply le_antisymm _ (canonicalCertificateThreshold_nonnegative t ht S)
    by_contra hn
    have hp : 0 < canonicalCertificateThreshold t ht S := lt_of_not_ge hn
    obtain ⟨T, hT, htT, hsmall⟩ := h _ (half_pos hp) t
    have hm := canonical_threshold_window_mono t T ht hT htT.le S
    linarith
end ConnesGreen
theorem solution
    (S : Finset CriticalZeros) :
    (∀ t : ℝ, ∀ ht : 0 < t,
      ((1 / 2 : ℝ) • (1 : ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ) →L[ℂ]
        ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ)) ≤ canonicalPicardMarker t ht S)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ,
      ∃ T : ℝ, ∃ hT : 0 < T, B < T ∧ canonicalCertificateThreshold T hT S < ε) := by
  rw [← canonical_all_thresholds_zero_iff_cofinal_small_thresholds]
  exact forall_congr' fun t => forall_congr' fun ht =>
    canonical_picard_half_iff_threshold_zero t ht S
