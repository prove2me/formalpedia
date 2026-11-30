-- Prove2me | solution 1 for ListReplicableBias.LowerBound.lemma_5_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:31:14.386027+00:00
-- url     : https://prove2.me/submissions/31518195-b2ee-461d-b322-9de7e1a46316

import Mathlib
import Definitions.hex_a7.hex_69.Def_ListReplicableBias_LowerBound_ListReplicability
import Theorems.hex_d9.hex_09.Thm_ListReplicableBias_LowerBound_theorem_5_2
import Theorems.hex_65.hex_4e.Thm_ListReplicableBias_LowerBound_lemma_5_6
import Theorems.hex_f0.hex_9f.Thm_ListReplicableBias_LowerBound_averaging
import Theorems.hex_03.hex_cb.Thm_ListReplicableBias_LowerBound_lemma_5_9
import Theorems.hex_ff.hex_63.Thm_ListReplicableBias_LowerBound_transcriptLaw_isProbabilityMeasure
import Theorems.hex_48.hex_b3.Thm_ListReplicableBias_LowerBound_measurableSet_outputEvent
import Theorems.hex_6b.hex_58.Thm_ListReplicableBias_LowerBound_measurableSet_some_image

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace LRB510Aux

lemma arith (d : ℕ) (N ε r c : ℝ) (hε : 0 < ε) (hr : 0 < r) (hr2 : r ≤ 2 * ε)
    (hc : (1 + r / (6 * ε)) ^ d ≤ c)
    (h : c * (1 / (2 * ((d : ℝ) + 1))) ^ 2 * Real.exp (-((16 / 3 : ℝ) * N * r ^ 2)) ≤ 1) :
    (d : ℝ) * r / (10 * ε) - 2 * Real.log (2 * ((d : ℝ) + 1)) ≤ (16 / 3 : ℝ) * N * r ^ 2 := by
  set x := r / (6 * ε) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 3 := by
    rw [hx, div_le_iff₀ (by positivity)]; linarith
  set X := (16 / 3 : ℝ) * N * r ^ 2
  have hdpos : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
  set α := 1 / (2 * ((d : ℝ) + 1)) with hα
  have hα0 : 0 < α := by positivity
  have hM0 : 0 < (1 + x) ^ d := by positivity
  have h2 : (1 + x) ^ d * α ^ 2 * Real.exp (-X) ≤ 1 := by
    refine le_trans ?_ h
    gcongr
  have hlog : Real.log ((1 + x) ^ d * α ^ 2 * Real.exp (-X)) ≤ 0 :=
    Real.log_nonpos (by positivity) h2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_exp, hα, one_div, Real.log_inv] at hlog
  have hl1 : 3 * x / 4 ≤ Real.log (1 + x) := by
    have := Real.one_sub_inv_le_log_of_pos (x := 1 + x) (by linarith)
    have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    rw [e] at this
    refine le_trans ?_ this
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hdx : (d : ℝ) * r / (10 * ε) = (6 / 10) * ((d : ℝ) * x) := by
    rw [hx]; field_simp
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have : (d : ℝ) * (3 * x / 4) ≤ (d : ℝ) * Real.log (1 + x) := mul_le_mul_of_nonneg_left hl1 hd0
  push_cast at hlog
  nlinarith

end LRB510Aux

open ListReplicableBias.LowerBound in
theorem solution {d N : ℕ} (A : SamplingAlgorithm d N) (ε δ r : ℝ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 8)) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 8))
    (hA : IsListReplicable A (d + 1) ε δ) (hr : r ∈ Set.Ioc (0 : ℝ) (2 * ε)) :
    (d : ℝ) * r / (10 * ε) - 2 * Real.log (2 * ((d : ℝ) + 1)) ≤
      (16 / 3 : ℝ) * (N : ℝ) * r ^ 2 := by
  obtain ⟨hε0, hε1⟩ := hε
  obtain ⟨hr0, hr2⟩ := hr
  -- the central region sits inside [1/4,3/4]^d ⊆ [0,1]^d
  have hreg14 : ∀ p ∈ region d ε, p ∈ cube d (1 / 4) (3 / 4) := by
    intro p hp i
    obtain ⟨h1, h2⟩ := hp i
    constructor <;> linarith
  have hreg01 : ∀ p ∈ region d ε, p ∈ cube d 0 1 := by
    intro p hp i
    obtain ⟨h1, h2⟩ := hp i
    constructor <;> linarith
  -- selection of a frequent accurate output
  have hsel : ∀ p ∈ cube d 0 1, ∃ y : Fin d → ℝ, ‖y - p‖ ≤ ε ∧
      1 / (2 * ((d : ℝ) + 1)) ≤ outputProb A p {some y} := by
    intro p hp
    obtain ⟨L, -, -, hLacc, -, y, hyL, h1, h2, h3⟩ := averaging A ε δ hε0 hδ hA p hp
    exact ⟨y, hLacc y hyL, le_trans h3 (le_trans h2 h1)⟩
  classical
  let χ : (Fin d → ℝ) → (Fin d → ℝ) := fun p =>
    if h : p ∈ cube d 0 1 then Classical.choose (hsel p h) else p
  have hχacc : ∀ p ∈ region d ε, ‖χ p - p‖ ≤ ε := by
    intro p hp
    have h01 := hreg01 p hp
    simp only [χ, dif_pos h01]
    exact (Classical.choose_spec (hsel p h01)).1
  have hχprob : ∀ p ∈ region d ε,
      1 / (2 * ((d : ℝ) + 1)) ≤ outputProb A p {some (χ p)} := by
    intro p hp
    have h01 := hreg01 p hp
    simp only [χ, dif_pos h01]
    exact (Classical.choose_spec (hsel p h01)).2
  have hsp : IsSpernerKKMColoring (1 / 2 - 2 * ε) (1 / 2 + 2 * ε) χ :=
    lemma_5_9 ε ⟨hε0, hε1⟩ χ hχacc
  have hab : (1 / 2 - 2 * ε : ℝ) < 1 / 2 + 2 * ε := by linarith
  have hrs : r ≤ ((1 / 2 + 2 * ε) - (1 / 2 - 2 * ε)) / 2 := by linarith
  obtain ⟨p0, hp0, T, hT, hinj, hcard⟩ :=
    theorem_5_2 (1 / 2 - 2 * ε) (1 / 2 + 2 * ε) r χ hab hsp hr0 hrs
  have hsimp : (1 + (2 / 3 : ℝ) * (r / ((1 / 2 + 2 * ε) - (1 / 2 - 2 * ε)))) =
      1 + r / (6 * ε) := by field_simp; ring
  rw [hsimp] at hcard
  have hp0reg : p0 ∈ region d ε := hp0
  have hp014 := hreg14 p0 hp0reg
  have hp001 := hreg01 p0 hp0reg
  have := transcriptLaw_isProbabilityMeasure A p0 hp001
  -- events
  let E : (Fin d → ℝ) → Set (A.Ω × (Fin N → Bool)) := fun y =>
    {z | A.out z.1 z.2 ∈ ({some y} : Set (Option (Fin d → ℝ)))}
  have hEmeas : ∀ y, MeasurableSet (E y) := by
    intro y
    apply measurableSet_outputEvent
    have := measurableSet_some_image ({y} : Set (Fin d → ℝ)) (measurableSet_singleton y)
    simpa [Set.image_singleton] using this
  set α : ℝ := 1 / (2 * ((d : ℝ) + 1)) with hα
  set X : ℝ := (16 / 3 : ℝ) * (N : ℝ) * r ^ 2 with hX
  have hα0 : 0 ≤ α := by positivity
  have hlow : ∀ q ∈ T, α ^ 2 * Real.exp (-X) ≤ (transcriptLaw A p0 (E (χ q))).toReal := by
    intro q hq
    obtain ⟨hqreg, hqball⟩ := hT q hq
    have hq01 := hreg01 q hqreg
    have h56 := (lemma_5_6 A p0 q hp014 hq01 (E (χ q)) (hEmeas _)).2 r (le_of_lt hqball)
    have hQ : α ≤ (transcriptLaw A q (E (χ q))).toReal := hχprob q hqreg
    have : α ^ 2 ≤ (transcriptLaw A q (E (χ q))).toReal ^ 2 := by gcongr
    calc α ^ 2 * Real.exp (-X) ≤ (transcriptLaw A q (E (χ q))).toReal ^ 2 * Real.exp (-X) := by
          gcongr
      _ ≤ _ := h56
  have hsum : ∑ q ∈ T, (transcriptLaw A p0 (E (χ q))).toReal ≤ 1 := by
    rw [← ENNReal.toReal_sum (fun q _ => measure_ne_top _ _)]
    have hdisj : Set.PairwiseDisjoint (↑T) (fun q => E (χ q)) := by
      intro q hq q' hq' hne
      rw [Function.onFun, Set.disjoint_left]
      intro z hz hz'
      simp only [E, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hz hz'
      rw [hz] at hz'
      exact hne (hinj hq hq' (Option.some_injective _ hz'))
    rw [← measure_biUnion_finset hdisj (fun q _ => hEmeas _)]
    have : transcriptLaw A p0 (⋃ q ∈ T, E (χ q)) ≤ 1 := prob_le_one
    have hne : transcriptLaw A p0 (⋃ q ∈ T, E (χ q)) ≠ ∞ := measure_ne_top _ _
    calc (transcriptLaw A p0 (⋃ q ∈ T, E (χ q))).toReal ≤ (1 : ℝ≥0∞).toReal :=
          ENNReal.toReal_mono ENNReal.one_ne_top this
      _ = 1 := by simp
  have htot : (T.card : ℝ) * α ^ 2 * Real.exp (-X) ≤ 1 := by
    calc (T.card : ℝ) * α ^ 2 * Real.exp (-X) = ∑ q ∈ T, α ^ 2 * Real.exp (-X) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ q ∈ T, (transcriptLaw A p0 (E (χ q))).toReal := Finset.sum_le_sum hlow
      _ ≤ 1 := hsum
  exact LRB510Aux.arith d N ε r T.card hε0 hr0 hr2 hcard htot
