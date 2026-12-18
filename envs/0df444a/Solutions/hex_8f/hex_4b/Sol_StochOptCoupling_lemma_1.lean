-- Prove2me | solution 1 for StochOptCoupling.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:02:43.095428+00:00
-- url     : https://prove2.me/submissions/f0cce942-888e-482d-bc9e-4531558349ec

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_68.hex_62.Def_StochOptCoupling_StochOpt


open MeasureTheory Filter Topology TopologicalSpace
open scoped Pointwise

namespace StochOptCoupling

section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

lemma IsTestCone.measurable_of_mem [PseudoMetrizableSpace X] [OpensMeasurableSpace X]
    {C : Set (X → ℝ)} (hC : IsTestCone C) {g : X → ℝ} (hg : g ∈ C) : Measurable g := by
  obtain ⟨u, hu, -, hlim⟩ := hC.approx_above g hg
  exact measurable_of_tendsto_metrizable (fun n => (hu n).2.measurable) (tendsto_pi_nhds.2 hlim)

lemma IsTestCone.integrable_of_mem [PseudoMetrizableSpace X] [OpensMeasurableSpace X]
    {C : Set (X → ℝ)} (hC : IsTestCone C) {g : X → ℝ} (hg : g ∈ C) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable g μ := by
  obtain ⟨B, hB⟩ := (hC.bddUSC g hg).2
  exact Integrable.of_bound (hC.measurable_of_mem hg).aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)

lemma integrable_of_continuous [CompactSpace X] [OpensMeasurableSpace X] {f : X → ℝ}
    (hf : Continuous f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The integral of a member of a test cone is the limit of the integrals of its continuous
approximations from above. -/
lemma IsTestCone.tendsto_integral_approx [CompactSpace X] [PseudoMetrizableSpace X]
    [OpensMeasurableSpace X]
    {C : Set (X → ℝ)} (hC : IsTestCone C) {g : X → ℝ} (hg : g ∈ C) {u : ℕ → X → ℝ}
    (hu : ∀ n, u n ∈ C ∧ Continuous (u n)) (hanti : Antitone u)
    (hlim : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (g x))) (μ : Measure X) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  obtain ⟨B, hB⟩ := (hC.bddUSC g hg).2
  obtain ⟨B0, hB0⟩ := (isCompact_univ.image (hu 0).2.abs).isBounded.bddAbove
  refine tendsto_integral_of_dominated_convergence (fun _ => B0 + B)
    (fun n => (hu n).2.aestronglyMeasurable) (integrable_const _) (fun n => ?_)
    (Eventually.of_forall hlim)
  refine Eventually.of_forall fun x => ?_
  have h1 : g x ≤ u n x := Antitone.le_of_tendsto (fun a b hab => hanti hab x) (hlim x) n
  have h2 : u n x ≤ u 0 x := hanti (Nat.zero_le n) x
  have h3 : |u 0 x| ≤ B0 := hB0 ⟨x, Set.mem_univ _, rfl⟩
  have h4 := hB x
  rw [abs_le] at h3 h4
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- To check `ν ⪯_C μ` it suffices to test continuous members of `C`. -/
lemma stochLE_of_continuous [CompactSpace X] [PseudoMetrizableSpace X] [OpensMeasurableSpace X]
    {C : Set (X → ℝ)} (hC : IsTestCone C) {ν μ : Measure X} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] (h : ∀ g ∈ C, Continuous g → ∫ x, g x ∂ν ≤ ∫ x, g x ∂μ) :
    StochLE C ν μ := by
  intro g hg
  obtain ⟨u, hu, hanti, hlim⟩ := hC.approx_above g hg
  exact le_of_tendsto_of_tendsto' (hC.tendsto_integral_approx hg hu hanti hlim ν)
    (hC.tendsto_integral_approx hg hu hanti hlim μ) fun n => h _ (hu n).1 (hu n).2

end

/-- Generic: an infimum of a family of feasible values is sublinear. -/
lemma sInf_sublinear {E : Type*} [AddCommGroup E] [Module ℝ E] (S : E → Set ℝ)
    (hne : ∀ F, (S F).Nonempty) (hbdd : ∀ F, BddBelow (S F))
    (hadd : ∀ F G a b, a ∈ S F → b ∈ S G → a + b ∈ S (F + G))
    (hsmul : ∀ c : ℝ, 0 < c → ∀ F a, a ∈ S F → c * a ∈ S (c • F))
    (hsmul' : ∀ c : ℝ, 0 < c → ∀ F a, a ∈ S (c • F) → a / c ∈ S F) :
    (∀ c : ℝ, 0 < c → ∀ F, sInf (S (c • F)) = c * sInf (S F)) ∧
    (∀ F G, sInf (S (F + G)) ≤ sInf (S F) + sInf (S G)) := by
  constructor
  · intro c hc F
    have : S (c • F) = c • S F := by
      ext a
      rw [Set.mem_smul_set]
      constructor
      · intro ha
        exact ⟨a / c, hsmul' c hc F a ha, by simp [smul_eq_mul]; field_simp⟩
      · rintro ⟨b, hb, rfl⟩
        exact hsmul c hc F b hb
    rw [this, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]
  · intro F G
    have h1 : ∀ b ∈ S G, sInf (S (F + G)) - b ≤ sInf (S F) := by
      intro b hb
      refine le_csInf (hne F) fun a ha => ?_
      have := csInf_le (hbdd (F + G)) (hadd F G a b ha hb)
      linarith
    have h2 : sInf (S (F + G)) - sInf (S F) ≤ sInf (S G) := by
      refine le_csInf (hne G) fun b hb => ?_
      have := h1 b hb
      linarith
    linarith

/-- Generic: the functional `c • D ↦ c * N D` on the span of `D` is dominated by a sublinear `N`
with `N 0 ≥ 0`. -/
lemma mkSpan_le {E : Type*} [AddCommGroup E] [Module ℝ E] (N : E → ℝ)
    (N_hom : ∀ c : ℝ, 0 < c → ∀ F, N (c • F) = c * N F)
    (N_add : ∀ F G, N (F + G) ≤ N F + N G) (N_zero : 0 ≤ N 0) (D : E) (c : ℝ) :
    c * N D ≤ N (c • D) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have h1 : N 0 ≤ N D + N (-D) := by simpa using N_add D (-D)
    have h2 : c • D = (-c) • (-D) := by simp
    rw [h2, N_hom (-c) (by linarith)]
    nlinarith
  · simpa using N_zero
  · rw [N_hom c hc]

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

/-- **Lemma 1.** A countable family of continuous members of `C` approximates every `g ∈ C`
from above pointwise. -/
theorem lemma_1' {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (C : Set (X → ℝ)) (hC : IsTestCone C) :
    ∃ Ĉ : Set (X → ℝ), Ĉ.Countable ∧ (∀ h ∈ Ĉ, h ∈ C ∧ Continuous h) ∧
      ∀ g ∈ C, ∃ u : ℕ → X → ℝ, (∀ n, u n ∈ Ĉ) ∧ (∀ n, g ≤ u n) ∧
        ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (g x)) := by
  letI := pseudoMetrizableSpacePseudoMetric X
  let S : Set C(X, ℝ) := {k | (k : X → ℝ) ∈ C}
  obtain ⟨T, hTS, hTc, hST⟩ := (IsSeparable.of_separableSpace S).exists_countable_dense_subset
  refine ⟨(fun k : C(X, ℝ) => (k : X → ℝ)) '' T, hTc.image _, ?_, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact ⟨hTS hk, k.continuous⟩
  · intro g hg
    obtain ⟨a, ha, hanti, hlim⟩ := hC.approx_above g hg
    have hga : ∀ n y, g y ≤ a n y := fun n y =>
      (show Antitone fun n => a n y from fun i j hij => hanti hij y).le_of_tendsto (hlim y) n
    have key : ∀ n : ℕ, ∃ t ∈ T, ∀ y, a n y + 1 / ((n : ℝ) + 1) < t y ∧
        t y < a n y + 3 * (1 / ((n : ℝ) + 1)) := by
      intro n
      set r : ℝ := 1 / ((n : ℝ) + 1) with hr
      have hrpos : 0 < r := by positivity
      let b : C(X, ℝ) := ⟨fun y => a n y + 2 * r, (ha n).2.add continuous_const⟩
      have hbS : b ∈ S := hC.add_mem _ (ha n).1 _ (hC.const_mem (2 * r))
      obtain ⟨t, htT, hdist⟩ := Metric.mem_closure_iff.1 (hST hbS) r hrpos
      refine ⟨t, htT, fun y => ?_⟩
      have hpt : |b y - t y| < r :=
        (ContinuousMap.dist_apply_le_dist (f := b) (g := t) y).trans_lt hdist
      rw [abs_lt] at hpt
      change -r < a n y + 2 * r - t y ∧ a n y + 2 * r - t y < r at hpt
      constructor <;> linarith [hpt.1, hpt.2]
    choose t htT ht using key
    refine ⟨fun n => (t n : X → ℝ), fun n => ⟨t n, htT n, rfl⟩, fun n y => ?_, fun y => ?_⟩
    · have := (ht n y).1
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith [hga n y]
    · have hu : Tendsto (fun n : ℕ => a n y + 3 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (g y)) := by
        have := (hlim y).add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 3)
        simpa using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun n => ?_)
        (fun n => (ht n y).2.le)
      have := (ht n y).1
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith [hga n y]

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology StochOptCoupling

theorem solution {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (C : Set (X → ℝ)) (hC : IsTestCone C) :
    ∃ Ĉ : Set (X → ℝ), Ĉ.Countable ∧ (∀ h ∈ Ĉ, h ∈ C ∧ Continuous h) ∧
      ∀ g ∈ C, ∃ u : ℕ → X → ℝ, (∀ n, u n ∈ Ĉ) ∧ (∀ n, g ≤ u n) ∧
        ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (g x)) :=
  StochOptCoupling.lemma_1' C hC
