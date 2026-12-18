-- Prove2me | solution 1 for StochOptCoupling.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:59:45.295481+00:00
-- url     : https://prove2.me/submissions/59054325-756c-4f43-8ea4-50bd58cd5fcc

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_68.hex_62.Def_StochOptCoupling_StochOpt
import Definitions.hex_3b.hex_bf.Def_StochOptCoupling_BlackwellPairs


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


open MeasureTheory

namespace StochOptCoupling

theorem exists_prob_of_sublinear {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (N : C(Y, ℝ) → ℝ)
    (N_hom : ∀ c : ℝ, 0 < c → ∀ F, N (c • F) = c * N F)
    (N_add : ∀ F G, N (F + G) ≤ N F + N G)
    (N_nonpos : ∀ F : C(Y, ℝ), (∀ y, F y ≤ 0) → N F ≤ 0)
    (N_one : N 1 ≤ 1) (N_neg_one : N (-1) ≤ -1)
    (ℓ : C(Y, ℝ) →ₗ.[ℝ] ℝ) (hℓ : ∀ F : ℓ.domain, ℓ F ≤ N F) :
    ∃ π : Measure Y, IsProbabilityMeasure π ∧ (∀ F : C(Y, ℝ), ∫ y, F y ∂π ≤ N F) ∧
      ∀ F : ℓ.domain, ∫ y, (F : C(Y, ℝ)) y ∂π = ℓ F := by
  obtain ⟨g, hgext, hgN⟩ := exists_extension_of_le_sublinear ℓ N N_hom N_add hℓ
  have hmono : ∀ F G : C(Y, ℝ), F ≤ G → g F ≤ g G := by
    intro F G hFG
    have : g (F - G) ≤ 0 :=
      (hgN _).trans (N_nonpos _ (fun y => by simpa using sub_nonpos.2 (hFG y)))
    simpa [map_sub, sub_nonpos] using this
  let Λ : CompactlySupportedContinuousMap Y ℝ →ₚ[ℝ] ℝ :=
  { toFun f := g f.toContinuousMap
    map_add' f f' := by
      rw [← map_add]; rfl
    map_smul' c f := by
      rw [← map_smul]; rfl
    monotone' f f' hff' := hmono _ _ hff' }
  let π := RealRMK.rieszMeasure Λ
  have hint : ∀ F : C(Y, ℝ), ∫ y, F y ∂π = g F := by
    intro F
    exact RealRMK.integral_rieszMeasure Λ ⟨F, HasCompactSupport.of_compactSpace _⟩
  have hg1 : g 1 = 1 := by
    have h1 : g 1 ≤ 1 := (hgN 1).trans N_one
    have h2 : g (-1) ≤ -1 := (hgN _).trans N_neg_one
    rw [map_neg] at h2
    linarith
  have hprob : IsProbabilityMeasure π := by
    constructor
    have := hint 1
    simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one, hg1] at this
    rw [Measure.real] at this
    have hfin : π Set.univ ≠ ⊤ := measure_ne_top π _
    rw [← ENNReal.ofReal_toReal hfin, this, ENNReal.ofReal_one]
  refine ⟨π, hprob, fun F => (hint F).trans_le (hgN F), fun F => (hint F).trans (hgext F)⟩

end StochOptCoupling


open MeasureTheory Filter Topology TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace StochOptCoupling

/-- If `∫ f φ dμ ≤ 0` for every nonnegative bounded continuous `f`, then `φ ≤ 0` a.e. -/
lemma ae_nonpos_of_forall_integral_mul_nonpos {X : Type*} [TopologicalSpace X]
    [PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {φ : X → ℝ} (hφm : Measurable φ) (hφ : Integrable φ μ)
    (h : ∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) → ∫ x, f x * φ x ∂μ ≤ 0) : ∀ᵐ x ∂μ, φ x ≤ 0 := by
  -- Step 1: closed sets
  have hclosed : ∀ K : Set X, IsClosed K → ∫ x in K, φ x ∂μ ≤ 0 := by
    intro K hK
    let f : ℕ → X →ᵇ ℝ := fun n => ⟨⟨fun x => (hK.apprSeq n x : ℝ),
      Continuous.comp' NNReal.continuous_coe (hK.apprSeq n).continuous⟩,
      (hK.apprSeq n).map_bounded'⟩
    have hf : ∀ n x, f n x = (hK.apprSeq n x : ℝ) := fun n x => rfl
    have hlim : Tendsto (fun n => ∫ x, f n x * φ x ∂μ) atTop
        (𝓝 (∫ x, K.indicator (fun _ => (1 : ℝ)) x * φ x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => |φ x|)
        (fun n => ((f n).continuous.measurable.mul hφm).aestronglyMeasurable) hφ.abs
        (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
      · rw [hf, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have : ((hK.apprSeq n x : ℝ≥0) : ℝ) ≤ 1 := by
          exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hK n x
        nlinarith [abs_nonneg (φ x)]
      · have h1 := tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hK) x
        have h2 := (NNReal.continuous_coe.tendsto _).comp h1
        have e : ((K.indicator (fun _ => (1 : ℝ≥0)) x : ℝ≥0) : ℝ) =
            K.indicator (fun _ => (1 : ℝ)) x := by
          by_cases hx : x ∈ K <;> simp [hx]
        rw [← e]
        exact Tendsto.mul_const _ h2
    have hle : ∫ x, K.indicator (fun _ => (1 : ℝ)) x * φ x ∂μ ≤ 0 :=
      le_of_tendsto' hlim fun n => h (f n) fun x => by rw [hf]; positivity
    have heq : (fun x => K.indicator (fun _ => (1 : ℝ)) x * φ x) = K.indicator φ := by
      ext x; by_cases hx : x ∈ K <;> simp [hx]
    rwa [heq, integral_indicator hK.measurableSet] at hle
  -- Step 2: contradiction via inner regularity
  have hA : ∀ n : ℕ, μ {x | 1 / ((n : ℝ) + 1) < φ x} = 0 := by
    intro n
    by_contra hn
    have hAm : MeasurableSet {x | 1 / ((n : ℝ) + 1) < φ x} :=
      measurableSet_lt measurable_const hφm
    obtain ⟨K, hKA, hKc, hKlt⟩ := hAm.exists_isClosed_lt_add (measure_ne_top μ _) hn
    have hK0 : μ K ≠ 0 := by
      intro h0
      rw [h0, zero_add] at hKlt
      exact lt_irrefl _ hKlt
    have h1 : 1 / ((n : ℝ) + 1) * μ.real K ≤ ∫ x in K, φ x ∂μ := by
      have := setIntegral_ge_of_const_le_real (μ := μ) (c := 1 / ((n : ℝ) + 1))
        hKc.measurableSet (measure_ne_top μ K) (fun x hx => (hKA hx).le) hφ.integrableOn
      linarith
    have h2 : 0 < μ.real K := by
      rw [Measure.real]
      exact ENNReal.toReal_pos hK0 (measure_ne_top μ K)
    have h3 := hclosed K hKc
    have h4 : 0 < 1 / ((n : ℝ) + 1) * μ.real K := by positivity
    linarith
  have hU : {x | 0 < φ x} = ⋃ n : ℕ, {x | 1 / ((n : ℝ) + 1) < φ x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact ⟨n, hn⟩
    · rintro ⟨n, hn⟩
      exact lt_trans (by positivity) hn
  rw [ae_iff]
  have : {x | ¬ φ x ≤ 0} = {x | 0 < φ x} := by ext x; simp
  rw [this, hU]
  exact measure_iUnion_null hA

end StochOptCoupling


open MeasureTheory Filter Topology TopologicalSpace

namespace StochOptCoupling

/-- Integral of a function of the second coordinate against a measure on `X × X`. -/
lemma integral_comp_snd_sub_fst {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {g : X → ℝ} (hg : Continuous g) (π : Measure (X × X)) [IsFiniteMeasure π] :
    ∫ p, (g p.2 - g p.1) ∂π = ∫ x, g x ∂(π.map Prod.snd) - ∫ x, g x ∂(π.map Prod.fst) := by
  rw [integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable,
    integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable]
  exact integral_sub (integrable_of_continuous (hg.comp continuous_snd) π)
    (integrable_of_continuous (hg.comp continuous_fst) π)

/-- **Separation lemma.** If a continuous `k` is monotone for `⪯_C` (i.e. `ν ⪯_C μ` implies
`∫ k dν ≤ ∫ k dμ`), then `k ∈ C`. -/
theorem mem_of_forall_stochLE {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {C : Set (X → ℝ)} (hC : IsTestCone C) {k : X → ℝ}
    (hk : Continuous k)
    (h : ∀ μ ν : ProbabilityMeasure X, StochLE C (ν : Measure X) (μ : Measure X) →
      ∫ x, k x ∂(ν : Measure X) ≤ ∫ x, k x ∂(μ : Measure X)) : k ∈ C := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · have : k = fun _ => 0 := funext fun x => isEmptyElim x
    rw [this]; exact hC.const_mem 0
  have h0 : (0 : X → ℝ) ∈ C := hC.const_mem 0
  let S : C(X × X, ℝ) → Set ℝ := fun F =>
    {c | ∃ g ∈ C, Continuous g ∧ ∀ p : X × X, F p ≤ c + g p.2 - g p.1}
  have hne : ∀ F, (S F).Nonempty := by
    intro F
    refine ⟨‖F‖, 0, h0, continuous_const, fun p => ?_⟩
    simp only [Pi.zero_apply, sub_zero, add_zero]
    exact (le_abs_self _).trans (F.norm_coe_le_norm p)
  have hlow : ∀ F, ∀ c ∈ S F, F (x0, x0) ≤ c := by
    rintro F c ⟨g, -, -, hg⟩
    simpa using hg (x0, x0)
  have hbdd : ∀ F, BddBelow (S F) := fun F => ⟨F (x0, x0), hlow F⟩
  have hadd : ∀ F G a b, a ∈ S F → b ∈ S G → a + b ∈ S (F + G) := by
    rintro F G a b ⟨g, hg, hgc, hFg⟩ ⟨g', hg', hgc', hGg⟩
    refine ⟨g + g', hC.add_mem g hg g' hg', hgc.add hgc', fun p => ?_⟩
    simp only [ContinuousMap.add_apply, Pi.add_apply]
    linarith [hFg p, hGg p]
  have hsmul : ∀ c : ℝ, 0 < c → ∀ F a, a ∈ S F → c * a ∈ S (c • F) := by
    rintro c hc F a ⟨g, hg, hgc, hFg⟩
    refine ⟨c • g, hC.smul_mem g hg c hc.le, hgc.const_smul c, fun p => ?_⟩
    simp only [ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hFg p]
  have hsmul' : ∀ c : ℝ, 0 < c → ∀ F a, a ∈ S (c • F) → a / c ∈ S F := by
    rintro c hc F a ⟨g, hg, hgc, hFg⟩
    refine ⟨c⁻¹ • g, hC.smul_mem g hg _ (inv_nonneg.2 hc.le), hgc.const_smul _, fun p => ?_⟩
    have h1 := hFg p
    simp only [ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
    have e : c⁻¹ * (a + g p.2 - g p.1) = a / c + c⁻¹ * g p.2 - c⁻¹ * g p.1 := by
      rw [div_eq_inv_mul]; ring
    linarith
  obtain ⟨N_hom, N_add⟩ := sInf_sublinear S hne hbdd hadd hsmul hsmul'
  let N : C(X × X, ℝ) → ℝ := fun F => sInf (S F)
  have N_nonpos : ∀ F : C(X × X, ℝ), (∀ y, F y ≤ 0) → N F ≤ 0 := by
    intro F hF
    refine csInf_le (hbdd F) ⟨0, h0, continuous_const, fun p => ?_⟩
    simpa using hF p
  have N_one : N 1 ≤ 1 := csInf_le (hbdd 1) ⟨0, h0, continuous_const, fun p => by simp⟩
  have N_neg_one : N (-1) ≤ -1 :=
    csInf_le (hbdd (-1)) ⟨0, h0, continuous_const, fun p => by simp⟩
  have N_zero : 0 ≤ N 0 := le_csInf (hne 0) fun c hc => by simpa using hlow 0 c hc
  have N_zero' : N 0 = 0 := le_antisymm (N_nonpos 0 fun _ => le_rfl) N_zero
  let D : C(X × X, ℝ) := ⟨fun p => k p.2 - k p.1, (hk.comp continuous_snd).sub
    (hk.comp continuous_fst)⟩
  have H : ∀ c : ℝ, c • D = 0 → (RingHom.id ℝ) c • N D = 0 := by
    intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · have : D = 0 := (smul_eq_zero.1 hc).resolve_left hc0
      simp [this, N_zero']
  let ℓ : C(X × X, ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' D (N D) H
  have hℓ : ∀ F : ℓ.domain, ℓ F ≤ N F := by
    rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have := LinearPMap.mkSpanSingleton'_apply D (N D) H c hz
    simp only [RingHom.id_apply, smul_eq_mul] at this
    rw [this]
    exact mkSpan_le N N_hom N_add N_zero D c
  obtain ⟨π, hπ, hle, heq⟩ :=
    exists_prob_of_sublinear N N_hom N_add N_nonpos N_one N_neg_one ℓ hℓ
  have hD : ∫ p, D p ∂π = N D := by
    have := heq ⟨D, Submodule.mem_span_singleton_self D⟩
    rw [this]
    exact LinearPMap.mkSpanSingleton'_apply_self D (N D) H _
  by_cases hND : N D ≤ 0
  · -- `k` is a uniform limit of members of `C`
    have key : ∀ n : ℕ, ∃ g, g ∈ C ∧ Continuous g ∧
        ∀ p : X × X, D p ≤ 1 / ((n : ℝ) + 1) + g p.2 - g p.1 := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨a, ⟨g, hg, hgc, hFg⟩, ha⟩ := exists_lt_of_csInf_lt (hne D) (hND.trans_lt hpos)
      exact ⟨g, hg, hgc, fun p => (hFg p).trans (by linarith)⟩
    choose g hg hgc hgD using key
    let u : ℕ → X → ℝ := fun n x => g n x + (k x0 - g n x0)
    refine hC.closed_cont u k (fun n => ⟨hC.add_mem _ (hg n) _ (hC.const_mem _),
      (hgc n).add continuous_const⟩) ?_
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop n0] with n hn x
    have h1 := hgD n (x0, x)
    have h2 := hgD n (x, x0)
    simp only [ContinuousMap.coe_mk, D] at h1 h2
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 / ((n0 : ℝ) + 1) := by
      gcongr
    rw [Real.dist_eq, abs_lt]
    simp only [u]
    constructor <;> linarith
  · exfalso
    push Not at hND
    let μ : ProbabilityMeasure X := ⟨π.map Prod.fst, Measure.isProbabilityMeasure_map
      measurable_fst.aemeasurable⟩
    let ν : ProbabilityMeasure X := ⟨π.map Prod.snd, Measure.isProbabilityMeasure_map
      measurable_snd.aemeasurable⟩
    have hle' : StochLE C (ν : Measure X) (μ : Measure X) := by
      refine stochLE_of_continuous hC fun g hg hgc => ?_
      let G : C(X × X, ℝ) := ⟨fun p => g p.2 - g p.1, (hgc.comp continuous_snd).sub
        (hgc.comp continuous_fst)⟩
      have h1 : ∫ p, G p ∂π ≤ 0 :=
        (hle G).trans (csInf_le (hbdd G) (show (0 : ℝ) ∈ S G from
          ⟨g, hg, hgc, fun p => by simp [G]⟩))
      have h2 := integral_comp_snd_sub_fst hgc π
      simp only [ContinuousMap.coe_mk, G] at h1
      change ∫ x, g x ∂(π.map Prod.snd) ≤ ∫ x, g x ∂(π.map Prod.fst)
      linarith
    have h1 := h μ ν hle'
    have h2 := integral_comp_snd_sub_fst hk π
    simp only [ContinuousMap.coe_mk, D] at hD
    change ∫ x, k x ∂(π.map Prod.snd) ≤ ∫ x, k x ∂(π.map Prod.fst) at h1
    linarith

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped BoundedContinuousFunction

namespace StochOptCoupling

/-- Running minimum of a sequence of functions. -/
noncomputable def runMin {X : Type*} (f : ℕ → X → ℝ) : ℕ → X → ℝ
  | 0 => f 0
  | n + 1 => fun y => min (runMin f n y) (f (n + 1) y)

lemma runMin_mem {X : Type*} {C : Set (X → ℝ)} (hmin : MinClosed C) {f : ℕ → X → ℝ}
    (hf : ∀ n, f n ∈ C) : ∀ n, runMin f n ∈ C
  | 0 => hf 0
  | n + 1 => hmin _ (runMin_mem hmin hf n) _ (hf (n + 1))

lemma runMin_antitone {X : Type*} (f : ℕ → X → ℝ) : Antitone (runMin f) :=
  antitone_nat_of_succ_le fun _ _ => min_le_left _ _

lemma runMin_le {X : Type*} (f : ℕ → X → ℝ) : ∀ n y, runMin f n y ≤ f n y
  | 0, _ => le_rfl
  | _ + 1, _ => min_le_right _ _

lemma le_runMin {X : Type*} (f : ℕ → X → ℝ) (y : X) (c : ℝ) (h : ∀ k, c ≤ f k y) :
    ∀ n, c ≤ runMin f n y
  | 0 => h 0
  | n + 1 => le_min (le_runMin f y c h n) (h (n + 1))

/-- Under min-closure, the infimum over `x` of the sections `G(x, ·)` of a continuous `G` with all
sections in `C` lies in `C` (taken over a dense sequence). -/
lemma iInf_sections_mem {X : Type*} [TopologicalSpace X] [CompactSpace X] [SeparableSpace X]
    [Nonempty X] {C : Set (X → ℝ)} (hC : IsTestCone C) (hmin : MinClosed C) (G : C(X × X, ℝ))
    (hG : ∀ x, (fun y => G (x, y)) ∈ C) :
    ∃ Gh : X → ℝ, Gh ∈ C ∧ (∀ x y, Gh y ≤ G (x, y)) ∧
      ∀ f : X → ℝ, (∀ x y, f y ≤ G (x, y)) → ∀ y, f y ≤ Gh y := by
  obtain ⟨u, hu⟩ := exists_dense_seq X
  let f : ℕ → X → ℝ := fun k y => G (u k, y)
  have hbdd : ∀ y, BddBelow (Set.range fun k => f k y) :=
    fun y => ⟨-‖G‖, by
      rintro _ ⟨k, rfl⟩
      exact neg_le_of_abs_le ((Real.norm_eq_abs _).symm ▸ G.norm_coe_le_norm _)⟩
  let Gh : X → ℝ := fun y => ⨅ k, f k y
  have hlim : ∀ y, Tendsto (fun n => runMin f n y) atTop (𝓝 (Gh y)) := by
    intro y
    have hanti : Antitone fun n => runMin f n y := fun a b hab => runMin_antitone f hab y
    have hb : BddBelow (Set.range fun n => runMin f n y) := by
      obtain ⟨c, hc⟩ := hbdd y
      exact ⟨c, by rintro _ ⟨n, rfl⟩; exact le_runMin f y c (fun k => hc ⟨k, rfl⟩) n⟩
    have := tendsto_atTop_ciInf hanti hb
    convert this using 2
    apply le_antisymm
    · exact le_ciInf fun n => le_runMin f y _ (fun k => ciInf_le (hbdd y) k) n
    · exact le_ciInf fun k => (ciInf_le hb k).trans (runMin_le f k y)
  have hGh_le : ∀ x y, Gh y ≤ G (x, y) := by
    intro x y
    have hcl : IsClosed {x' | Gh y ≤ G (x', y)} :=
      isClosed_le continuous_const (G.continuous.comp (Continuous.prodMk_left y))
    have hsub : Set.range u ⊆ {x' | Gh y ≤ G (x', y)} := by
      rintro _ ⟨k, rfl⟩
      exact ciInf_le (hbdd y) k
    have := hcl.closure_subset_iff.2 hsub
    rw [hu.closure_range] at this
    exact this (Set.mem_univ x)
  refine ⟨Gh, ?_, hGh_le, fun f' hf' y => le_ciInf fun k => hf' (u k) y⟩
  refine hC.closed_dec (runMin f) Gh (runMin_mem hmin fun k => hG (u k)) (runMin_antitone f)
    ⟨‖G‖, fun y => ?_⟩ hlim
  obtain ⟨x0⟩ := ‹Nonempty X›
  have h1 : Gh y ≤ G (x0, y) := hGh_le x0 y
  have h2 : -‖G‖ ≤ Gh y := le_ciInf fun k =>
    neg_le_of_abs_le ((Real.norm_eq_abs _).symm ▸ G.norm_coe_le_norm _)
  have h3 : G (x0, y) ≤ ‖G‖ := (le_abs_self _).trans (G.norm_coe_le_norm _)
  rw [abs_le]; constructor <;> linarith

/-- **Order-preserving couplings under min-closure** ((a) ⇒ (c) of Theorem 1). -/
theorem coupling_of_minClosed {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {C : Set (X → ℝ)} (hC : IsTestCone C)
    (hmin : MinClosed C) : AdmitsOrderPreservingCouplings C := by
  classical
  intro μ ν hνμ
  rcases isEmpty_or_nonempty X with hX | hX
  · exfalso
    have := measure_univ (μ := (μ : Measure X))
    rw [Set.univ_eq_empty_iff.mpr hX, measure_empty] at this
    exact zero_ne_one this
  -- the sublinear functional
  let S : C(X × X, ℝ) → Set ℝ := fun F =>
    {a | ∃ G : C(X × X, ℝ), (∀ x, (fun y => G (x, y)) ∈ C) ∧ (∀ p, F p ≤ G p) ∧
      a = ∫ x, G (x, x) ∂(μ : Measure X)}
  have hdiag : ∀ G : C(X × X, ℝ), Continuous fun x : X => G (x, x) :=
    fun G => G.continuous.comp (continuous_id.prodMk continuous_id)
  have hne : ∀ F, (S F).Nonempty := by
    intro F
    refine ⟨_, ContinuousMap.const _ ‖F‖, fun x => hC.const_mem _, fun p => ?_, rfl⟩
    exact (le_abs_self _).trans (F.norm_coe_le_norm p)
  have hlow : ∀ F, ∀ a ∈ S F, ∫ x, F (x, x) ∂(μ : Measure X) ≤ a := by
    rintro F a ⟨G, -, hFG, rfl⟩
    exact integral_mono (integrable_of_continuous (hdiag F) _)
      (integrable_of_continuous (hdiag G) _) fun x => hFG (x, x)
  have hbdd : ∀ F, BddBelow (S F) := fun F => ⟨_, hlow F⟩
  have hadd : ∀ F G a b, a ∈ S F → b ∈ S G → a + b ∈ S (F + G) := by
    rintro F G a b ⟨G1, hG1, hFG1, rfl⟩ ⟨G2, hG2, hFG2, rfl⟩
    refine ⟨G1 + G2, fun x => hC.add_mem _ (hG1 x) _ (hG2 x), fun p => ?_, ?_⟩
    · simp only [ContinuousMap.add_apply]; linarith [hFG1 p, hFG2 p]
    · simp only [ContinuousMap.add_apply]
      exact (integral_add (integrable_of_continuous (hdiag G1) _)
        (integrable_of_continuous (hdiag G2) _)).symm
  have hsmul : ∀ c : ℝ, 0 < c → ∀ F a, a ∈ S F → c * a ∈ S (c • F) := by
    rintro c hc F a ⟨G, hG, hFG, rfl⟩
    refine ⟨c • G, fun x => hC.smul_mem _ (hG x) c hc.le, fun p => ?_, ?_⟩
    · simp only [ContinuousMap.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hFG p) hc.le
    · simp only [ContinuousMap.smul_apply, smul_eq_mul]
      exact (integral_const_mul c _).symm
  have hsmul' : ∀ c : ℝ, 0 < c → ∀ F a, a ∈ S (c • F) → a / c ∈ S F := by
    rintro c hc F a ⟨G, hG, hFG, rfl⟩
    refine ⟨c⁻¹ • G, fun x => hC.smul_mem _ (hG x) _ (inv_nonneg.2 hc.le), fun p => ?_, ?_⟩
    · have h1 := hFG p
      simp only [ContinuousMap.smul_apply, smul_eq_mul] at h1 ⊢
      rw [le_inv_mul_iff₀ hc]
      exact h1
    · simp only [ContinuousMap.smul_apply, smul_eq_mul]
      rw [integral_const_mul, div_eq_inv_mul]
  obtain ⟨N_hom, N_add⟩ := sInf_sublinear S hne hbdd hadd hsmul hsmul'
  let N : C(X × X, ℝ) → ℝ := fun F => sInf (S F)
  have hmemS : ∀ F G : C(X × X, ℝ), (∀ x, (fun y => G (x, y)) ∈ C) → (∀ p, F p ≤ G p) →
      N F ≤ ∫ x, G (x, x) ∂(μ : Measure X) :=
    fun F G hG hFG => csInf_le (hbdd F) ⟨G, hG, hFG, rfl⟩
  have N_nonpos : ∀ F : C(X × X, ℝ), (∀ y, F y ≤ 0) → N F ≤ 0 := by
    intro F hF
    have := hmemS F 0 (fun x => by simpa using hC.const_mem 0) hF
    simpa using this
  have N_one : N 1 ≤ 1 := by
    have := hmemS 1 1 (fun x => by simpa using hC.const_mem 1) (fun p => le_rfl)
    simpa using this
  have N_neg_one : N (-1) ≤ -1 := by
    have := hmemS (-1) (-1) (fun x => by simpa using hC.const_mem (-1)) (fun p => le_rfl)
    simpa using this
  -- the linear functional `f(y) ↦ ∫ f dν`
  let φ : C(X, ℝ) →ₗ[ℝ] C(X × X, ℝ) :=
    { toFun := fun f => f.comp ContinuousMap.snd
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : ∀ f p, φ f p = f p.2 := fun _ _ => rfl
  have hinj : Function.Injective φ := by
    intro f f' h
    ext y
    have := congrArg (fun F : C(X × X, ℝ) => F (y, y)) h
    simpa [hφ] using this
  let νL : C(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, f x ∂(ν : Measure X)
      map_add' := fun f g => integral_add (integrable_of_continuous f.continuous _)
        (integrable_of_continuous g.continuous _)
      map_smul' := fun c f => integral_const_mul c _ }
  let ℓ : C(X × X, ℝ) →ₗ.[ℝ] ℝ :=
    { domain := LinearMap.range φ
      toFun := νL ∘ₗ (LinearEquiv.ofInjective φ hinj).symm.toLinearMap }
  have hℓφ : ∀ f : C(X, ℝ), ∀ h, ℓ ⟨φ f, h⟩ = ∫ x, f x ∂(ν : Measure X) := by
    intro f h
    have : (LinearEquiv.ofInjective φ hinj).symm ⟨φ f, h⟩ = f := by
      rw [LinearEquiv.symm_apply_eq]
      ext1
      simp
    change νL ((LinearEquiv.ofInjective φ hinj).symm ⟨φ f, h⟩) = _
    rw [this]
    rfl
  have hℓ : ∀ F : ℓ.domain, ℓ F ≤ N F := by
    rintro ⟨z, hz⟩
    obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hz
    rw [hℓφ]
    refine le_csInf (hne _) ?_
    rintro a ⟨G, hG, hFG, rfl⟩
    obtain ⟨Gh, hGhC, hGh_le, hle_Gh⟩ := iInf_sections_mem hC hmin G hG
    have hf : ∀ y, f y ≤ Gh y := hle_Gh f (fun x y => hFG (x, y)) 
    calc ∫ x, f x ∂(ν : Measure X) ≤ ∫ x, Gh x ∂(ν : Measure X) :=
          integral_mono (integrable_of_continuous f.continuous _)
            (hC.integrable_of_mem hGhC _) hf
      _ ≤ ∫ x, Gh x ∂(μ : Measure X) := hνμ Gh hGhC
      _ ≤ ∫ x, G (x, x) ∂(μ : Measure X) :=
          integral_mono (hC.integrable_of_mem hGhC _) (integrable_of_continuous (hdiag G) _)
            fun x => hGh_le x x
  obtain ⟨π, hπ, hle, heq⟩ :=
    exists_prob_of_sublinear N N_hom N_add N_nonpos N_one N_neg_one ℓ hℓ
  -- marginals
  have hsnd : π.map Prod.snd = (ν : Measure X) := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
    have h1 := heq ⟨φ f.toContinuousMap, ⟨_, rfl⟩⟩
    have h2 := hℓφ f.toContinuousMap ⟨_, rfl⟩
    rw [h2] at h1
    simpa [hφ] using h1
  have hfst : π.map Prod.fst = (μ : Measure X) := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
    let A : C(X × X, ℝ) := f.toContinuousMap.comp ContinuousMap.fst
    have h1 := (hle A).trans (hmemS A A (fun x => hC.const_mem (f x)) (fun p => le_rfl))
    have h2 := (hle (-A)).trans (hmemS (-A) (-A) (fun x => hC.const_mem (-f x))
      (fun p => le_rfl))
    have e1 : ∫ y, A y ∂π = ∫ p, f p.1 ∂π := rfl
    have e2 : ∫ y, (-A) y ∂π = -∫ p, f p.1 ∂π := by
      rw [← integral_neg]; rfl
    have e3 : ∫ x, A (x, x) ∂(μ : Measure X) = ∫ x, f x ∂(μ : Measure X) := rfl
    have e4 : ∫ x, (-A) (x, x) ∂(μ : Measure X) = -∫ x, f x ∂(μ : Measure X) := by
      rw [← integral_neg]; rfl
    rw [e1, e3] at h1
    rw [e2, e4] at h2
    linarith
  -- the order-preserving constraint
  have hcond : ∀ g ∈ C, Continuous g → ∀ h : C(X, ℝ), (∀ x, 0 ≤ h x) →
      ∫ p, h p.1 * (g p.2 - g p.1) ∂π ≤ 0 := by
    intro g hg hgc h hh
    let F : C(X × X, ℝ) := ⟨fun p => h p.1 * (g p.2 - g p.1),
      (h.continuous.comp continuous_fst).mul ((hgc.comp continuous_snd).sub
        (hgc.comp continuous_fst))⟩
    have hsec : ∀ x, (fun y => F (x, y)) ∈ C := by
      intro x
      have e : (fun y => F (x, y)) = h x • g + (fun _ => -(h x * g x)) := by
        ext y; simp [F]; ring
      rw [e]
      exact hC.add_mem _ (hC.smul_mem _ hg _ (hh x)) _ (hC.const_mem _)
    have := (hle F).trans (hmemS F F hsec fun p => le_rfl)
    simpa [F] using this
  -- disintegration
  let κ : Kernel X X := π.condKernel
  have hπeq : (μ : Measure X) ⊗ₘ κ = π := by
    have := Measure.disintegrate π π.condKernel
    rwa [Measure.fst, hfst] at this
  have hν : (ν : Measure X) = κ ∘ₘ (μ : Measure X) := by
    rw [← hsnd, ← hπeq, ← Measure.snd, Measure.snd_compProd]
  -- a.e. condition for continuous members
  have hae : ∀ g ∈ C, Continuous g → ∀ᵐ x ∂(μ : Measure X), ∫ y, g y ∂(κ x) ≤ g x := by
    intro g hg hgc
    have hm : Measurable fun x => ∫ y, g y ∂(κ x) - g x :=
      ((hgc.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable).sub
        hgc.measurable
    obtain ⟨B, hB⟩ : ∃ B, ∀ x, |g x| ≤ B := (hC.bddUSC g hg).2
    have hκB : ∀ x, |∫ y, g y ∂(κ x)| ≤ B := by
      intro x
      rw [← Real.norm_eq_abs]
      have := norm_integral_le_of_norm_le_const (μ := κ x) (f := g) (C := B)
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB y)
      simpa using this
    have hint : Integrable (fun x => ∫ y, g y ∂(κ x) - g x) (μ : Measure X) := by
      refine Integrable.of_bound hm.aestronglyMeasurable (B + B)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (hκB x) (hB x))
    have key := ae_nonpos_of_forall_integral_mul_nonpos (μ : Measure X) hm hint ?_
    · filter_upwards [key] with x hx
      linarith
    · intro h hh
      have hF : Integrable (fun p : X × X => h p.1 * (g p.2 - g p.1))
          ((μ : Measure X) ⊗ₘ κ) := by
        rw [hπeq]
        exact integrable_of_continuous ((h.continuous.comp continuous_fst).mul
          ((hgc.comp continuous_snd).sub (hgc.comp continuous_fst))) π
      have h1 := Measure.integral_compProd hF
      rw [hπeq] at h1
      have h2 := hcond g hg hgc h.toContinuousMap hh
      have h3 : ∀ x, ∫ y, h x * (g y - g x) ∂(κ x) = h x * (∫ y, g y ∂(κ x) - g x) := by
        intro x
        rw [integral_const_mul, integral_sub (integrable_of_continuous hgc _)
          (integrable_const _)]
        simp
      simp only [h3] at h1
      simp only [BoundedContinuousFunction.coe_toContinuousMap] at h2
      linarith
  -- countable dense family of continuous members of `C`
  let D0 : Set C(X, ℝ) := {g | (g : X → ℝ) ∈ C}
  obtain ⟨T, hTD, hTc, hDT⟩ := (IsSeparable.of_separableSpace D0).exists_countable_dense_subset
  have haeT : ∀ᵐ x ∂(μ : Measure X), ∀ d ∈ T, ∫ y, d y ∂(κ x) ≤ d x :=
    (ae_ball_iff hTc).2 fun d hd => hae d (hTD hd) d.continuous
  have hgood : ∀ x, (∀ d ∈ T, ∫ y, d y ∂(κ x) ≤ d x) →
      StochLE C (κ x) (Measure.dirac x) := by
    intro x hx
    refine stochLE_of_continuous hC fun g hg hgc => ?_
    rw [integral_dirac]
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hgD : (⟨g, hgc⟩ : C(X, ℝ)) ∈ closure T := hDT hg
    obtain ⟨d, hdT, hdist⟩ := Metric.mem_closure_iff.1 hgD (ε / 2) (by positivity)
    have hpt : ∀ y, |g y - d y| < ε / 2 := fun y =>
      (ContinuousMap.dist_apply_le_dist (f := ⟨g, hgc⟩) (g := d) y).trans_lt hdist
    have h1 : ∫ y, g y ∂(κ x) ≤ ∫ y, (d y + ε / 2) ∂(κ x) :=
      integral_mono (integrable_of_continuous hgc _)
        (integrable_of_continuous (d.continuous.add continuous_const) _)
        fun y => by linarith [(abs_lt.1 (hpt y)).2]
    rw [integral_add (integrable_of_continuous d.continuous _) (integrable_const _)] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    have h2 := hx d hdT
    have h3 := (abs_lt.1 (hpt x)).1
    linarith
  have hbad : (μ : Measure X) {x | ¬ StochLE C (κ x) (Measure.dirac x)} = 0 := by
    rw [← ae_iff]
    filter_upwards [haeT] with x hx using hgood x hx
  obtain ⟨T', hT'sub, hT'm, hT'0⟩ := exists_measurable_superset_of_null hbad
  let P : Kernel X X := Kernel.piecewise hT'm (Kernel.deterministic id measurable_id) κ
  refine ⟨P, inferInstance, ?_, fun x => ?_⟩
  · rw [hν]
    apply Measure.comp_congr
    have : ∀ᵐ x ∂(μ : Measure X), x ∉ T' := by
      rw [ae_iff]; simpa using hT'0
    filter_upwards [this] with x hx
    simp [P, Kernel.piecewise_apply, hx]
  · by_cases hx : x ∈ T'
    · simp only [P, Kernel.piecewise_apply, hx, if_true, Kernel.deterministic_apply, id]
      exact fun g _ => le_rfl
    · have : x ∉ {x | ¬ StochLE C (κ x) (Measure.dirac x)} := fun h => hx (hT'sub h)
      simp only [Set.mem_ofPred_eq, not_not] at this
      simpa [P, Kernel.piecewise_apply, hx] using this

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

section Mix
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

lemma integral_isMix {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {μ μ' ρ : ProbabilityMeasure X}
    (h : IsMix t μ μ' ρ) {g : X → ℝ} (hg : Integrable g (μ : Measure X))
    (hg' : Integrable g (μ' : Measure X)) :
    ∫ x, g x ∂(ρ : Measure X) =
      t * ∫ x, g x ∂(μ : Measure X) + (1 - t) * ∫ x, g x ∂(μ' : Measure X) := by
  rw [h, integral_add_measure (hg.smul_measure ENNReal.ofReal_ne_top)
    (hg'.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (by linarith [ht.2])]
  simp [smul_eq_mul]

lemma exists_isMix {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (μ μ' : ProbabilityMeasure X) :
    ∃ ρ, IsMix t μ μ' ρ := by
  refine ⟨⟨ENNReal.ofReal t • (μ : Measure X) + ENNReal.ofReal (1 - t) • (μ' : Measure X),
    ⟨?_⟩⟩, rfl⟩
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ht.1 (by linarith [ht.2])]
  simp

lemma isMix_self (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (μ : ProbabilityMeasure X) :
    IsMix t μ μ μ := by
  unfold IsMix
  rw [← add_smul, ← ENNReal.ofReal_add ht.1 (by linarith [ht.2])]
  simp

lemma isMix_comp {t : ℝ} {μ μ' ρ : ProbabilityMeasure X} (h : IsMix t μ μ' ρ)
    (P : Kernel X X) :
    P ∘ₘ (ρ : Measure X) = ENNReal.ofReal t • (P ∘ₘ (μ : Measure X)) +
      ENNReal.ofReal (1 - t) • (P ∘ₘ (μ' : Measure X)) := by
  rw [h, Measure.comp_add, Measure.comp_smul, Measure.comp_smul]

/-- The composition of a probability measure with a Markov kernel, as a probability measure. -/
noncomputable def compPM (P : Kernel X X) [IsMarkovKernel P] (μ : ProbabilityMeasure X) :
    ProbabilityMeasure X :=
  ⟨P ∘ₘ (μ : Measure X), inferInstance⟩

@[simp] lemma compPM_coe (P : Kernel X X) [IsMarkovKernel P] (μ : ProbabilityMeasure X) :
    (compPM P μ : Measure X) = P ∘ₘ (μ : Measure X) := rfl

lemma isMix_compPM {t : ℝ} {μ μ' ρ : ProbabilityMeasure X} (h : IsMix t μ μ' ρ)
    (P : Kernel X X) [IsMarkovKernel P] : IsMix t (compPM P μ) (compPM P μ') (compPM P ρ) :=
  isMix_comp h P

end Mix

section Kernel
variable {X : Type*} [MeasurableSpace X]

lemma integral_comp_kernel (μ : Measure X) [IsFiniteMeasure μ] (P : Kernel X X)
    [IsMarkovKernel P] {g : X → ℝ} (hg : Measurable g) (hb : ∃ B, ∀ x, |g x| ≤ B) :
    ∫ y, g y ∂(P ∘ₘ μ) = ∫ x, ∫ y, g y ∂(P x) ∂μ := by
  obtain ⟨B, hB⟩ := hb
  rw [← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable
    hg.aestronglyMeasurable]
  refine Measure.integral_compProd (f := fun p : X × X => g p.2) ?_
  exact Integrable.of_bound (hg.comp measurable_snd).aestronglyMeasurable B
    (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hB p.2)

lemma measurable_integral_kernel (P : Kernel X X) {g : X → ℝ} (hg : Measurable g) :
    Measurable fun x => ∫ y, g y ∂(P x) :=
  (hg.stronglyMeasurable.integral_kernel (κ := P)).measurable

lemma abs_integral_kernel_le (P : Kernel X X) [IsMarkovKernel P] {g : X → ℝ} {B : ℝ}
    (hB : ∀ x, |g x| ≤ B) (x : X) : |∫ y, g y ∂(P x)| ≤ B := by
  rw [← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (μ := P x) (f := g) (C := B)
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB y)
  simpa using this

end Kernel

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

lemma IsBddUSC.measurable {f : X → ℝ} (hf : IsBddUSC f) : Measurable f :=
  hf.1.measurable

lemma IsBddUSC.integrable {f : X → ℝ} (hf : IsBddUSC f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨B, hB⟩ := hf.2
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)

lemma abs_integral_le_of_bdd {f : X → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) (μ : ProbabilityMeasure X) :
    |∫ x, f x ∂(μ : Measure X)| ≤ B := by
  rw [← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (μ := (μ : Measure X)) (f := f) (C := B)
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB y)
  simpa using this

lemma mem_orbit_self (C : Set (X → ℝ)) (μ : ProbabilityMeasure X) : μ ∈ orbit C μ :=
  fun _ _ => le_rfl

lemma bddAbove_values {C : Set (X → ℝ)} {f : X → ℝ} (hf : ∃ B, ∀ x, |f x| ≤ B)
    (μ : ProbabilityMeasure X) :
    BddAbove ((fun ν : ProbabilityMeasure X => ∫ x, f x ∂(ν : Measure X)) '' orbit C μ) := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨B, by rintro _ ⟨ν, -, rfl⟩; exact (le_abs_self _).trans (abs_integral_le_of_bdd hB ν)⟩

lemma le_valueFn {C : Set (X → ℝ)} {f : X → ℝ} (hf : ∃ B, ∀ x, |f x| ≤ B)
    {μ ν : ProbabilityMeasure X} (hν : ν ∈ orbit C μ) :
    ∫ x, f x ∂(ν : Measure X) ≤ valueFn C f μ :=
  le_csSup (bddAbove_values hf μ) ⟨ν, hν, rfl⟩

lemma valueFn_le {C : Set (X → ℝ)} {f : X → ℝ} {μ : ProbabilityMeasure X} {c : ℝ}
    (h : ∀ ν ∈ orbit C μ, ∫ x, f x ∂(ν : Measure X) ≤ c) : valueFn C f μ ≤ c :=
  csSup_le ⟨_, μ, mem_orbit_self C μ, rfl⟩ (by rintro _ ⟨ν, hν, rfl⟩; exact h ν hν)

lemma exists_lt_valueFn {C : Set (X → ℝ)} {f : X → ℝ} (μ : ProbabilityMeasure X) {ε : ℝ}
    (hε : 0 < ε) : ∃ ν ∈ orbit C μ, valueFn C f μ - ε < ∫ x, f x ∂(ν : Measure X) := by
  obtain ⟨_, ⟨ν, hν, rfl⟩, h⟩ := exists_lt_of_lt_csSup
    (⟨_, μ, mem_orbit_self C μ, rfl⟩ : ((fun ν : ProbabilityMeasure X =>
      ∫ x, f x ∂(ν : Measure X)) '' orbit C μ).Nonempty) (sub_lt_self (valueFn C f μ) hε)
  exact ⟨ν, hν, h⟩

lemma valueFn_eq_of_mem_solSet {C : Set (X → ℝ)} {f : X → ℝ} {μ ν : ProbabilityMeasure X}
    (h : ν ∈ solSet C f μ) : valueFn C f μ = ∫ x, f x ∂(ν : Measure X) :=
  le_antisymm (valueFn_le h.2) (le_csSup ⟨∫ x, f x ∂(ν : Measure X), by
    rintro _ ⟨η, hη, rfl⟩; exact h.2 η hη⟩ ⟨ν, h.1, rfl⟩)

/-- Mixtures of ordered pairs are ordered. -/
lemma mix_mem_orbit [PseudoMetrizableSpace X] {C : Set (X → ℝ)} (hC : IsTestCone C) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {μ μ' ρ ν ν' η : ProbabilityMeasure X} (hρ : IsMix t μ μ' ρ)
    (hη : IsMix t ν ν' η) (hν : ν ∈ orbit C μ) (hν' : ν' ∈ orbit C μ') : η ∈ orbit C ρ := by
  intro g hg
  rw [integral_isMix ht hη (hC.integrable_of_mem hg _) (hC.integrable_of_mem hg _),
    integral_isMix ht hρ (hC.integrable_of_mem hg _) (hC.integrable_of_mem hg _)]
  have h1 := hν g hg
  have h2 := hν' g hg
  have h3 : 0 ≤ 1 - t := by linarith [ht.2]
  nlinarith [ht.1]

/-- A kernel improving pointwise in the `C`-order maps `μ` below `μ`. -/
lemma stochLE_comp [PseudoMetrizableSpace X] {C : Set (X → ℝ)} (hC : IsTestCone C)
    (μ : Measure X) [IsFiniteMeasure μ] (P : Kernel X X) [IsMarkovKernel P]
    (hP : ∀ᵐ x ∂μ, StochLE C (P x) (Measure.dirac x)) : StochLE C (P ∘ₘ μ) μ := by
  intro g hg
  have hgm := hC.measurable_of_mem hg
  obtain ⟨B, hB⟩ := (hC.bddUSC g hg).2
  rw [integral_comp_kernel μ P hgm ⟨B, hB⟩]
  refine integral_mono_ae (Integrable.of_bound (measurable_integral_kernel P hgm).aestronglyMeasurable
    B (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_integral_kernel_le P hB x))
    (hC.integrable_of_mem hg μ) ?_
  filter_upwards [hP] with x hx
  have := hx g hg
  rwa [integral_dirac' _ _ hgm.stronglyMeasurable] at this

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- (c) ⇒ (b): order-preserving couplings make every value function affine. -/
theorem valueFn_affine_of_coupling [PseudoMetrizableSpace X] {C : Set (X → ℝ)}
    (hC : IsTestCone C) (hcoup : AdmitsOrderPreservingCouplings C) {f : X → ℝ}
    (hf : IsBddUSC f) : IsMixAffine (valueFn C f) := by
  intro μ μ' ρ t ht hρ
  apply le_antisymm
  · apply valueFn_le
    intro ν hν
    obtain ⟨P, hPm, hνeq, hP⟩ := hcoup ρ ν hν
    have h1 : compPM P μ ∈ orbit C μ := stochLE_comp hC μ P (ae_of_all _ hP)
    have h2 : compPM P μ' ∈ orbit C μ' := stochLE_comp hC μ' P (ae_of_all _ hP)
    have hmix : IsMix t (compPM P μ) (compPM P μ') ν := by
      unfold IsMix; rw [hνeq]; exact isMix_comp hρ P
    rw [integral_isMix ht hmix (hf.integrable _) (hf.integrable _)]
    have h3 := le_valueFn hf.2 h1
    have h4 := le_valueFn hf.2 h2
    have h5 : 0 ≤ 1 - t := by linarith [ht.2]
    nlinarith [ht.1]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨ν, hν, hνlt⟩ := exists_lt_valueFn (C := C) (f := f) μ hε
    obtain ⟨ν', hν', hν'lt⟩ := exists_lt_valueFn (C := C) (f := f) μ' hε
    obtain ⟨η, hη⟩ := exists_isMix ht ν ν'
    have h1 := le_valueFn hf.2 (mix_mem_orbit hC ht hρ hη hν hν')
    rw [integral_isMix ht hη (hf.integrable _) (hf.integrable _)] at h1
    have h5 : 0 ≤ 1 - t := by linarith [ht.2]
    nlinarith [ht.1]

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Min-closure follows from min-closure on continuous members. -/
lemma minClosed_of_continuous [CompactSpace X] {C : Set (X → ℝ)} (hC : IsTestCone C)
    (h : ∀ g₁ ∈ C, ∀ g₂ ∈ C, Continuous g₁ → Continuous g₂ →
      (fun x => min (g₁ x) (g₂ x)) ∈ C) : MinClosed C := by
  intro g₁ hg₁ g₂ hg₂
  obtain ⟨u, hu, hua, hul⟩ := hC.approx_above g₁ hg₁
  obtain ⟨v, hv, hva, hvl⟩ := hC.approx_above g₂ hg₂
  obtain ⟨B₁, hB₁⟩ := (hC.bddUSC g₁ hg₁).2
  obtain ⟨B₂, hB₂⟩ := (hC.bddUSC g₂ hg₂).2
  refine hC.closed_dec (fun n x => min (u n x) (v n x)) _
    (fun n => h _ (hu n).1 _ (hv n).1 (hu n).2 (hv n).2)
    (fun a b hab x => min_le_min (hua hab x) (hva hab x)) ⟨max B₁ B₂, fun x => ?_⟩
    (fun x => (hul x).min (hvl x))
  have h1 := hB₁ x
  have h2 := hB₂ x
  rw [abs_le] at *
  constructor
  · exact le_min (by linarith [le_max_left B₁ B₂]) (by linarith [le_max_right B₁ B₂])
  · exact (min_le_left _ _).trans (by linarith [le_max_left B₁ B₂])

/-- A probability measure split along a measurable set is a mixture of its two conditionals. -/
lemma isMix_cond {μ : ProbabilityMeasure X} {U : Set X} (hU : MeasurableSet U)
    (h1 : (μ : Measure X) U ≠ 0) (h2 : (μ : Measure X) Uᶜ ≠ 0) :
    ∃ (μ₁ μ₂ : ProbabilityMeasure X), (μ₁ : Measure X) = (μ : Measure X)[|U] ∧
      (μ₂ : Measure X) = (μ : Measure X)[|Uᶜ] ∧
      IsMix ((μ : Measure X).real U) μ₁ μ₂ μ := by
  refine ⟨⟨(μ : Measure X)[|U], cond_isProbabilityMeasure h1⟩,
    ⟨(μ : Measure X)[|Uᶜ], cond_isProbabilityMeasure h2⟩, rfl, rfl, ?_⟩
  unfold IsMix
  have e1 : ENNReal.ofReal ((μ : Measure X).real U) = (μ : Measure X) U := by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have e2 : ENNReal.ofReal (1 - (μ : Measure X).real U) = (μ : Measure X) Uᶜ := by
    rw [prob_compl_eq_one_sub hU, ENNReal.ofReal_sub _ measureReal_nonneg, e1,
      ENNReal.ofReal_one]
  simp only [ProbabilityMeasure.coe_mk]
  rw [e1, e2]
  ext A hA
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← cond_add_cond_compl_eq hU (μ : Measure X) (t := A), mul_comm, mul_comm ((μ : Measure X) Uᶜ)]

/-- Small-set estimate for `k = min g₁ g₂`. -/
lemma valueFn_min_le_of_small [CompactSpace X] [PseudoMetrizableSpace X] {C : Set (X → ℝ)}
    (hC : IsTestCone C) {g₁ g₂ : X → ℝ} (hg₁ : g₁ ∈ C) (hg₂ : g₂ ∈ C) (hc₁ : Continuous g₁)
    (hc₂ : Continuous g₂) {δ : ℝ} {U : Set X}
    (hsmall : ∀ x ∈ U, ∀ y ∈ U, |g₁ x - g₁ y| < δ ∧ |g₂ x - g₂ y| < δ ∧
      |min (g₁ x) (g₂ x) - min (g₁ y) (g₂ y)| < δ)
    (μ : ProbabilityMeasure X) (hμ : (μ : Measure X) Uᶜ = 0) :
    valueFn C (fun x => min (g₁ x) (g₂ x)) μ ≤
      ∫ x, min (g₁ x) (g₂ x) ∂(μ : Measure X) + 2 * δ := by
  have hUne : U.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Set.compl_empty] at hμ
    simp at hμ
  obtain ⟨x0, hx0⟩ := hUne
  have hae : ∀ᵐ x ∂(μ : Measure X), x ∈ U := by
    rw [ae_iff]; exact hμ
  have hk : Continuous fun x => min (g₁ x) (g₂ x) := hc₁.min hc₂
  have bound : ∀ g ∈ C, Continuous g → (∀ x ∈ U, |g x - g x0| < δ) →
      (∀ x, min (g₁ x) (g₂ x) ≤ g x) → ∀ ν ∈ orbit C μ,
      ∫ x, min (g₁ x) (g₂ x) ∂(ν : Measure X) ≤ g x0 + δ := by
    intro g hg hgc hgU hkg ν hν
    calc ∫ x, min (g₁ x) (g₂ x) ∂(ν : Measure X) ≤ ∫ x, g x ∂(ν : Measure X) :=
          integral_mono (integrable_of_continuous hk _) (integrable_of_continuous hgc _) hkg
      _ ≤ ∫ x, g x ∂(μ : Measure X) := hν g hg
      _ ≤ ∫ _x, (g x0 + δ) ∂(μ : Measure X) := by
          refine integral_mono_ae (integrable_of_continuous hgc _) (integrable_const _) ?_
          filter_upwards [hae] with x hx
          linarith [(abs_lt.1 (hgU x hx)).2]
      _ = g x0 + δ := by simp
  apply valueFn_le
  intro ν hν
  have h1 := bound g₁ hg₁ hc₁ (fun x hx => (hsmall x hx x0 hx0).1) (fun x => min_le_left _ _) ν hν
  have h2 := bound g₂ hg₂ hc₂ (fun x hx => (hsmall x hx x0 hx0).2.1) (fun x => min_le_right _ _)
    ν hν
  have h3 : min (g₁ x0) (g₂ x0) - δ ≤ ∫ x, min (g₁ x) (g₂ x) ∂(μ : Measure X) := by
    calc min (g₁ x0) (g₂ x0) - δ = ∫ _x, (min (g₁ x0) (g₂ x0) - δ) ∂(μ : Measure X) := by simp
      _ ≤ ∫ x, min (g₁ x) (g₂ x) ∂(μ : Measure X) := by
          refine integral_mono_ae (integrable_const _) (integrable_of_continuous hk _) ?_
          filter_upwards [hae] with x hx
          linarith [(abs_lt.1 (hsmall x hx x0 hx0).2.2).1]
  have h4 : ∫ x, min (g₁ x) (g₂ x) ∂(ν : Measure X) ≤ min (g₁ x0) (g₂ x0) + δ := by
    rw [← min_add_add_right]; exact le_min h1 h2
  linarith

/-- **(b) ⇒ (a), core.** If `V⋆_k` is affine for `k = min g₁ g₂` with continuous `g₁, g₂ ∈ C`,
then `k ∈ C`. -/
theorem min_mem_of_affine [CompactSpace X] [PolishSpace X] [BorelSpace X] {C : Set (X → ℝ)}
    (hC : IsTestCone C) {g₁ g₂ : X → ℝ} (hg₁ : g₁ ∈ C) (hg₂ : g₂ ∈ C) (hc₁ : Continuous g₁)
    (hc₂ : Continuous g₂) (hV : IsMixAffine (valueFn C (fun x => min (g₁ x) (g₂ x)))) :
    (fun x => min (g₁ x) (g₂ x)) ∈ C := by
  classical
  set k : X → ℝ := fun x => min (g₁ x) (g₂ x) with hk_def
  have hk : Continuous k := hc₁.min hc₂
  have hkb : ∃ B, ∀ x, |k x| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_univ.image hk.abs).isBounded.bddAbove
    exact ⟨B, fun x => hB ⟨x, Set.mem_univ _, rfl⟩⟩
  refine mem_of_forall_stochLE hC hk fun μ ν hνμ => (le_valueFn hkb hνμ).trans ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / 2 with hδ
  have hδpos : 0 < δ := by positivity
  let U : X → Set X := fun x0 => {x | |g₁ x - g₁ x0| < δ / 2} ∩ {x | |g₂ x - g₂ x0| < δ / 2} ∩
    {x | |k x - k x0| < δ / 2}
  have hUo : ∀ x0, IsOpen (U x0) := fun x0 =>
    ((isOpen_lt (hc₁.sub continuous_const).abs continuous_const).inter
      (isOpen_lt (hc₂.sub continuous_const).abs continuous_const)).inter
      (isOpen_lt (hk.sub continuous_const).abs continuous_const)
  have hUself : ∀ x0, x0 ∈ U x0 := fun x0 => by
    have : 0 < δ / 2 := by positivity
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simpa using this
  have hUsmall : ∀ x0, ∀ x ∈ U x0, ∀ y ∈ U x0, |g₁ x - g₁ y| < δ ∧ |g₂ x - g₂ y| < δ ∧
      |k x - k y| < δ := by
    rintro x0 x ⟨⟨hx1, hx2⟩, hx3⟩ y ⟨⟨hy1, hy2⟩, hy3⟩
    simp only [Set.mem_ofPred_eq] at hx1 hx2 hx3 hy1 hy2 hy3
    simp only [abs_lt] at *
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun x _ => Set.mem_iUnion.2 ⟨x, hUself x⟩)
  have main : ∀ s : Finset X, ∀ μ : ProbabilityMeasure X,
      (μ : Measure X) (⋃ i ∈ s, U i)ᶜ = 0 → valueFn C k μ ≤ ∫ x, k x ∂(μ : Measure X) + 2 * δ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro μ hμ
      simp at hμ
    | insert a s ha ih =>
      intro μ hμ
      rw [Finset.set_biUnion_insert] at hμ
      set W := ⋃ i ∈ s, U i
      have hUm : MeasurableSet (U a) := (hUo a).measurableSet
      by_cases h1 : (μ : Measure X) (U a) = 0
      · apply ih
        refine measure_mono_null ?_ (measure_union_null h1 hμ)
        intro x hx
        by_cases hxa : x ∈ U a
        · exact Or.inl hxa
        · exact Or.inr fun h => h.elim hxa hx
      by_cases h2 : (μ : Measure X) (U a)ᶜ = 0
      · exact valueFn_min_le_of_small hC hg₁ hg₂ hc₁ hc₂ (hUsmall a) μ h2
      obtain ⟨μ₁, μ₂, e1, e2, hmix⟩ := isMix_cond hUm h1 h2
      have ht : (μ : Measure X).real (U a) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨measureReal_nonneg, measureReal_le_one⟩
      rw [hV μ₁ μ₂ μ _ ht hmix, integral_isMix ht hmix (integrable_of_continuous hk _)
        (integrable_of_continuous hk _)]
      have hb1 := valueFn_min_le_of_small hC hg₁ hg₂ hc₁ hc₂ (hUsmall a) μ₁ (by
        rw [e1, cond_apply hUm]; simp)
      have hb2 := ih μ₂ (by
        rw [e2, cond_apply hUm.compl]
        have : (U a)ᶜ ∩ Wᶜ ⊆ (U a ∪ W)ᶜ := fun x hx h => h.elim hx.1 hx.2
        simp [measure_mono_null this hμ])
      have h5 : 0 ≤ 1 - (μ : Measure X).real (U a) := by linarith [ht.2]
      nlinarith [ht.1]
  have := main s μ (by
    have : (⋃ i ∈ s, U i)ᶜ = ∅ := by
      rw [Set.compl_empty_iff]; exact Set.eq_univ_of_univ_subset hs
    rw [this, measure_empty])
  linarith

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- (b) ⇒ (a). -/
theorem minClosed_of_affine [CompactSpace X] [PolishSpace X] [BorelSpace X] {C : Set (X → ℝ)}
    (hC : IsTestCone C) (hV : ∀ f : X → ℝ, IsBddUSC f → IsMixAffine (valueFn C f)) :
    MinClosed C := by
  refine minClosed_of_continuous hC fun g₁ hg₁ g₂ hg₂ hc₁ hc₂ => ?_
  refine min_mem_of_affine hC hg₁ hg₂ hc₁ hc₂ (hV _ ⟨(hc₁.min hc₂).upperSemicontinuous, ?_⟩)
  obtain ⟨B, hB⟩ := (isCompact_univ.image (hc₁.min hc₂).abs).isBounded.bddAbove
  exact ⟨B, fun x => hB ⟨x, Set.mem_univ _, rfl⟩⟩

/-- The orbit is closed. -/
lemma isClosed_orbit [CompactSpace X] [PseudoMetrizableSpace X] {C : Set (X → ℝ)}
    (hC : IsTestCone C) (μ : ProbabilityMeasure X) : IsClosed (orbit C μ) := by
  have : orbit C μ = ⋂ g ∈ {g : C(X, ℝ) | (g : X → ℝ) ∈ C},
      {ν : ProbabilityMeasure X | ∫ x, g x ∂(ν : Measure X) ≤ ∫ x, g x ∂(μ : Measure X)} := by
    ext ν
    simp only [Set.mem_iInter]
    constructor
    · intro h g hg
      exact h g hg
    · intro h
      exact stochLE_of_continuous hC fun g hg hgc => h ⟨g, hgc⟩ hg
  rw [this]
  exact isClosed_biInter fun g _ =>
    isClosed_le (ProbabilityMeasure.continuous_integral_continuousMap g) continuous_const

/-- Existence of a solution for continuous objectives. -/
lemma exists_mem_solSet [CompactSpace X] [PolishSpace X] [BorelSpace X] {C : Set (X → ℝ)}
    (hC : IsTestCone C) {k : X → ℝ} (hk : Continuous k) (μ : ProbabilityMeasure X) :
    ∃ ν, ν ∈ solSet C k μ := by
  obtain ⟨ν, hν, hmax⟩ := (isClosed_orbit hC μ).isCompact.exists_isMaxOn
    ⟨μ, mem_orbit_self C μ⟩
    (ProbabilityMeasure.continuous_integral_continuousMap (⟨k, hk⟩ : C(X, ℝ))).continuousOn
  exact ⟨ν, hν, fun η hη => hmax hη⟩

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- (b) ∧ (c) ⇒ (d): the trapezoid graph property. -/
theorem trapezoid_of_coupling [PseudoMetrizableSpace X] {C : Set (X → ℝ)} (hC : IsTestCone C)
    (hcoup : AdmitsOrderPreservingCouplings C)
    (hV : ∀ f : X → ℝ, IsBddUSC f → IsMixAffine (valueFn C f)) {f : X → ℝ} (hf : IsBddUSC f) :
    HasTrapezoidGraph C f := by
  intro M _hMc hMconv
  constructor
  · rintro ⟨μ₁, ν₁⟩ ⟨hμ₁M, hν₁⟩ ⟨μ₂, ν₂⟩ ⟨hμ₂M, hν₂⟩ t ht ⟨μ, ν⟩ ⟨hmixμ, hmixν⟩
    refine ⟨hMconv μ₁ hμ₁M μ₂ hμ₂M t ht μ hmixμ, mix_mem_orbit hC ht hmixμ hmixν hν₁.1 hν₂.1,
      fun η hη => ?_⟩
    have h1 := le_valueFn hf.2 hη
    rw [hV f hf μ₁ μ₂ μ t ht hmixμ, valueFn_eq_of_mem_solSet hν₁,
      valueFn_eq_of_mem_solSet hν₂] at h1
    rwa [integral_isMix ht hmixν (hf.integrable _) (hf.integrable _)]
  · ext ⟨μ, ν⟩
    constructor
    · rintro ⟨⟨hμM, hνsol⟩, hext⟩
      refine ⟨⟨hμM, ?_⟩, ⟨hνsol, ?_⟩⟩
      · intro μ₁ hμ₁ μ₂ hμ₂ t ht hmix
        obtain ⟨P, hPm, hνeq, hP⟩ := hcoup μ ν hνsol.1
        have hmixν : IsMix t (compPM P μ₁) (compPM P μ₂) ν := by
          unfold IsMix; rw [hνeq]; exact isMix_comp hmix P
        have o₁ : compPM P μ₁ ∈ orbit C μ₁ := stochLE_comp hC μ₁ P (ae_of_all _ hP)
        have o₂ : compPM P μ₂ ∈ orbit C μ₂ := stochLE_comp hC μ₂ P (ae_of_all _ hP)
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
        have hsum := integral_isMix ht' hmixν (hf.integrable _) (hf.integrable _)
        have hVμ := valueFn_eq_of_mem_solSet hνsol
        have hVaff := hV f hf μ₁ μ₂ μ t ht' hmix
        have l₁ := le_valueFn hf.2 o₁
        have l₂ := le_valueFn hf.2 o₂
        have hz : t * (valueFn C f μ₁ - ∫ x, f x ∂(compPM P μ₁ : Measure X)) +
            (1 - t) * (valueFn C f μ₂ - ∫ x, f x ∂(compPM P μ₂ : Measure X)) = 0 := by
          linarith
        have p₁ := mul_nonneg ht.1.le (sub_nonneg.2 l₁)
        have p₂ := mul_nonneg (sub_pos.2 ht.2).le (sub_nonneg.2 l₂)
        have e₁ : t * (valueFn C f μ₁ - ∫ x, f x ∂(compPM P μ₁ : Measure X)) = 0 := by linarith
        have e₂ : (1 - t) * (valueFn C f μ₂ - ∫ x, f x ∂(compPM P μ₂ : Measure X)) = 0 := by
          linarith
        rcases mul_eq_zero.1 e₁ with h | h
        · exact absurd h ht.1.ne'
        rcases mul_eq_zero.1 e₂ with h' | h'
        · exact absurd h' (sub_pos.2 ht.2).ne'
        have s₁ : compPM P μ₁ ∈ solSet C f μ₁ :=
          ⟨o₁, fun η hη => (le_valueFn hf.2 hη).trans (by linarith)⟩
        have s₂ : compPM P μ₂ ∈ solSet C f μ₂ :=
          ⟨o₂, fun η hη => (le_valueFn hf.2 hη).trans (by linarith)⟩
        have := hext (μ₁, compPM P μ₁) ⟨hμ₁, s₁⟩ (μ₂, compPM P μ₂) ⟨hμ₂, s₂⟩ t ht ⟨hmix, hmixν⟩
        exact ⟨congrArg Prod.fst this.1, congrArg Prod.fst this.2⟩
      · intro ν₁ hν₁ ν₂ hν₂ t ht hmix
        have := hext (μ, ν₁) ⟨hμM, hν₁⟩ (μ, ν₂) ⟨hμM, hν₂⟩ t ht
          ⟨isMix_self t ⟨ht.1.le, ht.2.le⟩ μ, hmix⟩
        exact ⟨congrArg Prod.snd this.1, congrArg Prod.snd this.2⟩
    · rintro ⟨⟨hμM, hextM⟩, ⟨hνsol, hextS⟩⟩
      refine ⟨⟨hμM, hνsol⟩, ?_⟩
      rintro ⟨μ₁, ν₁⟩ ⟨hμ₁, hν₁⟩ ⟨μ₂, ν₂⟩ ⟨hμ₂, hν₂⟩ t ht ⟨hmixμ, hmixν⟩
      obtain ⟨rfl, rfl⟩ := hextM μ₁ hμ₁ μ₂ hμ₂ t ht hmixμ
      obtain ⟨rfl, rfl⟩ := hextS ν₁ hν₁ ν₂ hν₂ t ht hmixν
      exact ⟨rfl, rfl⟩

/-- (d) ⇒ (a). -/
theorem minClosed_of_trapezoid [CompactSpace X] [PolishSpace X] [BorelSpace X]
    {C : Set (X → ℝ)} (hC : IsTestCone C)
    (hT : ∀ f : X → ℝ, IsBddUSC f → HasTrapezoidGraph C f) : MinClosed C := by
  refine minClosed_of_continuous hC fun g₁ hg₁ g₂ hg₂ hc₁ hc₂ => ?_
  refine min_mem_of_affine hC hg₁ hg₂ hc₁ hc₂ ?_
  have hk : Continuous fun x => min (g₁ x) (g₂ x) := hc₁.min hc₂
  have hkb : IsBddUSC fun x => min (g₁ x) (g₂ x) := by
    refine ⟨hk.upperSemicontinuous, ?_⟩
    obtain ⟨B, hB⟩ := (isCompact_univ.image hk.abs).isBounded.bddAbove
    exact ⟨B, fun x => hB ⟨x, Set.mem_univ _, rfl⟩⟩
  obtain ⟨hconv, -⟩ := hT _ hkb Set.univ isClosed_univ (fun _ _ _ _ _ _ _ _ => trivial)
  intro μ₁ μ₂ ρ t ht hmix
  obtain ⟨ν₁, hν₁⟩ := exists_mem_solSet hC hk μ₁
  obtain ⟨ν₂, hν₂⟩ := exists_mem_solSet hC hk μ₂
  obtain ⟨η, hη⟩ := exists_isMix ht ν₁ ν₂
  have hG := hconv (μ₁, ν₁) ⟨trivial, hν₁⟩ (μ₂, ν₂) ⟨trivial, hν₂⟩ t ht (ρ, η) ⟨hmix, hη⟩
  rw [valueFn_eq_of_mem_solSet hG.2, valueFn_eq_of_mem_solSet hν₁,
    valueFn_eq_of_mem_solSet hν₂]
  exact integral_isMix ht hη (integrable_of_continuous hk _) (integrable_of_continuous hk _)

/-- **Theorem 1 (Equivalence Theorem).** -/
theorem theorem_1' {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (C : Set (X → ℝ)) (hC : IsTestCone C) :
    List.TFAE
      [MinClosed C,
       ∀ f : X → ℝ, IsBddUSC f → IsMixAffine (valueFn C f),
       AdmitsOrderPreservingCouplings C,
       ∀ f : X → ℝ, IsBddUSC f → HasTrapezoidGraph C f] := by
  tfae_have 1 → 3 := coupling_of_minClosed hC
  tfae_have 3 → 2 := fun h f hf => valueFn_affine_of_coupling hC h hf
  tfae_have 2 → 1 := minClosed_of_affine hC
  tfae_have 1 → 4 := fun ha f hf => trapezoid_of_coupling hC (coupling_of_minClosed hC ha)
    (fun f' hf' => valueFn_affine_of_coupling hC (coupling_of_minClosed hC ha) hf') hf
  tfae_have 4 → 1 := minClosed_of_trapezoid hC
  tfae_finish

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

section Sec4
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The negated cone `[-C] = {h : -h ∈ C}`. -/
def negCone (C : Set (X → ℝ)) : Set (X → ℝ) := {h | -h ∈ C}

lemma neg_mem_negCone {C : Set (X → ℝ)} {g : X → ℝ} (hg : g ∈ C) : -g ∈ negCone C := by
  simpa [negCone] using hg

lemma IsRegularCone.isTestCone_negCone {C : Set (X → ℝ)} (hC : IsRegularCone C) :
    IsTestCone (negCone C) where
  bddUSC h hh := by
    obtain ⟨hl, B, hB⟩ := hC.bddLSC _ hh
    refine ⟨?_, B, fun x => by simpa using hB x⟩
    have := hl.neg
    simpa using this
  add_mem g hg h hh := by
    show -(g + h) ∈ C
    rw [neg_add]; exact hC.add_mem _ hg _ hh
  smul_mem g hg c hc := by
    show -(c • g) ∈ C
    rw [← smul_neg]; exact hC.smul_mem _ hg c hc
  closed_cont u g hu hlim := by
    show -g ∈ C
    refine hC.closed_cont (fun n => -u n) (-g) (fun n => ⟨(hu n).1, (hu n).2.neg⟩) ?_
    rw [Metric.tendstoUniformly_iff] at hlim ⊢
    intro ε hε
    filter_upwards [hlim ε hε] with n hn x
    simpa [Real.dist_eq, abs_sub_comm, neg_sub_neg] using hn x
  const_mem c := by
    show -(fun _ => c) ∈ C
    have e : -(fun _ : X => c) = fun _ => -c := by ext; simp
    rw [e]; exact hC.const_mem (-c)
  approx_above g hg := by
    obtain ⟨u, hu, hmono, hlim⟩ := hC.approx_below (-g) hg
    refine ⟨fun n => -u n, fun n => ⟨by simpa [negCone] using (hu n).1, (hu n).2.neg⟩,
      fun a b hab x => by simpa using hmono hab x, fun x => ?_⟩
    simpa using (hlim x).neg
  closed_dec u g hu hanti hB hlim := by
    show -g ∈ C
    obtain ⟨B, hB⟩ := hB
    refine hC.closed_inc (fun n => -u n) (-g) hu (fun a b hab x => by simpa using hanti hab x)
      ⟨B, fun x => by simpa using hB x⟩ fun x => by simpa using (hlim x).neg

lemma maxClosed_iff_minClosed_negCone (C : Set (X → ℝ)) :
    MaxClosed C ↔ MinClosed (negCone C) := by
  constructor
  · intro h g₁ hg₁ g₂ hg₂
    have := h _ hg₁ _ hg₂
    show -(fun x => min (g₁ x) (g₂ x)) ∈ C
    convert this using 1
    ext x; simp [max_neg_neg]
  · intro h g₁ hg₁ g₂ hg₂
    have := h (-g₁) (neg_mem_negCone hg₁) (-g₂) (neg_mem_negCone hg₂)
    simp only [negCone, Set.mem_ofPred_eq] at this
    convert this using 1
    ext x; simp [min_neg_neg]

lemma valueLE_iff_stochLE {C : Set (X → ℝ)} (μ ν : ProbabilityMeasure X) :
    ValueLE C μ ν ↔ StochLE (negCone C) (ν : Measure X) (μ : Measure X) := by
  constructor
  · intro h g hg
    have := h _ hg
    simp only [Pi.neg_apply, integral_neg] at this
    linarith
  · intro h g hg
    have := h (-g) (by simpa [negCone] using hg)
    simp only [Pi.neg_apply, integral_neg] at this
    linarith

lemma IsRegularCone.measurable_of_mem [OpensMeasurableSpace X] {C : Set (X → ℝ)}
    (hC : IsRegularCone C) {g : X → ℝ} (hg : g ∈ C) : Measurable g :=
  (hC.bddLSC g hg).1.measurable

lemma IsRegularCone.integrable_of_mem [OpensMeasurableSpace X] {C : Set (X → ℝ)}
    (hC : IsRegularCone C) {g : X → ℝ} (hg : g ∈ C) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable g μ := by
  obtain ⟨-, B, hB⟩ := hC.bddLSC g hg
  exact Integrable.of_bound (hC.measurable_of_mem hg).aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)

/-- `δ_x ⪯_C η` in integral form. -/
lemma stochLE_negCone_dirac_iff [OpensMeasurableSpace X] {C : Set (X → ℝ)}
    (hC : IsRegularCone C) (η : Measure X) (x : X) :
    StochLE (negCone C) η (Measure.dirac x) ↔ ∀ g ∈ C, g x ≤ ∫ y, g y ∂η := by
  constructor
  · intro h g hg
    have := h (-g) (neg_mem_negCone hg)
    simp only [Pi.neg_apply, integral_neg] at this
    rw [integral_dirac' _ _ (hC.measurable_of_mem hg).stronglyMeasurable] at this
    linarith
  · intro h g hg
    have hm : Measurable g := by simpa using (hC.measurable_of_mem hg).neg
    have := h _ hg
    simp only [Pi.neg_apply, integral_neg] at this
    rw [integral_dirac' _ _ hm.stronglyMeasurable]
    linarith

lemma dirac_comp (P : Kernel X X) (x : X) : P ∘ₘ Measure.dirac x = P x :=
  Measure.dirac_bind P.measurable x

/-- The kernel equal to `η` at `x` and to the identity elsewhere. -/
noncomputable def kernelAt [MeasurableSingletonClass X] (x : X) (η : ProbabilityMeasure X) :
    Kernel X X := by
  classical
  exact Kernel.piecewise (measurableSet_singleton x) (Kernel.const X (η : Measure X))
    (Kernel.deterministic id measurable_id)

instance [MeasurableSingletonClass X] (x : X) (η : ProbabilityMeasure X) :
    IsMarkovKernel (kernelAt x η) := by
  unfold kernelAt; infer_instance

lemma kernelAt_apply_self [MeasurableSingletonClass X] (x : X) (η : ProbabilityMeasure X) :
    kernelAt x η x = (η : Measure X) := by
  classical
  unfold kernelAt
  rw [Kernel.piecewise_apply]
  simp

lemma kernelAt_apply_ne [MeasurableSingletonClass X] (x : X) (η : ProbabilityMeasure X) {y : X}
    (hy : y ≠ x) : kernelAt x η y = Measure.dirac y := by
  classical
  unfold kernelAt
  rw [Kernel.piecewise_apply]
  simp [hy, Kernel.deterministic_apply]

end Sec4

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

section Sec4b
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

lemma mem_Psi_iff [OpensMeasurableSpace X] {C : Set (X → ℝ)} (hC : IsRegularCone C)
    (P : Kernel X X) :
    P ∈ Psi C ↔ IsMarkovKernel P ∧ ∀ x, StochLE (negCone C) (P x) (Measure.dirac x) := by
  simp only [Psi, Set.mem_ofPred_eq, stochLE_negCone_dirac_iff hC]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun x g hg => h2 g hg x⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun g hg x => h2 x g hg⟩

/-- Information improvement by `Ψ(C)` implies value improvement. -/
lemma valueLE_of_mem_Psi [OpensMeasurableSpace X] [PseudoMetrizableSpace X]
    {C : Set (X → ℝ)} (hC : IsRegularCone C) {P : Kernel X X} (hP : P ∈ Psi C)
    {μ ν : ProbabilityMeasure X} (hν : (ν : Measure X) = P ∘ₘ (μ : Measure X)) :
    ValueLE C μ ν := by
  obtain ⟨hPm, hPx⟩ := (mem_Psi_iff hC P).1 hP
  rw [valueLE_iff_stochLE, hν]
  exact stochLE_comp hC.isTestCone_negCone (μ : Measure X) P (ae_of_all _ hPx)

lemma valueLE_of_infoLE_Psi [OpensMeasurableSpace X] [PseudoMetrizableSpace X]
    {C : Set (X → ℝ)} (hC : IsRegularCone C) {μ ν : ProbabilityMeasure X}
    (h : InfoLE (Psi C) μ ν) : ValueLE C μ ν := by
  obtain ⟨P, hP, hν⟩ := h
  exact valueLE_of_mem_Psi hC hP hν

variable [CompactSpace X] [PolishSpace X] [BorelSpace X]

/-- Sections of `Ψ(C)`. -/
lemma mem_kernelSection_Psi_iff {C : Set (X → ℝ)} (hC : IsRegularCone C) (x : X)
    (η : ProbabilityMeasure X) :
    (η : Measure X) ∈ kernelSection (Psi C) x ↔
      ∀ g ∈ C, Continuous g → g x ≤ ∫ y, g y ∂(η : Measure X) := by
  constructor
  · rintro ⟨P, hP, hPx⟩ g hg _
    rw [← hPx]
    exact hP.2 g hg x
  · intro h
    have hle : StochLE (negCone C) (η : Measure X) (Measure.dirac x) := by
      refine stochLE_of_continuous hC.isTestCone_negCone fun g hg hgc => ?_
      have := h (-g) hg hgc.neg
      simp only [Pi.neg_apply, integral_neg] at this
      rw [integral_dirac' _ _ hgc.measurable.stronglyMeasurable]
      linarith
    refine ⟨kernelAt x η, (mem_Psi_iff hC _).2 ⟨inferInstance, fun y => ?_⟩,
      kernelAt_apply_self x η⟩
    by_cases hy : y = x
    · subst hy; rw [kernelAt_apply_self]; exact hle
    · rw [kernelAt_apply_ne x η hy]; exact fun _ _ => le_rfl

lemma IsRegularCone.isRegularKernelSet_Psi {C : Set (X → ℝ)} (hC : IsRegularCone C) :
    IsRegularKernelSet (Psi C) where
  markov P hP := hP.1
  closedGraph := by
    unfold HasClosedGraph
    have : {q : X × ProbabilityMeasure X | (q.2 : Measure X) ∈ kernelSection (Psi C) q.1} =
        ⋂ g ∈ {g : C(X, ℝ) | (g : X → ℝ) ∈ C},
          {q : X × ProbabilityMeasure X | g q.1 ≤ ∫ y, g y ∂(q.2 : Measure X)} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, mem_kernelSection_Psi_iff hC]
      constructor
      · intro h g hg; exact h g hg g.continuous
      · intro h g hg hgc; exact h ⟨g, hgc⟩ hg
    rw [this]
    exact isClosed_biInter fun g _ => isClosed_le (g.continuous.comp continuous_fst)
      ((ProbabilityMeasure.continuous_integral_continuousMap g).comp continuous_snd)
  id_mem := by
    refine ⟨inferInstance, fun g hg x => ?_⟩
    rw [Kernel.id_apply, integral_dirac' _ _ (hC.measurable_of_mem hg).stronglyMeasurable]
  convex := by
    intro P hP Q hQ t ht R hR
    have hPm := hP.1
    have hQm := hQ.1
    have hRm : IsMarkovKernel R := ⟨fun x => ⟨by
      rw [hR x]
      simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add ht.1 (by linarith [ht.2])]
      simp⟩⟩
    refine ⟨hRm, fun g hg x => ?_⟩
    have hi : ∀ (m : Measure X) [IsFiniteMeasure m], Integrable g m :=
      fun m _ => hC.integrable_of_mem hg m
    rw [hR x, integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
      ((hi _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (by linarith [ht.2])]
    have h1 := hP.2 g hg x
    have h2 := hQ.2 g hg x
    simp only [smul_eq_mul]
    have h3 : 0 ≤ 1 - t := by linarith [ht.2]
    nlinarith [ht.1]
  rect := by
    intro P hP hsec
    refine ⟨hP, fun g hg x => ?_⟩
    obtain ⟨Q, hQ, hQx⟩ := hsec x
    rw [← hQx]
    exact hQ.2 g hg x

end Sec4b

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

section Sep
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [MeasurableSpace X]
  [BorelSpace X]

/-- Distinct probability measures are distinguished by a continuous function. -/
lemma exists_integral_ne {ζ η : ProbabilityMeasure X} (h : ζ ≠ η) :
    ∃ f : C(X, ℝ), ∫ x, f x ∂(ζ : Measure X) ≠ ∫ x, f x ∂(η : Measure X) := by
  by_contra hcon
  push Not at hcon
  apply h
  have : (ζ : Measure X) = (η : Measure X) :=
    ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => hcon f.toContinuousMap
  exact Subtype.ext this

/-- **Separation in `Δ(X)`.** A point outside a closed mixture-convex set of probability measures is
strictly separated from it by the integral of a continuous function. -/
theorem exists_separating {K : Set (ProbabilityMeasure X)} (hKc : IsClosed K)
    (hKconv : MixConvex IsMix K) {η : ProbabilityMeasure X} (hη : η ∉ K) :
    ∃ h : C(X, ℝ), ∀ ζ ∈ K, ∫ x, h x ∂(ζ : Measure X) < ∫ x, h x ∂(η : Measure X) := by
  classical
  -- a distinguishing function for every point
  have hf : ∀ ζ : ProbabilityMeasure X, ∃ f : C(X, ℝ), ζ ≠ η →
      ∫ x, f x ∂(ζ : Measure X) ≠ ∫ x, f x ∂(η : Measure X) := by
    intro ζ
    by_cases hz : ζ = η
    · exact ⟨0, fun h => absurd hz h⟩
    · obtain ⟨f, hf⟩ := exists_integral_ne hz
      exact ⟨f, fun _ => hf⟩
  choose f hf using hf
  let d : ProbabilityMeasure X → ℝ := fun ζ =>
    |∫ x, f ζ x ∂(ζ : Measure X) - ∫ x, f ζ x ∂(η : Measure X)|
  let U : ProbabilityMeasure X → Set (ProbabilityMeasure X) := fun ζ =>
    {ζ' | d ζ / 2 < |∫ x, f ζ x ∂(ζ' : Measure X) - ∫ x, f ζ x ∂(η : Measure X)|}
  have hUo : ∀ ζ, IsOpen (U ζ) := fun ζ =>
    isOpen_lt continuous_const
      (((ProbabilityMeasure.continuous_integral_continuousMap (f ζ)).sub continuous_const).abs)
  have hcov : K ⊆ ⋃ ζ, U ζ := by
    intro ζ hζ
    refine Set.mem_iUnion.2 ⟨ζ, ?_⟩
    have hne : ζ ≠ η := fun h => hη (h ▸ hζ)
    have hpos : 0 < d ζ := abs_pos.2 (sub_ne_zero.2 (hf ζ hne))
    show d ζ / 2 < d ζ
    linarith
  obtain ⟨t, ht⟩ := hKc.isCompact.elim_finite_subcover U hUo hcov
  -- the finite-dimensional picture
  let E := (t → ℝ)
  let T : ProbabilityMeasure X → E := fun ζ i =>
    ∫ x, f i x ∂(ζ : Measure X) - ∫ x, f i x ∂(η : Measure X)
  have hTc : Continuous T := continuous_pi fun i =>
    (ProbabilityMeasure.continuous_integral_continuousMap (f i)).sub continuous_const
  have hAc : IsCompact (T '' K) := hKc.isCompact.image hTc
  have hAconv : Convex ℝ (T '' K) := by
    rintro _ ⟨ζ₁, hζ₁, rfl⟩ _ ⟨ζ₂, hζ₂, rfl⟩ a b ha hb hab
    have hb' : b = 1 - a := by linarith
    subst hb'
    have hmem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    obtain ⟨ρ, hρ⟩ := exists_isMix hmem ζ₁ ζ₂
    refine ⟨ρ, hKconv ζ₁ hζ₁ ζ₂ hζ₂ a hmem ρ hρ, ?_⟩
    ext i
    change _ = a * (∫ x, f i x ∂(ζ₁ : Measure X) - ∫ x, f i x ∂(η : Measure X)) +
      (1 - a) * (∫ x, f i x ∂(ζ₂ : Measure X) - ∫ x, f i x ∂(η : Measure X))
    simp only [T]
    rw [integral_isMix hmem hρ (integrable_of_continuous (f i).continuous _)
      (integrable_of_continuous (f i).continuous _)]
    ring
  have hdisj : Disjoint (T '' K) {0} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨ζ, hζ, hTz⟩
    obtain ⟨i, hi, hiU⟩ := Set.mem_iUnion₂.1 (ht hζ)
    have h0 : ∫ x, f i x ∂(ζ : Measure X) - ∫ x, f i x ∂(η : Measure X) = 0 :=
      congrFun hTz ⟨i, hi⟩
    simp only [U, Set.mem_ofPred_eq, h0, abs_zero] at hiU
    have : 0 ≤ d i := abs_nonneg _
    linarith
  obtain ⟨φ, u, v, hφu, huv, hφv⟩ := geometric_hahn_banach_compact_closed hAconv hAc
    (convex_singleton 0) isClosed_singleton hdisj
  have hφ0 : φ 0 = 0 := map_zero φ
  have hneg : ∀ ζ ∈ K, φ (T ζ) < 0 := by
    intro ζ hζ
    have h1 := hφu (T ζ) ⟨ζ, hζ, rfl⟩
    have h2 := hφv 0 rfl
    linarith
  let c : t → ℝ := fun i => φ (fun j => if i = j then 1 else 0)
  let h : C(X, ℝ) := ⟨fun x => ∑ i : t, c i * f i x,
    continuous_finsetSum _ fun i _ => continuous_const.mul (f i).continuous⟩
  refine ⟨h, fun ζ hζ => ?_⟩
  have hexp : ∀ μ : ProbabilityMeasure X,
      ∫ x, h x ∂(μ : Measure X) = ∑ i : t, c i * ∫ x, f i x ∂(μ : Measure X) := by
    intro μ
    change ∫ x, (∑ i : t, c i * f i x) ∂(μ : Measure X) = _
    rw [integral_finsetSum _ fun (i : t) _ =>
      (integrable_of_continuous (f i).continuous _).const_mul (c i)]
    simp only [integral_const_mul]
  have hφT : φ (T ζ) = ∑ i, T ζ i * c i := by
    have := LinearMap.pi_apply_eq_sum_univ (φ : E →ₗ[ℝ] ℝ) (T ζ)
    simpa [smul_eq_mul, c] using this
  have := hneg ζ hζ
  rw [hφT] at this
  rw [hexp, hexp]
  have e : ∑ i, T ζ i * c i =
      ∑ i, c i * ∫ x, f i x ∂(ζ : Measure X) - ∑ i, c i * ∫ x, f i x ∂(η : Measure X) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [T]; ring
  linarith

end Sep

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

/-- Continuous approximation from above of a bounded upper semicontinuous function on a
pseudometrizable space (Lipschitz regularization `h_n(x) = sup_y (f y - n d(x,y))`). -/
lemma exists_cont_approx_usc {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    {f : X → ℝ} (hf : UpperSemicontinuous f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    ∃ h : ℕ → C(X, ℝ), Antitone (fun n => (h n : X → ℝ)) ∧ (∀ n x, f x ≤ h n x) ∧
      (∀ n x, |h n x| ≤ B) ∧ ∀ x, Tendsto (fun n => h n x) atTop (𝓝 (f x)) := by
  letI := pseudoMetrizableSpacePseudoMetric X
  let g : ℕ → X → ℝ := fun n x => ⨆ y, (f y - n * dist x y)
  have hbdd : ∀ (n : ℕ) x, BddAbove (Set.range fun y => f y - n * dist x y) := by
    intro n x
    refine ⟨B, ?_⟩
    rintro _ ⟨y, rfl⟩
    have := (abs_le.1 (hB y)).2
    have : 0 ≤ (n : ℝ) * dist x y := by positivity
    linarith
  have hge : ∀ n x, f x ≤ g n x := by
    intro n x
    have := le_ciSup (hbdd n x) x
    simpa using this
  have hle : ∀ n x, g n x ≤ B := by
    intro n x
    haveI : Nonempty X := ⟨x⟩
    refine ciSup_le fun y => ?_
    have := (abs_le.1 (hB y)).2
    have : 0 ≤ (n : ℝ) * dist x y := by positivity
    linarith
  have hlip : ∀ (n : ℕ) x x', g n x ≤ g n x' + n * dist x x' := by
    intro n x x'
    haveI : Nonempty X := ⟨x⟩
    refine ciSup_le fun y => ?_
    have h1 := le_ciSup (hbdd n x') y
    have h2 : dist x' y ≤ dist x x' + dist x y := by
      have := dist_triangle x' x y
      rw [dist_comm x' x] at this; exact this
    have : (n : ℝ) * dist x' y ≤ n * dist x x' + n * dist x y := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
    linarith
  have hcont : ∀ n, Continuous (g n) := fun n =>
    (LipschitzWith.of_le_add_mul' (n : ℝ) (hlip n)).continuous
  refine ⟨fun n => ⟨g n, hcont n⟩, ?_, hge, ?_, ?_⟩
  · intro m n hmn x
    haveI : Nonempty X := ⟨x⟩
    refine ciSup_le fun y => ?_
    have h1 := le_ciSup (hbdd m x) y
    have : (m : ℝ) * dist x y ≤ n * dist x y :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 hmn) dist_nonneg
    change f y - n * dist x y ≤ g m x
    linarith
  · intro n x
    show |g n x| ≤ B
    rw [abs_le]
    have := (abs_le.1 (hB x)).1
    exact ⟨by linarith [hge n x], hle n x⟩
  · intro x
    haveI : Nonempty X := ⟨x⟩
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hge n x), fun a ha => ?_⟩
    have hε : f x < (f x + a) / 2 := by linarith
    have hev := hf x _ hε
    obtain ⟨δ, hδ, hδf⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * B / δ)
    filter_upwards [eventually_ge_atTop N] with n hn
    refine lt_of_le_of_lt (ciSup_le fun y => ?_) (show (f x + a) / 2 < a by linarith)
    by_cases hy : dist y x < δ
    · have := hδf hy
      have : 0 ≤ (n : ℝ) * dist x y := by positivity
      linarith
    · push Not at hy
      have hnN : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      have h1 : 2 * B < N * δ := by rwa [div_lt_iff₀ hδ] at hN
      have h2 : (N : ℝ) * δ ≤ n * dist x y := by
        rw [dist_comm]
        exact mul_le_mul hnN hy hδ.le (Nat.cast_nonneg n)
      have h3 := (abs_le.1 (hB y)).2
      have h4 := (abs_le.1 (hB x)).1
      linarith

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Under min-closure, a bounded function has a least majorant in `D` (with respect to continuous
majorants in `D`). -/
lemma exists_least_majorant [CompactSpace X] [PseudoMetrizableSpace X] [SeparableSpace X]
    {D : Set (X → ℝ)} (hD : IsTestCone D) (hmin : MinClosed D) {f : X → ℝ} {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) :
    ∃ fb ∈ D, f ≤ fb ∧ ∀ k : C(X, ℝ), (k : X → ℝ) ∈ D → f ≤ k → fb ≤ k := by
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨fun _ => 0, hD.const_mem 0, fun x => isEmptyElim x, fun k _ _ x => isEmptyElim x⟩
  letI := pseudoMetrizableSpacePseudoMetric X
  haveI : SecondCountableTopology X := inferInstance
  let S : Set C(X, ℝ) := {k | (k : X → ℝ) ∈ D ∧ f ≤ k}
  have hS : (ContinuousMap.const X B) ∈ S :=
    ⟨hD.const_mem B, fun x => (le_abs_self _).trans (hB x)⟩
  haveI : Nonempty S := ⟨⟨_, hS⟩⟩
  obtain ⟨u, hu⟩ := exists_dense_seq S
  let F : ℕ → X → ℝ := fun k => ((u k : C(X, ℝ)) : X → ℝ)
  have hFlow : ∀ k y, f y ≤ F k y := fun k y => (u k).2.2 y
  have hbdd : ∀ y, BddBelow (Set.range fun k => F k y) :=
    fun y => ⟨f y, by rintro _ ⟨k, rfl⟩; exact hFlow k y⟩
  let fb : X → ℝ := fun y => ⨅ k, F k y
  have hlim : ∀ y, Tendsto (fun n => runMin F n y) atTop (𝓝 (fb y)) := by
    intro y
    have hanti : Antitone fun n => runMin F n y := fun a b hab => runMin_antitone F hab y
    have hb : BddBelow (Set.range fun n => runMin F n y) :=
      ⟨f y, by rintro _ ⟨n, rfl⟩; exact le_runMin F y _ (fun k => hFlow k y) n⟩
    have := tendsto_atTop_ciInf hanti hb
    convert this using 2
    apply le_antisymm
    · exact le_ciInf fun n => le_runMin F y _ (fun k => ciInf_le (hbdd y) k) n
    · exact le_ciInf fun k => (ciInf_le hb k).trans (runMin_le F k y)
  have hfb_le_S : ∀ k : S, ∀ y, fb y ≤ (k : C(X, ℝ)) y := by
    intro k y
    have hcl : IsClosed {k' : S | fb y ≤ (k' : C(X, ℝ)) y} :=
      isClosed_le continuous_const
        ((continuous_eval_const y).comp continuous_subtype_val)
    have hsub : Set.range u ⊆ {k' : S | fb y ≤ (k' : C(X, ℝ)) y} := by
      rintro _ ⟨k, rfl⟩
      exact ciInf_le (hbdd y) k
    have := hcl.closure_subset_iff.2 hsub
    rw [hu.closure_range] at this
    exact this (Set.mem_univ k)
  have hfb_mem : fb ∈ D := by
    refine hD.closed_dec (runMin F) fb (runMin_mem hmin fun k => (u k).2.1)
      (runMin_antitone F) ⟨B, fun y => ?_⟩ hlim
    have h1 : fb y ≤ B := hfb_le_S ⟨_, hS⟩ y
    have h2 : f y ≤ fb y := le_ciInf fun k => hFlow k y
    have h3 := (abs_le.1 (hB y)).1
    rw [abs_le]; constructor <;> linarith
  exact ⟨fb, hfb_mem, fun y => le_ciInf fun k => hFlow k y,
    fun k hk hfk y => hfb_le_S ⟨k, hk, hfk⟩ y⟩

/-- **Pointwise duality.** If every continuous `k ∈ D` dominating the continuous `h` satisfies
`c ≤ k x₀`, then some `η ⪯_D δ_{x₀}` has `c ≤ ∫ h dη`. -/
lemma exists_orbit_ge [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X] [BorelSpace X]
    {D : Set (X → ℝ)} (hD : IsTestCone D) (h : C(X, ℝ)) (x0 : X) (c : ℝ)
    (hc : ∀ k : C(X, ℝ), (k : X → ℝ) ∈ D → (∀ y, h y ≤ k y) → c ≤ k x0) :
    ∃ η : ProbabilityMeasure X, StochLE D (η : Measure X) (Measure.dirac x0) ∧
      c ≤ ∫ x, h x ∂(η : Measure X) := by
  let S : C(X, ℝ) → Set ℝ := fun F =>
    {a | ∃ g ∈ D, Continuous g ∧ (∀ y, F y ≤ g y) ∧ g x0 ≤ a}
  have hne : ∀ F, (S F).Nonempty := by
    intro F
    exact ⟨‖F‖, fun _ => ‖F‖, hD.const_mem _, continuous_const,
      fun y => (le_abs_self _).trans (F.norm_coe_le_norm y), le_rfl⟩
  have hlow : ∀ F, ∀ a ∈ S F, F x0 ≤ a := by
    rintro F a ⟨g, -, -, hg, ha⟩
    exact (hg x0).trans ha
  have hbdd : ∀ F, BddBelow (S F) := fun F => ⟨F x0, hlow F⟩
  have hadd : ∀ F G a b, a ∈ S F → b ∈ S G → a + b ∈ S (F + G) := by
    rintro F G a b ⟨g, hg, hgc, hFg, ha⟩ ⟨g', hg', hgc', hGg, hb⟩
    refine ⟨g + g', hD.add_mem g hg g' hg', hgc.add hgc', fun y => ?_, ?_⟩
    · simp only [ContinuousMap.add_apply, Pi.add_apply]
      linarith [hFg y, hGg y]
    · simp only [Pi.add_apply]; linarith
  have hsmul : ∀ c : ℝ, 0 < c → ∀ F a, a ∈ S F → c * a ∈ S (c • F) := by
    rintro c hc F a ⟨g, hg, hgc, hFg, ha⟩
    refine ⟨c • g, hD.smul_mem g hg c hc.le, hgc.const_smul c, fun y => ?_, ?_⟩
    · simp only [ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hFg y) hc.le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left ha hc.le
  have hsmul' : ∀ c : ℝ, 0 < c → ∀ F a, a ∈ S (c • F) → a / c ∈ S F := by
    rintro c hc F a ⟨g, hg, hgc, hFg, ha⟩
    refine ⟨c⁻¹ • g, hD.smul_mem g hg _ (inv_nonneg.2 hc.le), hgc.const_smul _, fun y => ?_, ?_⟩
    · have h1 := hFg y
      simp only [ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left ha (inv_nonneg.2 hc.le)
  obtain ⟨N_hom, N_add⟩ := sInf_sublinear S hne hbdd hadd hsmul hsmul'
  let N : C(X, ℝ) → ℝ := fun F => sInf (S F)
  have h0 : (0 : X → ℝ) ∈ D := hD.const_mem 0
  have N_nonpos : ∀ F : C(X, ℝ), (∀ y, F y ≤ 0) → N F ≤ 0 :=
    fun F hF => csInf_le (hbdd F) ⟨0, h0, continuous_const, hF, le_rfl⟩
  have N_one : N 1 ≤ 1 :=
    csInf_le (hbdd 1) ⟨fun _ => 1, hD.const_mem 1, continuous_const, fun y => by simp, le_rfl⟩
  have N_neg_one : N (-1) ≤ -1 :=
    csInf_le (hbdd (-1)) ⟨fun _ => -1, hD.const_mem (-1), continuous_const,
      fun y => by simp, le_rfl⟩
  have N_zero : 0 ≤ N 0 := le_csInf (hne 0) fun a ha => by simpa using hlow 0 a ha
  have N_zero' : N 0 = 0 := le_antisymm (N_nonpos 0 fun _ => le_rfl) N_zero
  have H : ∀ c : ℝ, c • h = 0 → (RingHom.id ℝ) c • N h = 0 := by
    intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · have : h = 0 := (smul_eq_zero.1 hc).resolve_left hc0
      simp [this, N_zero']
  let ℓ : C(X, ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' h (N h) H
  have hℓ : ∀ F : ℓ.domain, ℓ F ≤ N F := by
    rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have := LinearPMap.mkSpanSingleton'_apply h (N h) H c hz
    simp only [RingHom.id_apply, smul_eq_mul] at this
    rw [this]
    exact mkSpan_le N N_hom N_add N_zero h c
  obtain ⟨π, hπ, hle, heq⟩ :=
    exists_prob_of_sublinear N N_hom N_add N_nonpos N_one N_neg_one ℓ hℓ
  have hh : ∫ x, h x ∂π = N h := by
    have := heq ⟨h, Submodule.mem_span_singleton_self h⟩
    rw [this]
    exact LinearPMap.mkSpanSingleton'_apply_self h (N h) H _
  refine ⟨⟨π, hπ⟩, ?_, ?_⟩
  · change StochLE D π (Measure.dirac x0)
    haveI := hπ
    refine stochLE_of_continuous hD fun g hg hgc => ?_
    have h1 := hle ⟨g, hgc⟩
    have h2 : N ⟨g, hgc⟩ ≤ g x0 :=
      csInf_le (hbdd _) ⟨g, hg, hgc, fun y => le_rfl, le_rfl⟩
    rw [integral_dirac]
    exact h1.trans h2
  · change c ≤ ∫ x, h x ∂π
    rw [hh]
    refine le_csInf (hne h) ?_
    rintro a ⟨g, hg, hgc, hhg, ha⟩
    exact (hc ⟨g, hgc⟩ hg hhg).trans ha

/-- **H1 core.** Under min-closure, a bounded upper semicontinuous `f` with
`∫ f dη ≤ f x` whenever `η ⪯_D δ_x` belongs to `D`. -/
theorem mem_of_dirac_monotone [CompactSpace X] [PolishSpace X] [BorelSpace X]
    {D : Set (X → ℝ)} (hD : IsTestCone D) (hmin : MinClosed D) {f : X → ℝ} (hf : IsBddUSC f)
    (hmono : ∀ x (η : ProbabilityMeasure X), StochLE D (η : Measure X) (Measure.dirac x) →
      ∫ y, f y ∂(η : Measure X) ≤ f x) : f ∈ D := by
  obtain ⟨B, hB⟩ := hf.2
  obtain ⟨fb, hfbD, hffb, hfbmin⟩ := exists_least_majorant hD hmin hB
  obtain ⟨h, hanti, hfh, hhB, hlim⟩ := exists_cont_approx_usc hf.1 B hB
  suffices hfbf : fb = f by rw [← hfbf]; exact hfbD
  funext x0
  refine le_antisymm ?_ (hffb x0)
  let A : ℕ → Set (ProbabilityMeasure X) := fun n =>
    orbit D (diracPM x0) ∩ {η | fb x0 ≤ ∫ x, h n x ∂(η : Measure X)}
  have hAcl : ∀ n, IsClosed (A n) := fun n =>
    (isClosed_orbit hD _).inter (isClosed_le continuous_const
      (ProbabilityMeasure.continuous_integral_continuousMap (h n)))
  have hAne : ∀ n, (A n).Nonempty := by
    intro n
    obtain ⟨η, hη, hηc⟩ := exists_orbit_ge hD (h n) x0 (fb x0) fun k hk hhk =>
      hfbmin k hk (fun y => (hfh n y).trans (hhk y)) x0
    exact ⟨η, hη, hηc⟩
  have hAdec : ∀ n, A (n + 1) ⊆ A n := by
    rintro n η ⟨hη, hηc⟩
    refine ⟨hη, show fb x0 ≤ _ from (show fb x0 ≤ _ from hηc).trans ?_⟩
    exact integral_mono (integrable_of_continuous (h (n + 1)).continuous _)
      (integrable_of_continuous (h n).continuous _) (hanti (Nat.le_succ n))
  obtain ⟨η, hη⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A hAdec
    hAne (hAcl 0).isCompact hAcl
  rw [Set.mem_iInter] at hη
  have hlimint : Tendsto (fun n => ∫ x, h n x ∂(η : Measure X)) atTop
      (𝓝 (∫ x, f x ∂(η : Measure X))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => (h n).continuous.aestronglyMeasurable) (integrable_const B) (fun n => ?_)
      (Eventually.of_forall hlim)
    exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hhB n x
  have h1 : fb x0 ≤ ∫ x, f x ∂(η : Measure X) :=
    ge_of_tendsto' hlimint fun n => (hη n).2
  exact h1.trans (hmono x0 η (hη 0).1)

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

section T3a
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

lemma IsBddLSC.measurable [OpensMeasurableSpace X] {g : X → ℝ} (hg : IsBddLSC g) :
    Measurable g :=
  hg.1.measurable

lemma IsBddLSC.integrable [OpensMeasurableSpace X] {g : X → ℝ} (hg : IsBddLSC g)
    (μ : Measure X) [IsFiniteMeasure μ] : Integrable g μ := by
  obtain ⟨B, hB⟩ := hg.2
  exact Integrable.of_bound hg.measurable.aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)

/-- `Φ(Ps)` is max-closed. -/
lemma maxClosed_Phi [OpensMeasurableSpace X] (Ps : Set (Kernel X X))
    (hm : ∀ P ∈ Ps, IsMarkovKernel P) : MaxClosed (Phi Ps) := by
  rintro g₁ ⟨hg₁, hP₁⟩ g₂ ⟨hg₂, hP₂⟩
  obtain ⟨B₁, hB₁⟩ := hg₁.2
  obtain ⟨B₂, hB₂⟩ := hg₂.2
  have hl : IsBddLSC (fun x => max (g₁ x) (g₂ x)) := by
    refine ⟨hg₁.1.sup hg₂.1, max B₁ B₂, fun x => ?_⟩
    have h1 := hB₁ x
    have h2 := hB₂ x
    rw [abs_le] at h1 h2 ⊢
    constructor
    · exact le_max_of_le_left (by linarith [le_max_left B₁ B₂])
    · exact max_le (h1.2.trans (le_max_left _ _)) (h2.2.trans (le_max_right _ _))
  refine ⟨hl, fun P hP x => ?_⟩
  haveI := hm P hP
  have i1 := hg₁.integrable (P x)
  have i2 := hg₂.integrable (P x)
  have im := hl.integrable (P x)
  exact max_le ((hP₁ P hP x).trans (integral_mono i1 im fun y => le_max_left _ _))
    ((hP₂ P hP x).trans (integral_mono i2 im fun y => le_max_right _ _))

variable [CompactSpace X] [PolishSpace X] [BorelSpace X]

/-- **H1.** For a regular max-closed cone, `Φ(Ψ(C)) = C`. -/
theorem Phi_Psi_eq {C : Set (X → ℝ)} (hC : IsRegularCone C) (hmax : MaxClosed C) :
    Phi (Psi C) = C := by
  apply Set.Subset.antisymm
  · rintro g ⟨hg, hgP⟩
    have hD := hC.isTestCone_negCone
    have hmin := (maxClosed_iff_minClosed_negCone C).1 hmax
    obtain ⟨B, hB⟩ := hg.2
    have hf : IsBddUSC (-g) := ⟨hg.1.neg, B, fun x => by simpa using hB x⟩
    have key := mem_of_dirac_monotone hD hmin hf fun x η hη => by
      have hK : kernelAt x η ∈ Psi C := by
        refine (mem_Psi_iff hC _).2 ⟨inferInstance, fun y => ?_⟩
        by_cases hy : y = x
        · subst hy; rw [kernelAt_apply_self]; exact hη
        · rw [kernelAt_apply_ne x η hy]; exact fun _ _ => le_rfl
      have := hgP _ hK x
      rw [kernelAt_apply_self] at this
      simp only [Pi.neg_apply, integral_neg]
      linarith
    simpa [negCone] using key
  · intro g hg
    exact ⟨hC.bddLSC g hg, fun P hP x => hP.2 g hg x⟩

lemma valueLE_dirac_iff {C : Set (X → ℝ)} (hC : IsRegularCone C) (x : X)
    (η : ProbabilityMeasure X) :
    ValueLE C (diracPM x) η ↔ ∀ g ∈ C, g x ≤ ∫ y, g y ∂(η : Measure X) := by
  rw [valueLE_iff_stochLE]
  exact stochLE_negCone_dirac_iff hC (η : Measure X) x

lemma mem_Psi_iff_valueLE {C : Set (X → ℝ)} (hC : IsRegularCone C) (P : Kernel X X)
    [IsMarkovKernel P] :
    P ∈ Psi C ↔ ∀ x, ValueLE C (diracPM x) (⟨P x, inferInstance⟩ : ProbabilityMeasure X) := by
  constructor
  · intro h x; exact (valueLE_dirac_iff hC x _).2 fun g hg => h.2 g hg x
  · intro h; exact ⟨inferInstance, fun g hg x => (valueLE_dirac_iff hC x _).1 (h x) g hg⟩

/-- (a) ⇒ (e). -/
theorem a_to_e {C : Set (X → ℝ)} {Ps : Set (Kernel X X)} (hC : IsRegularCone C)
    (hP : IsRegularKernelSet Ps) (ha : IsBlackwellConsistentPair C Ps) :
    MaxClosed C ∧ Ps = Psi C := by
  constructor
  · have hT := theorem_1' (negCone C) hC.isTestCone_negCone
    rw [maxClosed_iff_minClosed_negCone]
    refine (hT.out 0 2).2 ?_
    intro μ ν hνμ
    have hv : ValueLE C μ ν := (valueLE_iff_stochLE μ ν).2 hνμ
    obtain ⟨P, hPs, hνeq⟩ := (ha μ ν).1 hv
    have hPm := hP.markov P hPs
    refine ⟨P, hPm, hνeq, fun x => ?_⟩
    have hinfo : InfoLE Ps (diracPM x) ⟨P x, inferInstance⟩ :=
      ⟨P, hPs, (dirac_comp P x).symm⟩
    exact (valueLE_iff_stochLE _ _).1 ((ha _ _).2 hinfo)
  · ext P
    constructor
    · intro hPs
      haveI := hP.markov P hPs
      refine (mem_Psi_iff_valueLE hC P).2 fun x => (ha _ _).2 ?_
      exact ⟨P, hPs, (dirac_comp P x).symm⟩
    · intro hPsi
      haveI := hPsi.1
      refine hP.rect P hPsi.1 fun x => ?_
      obtain ⟨Q, hQ, hQx⟩ := (ha _ _).1 ((mem_Psi_iff_valueLE hC P).1 hPsi x)
      refine ⟨Q, hQ, ?_⟩
      change P x = Q ∘ₘ Measure.dirac x at hQx
      rw [hQx, dirac_comp]

/-- (e) ⇒ (a). -/
theorem e_to_a {C : Set (X → ℝ)} {Ps : Set (Kernel X X)} (hC : IsRegularCone C)
    (he : MaxClosed C ∧ Ps = Psi C) : IsBlackwellConsistentPair C Ps := by
  obtain ⟨hmax, rfl⟩ := he
  intro μ ν
  constructor
  · intro hv
    have hT := theorem_1' (negCone C) hC.isTestCone_negCone
    have hcoup := (hT.out 0 2).1 ((maxClosed_iff_minClosed_negCone C).1 hmax)
    obtain ⟨P, hPm, hνeq, hP⟩ := hcoup μ ν ((valueLE_iff_stochLE μ ν).1 hv)
    exact ⟨P, (mem_Psi_iff hC P).2 ⟨hPm, hP⟩, hνeq⟩
  · intro h
    exact valueLE_of_infoLE_Psi hC h

/-- (e) ⇒ (b). -/
theorem e_to_b {C : Set (X → ℝ)} {Ps : Set (Kernel X X)} (hC : IsRegularCone C)
    (he : MaxClosed C ∧ Ps = Psi C) : BlackwellInvariant C Ps := by
  obtain ⟨hmax, rfl⟩ := he
  exact ⟨rfl, Phi_Psi_eq hC hmax⟩

/-- (b) ⇒ (e). -/
theorem b_to_e {C : Set (X → ℝ)} {Ps : Set (Kernel X X)} (hP : IsRegularKernelSet Ps)
    (hb : BlackwellInvariant C Ps) : MaxClosed C ∧ Ps = Psi C := by
  refine ⟨?_, hb.1.symm⟩
  rw [← hb.2]
  exact maxClosed_Phi Ps hP.markov

/-- `Ψ(C)` is composition-closed. -/
lemma compositionClosed_Psi {C : Set (X → ℝ)} (hC : IsRegularCone C) :
    CompositionClosed (Psi C) := by
  intro P₁ hP₁ P₂ hP₂
  haveI := hP₁.1
  haveI := hP₂.1
  refine ⟨inferInstance, fun g hg x => ?_⟩
  have hgm := hC.measurable_of_mem hg
  obtain ⟨B, hB⟩ := (hC.bddLSC g hg).2
  rw [Kernel.comp_apply]
  change g x ≤ ∫ y, g y ∂(P₁ ∘ₘ P₂ x)
  rw [integral_comp_kernel (P₂ x) P₁ hgm ⟨B, hB⟩]
  refine (hP₂.2 g hg x).trans (integral_mono (hC.integrable_of_mem hg _) ?_ fun y =>
    hP₁.2 g hg y)
  exact Integrable.of_bound (measurable_integral_kernel P₁ hgm).aestronglyMeasurable B
    (Eventually.of_forall fun y => by
      simpa [Real.norm_eq_abs] using abs_integral_kernel_le P₁ hB y)

lemma twiceComp_eq {Ps : Set (Kernel X X)} (hid : Kernel.id ∈ Ps) (hcc : CompositionClosed Ps) :
    twiceComp Ps = Ps := by
  ext Q
  constructor
  · rintro ⟨P₁, h₁, P₂, h₂, rfl⟩; exact hcc P₁ h₁ P₂ h₂
  · intro hQ; exact ⟨Q, hQ, Kernel.id, hid, (Kernel.comp_id Q).symm⟩

/-- (d) ⇒ (c). -/
theorem d_to_c {C : Set (X → ℝ)} {Ps : Set (Kernel X X)} (hP : IsRegularKernelSet Ps)
    (hd : CompositionClosed Ps ∧ C = Phi Ps) : OneShotSufficient Ps ∧ C = Phi Ps := by
  refine ⟨fun f _ x => ?_, hd.2⟩
  rw [twiceComp_eq hP.id_mem hd.1]

/-- (b) ⇒ (d). -/
theorem b_to_d {C : Set (X → ℝ)} {Ps : Set (Kernel X X)} (hC : IsRegularCone C)
    (hb : BlackwellInvariant C Ps) : CompositionClosed Ps ∧ C = Phi Ps := by
  refine ⟨?_, hb.2.symm⟩
  rw [← hb.1]
  exact compositionClosed_Psi hC

/-- Uniqueness of the consistent pair. -/
theorem unique_consistent_pair (R : ProbabilityMeasure X → ProbabilityMeasure X → Prop)
    (hR : IsBlackwellConsistent R) :
    ∃! CP : Set (X → ℝ) × Set (Kernel X X), IsConsistentPairFor R CP.1 CP.2 := by
  obtain ⟨C, Ps, hcons⟩ := hR
  have key : ∀ C Ps, IsConsistentPairFor R C Ps → Ps = Psi C ∧ C = Phi (Psi C) := by
    intro C Ps h
    have ha : IsBlackwellConsistentPair C Ps := fun μ ν => (h.2.1 μ ν).trans (h.2.2 μ ν)
    obtain ⟨hmax, hPs⟩ := a_to_e h.1.1 h.1.2 ha
    exact ⟨hPs, (Phi_Psi_eq h.1.1 hmax).symm⟩
  refine ⟨(C, Ps), hcons, ?_⟩
  rintro ⟨C', Ps'⟩ hcons'
  obtain ⟨h1, h2⟩ := key C Ps hcons
  obtain ⟨h1', h2'⟩ := key C' Ps' hcons'
  have hPsi : Psi C' = Psi C := by
    ext P
    constructor
    · intro hP
      haveI := hP.1
      refine (mem_Psi_iff_valueLE hcons.1.1 P).2 fun x => ?_
      exact (hcons.2.1 _ _).2 ((hcons'.2.1 _ _).1 ((mem_Psi_iff_valueLE hcons'.1.1 P).1 hP x))
    · intro hP
      haveI := hP.1
      refine (mem_Psi_iff_valueLE hcons'.1.1 P).2 fun x => ?_
      exact (hcons'.2.1 _ _).2 ((hcons.2.1 _ _).1 ((mem_Psi_iff_valueLE hcons.1.1 P).1 hP x))
  rw [hPsi] at h1' h2'
  exact Prod.ext (h2'.trans h2.symm) (h1'.trans h1.symm)

end T3a

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

section T3b
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The section `𝒫_y` as a set of probability measures. -/
def Kset (Ps : Set (Kernel X X)) (y : X) : Set (ProbabilityMeasure X) :=
  {ζ | (ζ : Measure X) ∈ kernelSection Ps y}

/-- Mixture of two kernels. -/
noncomputable def mixKernel (t : ℝ) (P Q : Kernel X X) : Kernel X X :=
  ⟨fun x => ENNReal.ofReal t • P x + ENNReal.ofReal (1 - t) • Q x, by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((Kernel.measurable_coe P hs).const_mul _).add ((Kernel.measurable_coe Q hs).const_mul _)⟩

lemma mixKernel_apply (t : ℝ) (P Q : Kernel X X) (x : X) :
    mixKernel t P Q x = ENNReal.ofReal t • P x + ENNReal.ofReal (1 - t) • Q x := rfl

lemma mem_Kset_of_mem {Ps : Set (Kernel X X)} {P : Kernel X X} [IsMarkovKernel P] (hP : P ∈ Ps)
    (y : X) : (⟨P y, inferInstance⟩ : ProbabilityMeasure X) ∈ Kset Ps y :=
  ⟨P, hP, rfl⟩

variable [OpensMeasurableSpace X]

lemma isClosed_Kset {Ps : Set (Kernel X X)} (hP : IsRegularKernelSet Ps) (y : X) :
    IsClosed (Kset Ps y) :=
  hP.closedGraph.preimage (Continuous.prodMk_right y)

lemma dirac_mem_Kset {Ps : Set (Kernel X X)} (hP : IsRegularKernelSet Ps) (y : X) :
    diracPM y ∈ Kset Ps y :=
  ⟨Kernel.id, hP.id_mem, by simp [diracPM, Kernel.id_apply]⟩

lemma mixConvex_Kset {Ps : Set (Kernel X X)} (hP : IsRegularKernelSet Ps) (y : X) :
    MixConvex IsMix (Kset Ps y) := by
  rintro a ⟨P, hP1, hPa⟩ b ⟨Q, hQ1, hQb⟩ t ht c hc
  refine ⟨mixKernel t P Q, hP.convex P hP1 Q hQ1 t ht _ (fun x => rfl), ?_⟩
  change mixKernel t P Q y = (c : Measure X)
  rw [mixKernel_apply, hc]
  simp only at hPa hQb
  rw [hPa, hQb]

lemma kernel_isMarkov_of_mem {Ps : Set (Kernel X X)} (hP : IsRegularKernelSet Ps)
    {P : Kernel X X} (h : P ∈ Ps) : IsMarkovKernel P := hP.markov P h

variable [CompactSpace X] [PolishSpace X] [BorelSpace X]

/-- Separation from a section, with the supremum over the section attained. -/
lemma exists_sep_Kset {Ps : Set (Kernel X X)} (hP : IsRegularKernelSet Ps) {y : X}
    {η : ProbabilityMeasure X} (hη : η ∉ Kset Ps y) :
    ∃ h : C(X, ℝ), ∃ c : ℝ, (∀ ζ ∈ Kset Ps y, ∫ x, h x ∂(ζ : Measure X) ≤ c) ∧
      c < ∫ x, h x ∂(η : Measure X) := by
  obtain ⟨h, hh⟩ := exists_separating (isClosed_Kset hP y) (mixConvex_Kset hP y) hη
  obtain ⟨ζ0, hζ0, hmax⟩ := (isClosed_Kset hP y).isCompact.exists_isMaxOn
    ⟨_, dirac_mem_Kset hP y⟩
    (ProbabilityMeasure.continuous_integral_continuousMap h).continuousOn
  exact ⟨h, _, fun ζ hζ => hmax hζ, hh ζ0 hζ0⟩

lemma abs_integral_le_norm (h : C(X, ℝ)) (μ : Measure X) [IsProbabilityMeasure μ] :
    |∫ x, h x ∂μ| ≤ ‖h‖ := by
  rw [← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => h x) (C := ‖h‖)
    (Eventually.of_forall fun x => h.norm_coe_le_norm x)
  simpa using this

/-- (c) ⇒ (d). -/
theorem c_to_d {C : Set (X → ℝ)} {Ps : Set (Kernel X X)} (hP : IsRegularKernelSet Ps)
    (hc : OneShotSufficient Ps ∧ C = Phi Ps) : CompositionClosed Ps ∧ C = Phi Ps := by
  refine ⟨fun P₁ hP₁ P₂ hP₂ => ?_, hc.2⟩
  haveI := hP.markov P₁ hP₁
  haveI := hP.markov P₂ hP₂
  refine hP.rect _ inferInstance fun x => ?_
  by_contra hx
  let η : ProbabilityMeasure X := ⟨(P₁ ∘ₖ P₂) x, inferInstance⟩
  have hη : η ∉ Kset Ps x := hx
  obtain ⟨h, c, hle, hlt⟩ := exists_sep_Kset hP hη
  have hfu : IsBddUSC (h : X → ℝ) :=
    ⟨h.continuous.upperSemicontinuous, ‖h‖, fun x => by
      rw [← Real.norm_eq_abs]; exact h.norm_coe_le_norm x⟩
  have hos := hc.1 h hfu x
  have h1 : sSup ((fun P : Kernel X X => ∫ y, h y ∂(P x)) '' Ps) ≤ c := by
    refine csSup_le ⟨_, Kernel.id, hP.id_mem, rfl⟩ ?_
    rintro _ ⟨P, hP', rfl⟩
    haveI := hP.markov P hP'
    exact hle _ (mem_Kset_of_mem hP' x)
  have h2 : ∫ y, h y ∂((P₁ ∘ₖ P₂) x) ≤
      sSup ((fun P : Kernel X X => ∫ y, h y ∂(P x)) '' twiceComp Ps) := by
    refine le_csSup ⟨‖h‖, ?_⟩ ⟨_, ⟨P₁, hP₁, P₂, hP₂, rfl⟩, rfl⟩
    rintro _ ⟨Q, ⟨Q₁, hQ₁, Q₂, hQ₂, rfl⟩, rfl⟩
    haveI := hP.markov Q₁ hQ₁
    haveI := hP.markov Q₂ hQ₂
    exact (le_abs_self _).trans (abs_integral_le_norm h _)
  have : ∫ y, h y ∂((P₁ ∘ₖ P₂) x) = ∫ y, h y ∂(η : Measure X) := rfl
  linarith

end T3b

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace StochOptCoupling

section T3c
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X] [PolishSpace X]
  [BorelSpace X]

lemma integrable_of_bdd_meas {g : X → ℝ} (hm : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B)
    (μ : Measure X) [IsFiniteMeasure μ] : Integrable g μ :=
  Integrable.of_bound hm.aestronglyMeasurable B
    (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hB y)

lemma abs_integral_sub_le (φ ψ : C(X, ℝ)) (μ : Measure X) [IsProbabilityMeasure μ] :
    |∫ z, φ z ∂μ - ∫ z, ψ z ∂μ| ≤ ‖φ - ψ‖ := by
  rw [← integral_sub (integrable_of_continuous φ.continuous μ)
    (integrable_of_continuous ψ.continuous μ)]
  exact abs_integral_le_norm (φ - ψ) μ

lemma continuous_integral_pair :
    Continuous fun p : C(X, ℝ) × ProbabilityMeasure X => ∫ z, p.1 z ∂(p.2 : Measure X) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨φ0, ζ0⟩
  have hsplit : ∀ p : C(X, ℝ) × ProbabilityMeasure X,
      ∫ z, φ0 z ∂(p.2 : Measure X) + ∫ z, (p.1 - φ0) z ∂(p.2 : Measure X) =
        ∫ z, p.1 z ∂(p.2 : Measure X) := by
    intro p
    rw [← integral_add (integrable_of_continuous φ0.continuous _)
      (integrable_of_continuous (p.1 - φ0).continuous _)]
    congr 1; ext z; simp
  have h1 : Tendsto (fun p : C(X, ℝ) × ProbabilityMeasure X => ∫ z, φ0 z ∂(p.2 : Measure X))
      (𝓝 (φ0, ζ0)) (𝓝 (∫ z, φ0 z ∂(ζ0 : Measure X))) :=
    ((ProbabilityMeasure.continuous_integral_continuousMap φ0).comp continuous_snd).tendsto _
  have h2 : Tendsto (fun p : C(X, ℝ) × ProbabilityMeasure X =>
      ∫ z, (p.1 - φ0) z ∂(p.2 : Measure X)) (𝓝 (φ0, ζ0)) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun p => ‖p.1 - φ0‖) (fun p => ?_) ?_
    · rw [Real.norm_eq_abs]; exact abs_integral_le_norm _ _
    · have : Tendsto (fun p : C(X, ℝ) × ProbabilityMeasure X => ‖p.1 - φ0‖) (𝓝 (φ0, ζ0))
          (𝓝 ‖φ0 - φ0‖) :=
        ((continuous_fst.sub continuous_const).norm).tendsto _
      simpa using this
  have := h1.add h2
  rw [add_zero] at this
  exact this.congr hsplit

/-- `(y, ζ) ↦ ∫ F(y, z) dζ(z)`. -/
noncomputable def jInt (F : C(X × X, ℝ)) (p : X × ProbabilityMeasure X) : ℝ :=
  ∫ z, F (p.1, z) ∂(p.2 : Measure X)

lemma continuous_jInt (F : C(X × X, ℝ)) : Continuous (jInt F) := by
  have := continuous_integral_pair.comp
    ((F.curry.continuous.comp continuous_fst).prodMk (continuous_snd (X := X)
      (Y := ProbabilityMeasure X)))
  exact this

lemma abs_jInt_le (F : C(X × X, ℝ)) (p : X × ProbabilityMeasure X) : |jInt F p| ≤ ‖F‖ := by
  rw [← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (μ := (p.2 : Measure X)) (f := fun z => F (p.1, z))
    (C := ‖F‖) (Eventually.of_forall fun z => F.norm_coe_le_norm _)
  simpa [jInt] using this

/-- The section supremum `S_F(y) = sup_{ζ ∈ 𝒫_y} ∫ F(y, ·) dζ`. -/
noncomputable def supSec (Ps : Set (Kernel X X)) (F : C(X × X, ℝ)) (y : X) : ℝ :=
  sSup ((fun ζ => jInt F (y, ζ)) '' Kset Ps y)

variable {Ps : Set (Kernel X X)}

lemma supSec_spec (hP : IsRegularKernelSet Ps) (F : C(X × X, ℝ)) (y : X) :
    ∃ ζ ∈ Kset Ps y, jInt F (y, ζ) = supSec Ps F y ∧
      ∀ ζ' ∈ Kset Ps y, jInt F (y, ζ') ≤ supSec Ps F y := by
  obtain ⟨ζ0, hζ0, hmax⟩ := (isClosed_Kset hP y).isCompact.exists_isMaxOn
    ⟨_, dirac_mem_Kset hP y⟩ ((continuous_jInt F).comp (Continuous.prodMk_right y)).continuousOn
  have hG : IsGreatest ((fun ζ => jInt F (y, ζ)) '' Kset Ps y) (jInt F (y, ζ0)) :=
    ⟨⟨ζ0, hζ0, rfl⟩, by rintro _ ⟨ζ, hζ, rfl⟩; exact hmax hζ⟩
  have := hG.csSup_eq
  refine ⟨ζ0, hζ0, this.symm, fun ζ hζ => ?_⟩
  rw [supSec, this]; exact hmax hζ

lemma le_supSec (hP : IsRegularKernelSet Ps) (F : C(X × X, ℝ)) {y : X} {ζ : ProbabilityMeasure X}
    (hζ : ζ ∈ Kset Ps y) : jInt F (y, ζ) ≤ supSec Ps F y := by
  obtain ⟨-, -, -, h⟩ := supSec_spec hP F y
  exact h ζ hζ

lemma abs_supSec_le (hP : IsRegularKernelSet Ps) (F : C(X × X, ℝ)) (y : X) :
    |supSec Ps F y| ≤ ‖F‖ := by
  obtain ⟨ζ, -, heq, -⟩ := supSec_spec hP F y
  rw [← heq]; exact abs_jInt_le F _

lemma usc_supSec (hP : IsRegularKernelSet Ps) (F : C(X × X, ℝ)) :
    UpperSemicontinuous (supSec Ps F) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro a
  have : supSec Ps F ⁻¹' Set.Ici a = Prod.fst ''
      {p : X × ProbabilityMeasure X | (p.2 : Measure X) ∈ kernelSection Ps p.1 ∧
        a ≤ jInt F p} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_image]
    constructor
    · intro h
      obtain ⟨ζ, hζ, heq, -⟩ := supSec_spec hP F y
      exact ⟨(y, ζ), ⟨hζ, heq ▸ h⟩, rfl⟩
    · rintro ⟨⟨y', ζ⟩, ⟨hζ, ha⟩, rfl⟩
      exact ha.trans (le_supSec hP F hζ)
  rw [this]
  exact isClosedMap_fst_of_compactSpace _
    (hP.closedGraph.inter (isClosed_le continuous_const (continuous_jInt F)))

lemma measurable_supSec (hP : IsRegularKernelSet Ps) (F : C(X × X, ℝ)) :
    Measurable (supSec Ps F) :=
  (usc_supSec hP F).measurable

lemma integrable_supSec (hP : IsRegularKernelSet Ps) (F : C(X × X, ℝ)) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable (supSec Ps F) μ :=
  integrable_of_bdd_meas (measurable_supSec hP F) (abs_supSec_le hP F) μ

lemma supSec_mul (hP : IsRegularKernelSet Ps) (F G : C(X × X, ℝ)) (y : X) (w : ℝ) (hw : 0 ≤ w)
    (hG : ∀ z, G (y, z) = w * F (y, z)) : supSec Ps G y = w * supSec Ps F y := by
  have hj : ∀ ζ : ProbabilityMeasure X, jInt G (y, ζ) = w * jInt F (y, ζ) := by
    intro ζ
    simp only [jInt, hG]
    exact integral_const_mul w _
  apply le_antisymm
  · obtain ⟨ζ, hζ, heq, -⟩ := supSec_spec hP G y
    rw [← heq, hj]
    exact mul_le_mul_of_nonneg_left (le_supSec hP F hζ) hw
  · obtain ⟨ζ, hζ, heq, -⟩ := supSec_spec hP F y
    rw [← heq, ← hj]
    exact le_supSec hP G hζ

lemma supSec_add_le (hP : IsRegularKernelSet Ps) (F G : C(X × X, ℝ)) (y : X) :
    supSec Ps (F + G) y ≤ supSec Ps F y + supSec Ps G y := by
  obtain ⟨ζ, hζ, heq, -⟩ := supSec_spec hP (F + G) y
  rw [← heq]
  have : jInt (F + G) (y, ζ) = jInt F (y, ζ) + jInt G (y, ζ) := by
    simp only [jInt, ContinuousMap.add_apply]
    exact integral_add (integrable_of_continuous (F.curry y).continuous _)
      (integrable_of_continuous (G.curry y).continuous _)
  rw [this]
  exact add_le_add (le_supSec hP F hζ) (le_supSec hP G hζ)

lemma supSec_nonpos (hP : IsRegularKernelSet Ps) (F : C(X × X, ℝ)) (hF : ∀ p, F p ≤ 0)
    (y : X) : supSec Ps F y ≤ 0 := by
  obtain ⟨ζ, -, heq, -⟩ := supSec_spec hP F y
  rw [← heq]
  exact integral_nonpos fun z => hF _

lemma supSec_const (hP : IsRegularKernelSet Ps) (F : C(X × X, ℝ)) (y : X) (a : ℝ)
    (hF : ∀ z, F (y, z) = a) : supSec Ps F y = a := by
  obtain ⟨ζ, -, heq, -⟩ := supSec_spec hP F y
  rw [← heq]
  simp [jInt, hF]

/-- **H3: the dynamic-programming inequality.** For a regular composition-closed `Ps`, the
section supremum `u = S_H` of `H(y,z) = h(z)` satisfies `∫ u dQ(·|x) ≤ u(x)` for `Q ∈ Ps`. -/
theorem dp_ineq (hP : IsRegularKernelSet Ps) (hcc : CompositionClosed Ps) (h : C(X, ℝ))
    {Q : Kernel X X} (hQ : Q ∈ Ps) (x0 : X) :
    ∫ y, supSec Ps (h.comp ContinuousMap.snd) y ∂(Q x0) ≤
      supSec Ps (h.comp ContinuousMap.snd) x0 := by
  classical
  haveI := hP.markov Q hQ
  haveI : Nonempty X := ⟨x0⟩
  set m : Measure X := Q x0 with hm
  let H : C(X × X, ℝ) := h.comp ContinuousMap.snd
  let N : C(X × X, ℝ) → ℝ := fun F => ∫ y, supSec Ps F y ∂m
  have N_hom : ∀ c : ℝ, 0 < c → ∀ F, N (c • F) = c * N F := by
    intro c hc F
    simp only [N]
    rw [← integral_const_mul]
    congr 1; ext y
    exact supSec_mul hP F (c • F) y c hc.le fun z => by simp
  have N_add : ∀ F G, N (F + G) ≤ N F + N G := by
    intro F G
    simp only [N]
    rw [← integral_add (integrable_supSec hP F m) (integrable_supSec hP G m)]
    exact integral_mono (integrable_supSec hP _ m)
      ((integrable_supSec hP F m).add (integrable_supSec hP G m)) fun y => supSec_add_le hP F G y
  have N_nonpos : ∀ F : C(X × X, ℝ), (∀ y, F y ≤ 0) → N F ≤ 0 :=
    fun F hF => integral_nonpos fun y => supSec_nonpos hP F hF y
  have N_const : ∀ a : ℝ, N (ContinuousMap.const _ a) = a := by
    intro a
    simp only [N]
    rw [show (fun y => supSec Ps (ContinuousMap.const _ a) y) = fun _ => a from
      funext fun y => supSec_const hP _ y a fun z => rfl]
    simp
  have N_one : N 1 ≤ 1 := (N_const 1).le
  have N_neg_one : N (-1) ≤ -1 := by
    have : (-1 : C(X × X, ℝ)) = ContinuousMap.const _ (-1) := by ext; simp
    rw [this, N_const]
  have N_zero' : N 0 = 0 := by
    have : (0 : C(X × X, ℝ)) = ContinuousMap.const _ 0 := by ext; simp
    rw [this, N_const]
  have N_zero : 0 ≤ N 0 := N_zero'.ge
  have Hz : ∀ c : ℝ, c • H = 0 → (RingHom.id ℝ) c • N H = 0 := by
    intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · have : H = 0 := (smul_eq_zero.1 hc).resolve_left hc0
      simp [this, N_zero']
  let ℓ : C(X × X, ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' H (N H) Hz
  have hℓ : ∀ F : ℓ.domain, ℓ F ≤ N F := by
    rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have := LinearPMap.mkSpanSingleton'_apply H (N H) Hz c hz
    simp only [RingHom.id_apply, smul_eq_mul] at this
    rw [this]
    exact mkSpan_le N N_hom N_add N_zero H c
  obtain ⟨π, hπ, hle, heq⟩ :=
    exists_prob_of_sublinear N N_hom N_add N_nonpos N_one N_neg_one ℓ hℓ
  have hH : ∫ p, H p ∂π = N H := by
    have := heq ⟨H, Submodule.mem_span_singleton_self H⟩
    rw [this]
    exact LinearPMap.mkSpanSingleton'_apply_self H (N H) Hz _
  -- first marginal
  have hmarg : ∀ φ : C(X, ℝ), ∫ p, φ p.1 ∂π = ∫ y, φ y ∂m := by
    intro φ
    have key : ∀ ψ : C(X, ℝ), ∫ p, ψ p.1 ∂π ≤ ∫ y, ψ y ∂m := by
      intro ψ
      have h1 := hle (ψ.comp ContinuousMap.fst)
      have h2 : N (ψ.comp ContinuousMap.fst) = ∫ y, ψ y ∂m := by
        simp only [N]
        congr 1; ext y
        exact supSec_const hP _ y (ψ y) fun z => rfl
      rw [h2] at h1
      exact h1
    apply le_antisymm (key φ)
    have := key (-φ)
    simp only [ContinuousMap.neg_apply, integral_neg] at this
    linarith
  have hfst : π.map Prod.fst = m := by
    haveI : IsProbabilityMeasure (π.map Prod.fst) :=
      Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
    exact hmarg f.toContinuousMap
  -- disintegration
  let κ : Kernel X X := π.condKernel
  have hπeq : m ⊗ₘ κ = π := by
    have := Measure.disintegrate π π.condKernel
    rwa [Measure.fst, hfst] at this
  have hint2 : ∀ F : C(X × X, ℝ), ∫ p, F p ∂π = ∫ y, ∫ z, F (y, z) ∂(κ y) ∂m := by
    intro F
    have hF : Integrable (fun p : X × X => F p) (m ⊗ₘ κ) := by
      rw [hπeq]; exact integrable_of_continuous F.continuous π
    have := Measure.integral_compProd hF
    rwa [hπeq] at this
  have hκint : ∀ φ : C(X, ℝ), Integrable (fun y => ∫ z, φ z ∂(κ y)) m := fun φ =>
    integrable_of_bdd_meas (measurable_integral_kernel κ φ.continuous.measurable)
      (fun y => abs_integral_le_norm φ (κ y)) m
  -- Claim A: a.e. inequality for each continuous `φ`
  have claimA : ∀ φ : C(X, ℝ), ∀ᵐ y ∂m,
      ∫ z, φ z ∂(κ y) ≤ supSec Ps (φ.comp ContinuousMap.snd) y := by
    intro φ
    let Φ : C(X × X, ℝ) := φ.comp ContinuousMap.snd
    have hψm : Measurable fun y => ∫ z, φ z ∂(κ y) - supSec Ps Φ y :=
      (measurable_integral_kernel κ φ.continuous.measurable).sub (measurable_supSec hP Φ)
    have hψi : Integrable (fun y => ∫ z, φ z ∂(κ y) - supSec Ps Φ y) m :=
      (hκint φ).sub (integrable_supSec hP Φ m)
    have key := ae_nonpos_of_forall_integral_mul_nonpos m hψm hψi ?_
    · filter_upwards [key] with y hy
      linarith
    · intro f hf
      let F : C(X × X, ℝ) := ⟨fun p => f p.1 * φ p.2,
        (f.continuous.comp continuous_fst).mul (φ.continuous.comp continuous_snd)⟩
      have h1 := hle F
      rw [hint2 F] at h1
      have e1 : ∀ y, ∫ z, F (y, z) ∂(κ y) = f y * ∫ z, φ z ∂(κ y) := fun y =>
        integral_const_mul (f y) _
      have e2 : ∀ y, supSec Ps F y = f y * supSec Ps Φ y := fun y =>
        supSec_mul hP Φ F y (f y) (hf y) fun z => rfl
      simp only [e1] at h1
      have h2 : N F = ∫ y, f y * supSec Ps Φ y ∂m := by
        simp only [N]; congr 1; ext y; exact e2 y
      rw [h2] at h1
      have hfb : ∀ y, |f y| ≤ ‖f‖ := fun y => by
        rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm y
      have i1 : Integrable (fun y => f y * ∫ z, φ z ∂(κ y)) m :=
        integrable_of_bdd_meas (f.continuous.measurable.mul
          (measurable_integral_kernel κ φ.continuous.measurable)) (B := ‖f‖ * ‖φ‖)
          (fun y => by
            show |f y * ∫ z, φ z ∂(κ y)| ≤ ‖f‖ * ‖φ‖
            rw [abs_mul]
            exact mul_le_mul (hfb y) (abs_integral_le_norm φ (κ y)) (abs_nonneg _)
              (norm_nonneg _)) m
      have i2 : Integrable (fun y => f y * supSec Ps Φ y) m :=
        integrable_of_bdd_meas (f.continuous.measurable.mul (measurable_supSec hP Φ))
          (B := ‖f‖ * ‖Φ‖)
          (fun y => by
            show |f y * supSec Ps Φ y| ≤ ‖f‖ * ‖Φ‖
            rw [abs_mul]
            exact mul_le_mul (hfb y) (abs_supSec_le hP Φ y) (abs_nonneg _) (norm_nonneg _)) m
      have : ∫ y, f y * (∫ z, φ z ∂(κ y) - supSec Ps Φ y) ∂m =
          ∫ y, f y * ∫ z, φ z ∂(κ y) ∂m - ∫ y, f y * supSec Ps Φ y ∂m := by
        rw [← integral_sub i1 i2]
        congr 1; ext y; ring
      rw [this]
      linarith
  -- Claim B: a.e. membership in the sections
  obtain ⟨φs, hφs⟩ := exists_dense_seq C(X, ℝ)
  have haeall : ∀ᵐ y ∂m, ∀ k, ∫ z, φs k z ∂(κ y) ≤
      supSec Ps ((φs k).comp ContinuousMap.snd) y :=
    ae_all_iff.2 fun k => claimA (φs k)
  have claimB : ∀ᵐ y ∂m, κ y ∈ kernelSection Ps y := by
    filter_upwards [haeall] with y hy
    by_contra hnot
    have hη : (⟨κ y, inferInstance⟩ : ProbabilityMeasure X) ∉ Kset Ps y := hnot
    obtain ⟨g, c, hgle, hglt⟩ := exists_sep_Kset hP hη
    change c < ∫ z, g z ∂(κ y) at hglt
    set ε := (∫ z, g z ∂(κ y) - c) / 3 with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.1 hφs g ε hεpos
    rw [dist_eq_norm] at hk
    have h1 := abs_integral_sub_le g (φs k) (κ y)
    obtain ⟨ζ, hζ, heq, -⟩ := supSec_spec hP ((φs k).comp ContinuousMap.snd) y
    have h2 : jInt ((φs k).comp ContinuousMap.snd) (y, ζ) = ∫ z, φs k z ∂(ζ : Measure X) := rfl
    have h3 := abs_integral_sub_le (φs k) g (ζ : Measure X)
    rw [norm_sub_rev] at h3
    have h4 := hgle ζ hζ
    have h5 := hy k
    rw [← heq, h2] at h5
    rw [abs_le] at h1 h3
    linarith [h1.2, h3.2]
  -- Claim C: modification on a null set
  have hbad : m {y | ¬ (κ y ∈ kernelSection Ps y)} = 0 := by
    rw [← ae_iff]; exact claimB
  obtain ⟨T, hTsub, hTm, hT0⟩ := exists_measurable_superset_of_null hbad
  let κ' : Kernel X X := Kernel.piecewise hTm Kernel.id κ
  have hκ'mem : κ' ∈ Ps := by
    refine hP.rect κ' inferInstance fun y => ?_
    by_cases hy : y ∈ T
    · refine ⟨Kernel.id, hP.id_mem, ?_⟩
      simp [κ', Kernel.piecewise_apply, hy]
    · have : y ∉ {y | ¬ (κ y ∈ kernelSection Ps y)} := fun h => hy (hTsub h)
      simp only [Set.mem_ofPred_eq, not_not] at this
      simpa [κ', Kernel.piecewise_apply, hy] using this
  have hκae : ∀ᵐ y ∂m, κ' y = κ y := by
    have : ∀ᵐ y ∂m, y ∉ T := by
      rw [ae_iff]; simpa using hT0
    filter_upwards [this] with y hy
    simp [κ', Kernel.piecewise_apply, hy]
  -- conclusion
  have hcomp : κ' ∘ₖ Q ∈ Ps := hcc κ' hκ'mem Q hQ
  haveI : IsMarkovKernel (κ' ∘ₖ Q) := hP.markov _ hcomp
  have hfin : ∫ p, H p ∂π = ∫ z, h z ∂((κ' ∘ₖ Q) x0) := by
    rw [hint2 H, Kernel.comp_apply]
    change ∫ y, ∫ z, h z ∂(κ y) ∂m = ∫ z, h z ∂(κ' ∘ₘ m)
    rw [integral_comp_kernel m κ' h.continuous.measurable
      ⟨‖h‖, fun z => by rw [← Real.norm_eq_abs]; exact h.norm_coe_le_norm z⟩]
    refine integral_congr_ae ?_
    filter_upwards [hκae] with y hy
    rw [hy]
  have hlast : ∫ z, h z ∂((κ' ∘ₖ Q) x0) ≤ supSec Ps H x0 :=
    le_supSec hP H (mem_Kset_of_mem hcomp x0)
  have : N H = ∫ y, supSec Ps (h.comp ContinuousMap.snd) y ∂(Q x0) := rfl
  rw [← this, ← hH, hfin]
  exact hlast

/-- (d) ⇒ (e). -/
theorem d_to_e {C : Set (X → ℝ)} (hP : IsRegularKernelSet Ps)
    (hd : CompositionClosed Ps ∧ C = Phi Ps) : MaxClosed C ∧ Ps = Psi C := by
  obtain ⟨hcc, rfl⟩ := hd
  refine ⟨maxClosed_Phi Ps hP.markov, ?_⟩
  ext P
  constructor
  · intro hPs
    haveI := hP.markov P hPs
    exact ⟨inferInstance, fun g hg x => hg.2 P hPs x⟩
  · intro hPsi
    haveI := hPsi.1
    refine hP.rect P hPsi.1 fun x => ?_
    by_contra hx
    have hη : (⟨P x, inferInstance⟩ : ProbabilityMeasure X) ∉ Kset Ps x := hx
    obtain ⟨h, c, hle, hlt⟩ := exists_sep_Kset hP hη
    change c < ∫ z, h z ∂(P x) at hlt
    let H : C(X × X, ℝ) := h.comp ContinuousMap.snd
    have hmem : (fun y => -supSec Ps H y) ∈ Phi Ps := by
      refine ⟨⟨(usc_supSec hP H).neg, ‖H‖, fun y => by
        rw [abs_neg]; exact abs_supSec_le hP H y⟩, fun Q hQ y => ?_⟩
      haveI := hP.markov Q hQ
      have := dp_ineq hP hcc h hQ y
      rw [integral_neg]
      linarith
    have h1 := hPsi.2 _ hmem x
    rw [integral_neg] at h1
    have h2 : supSec Ps H x ≤ c := by
      obtain ⟨ζ, hζ, heq, -⟩ := supSec_spec hP H x
      rw [← heq]; exact hle ζ hζ
    have h3 : ∫ y, h y ∂(P x) ≤ ∫ y, supSec Ps H y ∂(P x) := by
      refine integral_mono (integrable_of_continuous h.continuous _)
        (integrable_supSec hP H _) fun y => ?_
      have := le_supSec hP H (dirac_mem_Kset hP y)
      have e : jInt H (y, diracPM y) = h y := by
        show ∫ z, h z ∂(Measure.dirac y) = h y
        exact integral_dirac _ _
      rwa [e] at this
    linarith

end T3c

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

/-- **Theorem 3.** -/
theorem theorem_3' {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    (∀ (C : Set (X → ℝ)) (Ps : Set (Kernel X X)), IsRegularPair C Ps →
      List.TFAE
        [IsBlackwellConsistentPair C Ps,
         BlackwellInvariant C Ps,
         OneShotSufficient Ps ∧ C = Phi Ps,
         CompositionClosed Ps ∧ C = Phi Ps,
         MaxClosed C ∧ Ps = Psi C]) ∧
    ∀ R : ProbabilityMeasure X → ProbabilityMeasure X → Prop, IsBlackwellConsistent R →
      ∃! CP : Set (X → ℝ) × Set (Kernel X X), IsConsistentPairFor R CP.1 CP.2 := by
  refine ⟨fun C Ps hreg => ?_, unique_consistent_pair⟩
  obtain ⟨hC, hP⟩ := hreg
  tfae_have 1 → 5 := a_to_e hC hP
  tfae_have 5 → 1 := e_to_a hC
  tfae_have 5 → 2 := e_to_b hC
  tfae_have 2 → 4 := b_to_d hC
  tfae_have 4 → 3 := d_to_c hP
  tfae_have 3 → 4 := c_to_d hP
  tfae_have 4 → 5 := d_to_e hP
  tfae_finish

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology StochOptCoupling

theorem solution {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    (∀ (C : Set (X → ℝ)) (Ps : Set (Kernel X X)), IsRegularPair C Ps →
      List.TFAE
        [IsBlackwellConsistentPair C Ps,
         BlackwellInvariant C Ps,
         OneShotSufficient Ps ∧ C = Phi Ps,
         CompositionClosed Ps ∧ C = Phi Ps,
         MaxClosed C ∧ Ps = Psi C]) ∧
    ∀ R : ProbabilityMeasure X → ProbabilityMeasure X → Prop, IsBlackwellConsistent R →
      ∃! CP : Set (X → ℝ) × Set (Kernel X X), IsConsistentPairFor R CP.1 CP.2 :=
  StochOptCoupling.theorem_3'
