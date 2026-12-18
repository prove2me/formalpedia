-- Prove2me | solution 1 for QuantileDisclosure.lemma_D_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:14:11.106496+00:00
-- url     : https://prove2.me/submissions/cf02ba4f-cd9e-443a-bc36-6fea303473d3

import Definitions.hex_98.hex_5d.Def_QuantileDisclosure_Rdd
import Definitions.hex_e7.hex_2b.Def_QuantileDisclosure_Fixed

-- ===== Econ =====
section
noncomputable section
open MeasureTheory Set Function
open scoped ENNReal NNReal

namespace QuantileDisclosure

/-- Measure of an upper set is the sup of measures of the principal up-sets it contains. -/
theorem measure_upperSet_le (μ : Measure Quality) (A : Set Quality) (hA : IsUpperSet A) :
    μ A ≤ ⨆ θ₁ ∈ A, μ {θ | θ₁ ≤ θ} := by
  by_cases hmin : ∃ a ∈ A, ∀ b ∈ A, a ≤ b
  · obtain ⟨a, ha, hab⟩ := hmin
    calc μ A ≤ μ {θ | a ≤ θ} := measure_mono (fun b hb => hab b hb)
      _ ≤ ⨆ θ₁ ∈ A, μ {θ | θ₁ ≤ θ} := le_iSup₂ (f := fun θ₁ _ => μ {θ | θ₁ ≤ θ}) a ha
  · push Not at hmin
    set S : Set Quality := {θ₁ | θ₁ ∈ A ∧ ∃ q : ℚ, (θ₁ : ℝ) = q} with hS
    have hSc : S.Countable := by
      have : S ⊆ (fun q : ℚ => (clampQuality (q : ℝ))) '' univ := by
        rintro θ ⟨_, q, hq⟩
        refine ⟨q, trivial, ?_⟩
        apply Subtype.ext
        simp only [clampQuality, ← hq]
        rw [min_eq_right θ.2.2, max_eq_right θ.2.1]
      exact (countable_univ.image _).mono this
    have hsub : A ⊆ ⋃ θ₁ ∈ S, {θ | θ₁ ≤ θ} := by
      intro b hb
      obtain ⟨a, ha, hab⟩ := hmin b hb
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
      have hq0 : (0 : ℝ) ≤ q := le_trans a.2.1 hq1.le
      have hq1' : (q : ℝ) ≤ 1 := le_trans hq2.le b.2.2
      let θq : Quality := ⟨q, hq0, hq1'⟩
      have hθqA : θq ∈ A := hA (show a ≤ θq from Subtype.mk_le_mk.mpr hq1.le) ha
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨θq, ⟨hθqA, q, rfl⟩, Subtype.mk_le_mk.mpr hq2.le⟩
    have hdir : DirectedOn ((· ⊆ ·) on fun θ₁ : Quality => {θ : Quality | θ₁ ≤ θ}) S := by
      intro x hx y hy
      refine ⟨if x ≤ y then x else y, ?_, ?_, ?_⟩
      · split_ifs <;> assumption
      · intro θ hθ; simp only [mem_ofPred_eq] at hθ ⊢; split_ifs with h
        · exact hθ
        · exact le_trans (le_of_lt (not_le.mp h)) hθ
      · intro θ hθ; simp only [mem_ofPred_eq] at hθ ⊢; split_ifs with h
        · exact le_trans h hθ
        · exact hθ
    calc μ A ≤ μ (⋃ θ₁ ∈ S, {θ | θ₁ ≤ θ}) := measure_mono hsub
      _ = ⨆ θ₁ ∈ S, μ {θ | θ₁ ≤ θ} := measure_biUnion_eq_iSup hSc hdir
      _ ≤ ⨆ θ₁ ∈ A, μ {θ | θ₁ ≤ θ} := by
        apply iSup₂_le
        intro θ₁ hθ₁
        exact le_iSup₂ (f := fun θ₁ _ => μ {θ | θ₁ ≤ θ}) θ₁ hθ₁.1

/-- The cutoff-type revenue `D{θ ≥ θ₁} · v(θ₁,x)`. -/
def cutoffRevenue (v : Valuation) (D : ProbabilityMeasure Quality) (θ₁ x : Quality) : ℝ≥0∞ :=
  (D : Measure Quality) {θ | θ₁ ≤ θ} * (v θ₁ x : ℝ≥0∞)

theorem cutoffRevenue_le (v : Valuation) (hmono : ∀ ω, Monotone (fun θ => v θ ω))
    (D : ProbabilityMeasure Quality) (θ₁ x : Quality) :
    cutoffRevenue v D θ₁ x ≤ postedPriceRevenue v D x := by
  unfold cutoffRevenue postedPriceRevenue
  refine le_trans ?_ (le_iSup _ (v θ₁ x))
  rw [mul_comm]
  refine mul_le_mul_right (measure_mono ?_) _
  intro θ hθ
  exact hmono x hθ

theorem postedPriceRevenue_eq_iSup (v : Valuation) (hmono : ∀ ω, Monotone (fun θ => v θ ω))
    (D : ProbabilityMeasure Quality) (x : Quality) :
    postedPriceRevenue v D x = ⨆ θ₁, cutoffRevenue v D θ₁ x := by
  apply le_antisymm
  · unfold postedPriceRevenue
    apply iSup_le
    intro p
    set A : Set Quality := {θ | p ≤ v θ x}
    have hA : IsUpperSet A := fun a b hab ha => le_trans ha (hmono x hab)
    calc (p : ℝ≥0∞) * (D : Measure Quality) A
        ≤ (p : ℝ≥0∞) * ⨆ θ₁ ∈ A, (D : Measure Quality) {θ | θ₁ ≤ θ} := by
          gcongr; exact measure_upperSet_le _ A hA
      _ = ⨆ θ₁ ∈ A, (p : ℝ≥0∞) * (D : Measure Quality) {θ | θ₁ ≤ θ} := by
          rw [ENNReal.mul_iSup]; congr 1; ext θ₁; rw [ENNReal.mul_iSup]
      _ ≤ ⨆ θ₁, cutoffRevenue v D θ₁ x := by
          apply iSup₂_le
          intro θ₁ hθ₁
          refine le_trans ?_ (le_iSup _ θ₁)
          unfold cutoffRevenue
          rw [mul_comm]
          gcongr
          exact_mod_cast hθ₁
  · exact iSup_le fun θ₁ => cutoffRevenue_le v hmono D θ₁ x


theorem postedPriceRevenue_le_one (v : Valuation) (hmono : ∀ ω, Monotone (fun θ => v θ ω))
    (D : ProbabilityMeasure Quality) (x : Quality) :
    postedPriceRevenue v D x ≤ (v qOne x : ℝ≥0∞) := by
  rw [postedPriceRevenue_eq_iSup v hmono]
  apply iSup_le
  intro θ₁
  unfold cutoffRevenue
  calc (D : Measure Quality) {θ | θ₁ ≤ θ} * (v θ₁ x : ℝ≥0∞) ≤ 1 * (v qOne x : ℝ≥0∞) := by
        gcongr
        · exact prob_le_one (μ := (D : Measure Quality))
        · exact_mod_cast hmono x (show θ₁ ≤ qOne from θ₁.2.2)
    _ = _ := one_mul _

theorem postedPriceRevenue_ne_top (v : Valuation) (hmono : ∀ ω, Monotone (fun θ => v θ ω))
    (D : ProbabilityMeasure Quality) (x : Quality) : postedPriceRevenue v D x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (postedPriceRevenue_le_one v hmono D x)

theorem linear_affine (v : Valuation) (hv : IsLinearValuation v) (θ : Quality) (x y z : Quality)
    (t : ℝ) (hz : (z : ℝ) = t * (x : ℝ) + (1 - t) * (y : ℝ)) :
    (v θ z : ℝ) = t * (v θ x : ℝ) + (1 - t) * (v θ y : ℝ) := by
  obtain ⟨a, b, hab⟩ := hv.1 θ
  rw [hab z, hab x, hab y, hz]; ring

theorem linear_lower (v : Valuation) (hv : IsLinearValuation v) (θ x : Quality) :
    (x : ℝ) * (v θ qOne : ℝ) ≤ (v θ x : ℝ) := by
  obtain ⟨a, b, hab⟩ := hv.1 θ
  have h0 := hab qZero
  have hb : 0 ≤ b := by
    have : (0 : ℝ) ≤ (v θ qZero : ℝ) := NNReal.coe_nonneg _
    simp only [qZero] at h0
    linarith
  rw [hab qOne, hab x]
  simp only [qOne]
  have := x.2.2
  nlinarith

theorem postedPriceRevenue_mono (v : Valuation) (hv : IsLinearValuation v)
    (D : ProbabilityMeasure Quality) : Monotone (postedPriceRevenue v D) := by
  intro x y hxy
  unfold postedPriceRevenue
  apply iSup_mono
  intro p
  refine mul_le_mul_right (measure_mono (μ := (D : Measure Quality)) ?_) _
  intro θ hθ
  exact le_trans hθ (hv.2.1 θ hxy)

theorem postedPriceRevenue_convex (v : Valuation) (hv : IsLinearValuation v)
    (D : ProbabilityMeasure Quality) (x y z : Quality) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hz : (z : ℝ) = t * (x : ℝ) + (1 - t) * (y : ℝ)) :
    postedPriceRevenue v D z ≤
      ENNReal.ofReal t * postedPriceRevenue v D x +
        ENNReal.ofReal (1 - t) * postedPriceRevenue v D y := by
  rw [postedPriceRevenue_eq_iSup v hv.2.2 D z]
  apply iSup_le
  intro θ₁
  unfold cutoffRevenue
  have hvz : (v θ₁ z : ℝ≥0∞) =
      ENNReal.ofReal t * (v θ₁ x : ℝ≥0∞) + ENNReal.ofReal (1 - t) * (v θ₁ y : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := v θ₁ x),
      ← ENNReal.ofReal_coe_nnreal (p := v θ₁ y), ← ENNReal.ofReal_mul ht0,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity)
      (by have := NNReal.coe_nonneg (v θ₁ y); nlinarith), linear_affine v hv θ₁ x y z t hz]
  rw [hvz, mul_add, mul_left_comm, mul_left_comm ((D : Measure Quality) {θ | θ₁ ≤ θ})]
  exact add_le_add (mul_le_mul_right (cutoffRevenue_le v hv.2.2 D θ₁ x) _)
    (mul_le_mul_right (cutoffRevenue_le v hv.2.2 D θ₁ y) _)

theorem postedPriceRevenue_lower (v : Valuation) (hv : IsLinearValuation v)
    (D : ProbabilityMeasure Quality) (x : Quality) :
    ENNReal.ofReal (x : ℝ) * postedPriceRevenue v D qOne ≤ postedPriceRevenue v D x := by
  rw [postedPriceRevenue_eq_iSup v hv.2.2 D qOne, ENNReal.mul_iSup]
  apply iSup_le
  intro θ₁
  refine le_trans ?_ (cutoffRevenue_le v hv.2.2 D θ₁ x)
  unfold cutoffRevenue
  rw [mul_left_comm]
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := v θ₁ x),
    ← ENNReal.ofReal_mul x.2.1]
  exact ENNReal.ofReal_le_ofReal (linear_lower v hv θ₁ x)

end QuantileDisclosure

end

-- ===== Econ2 =====
section
noncomputable section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace QuantileDisclosure

/-- Mean of a probability law on qualities, as in `posteriorMean`. -/
def meanOf (μ : Measure Quality) : Quality :=
  clampQuality ((∫⁻ ω, ENNReal.ofReal (ω : ℝ) ∂μ).toReal)

theorem lintegral_ofReal_val_le_one (μ : Measure Quality) [IsProbabilityMeasure μ] :
    ∫⁻ ω, ENNReal.ofReal (ω : ℝ) ∂μ ≤ 1 := by
  calc ∫⁻ ω, ENNReal.ofReal (ω : ℝ) ∂μ ≤ ∫⁻ _ω, 1 ∂μ := by
        apply lintegral_mono; intro ω; exact ENNReal.ofReal_le_one.mpr ω.2.2
    _ = 1 := by simp

theorem meanOf_val (μ : Measure Quality) [IsProbabilityMeasure μ] :
    ((meanOf μ : Quality) : ℝ) = (∫⁻ ω, ENNReal.ofReal (ω : ℝ) ∂μ).toReal := by
  have h1 := lintegral_ofReal_val_le_one μ
  have h2 : (∫⁻ ω, ENNReal.ofReal (ω : ℝ) ∂μ).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top h1; simpa using this
  simp only [meanOf, clampQuality]
  rw [min_eq_right h2, max_eq_right ENNReal.toReal_nonneg]

theorem ofReal_meanOf (μ : Measure Quality) [IsProbabilityMeasure μ] :
    ENNReal.ofReal ((meanOf μ : Quality) : ℝ) = ∫⁻ ω, ENNReal.ofReal (ω : ℝ) ∂μ := by
  rw [meanOf_val, ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_ofReal_val_le_one μ)

theorem posteriorMean_eq {F : ProbabilityMeasure Quality} (S : SignalingScheme F) (s : ℝ) :
    posteriorMean S s = meanOf (S.posterior s : Measure Quality) := rfl

/-- A linear valuation as an affine function in `ℝ≥0∞` form. -/
theorem linear_coe_eq (v : Valuation) (hv : IsLinearValuation v) (θ ω : Quality) :
    (v θ ω : ℝ≥0∞) = (v θ qZero : ℝ≥0∞) +
      ENNReal.ofReal ((v θ qOne : ℝ) - v θ qZero) * ENNReal.ofReal (ω : ℝ) := by
  obtain ⟨a, b, hab⟩ := hv.1 θ
  have h0 : (v θ qZero : ℝ) = b := by rw [hab qZero]; simp [qZero]
  have h1 : (v θ qOne : ℝ) = a + b := by rw [hab qOne]; simp [qOne]
  have ha : 0 ≤ a := by
    have := hv.2.1 θ (show qZero ≤ qOne from by simp [qZero, qOne])
    have : (v θ qZero : ℝ) ≤ v θ qOne := by exact_mod_cast this
    linarith
  have hω := hab ω
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := v θ qZero),
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (NNReal.coe_nonneg _)
      (mul_nonneg (by linarith) ω.2.1)]
  congr 1
  rw [hω, h0, h1]; ring

/-- Expected valuation under any probability law equals the valuation at the mean. -/
theorem lintegral_linear_eq (v : Valuation) (hv : IsLinearValuation v) (θ : Quality)
    (μ : Measure Quality) [IsProbabilityMeasure μ] :
    ∫⁻ ω, (v θ ω : ℝ≥0∞) ∂μ = (v θ (meanOf μ) : ℝ≥0∞) := by
  have hfun : (fun ω : Quality => (v θ ω : ℝ≥0∞)) = fun ω : Quality => (v θ qZero : ℝ≥0∞) +
      ENNReal.ofReal ((v θ qOne : ℝ) - v θ qZero) * ENNReal.ofReal (ω : ℝ) :=
    funext (linear_coe_eq v hv θ)
  rw [hfun, lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _
    (by fun_prop), measure_univ, mul_one, ← ofReal_meanOf μ]
  exact (linear_coe_eq v hv θ (meanOf μ)).symm

theorem posteriorValue_eq_linear {F : ProbabilityMeasure Quality} (S : SignalingScheme F)
    (v : Valuation) (hv : IsLinearValuation v) (θ : Quality) (s : ℝ) :
    posteriorValue S v θ s = (v θ (posteriorMean S s) : ℝ≥0∞) :=
  lintegral_linear_eq v hv θ _

theorem measurable_clampQuality : Measurable clampQuality := by
  apply Continuous.measurable
  unfold clampQuality
  fun_prop

theorem measurable_posteriorMean {F : ProbabilityMeasure Quality} (S : SignalingScheme F) :
    Measurable (posteriorMean S) := by
  have h1 : Measurable (fun s => (S.posterior s : Measure Quality)) :=
    measurable_subtype_coe.comp S.posterior_measurable
  have h2 : Measurable (fun s => ∫⁻ ω, ENNReal.ofReal (ω : ℝ) ∂(S.posterior s : Measure Quality)) :=
    (Measure.measurable_lintegral (by fun_prop)).comp h1
  exact measurable_clampQuality.comp h2.ennreal_toReal

theorem measurable_postedPriceRevenue (v : Valuation) (hv : IsLinearValuation v)
    (D : ProbabilityMeasure Quality) : Measurable (postedPriceRevenue v D) :=
  (postedPriceRevenue_mono v hv D).measurable

theorem measurable_demand (v : Valuation) (hv : IsLinearValuation v)
    (D : ProbabilityMeasure Quality) (p : ℝ≥0) :
    Measurable (fun x : Quality => (D : Measure Quality) {θ | p ≤ v θ x}) := by
  apply Monotone.measurable
  intro x y hxy
  apply measure_mono
  intro θ hθ
  exact le_trans hθ (hv.2.1 θ hxy)


theorem revenueAtPrice_eq_linear {F : ProbabilityMeasure Quality} (v : Valuation)
    (hv : IsLinearValuation v) (D : ProbabilityMeasure Quality) (S : SignalingScheme F)
    (t : PricingScheme) :
    revenueAtPrice v D S t = ∫⁻ s, (t.price s : ℝ≥0∞) *
      (D : Measure Quality) {θ | t.price s ≤ v θ (posteriorMean S s)} ∂(S.signalLaw : Measure ℝ) := by
  unfold revenueAtPrice
  congr 1; ext s
  congr 2; ext θ
  simp only [mem_ofPred_eq, posteriorValue_eq_linear S v hv, ENNReal.coe_le_coe]

/-- `Rev(ϕ) ≤ E_{x∼ϕ(F)} h(x)`. -/
theorem schemeRevenue_le {F : ProbabilityMeasure Quality} (v : Valuation)
    (hv : IsLinearValuation v) (D : ProbabilityMeasure Quality) (S : SignalingScheme F) :
    schemeRevenue v D S ≤
      ∫⁻ s, postedPriceRevenue v D (posteriorMean S s) ∂(S.signalLaw : Measure ℝ) := by
  unfold schemeRevenue
  apply iSup_le
  intro t
  rw [revenueAtPrice_eq_linear v hv]
  apply lintegral_mono
  intro s
  exact le_iSup (fun p : ℝ≥0 => (p : ℝ≥0∞) *
    (D : Measure Quality) {θ | p ≤ v θ (posteriorMean S s)}) (t.price s)

/-- Jensen's inequality for `h_{v,D}` against any probability law. -/
theorem postedPriceRevenue_meanOf_le (v : Valuation) (hv : IsLinearValuation v)
    (D : ProbabilityMeasure Quality) (μ : Measure Quality) [IsProbabilityMeasure μ] :
    postedPriceRevenue v D (meanOf μ) ≤ ∫⁻ ω, postedPriceRevenue v D ω ∂μ := by
  rw [postedPriceRevenue_eq_iSup v hv.2.2]
  apply iSup_le
  intro θ₁
  unfold cutoffRevenue
  rw [← lintegral_linear_eq v hv θ₁ μ, ← lintegral_const_mul _ (by
    exact (hv.2.1 θ₁).measurable.coe_nnreal_ennreal)]
  apply lintegral_mono
  intro ω
  exact cutoffRevenue_le v hv.2.2 D θ₁ ω

/-- Tower property of the regular conditional posterior. -/
theorem lintegral_posterior {F : ProbabilityMeasure Quality} (S : SignalingScheme F)
    {g : Quality → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s, (∫⁻ ω, g ω ∂(S.posterior s : Measure Quality)) ∂(S.signalLaw : Measure ℝ) =
      ∫⁻ ω, g ω ∂(F : Measure Quality) := by
  have hmeas : Measurable (fun s => (S.posterior s : Measure Quality)) :=
    measurable_subtype_coe.comp S.posterior_measurable
  have hbind : (S.signalLaw : Measure ℝ).bind (fun s => (S.posterior s : Measure Quality)) =
      (F : Measure Quality) := by
    ext B hB
    rw [Measure.bind_apply hB hmeas.aemeasurable]
    have := S.bayes_spec B hB univ MeasurableSet.univ
    simp only [Measure.restrict_univ] at this
    rw [this]
    simp [measure_univ]
  rw [← Measure.lintegral_bind hmeas.aemeasurable hg.aemeasurable, hbind]

/-- `Opt ≤ E_F h`. -/
theorem optimalRevenue_le (v : Valuation) (hv : IsLinearValuation v)
    (F D : ProbabilityMeasure Quality) :
    optimalRevenue v F D ≤ ∫⁻ ω, postedPriceRevenue v D ω ∂(F : Measure Quality) := by
  unfold optimalRevenue
  apply iSup_le
  intro S
  calc schemeRevenue v D S
      ≤ ∫⁻ s, postedPriceRevenue v D (posteriorMean S s) ∂(S.signalLaw : Measure ℝ) :=
        schemeRevenue_le v hv D S
    _ ≤ ∫⁻ s, (∫⁻ ω, postedPriceRevenue v D ω ∂(S.posterior s : Measure Quality))
          ∂(S.signalLaw : Measure ℝ) := by
        apply lintegral_mono
        intro s
        exact postedPriceRevenue_meanOf_le v hv D _
    _ = _ := lintegral_posterior S (measurable_postedPriceRevenue v hv D)


/-- An enumeration of the nonnegative rationals (with repetitions). -/
def priceGrid (n : ℕ) : ℝ≥0 := Real.toNNReal (((Denumerable.eqv ℚ).symm n : ℚ) : ℝ)

theorem postedPriceRevenue_eq_iSup_grid (v : Valuation) (D : ProbabilityMeasure Quality)
    (x : Quality) :
    postedPriceRevenue v D x =
      ⨆ n, (priceGrid n : ℝ≥0∞) * (D : Measure Quality) {θ | priceGrid n ≤ v θ x} := by
  apply le_antisymm
  · unfold postedPriceRevenue
    apply iSup_le
    intro p
    set m := (D : Measure Quality) {θ | p ≤ v θ x} with hm
    apply le_of_forall_lt
    intro r hr
    have hmtop : m ≠ ∞ := measure_ne_top _ _
    have hrtop : r ≠ ∞ := ne_top_of_lt (lt_of_lt_of_le hr le_top)
    have hr' : r.toReal < (p : ℝ) * m.toReal := by
      have := (ENNReal.toReal_lt_toReal hrtop (ENNReal.mul_ne_top ENNReal.coe_ne_top hmtop)).mpr hr
      simpa [ENNReal.toReal_mul] using this
    have hm0 : 0 < m.toReal := by
      by_contra h
      have : m.toReal = 0 := le_antisymm (not_lt.mp h) ENNReal.toReal_nonneg
      rw [this, mul_zero] at hr'
      exact absurd hr' (not_lt.mpr ENNReal.toReal_nonneg)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r.toReal / m.toReal < p from by
      rw [div_lt_iff₀ hm0]; exact hr')
    have hq0 : (0 : ℝ) ≤ q := le_trans (div_nonneg ENNReal.toReal_nonneg hm0.le) hq1.le
    have hgrid : priceGrid (Denumerable.eqv ℚ q) = Real.toNNReal q := by
      simp only [priceGrid, Equiv.symm_apply_apply]
    rw [lt_iSup_iff]
    refine ⟨Denumerable.eqv ℚ q, ?_⟩
    rw [hgrid]
    have hqp : Real.toNNReal q ≤ p := by
      rw [Real.toNNReal_le_iff_le_coe]; exact hq2.le
    calc r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hrtop).symm
      _ < ENNReal.ofReal (q * m.toReal) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos (lt_of_le_of_lt (div_nonneg
            ENNReal.toReal_nonneg hm0.le) hq1) hm0)]
          rwa [div_lt_iff₀ hm0] at hq1
      _ = (Real.toNNReal q : ℝ≥0∞) * m := by
          rw [ENNReal.ofReal_mul hq0, ENNReal.ofReal_toReal hmtop]; rfl
      _ ≤ (Real.toNNReal q : ℝ≥0∞) * (D : Measure Quality) {θ | Real.toNNReal q ≤ v θ x} := by
          refine mul_le_mul_right (measure_mono (μ := (D : Measure Quality)) ?_) _
          intro θ hθ
          exact le_trans hqp hθ
  · apply iSup_le
    intro n
    exact le_iSup (fun p : ℝ≥0 => (p : ℝ≥0∞) * (D : Measure Quality) {θ | p ≤ v θ x})
      (priceGrid n)

/-- Revenue from charging `p` after signal `s`. -/
def priceValue {F : ProbabilityMeasure Quality} (v : Valuation) (D : ProbabilityMeasure Quality)
    (S : SignalingScheme F) (p : ℝ≥0) (s : ℝ) : ℝ≥0∞ :=
  (p : ℝ≥0∞) * (D : Measure Quality) {θ | p ≤ v θ (posteriorMean S s)}

/-- Greedy selection among the first `N+1` grid prices. -/
def greedyPrice {F : ProbabilityMeasure Quality} (v : Valuation) (D : ProbabilityMeasure Quality)
    (S : SignalingScheme F) : ℕ → ℝ → ℝ≥0
  | 0 => fun _ => priceGrid 0
  | N + 1 => fun s =>
      if priceValue v D S (greedyPrice v D S N s) s < priceValue v D S (priceGrid (N + 1)) s
      then priceGrid (N + 1) else greedyPrice v D S N s

theorem measurable_priceValue {F : ProbabilityMeasure Quality} (v : Valuation)
    (hv : IsLinearValuation v) (D : ProbabilityMeasure Quality) (S : SignalingScheme F)
    (p : ℝ≥0) : Measurable (priceValue v D S p) :=
  ((measurable_demand v hv D p).comp (measurable_posteriorMean S)).const_mul _

theorem greedyPrice_succ_val {F : ProbabilityMeasure Quality} (v : Valuation)
    (D : ProbabilityMeasure Quality) (S : SignalingScheme F) (N : ℕ) (s : ℝ) :
    priceValue v D S (greedyPrice v D S (N + 1) s) s =
      max (priceValue v D S (greedyPrice v D S N s) s) (priceValue v D S (priceGrid (N + 1)) s) := by
  rw [show greedyPrice v D S (N + 1) s =
      if priceValue v D S (greedyPrice v D S N s) s < priceValue v D S (priceGrid (N + 1)) s
      then priceGrid (N + 1) else greedyPrice v D S N s from rfl]
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (not_lt.mp h)).symm

theorem greedyPrice_spec {F : ProbabilityMeasure Quality} (v : Valuation)
    (hv : IsLinearValuation v) (D : ProbabilityMeasure Quality) (S : SignalingScheme F) (N : ℕ) :
    Measurable (greedyPrice v D S N) ∧
      Measurable (fun s => priceValue v D S (greedyPrice v D S N s) s) ∧
      (∀ n ≤ N, ∀ s, priceValue v D S (priceGrid n) s ≤
        priceValue v D S (greedyPrice v D S N s) s) ∧
      (∀ s, priceValue v D S (greedyPrice v D S N s) s ≤
        priceValue v D S (greedyPrice v D S (N + 1) s) s) := by
  induction N with
  | zero =>
    refine ⟨measurable_const, measurable_priceValue v hv D S _, ?_, ?_⟩
    · intro n hn s
      obtain rfl : n = 0 := by omega
      exact le_rfl
    · intro s
      rw [greedyPrice_succ_val]
      exact le_max_left _ _
  | succ N ih =>
    obtain ⟨h1, h2, h3, _⟩ := ih
    have hset : MeasurableSet {s | priceValue v D S (greedyPrice v D S N s) s <
        priceValue v D S (priceGrid (N + 1)) s} :=
      measurableSet_lt h2 (measurable_priceValue v hv D S _)
    have hfun : (fun s => priceValue v D S (greedyPrice v D S (N + 1) s) s) =
        fun s => max (priceValue v D S (greedyPrice v D S N s) s)
          (priceValue v D S (priceGrid (N + 1)) s) := by
      ext s; exact greedyPrice_succ_val v D S N s
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Measurable.ite hset measurable_const h1
    · rw [hfun]; exact Measurable.max h2 (measurable_priceValue v hv D S (priceGrid (N + 1)))
    · intro n hn s
      rw [greedyPrice_succ_val]
      rcases Nat.lt_or_ge n (N + 1) with hlt | hge
      · exact le_trans (h3 n (by omega) s) (le_max_left _ _)
      · obtain rfl : n = N + 1 := by omega
        exact le_max_right _ _
    · intro s
      rw [greedyPrice_succ_val v D S (N + 1) s]
      exact le_max_left _ _

/-- `Rev(ϕ) ≥ E_{x∼ϕ(F)} h(x)`. -/
theorem le_schemeRevenue {F : ProbabilityMeasure Quality} (v : Valuation)
    (hv : IsLinearValuation v) (D : ProbabilityMeasure Quality) (S : SignalingScheme F) :
    ∫⁻ s, postedPriceRevenue v D (posteriorMean S s) ∂(S.signalLaw : Measure ℝ) ≤
      schemeRevenue v D S := by
  have hrev : ∀ N, revenueAtPrice v D S ⟨greedyPrice v D S N, (greedyPrice_spec v hv D S N).1⟩ =
      ∫⁻ s, priceValue v D S (greedyPrice v D S N s) s ∂(S.signalLaw : Measure ℝ) := by
    intro N
    rw [revenueAtPrice_eq_linear v hv]
    rfl
  calc ∫⁻ s, postedPriceRevenue v D (posteriorMean S s) ∂(S.signalLaw : Measure ℝ)
      ≤ ∫⁻ s, ⨆ N, priceValue v D S (greedyPrice v D S N s) s ∂(S.signalLaw : Measure ℝ) := by
        apply lintegral_mono
        intro s
        dsimp only
        rw [postedPriceRevenue_eq_iSup_grid]
        apply iSup_le
        intro n
        exact le_trans ((greedyPrice_spec v hv D S n).2.2.1 n le_rfl s)
          (le_iSup (fun N => priceValue v D S (greedyPrice v D S N s) s) n)
    _ = ⨆ N, ∫⁻ s, priceValue v D S (greedyPrice v D S N s) s ∂(S.signalLaw : Measure ℝ) := by
        apply lintegral_iSup
        · exact fun N => (greedyPrice_spec v hv D S N).2.1
        · intro N M hNM s
          induction hNM with
          | refl => exact le_rfl
          | step _ ih => exact le_trans ih ((greedyPrice_spec v hv D S _).2.2.2 s)
    _ ≤ schemeRevenue v D S := by
        apply iSup_le
        intro N
        rw [← hrev N]
        exact le_iSup (revenueAtPrice v D S) _

theorem schemeRevenue_eq {F : ProbabilityMeasure Quality} (v : Valuation)
    (hv : IsLinearValuation v) (D : ProbabilityMeasure Quality) (S : SignalingScheme F) :
    schemeRevenue v D S =
      ∫⁻ s, postedPriceRevenue v D (posteriorMean S s) ∂(S.signalLaw : Measure ℝ) :=
  le_antisymm (schemeRevenue_le v hv D S) (le_schemeRevenue v hv D S)


theorem clampQuality_val (ω : Quality) : clampQuality (ω : ℝ) = ω := by
  apply Subtype.ext
  simp only [clampQuality]
  rw [min_eq_right ω.2.2, max_eq_right ω.2.1]

theorem measurable_dirac_clamp :
    Measurable (fun s : ℝ => (⟨Measure.dirac (clampQuality s), inferInstance⟩ :
      ProbabilityMeasure Quality)) :=
  (Measure.measurable_dirac.comp measurable_clampQuality).subtype_mk

/-- The full-information signaling scheme for a prior `F`. -/
def fullInfoScheme (F : ProbabilityMeasure Quality) : SignalingScheme F where
  signal := Kernel.deterministic (fun ω : Quality => (ω : ℝ)) measurable_subtype_coe
  signal_markov := inferInstance
  signalLaw := F.map measurable_subtype_coe.aemeasurable
  signalLaw_spec := by
    intro D hD
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_apply measurable_subtype_coe hD]
    simp_rw [Kernel.deterministic_apply' measurable_subtype_coe _ hD]
    rw [← lintegral_indicator_one (measurable_subtype_coe hD)]
    rfl
  posterior := fun s => ⟨Measure.dirac (clampQuality s), inferInstance⟩
  posterior_measurable := measurable_dirac_clamp
  bayes_spec := by
    intro B hB D hD
    simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk]
    have hg : Measurable (fun s : ℝ => Measure.dirac (clampQuality s) B) :=
      (Measure.measurable_coe hB).comp (Measure.measurable_dirac.comp measurable_clampQuality)
    rw [setLIntegral_map hD hg measurable_subtype_coe]
    simp_rw [Kernel.deterministic_apply' measurable_subtype_coe _ hD,
      Measure.dirac_apply' _ hB, clampQuality_val]
    have h1 : ∫⁻ ω in Subtype.val ⁻¹' D, B.indicator 1 ω ∂(F : Measure Quality) =
        (F : Measure Quality) (B ∩ Subtype.val ⁻¹' D) := by
      rw [lintegral_indicator_one hB, Measure.restrict_apply hB]
    have h2 : ∫⁻ ω in B, D.indicator (fun _ => (1 : ℝ≥0∞)) (ω : ℝ) ∂(F : Measure Quality) =
        (F : Measure Quality) (Subtype.val ⁻¹' D ∩ B) := by
      rw [← Measure.restrict_apply (measurable_subtype_coe hD),
        ← lintegral_indicator_one (measurable_subtype_coe hD)]
      rfl
    rw [h2, inter_comm]
    exact h1

theorem fullInfoScheme_posteriorMean (F : ProbabilityMeasure Quality) (s : ℝ) :
    posteriorMean (fullInfoScheme F) s = clampQuality s := by
  rw [posteriorMean_eq]
  apply Subtype.ext
  rw [meanOf_val]
  simp only [fullInfoScheme, ProbabilityMeasure.coe_mk]
  rw [lintegral_dirac' _ (by fun_prop), ENNReal.toReal_ofReal (clampQuality s).2.1]

theorem fullInfo_revenue (v : Valuation) (hv : IsLinearValuation v)
    (F D : ProbabilityMeasure Quality) :
    schemeRevenue v D (fullInfoScheme F) =
      ∫⁻ ω, postedPriceRevenue v D ω ∂(F : Measure Quality) := by
  rw [schemeRevenue_eq v hv]
  simp_rw [fullInfoScheme_posteriorMean]
  simp only [fullInfoScheme, ProbabilityMeasure.toMeasure_map]
  rw [lintegral_map (f := fun s => postedPriceRevenue v D (clampQuality s))
    ((measurable_postedPriceRevenue v hv D).comp measurable_clampQuality) measurable_subtype_coe]
  simp_rw [clampQuality_val]

/-- `Opt = E_F h` (full information is optimal). -/
theorem optimalRevenue_eq (v : Valuation) (hv : IsLinearValuation v)
    (F D : ProbabilityMeasure Quality) :
    optimalRevenue v F D = ∫⁻ ω, postedPriceRevenue v D ω ∂(F : Measure Quality) := by
  apply le_antisymm (optimalRevenue_le v hv F D)
  rw [← fullInfo_revenue v hv F D]
  exact le_iSup (fun S => schemeRevenue v D S) (fullInfoScheme F)

end QuantileDisclosure

end

-- ===== QScheme =====
section
noncomputable section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace QuantileDisclosure

variable {K : ℕ}

/-- Lower threshold `Q_r` of bin `r` (paper's `Q_{r-1}`). -/
abbrev qlo (Q : Fin (K + 1) → ℝ) (r : Fin K) : ℝ := Q ⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self K)⟩
/-- Upper threshold `Q_{r+1}` of bin `r` (paper's `Q_r`). -/
abbrev qhi (Q : Fin (K + 1) → ℝ) (r : Fin K) : ℝ := Q ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩

theorem profile_nonneg {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q) (i : Fin (K + 1)) :
    0 ≤ Q i := by
  rw [← hQ.1]; exact hQ.2.2 (Fin.zero_le _)

theorem profile_le_one {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q) (i : Fin (K + 1)) :
    Q i ≤ 1 := by
  rw [← hQ.2.1]; exact hQ.2.2 (Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp i.2))

theorem qlo_le_qhi {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q) (r : Fin K) :
    qlo Q r ≤ qhi Q r :=
  hQ.2.2 (Fin.le_iff_val_le_val.mpr (by simp))

theorem quantileBin_eq_of_mem (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    (u : Quality) (r : Fin K) (h1 : qlo Q r < u) (h2 : (u : ℝ) ≤ qhi Q r) :
    quantileBin hK Q u = r := by
  have hex : ∃ r : Fin K, qlo Q r < (u : ℝ) ∧ (u : ℝ) ≤ qhi Q r := ⟨r, h1, h2⟩
  simp only [quantileBin, dif_pos hex]
  obtain ⟨g1, g2⟩ := Classical.choose_spec hex
  set r' := Classical.choose hex
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : qhi Q r' ≤ qlo Q r := hQ.2.2 (Fin.le_iff_val_le_val.mpr (by simp; omega))
    linarith
  · have : qhi Q r ≤ qlo Q r' := hQ.2.2 (Fin.le_iff_val_le_val.mpr (by simp; omega))
    linarith

theorem quantileBin_zero (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    (u : Quality) (hu : (u : ℝ) = 0) : quantileBin hK Q u = ⟨0, hK⟩ := by
  have hex : ¬ ∃ r : Fin K, qlo Q r < (u : ℝ) ∧ (u : ℝ) ≤ qhi Q r := by
    rintro ⟨r, h1, _⟩
    have := profile_nonneg hQ ⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self K)⟩
    linarith
  simp only [quantileBin, dif_neg hex]

theorem exists_bin (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    (u : Quality) (hu : 0 < (u : ℝ)) : ∃ r : Fin K, qlo Q r < u ∧ (u : ℝ) ≤ qhi Q r := by
  have hex : ∃ j : ℕ, ∃ hj : j < K + 1, (u : ℝ) ≤ Q ⟨j, hj⟩ :=
    ⟨K, Nat.lt_succ_self K, by rw [hQ.2.1]; exact u.2.2⟩
  classical
  let j := Nat.find hex
  obtain ⟨hj, hju⟩ := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h0
    have : (u : ℝ) ≤ Q ⟨0, Nat.zero_lt_succ K⟩ := by
      have h := hju; simp only [show Nat.find hex = 0 from h0] at h; exact h
    rw [hQ.1] at this; linarith
  refine ⟨⟨j - 1, by omega⟩, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have := Nat.find_min hex (show j - 1 < j by omega)
    exact this ⟨by omega, hcon⟩
  · have : (⟨j - 1 + 1, by omega⟩ : Fin (K + 1)) = ⟨j, hj⟩ := by
      apply Fin.ext; simp; omega
    simp only [qhi]; rw [this]; exact hju

/-- The set of uniform draws reported in bin `r`. -/
def binSet (hK : 0 < K) (Q : Fin (K + 1) → ℝ) (r : Fin K) : Set Quality :=
  quantileBin hK Q ⁻¹' {r}

theorem binSet_eq (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q) (r : Fin K) :
    binSet hK Q r = {u : Quality | (qlo Q r < u ∧ (u : ℝ) ≤ qhi Q r) ∨ ((u : ℝ) = 0 ∧ r.1 = 0)} := by
  ext u
  simp only [binSet, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · intro h
    rcases eq_or_lt_of_le u.2.1 with hu | hu
    · right; refine ⟨hu.symm, ?_⟩
      rw [quantileBin_zero hK hQ u hu.symm] at h; rw [← h]
    · left
      obtain ⟨r', h1, h2⟩ := exists_bin hK hQ u hu
      rw [quantileBin_eq_of_mem hK hQ u r' h1 h2] at h
      rw [← h]; exact ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact quantileBin_eq_of_mem hK hQ u r h1 h2
    · rw [quantileBin_zero hK hQ u h1]; exact Fin.ext h2.symm

theorem measurableSet_binSet (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    (r : Fin K) : MeasurableSet (binSet hK Q r) := by
  rw [binSet_eq hK hQ r]
  apply MeasurableSet.union
  · exact (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_le measurable_subtype_coe measurable_const)
  · exact (measurableSet_eq_fun measurable_subtype_coe measurable_const).inter
      (MeasurableSet.const _)

theorem measurable_quantileBin (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q) :
    Measurable (quantileBin hK Q) := by
  apply measurable_to_countable'
  intro r
  exact measurableSet_binSet hK hQ r

theorem uniform_zero {U : ProbabilityMeasure Quality} (hU : IsUniform01 U) :
    (U : Measure Quality) {u | (u : ℝ) = 0} = 0 := by
  have h1 := hU 0 1 le_rfl zero_le_one le_rfl
  have hdisj : Disjoint {u : Quality | (u : ℝ) = 0} {u : Quality | 0 < (u : ℝ) ∧ (u : ℝ) ≤ 1} := by
    rw [Set.disjoint_left]; rintro u hu ⟨h, _⟩; simp only [mem_ofPred_eq] at hu; linarith
  have hunion : {u : Quality | (u : ℝ) = 0} ∪ {u : Quality | 0 < (u : ℝ) ∧ (u : ℝ) ≤ 1} = univ := by
    ext u; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
    rcases eq_or_lt_of_le u.2.1 with h | h
    · left; exact h.symm
    · right; exact ⟨h, u.2.2⟩
  have hm : MeasurableSet {u : Quality | 0 < (u : ℝ) ∧ (u : ℝ) ≤ 1} :=
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_le measurable_subtype_coe measurable_const)
  have := measure_union hdisj hm (μ := (U : Measure Quality))
  rw [hunion, measure_univ, h1] at this
  simp only [sub_zero, ENNReal.ofReal_one] at this
  have hfin : (U : Measure Quality) {u | (u : ℝ) = 0} ≠ ∞ := measure_ne_top _ _
  have : (U : Measure Quality) {u | (u : ℝ) = 0} + 1 = 0 + 1 := by rw [zero_add]; exact this.symm
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp this

theorem uniform_binSet (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    {U : ProbabilityMeasure Quality} (hU : IsUniform01 U) (r : Fin K) :
    (U : Measure Quality) (binSet hK Q r) = ENNReal.ofReal (qhi Q r - qlo Q r) := by
  rw [binSet_eq hK hQ r]
  rw [← hU (qlo Q r) (qhi Q r) (profile_nonneg hQ _) (qlo_le_qhi hQ r) (profile_le_one hQ _)]
  apply le_antisymm
  · calc (U : Measure Quality) _ ≤ (U : Measure Quality) ({u : Quality | qlo Q r < u ∧ (u : ℝ) ≤ qhi Q r}
          ∪ {u | (u : ℝ) = 0}) := by
          apply measure_mono
          rintro u (h | ⟨h, _⟩)
          · left; exact h
          · right; exact h
      _ ≤ _ + _ := measure_union_le _ _
      _ = _ := by rw [uniform_zero hU, add_zero]
  · apply measure_mono
    intro u hu; left; exact hu


theorem cdfRight_one (F : ProbabilityMeasure Quality) : cdfRight F 1 = 1 := by
  unfold cdfRight
  have : {ω : Quality | (ω : ℝ) ≤ 1} = univ := by ext ω; simp [ω.2.2]
  rw [this, measure_univ]; rfl

theorem quantile_mono (F : ProbabilityMeasure Quality) : Monotone (quantile F) := by
  intro u u' huu'
  unfold quantile
  apply Subtype.mk_le_mk.mpr
  apply max_le_max le_rfl (min_le_min le_rfl _)
  apply csInf_le_csInf ⟨0, fun x hx => hx.1.1⟩
  · exact ⟨1, ⟨by norm_num, le_rfl⟩, by rw [cdfRight_one]; exact u'.2.2⟩
  · intro x ⟨hx, hux⟩; exact ⟨hx, le_trans huu' hux⟩

theorem measurable_quantile (F : ProbabilityMeasure Quality) : Measurable (quantile F) :=
  (quantile_mono F).measurable

/-- The joint identity of a comonotone quantile scheme, with a fixed uniform law. -/
def JointSpec (hK : 0 < K) (Q : Fin (K + 1) → ℝ) (F : ProbabilityMeasure Quality)
    (S : SignalingScheme F) (U : ProbabilityMeasure Quality) : Prop :=
  ∀ (B : Set Quality), MeasurableSet B → ∀ (D : Set ℝ), MeasurableSet D →
    ∫⁻ ω in B, S.signal ω D ∂(F : Measure Quality) =
      (U : Measure Quality) {u | quantile F u ∈ B ∧ signalCode (quantileBin hK Q u) ∈ D}

theorem signalCode_injective : Injective (signalCode (K := K)) := by
  intro a b h
  simp only [signalCode] at h
  exact Fin.ext (by exact_mod_cast (add_right_cancel h))

theorem prior_eq_map (hK : 0 < K) {Q : Fin (K + 1) → ℝ} {F : ProbabilityMeasure Quality}
    {S : SignalingScheme F} {U : ProbabilityMeasure Quality} (hJ : JointSpec hK Q F S U) :
    (F : Measure Quality) = (U : Measure Quality).map (quantile F) := by
  ext B hB
  rw [Measure.map_apply (measurable_quantile F) hB]
  have := hJ B hB univ MeasurableSet.univ
  simp only [measure_univ, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    one_mul, mem_univ, and_true] at this
  rw [this]; rfl

theorem signalLaw_apply (hK : 0 < K) {Q : Fin (K + 1) → ℝ} {F : ProbabilityMeasure Quality}
    {S : SignalingScheme F} {U : ProbabilityMeasure Quality} (hJ : JointSpec hK Q F S U)
    (D : Set ℝ) (hD : MeasurableSet D) :
    (S.signalLaw : Measure ℝ) D = (U : Measure Quality) {u | signalCode (quantileBin hK Q u) ∈ D} := by
  rw [S.signalLaw_spec D hD]
  have := hJ univ MeasurableSet.univ D hD
  simp only [Measure.restrict_univ, mem_univ, true_and] at this
  exact this

theorem signalLaw_eq_sum (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    {F : ProbabilityMeasure Quality}
    {S : SignalingScheme F} {U : ProbabilityMeasure Quality} (hJ : JointSpec hK Q F S U) :
    (S.signalLaw : Measure ℝ) =
      ∑ r : Fin K, (U : Measure Quality) (binSet hK Q r) • Measure.dirac (signalCode r) := by
  classical
  ext D hD
  rw [signalLaw_apply hK hJ D hD, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ hD, smul_eq_mul]
  have hset : {u | signalCode (quantileBin hK Q u) ∈ D} =
      ⋃ r ∈ (Finset.univ.filter (fun r : Fin K => signalCode r ∈ D)), binSet hK Q r := by
    ext u; simp [binSet]
  rw [hset, measure_biUnion_finset]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : signalCode r ∈ D
    · simp [h, indicator_of_mem]
    · simp [h, indicator_of_notMem]
  · intro a _ b _ hab
    exact Disjoint.preimage _ (disjoint_singleton.mpr hab)
  · intro r _; exact measurableSet_binSet hK hQ r

theorem signalLaw_code (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    {F : ProbabilityMeasure Quality}
    {S : SignalingScheme F} {U : ProbabilityMeasure Quality} (hJ : JointSpec hK Q F S U)
    (r : Fin K) :
    (S.signalLaw : Measure ℝ) {signalCode r} = (U : Measure Quality) (binSet hK Q r) := by
  rw [signalLaw_apply hK hJ _ (measurableSet_singleton _)]
  congr 1
  ext u
  simp [binSet, signalCode_injective.eq_iff]

/-- The posterior after signal `r`, scaled by the bin mass, is the bin-restricted law of `F⁻¹(u)`. -/
theorem posterior_code (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    {F : ProbabilityMeasure Quality}
    {S : SignalingScheme F} {U : ProbabilityMeasure Quality} (hJ : JointSpec hK Q F S U)
    (r : Fin K) :
    (U : Measure Quality) (binSet hK Q r) • (S.posterior (signalCode r) : Measure Quality) =
      ((U : Measure Quality).restrict (binSet hK Q r)).map (quantile F) := by
  ext B hB
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_quantile F) hB,
    Measure.restrict_apply (measurable_quantile F hB)]
  have h1 := S.bayes_spec B hB {signalCode r} (measurableSet_singleton _)
  rw [lintegral_singleton, signalLaw_code hK hQ hJ r, hJ B hB _ (measurableSet_singleton _)] at h1
  rw [mul_comm, h1]
  congr 1
  ext u
  simp [binSet, signalCode_injective.eq_iff, and_comm]

theorem lintegral_posterior_code (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    {F : ProbabilityMeasure Quality}
    {S : SignalingScheme F} {U : ProbabilityMeasure Quality} (hJ : JointSpec hK Q F S U)
    (r : Fin K) {g : Quality → ℝ≥0∞} (hg : Measurable g) :
    (U : Measure Quality) (binSet hK Q r) *
        ∫⁻ ω, g ω ∂(S.posterior (signalCode r) : Measure Quality) =
      ∫⁻ u in binSet hK Q r, g (quantile F u) ∂(U : Measure Quality) := by
  rw [← smul_eq_mul, ← lintegral_smul_measure, posterior_code hK hQ hJ r, lintegral_map hg (measurable_quantile F)]

/-- The indirect expectation of a quantile scheme as a finite sum over bins. -/
theorem indirectExpectation_eq_sum (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    {F : ProbabilityMeasure Quality}
    {S : SignalingScheme F} {U : ProbabilityMeasure Quality} (hJ : JointSpec hK Q F S U)
    (h : Quality → ℝ) :
    indirectExpectation S h = ∑ r : Fin K, (U : Measure Quality) (binSet hK Q r) *
      ENNReal.ofReal (h (meanOf (S.posterior (signalCode r) : Measure Quality))) := by
  unfold indirectExpectation
  rw [signalLaw_eq_sum hK hQ hJ, lintegral_finset_sum_measure]
  apply Finset.sum_congr rfl
  intro r _
  rw [lintegral_smul_measure, lintegral_dirac]
  rfl

/-- Bin mass times the posterior mean equals the bin integral of `F⁻¹`. -/
theorem binMass_mul_mean (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    {F : ProbabilityMeasure Quality}
    {S : SignalingScheme F} {U : ProbabilityMeasure Quality} (hJ : JointSpec hK Q F S U)
    (r : Fin K) :
    (U : Measure Quality) (binSet hK Q r) *
        ENNReal.ofReal ((meanOf (S.posterior (signalCode r) : Measure Quality) : Quality) : ℝ) =
      ∫⁻ u in binSet hK Q r, ENNReal.ofReal ((quantile F u : Quality) : ℝ) ∂(U : Measure Quality) := by
  rw [ofReal_meanOf]
  exact lintegral_posterior_code hK hQ hJ r (by fun_prop)

theorem directExpectation_eq (hK : 0 < K) {Q : Fin (K + 1) → ℝ}
    {F : ProbabilityMeasure Quality}
    {S : SignalingScheme F} {U : ProbabilityMeasure Quality} (hJ : JointSpec hK Q F S U)
    {h : Quality → ℝ} (hh : Measurable h) :
    directExpectation F h = ∫⁻ u, ENNReal.ofReal (h (quantile F u)) ∂(U : Measure Quality) := by
  unfold directExpectation
  rw [prior_eq_map hK hJ, lintegral_map (by fun_prop) (measurable_quantile F)]

end QuantileDisclosure

end

-- ===== Hinge =====
section
noncomputable section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace QuantileDisclosure

theorem core_quad (c b Q : ℝ) (hc : 0 ≤ c) (hcb : c ≤ b) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) :
    c * (b - c) * (1 + Real.sqrt (1 - Q)) ^ 2 ≤ b * (c * Q + b * (1 - Q)) := by
  set s := Real.sqrt (1 - Q) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - Q := Real.sq_sqrt (by linarith)
  have hQ : Q = 1 - s ^ 2 := by linarith
  rw [hQ]
  nlinarith [sq_nonneg (s * b - (1 + s) * c)]

theorem core_bin (c b w n I Q : ℝ) (hc : 0 ≤ c) (hcb : c ≤ b) (hb : 0 < b) (hw : 0 ≤ w)
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (hn : b * n ≤ c * b * w + (b - c) * I) :
    (n - max (c * w) I) * (1 + Real.sqrt (1 - Q)) ^ 2 ≤ w * (c * Q + b * (1 - Q)) := by
  have hmax : b * (n - max (c * w) I) ≤ w * (c * (b - c)) := by
    rcases le_total I (c * w) with h | h
    · rw [max_eq_left h]; nlinarith
    · rw [max_eq_right h]; nlinarith
  have hq := core_quad c b Q hc hcb hQ0 hQ1
  have hpos : 0 < (1 + Real.sqrt (1 - Q)) ^ 2 := by positivity
  have h1 : b * ((n - max (c * w) I) * (1 + Real.sqrt (1 - Q)) ^ 2) ≤
      b * (w * (c * Q + b * (1 - Q))) := by
    calc b * ((n - max (c * w) I) * (1 + Real.sqrt (1 - Q)) ^ 2)
        = (b * (n - max (c * w) I)) * (1 + Real.sqrt (1 - Q)) ^ 2 := by ring
      _ ≤ (w * (c * (b - c))) * (1 + Real.sqrt (1 - Q)) ^ 2 := by gcongr
      _ = w * (c * (b - c) * (1 + Real.sqrt (1 - Q)) ^ 2) := by ring
      _ ≤ w * (b * (c * Q + b * (1 - Q))) := by gcongr
      _ = b * (w * (c * Q + b * (1 - Q))) := by ring
  exact le_of_mul_le_mul_left h1 hb

variable {K : ℕ}

/-- Telescoping widths of the first `m` bins. -/
theorem sum_widths_lt (Q : Fin (K + 1) → ℝ) (m : ℕ) (hm : m ≤ K) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin K => i.1 < m), (qhi Q i - qlo Q i) =
      Q ⟨m, Nat.lt_succ_of_le hm⟩ - Q ⟨0, Nat.zero_lt_succ K⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < K := hm
    have hsplit : Finset.univ.filter (fun i : Fin K => i.1 < m + 1) =
        insert ⟨m, hm'⟩ (Finset.univ.filter (fun i : Fin K => i.1 < m)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
        · right; exact h
        · left; exact Fin.ext h
      · rintro (h | h)
        · rw [h]; exact Nat.lt_succ_self m
        · omega
    rw [hsplit, Finset.sum_insert (by simp), ih (by omega)]
    simp only [qhi, qlo]
    ring


theorem binRatio_eq (Q : Fin (K + 1) → ℝ) (r : Fin K) :
    binRatio Q r = 1 + (qhi Q r - qlo Q r) / (1 + Real.sqrt (1 - qhi Q r)) ^ 2 := rfl

theorem one_le_binRatio {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q) (r : Fin K) :
    1 ≤ binRatio Q r := by
  rw [binRatio_eq]
  have := qlo_le_qhi hQ r
  have : 0 ≤ (qhi Q r - qlo Q r) / (1 + Real.sqrt (1 - qhi Q r)) ^ 2 := by
    apply div_nonneg <;> [linarith; positivity]
  linarith

theorem binRatio_le_max (Q : Fin (K + 1) → ℝ) (r : Fin K) : binRatio Q r ≤ maxBinRatio K Q :=
  le_csSup (Set.finite_range _).bddAbove ⟨r, rfl⟩

theorem one_le_maxBinRatio (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q) :
    1 ≤ maxBinRatio K Q :=
  le_trans (one_le_binRatio hQ ⟨0, hK⟩) (binRatio_le_max Q _)

theorem real_assembly (w n i : Fin K → ℝ) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    (hw : ∀ j, w j = qhi Q j - qlo Q j) (c b Γ : ℝ) (r : Fin K) (hc : 0 ≤ c) (hcb : c ≤ b)
    (hb : 0 < b) (hΓ : binRatio Q r ≤ Γ)
    (hA : ∀ j, j < r → n j = c * w j ∧ i j ≤ c * w j)
    (hB : ∀ j, r < j → n j = i j ∧ b * w j ≤ i j)
    (hC : b * n r ≤ c * b * w r + (b - c) * i r) :
    ∑ j, n j ≤ Γ * ∑ j, max (c * w j) (i j) := by
  classical
  have hwnn : ∀ j, 0 ≤ w j := fun j => by rw [hw j]; linarith [qlo_le_qhi hQ j]
  -- the Jensen gap lives only in bin `r`
  have hΔ : ∑ j, n j - ∑ j, max (c * w j) (i j) = n r - max (c * w r) (i r) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_single r
    · intro j _ hjr
      rcases lt_or_gt_of_ne hjr with h | h
      · obtain ⟨h1, h2⟩ := hA j h; rw [h1, max_eq_left h2]; ring
      · obtain ⟨h1, h2⟩ := hB j h
        have : c * w j ≤ i j := le_trans (mul_le_mul_of_nonneg_right hcb (hwnn j)) h2
        rw [h1, max_eq_right this]; ring
    · simp
  -- lower bound on the denominator
  have hden : c * qhi Q r + b * (1 - qhi Q r) ≤ ∑ j, max (c * w j) (i j) := by
    have hle : ∀ j, (if j.1 < r.1 + 1 then c * w j else b * w j) ≤ max (c * w j) (i j) := by
      intro j
      split_ifs with h
      · exact le_max_left _ _
      · exact le_trans (hB j (by rw [Fin.lt_def]; omega)).2 (le_max_right _ _)
    calc c * qhi Q r + b * (1 - qhi Q r)
        = ∑ j, (if j.1 < r.1 + 1 then c * w j else b * w j) := by
          rw [Finset.sum_ite, ← Finset.mul_sum, ← Finset.mul_sum]
          have h1 := sum_widths_lt Q (r.1 + 1) r.2
          have h2 := sum_widths_lt Q K le_rfl
          have hall : Finset.univ.filter (fun j : Fin K => j.1 < K) = Finset.univ := by
            ext j; simp [j.2]
          rw [hall] at h2
          have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin K => j.1 < r.1 + 1) w
          simp_rw [hw] at hsplit ⊢
          rw [h1] at hsplit ⊢
          have hq0 : Q ⟨0, Nat.zero_lt_succ K⟩ = 0 := hQ.1
          have hqK : Q ⟨K, Nat.lt_succ_self K⟩ = 1 := hQ.2.1
          rw [hq0, hqK] at h2
          rw [hq0] at hsplit
          have : ∑ x ∈ Finset.univ.filter (fun j : Fin K => ¬ j.1 < r.1 + 1), (qhi Q x - qlo Q x)
              = 1 - qhi Q r := by
            simp only [qhi] at hsplit ⊢; linarith
          rw [this, hq0]; simp only [qhi]; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => hle j
  have hqr0 : 0 ≤ qhi Q r := profile_nonneg hQ _
  have hqr1 : qhi Q r ≤ 1 := profile_le_one hQ _
  have hcore := core_bin c b (w r) (n r) (i r) (qhi Q r) hc hcb hb (hwnn r) hqr0 hqr1 hC
  have hpos : 0 < (1 + Real.sqrt (1 - qhi Q r)) ^ 2 := by positivity
  have hratio : w r / (1 + Real.sqrt (1 - qhi Q r)) ^ 2 ≤ Γ - 1 := by
    rw [binRatio_eq, ← hw r] at hΓ; linarith
  have hnonneg : 0 ≤ c * qhi Q r + b * (1 - qhi Q r) := by
    have : 0 ≤ 1 - qhi Q r := by linarith
    positivity
  have hstep : n r - max (c * w r) (i r) ≤ (Γ - 1) * (c * qhi Q r + b * (1 - qhi Q r)) := by
    have h1 : n r - max (c * w r) (i r) ≤
        w r / (1 + Real.sqrt (1 - qhi Q r)) ^ 2 * (c * qhi Q r + b * (1 - qhi Q r)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; linarith
    calc n r - max (c * w r) (i r) ≤ _ := h1
      _ ≤ (Γ - 1) * (c * qhi Q r + b * (1 - qhi Q r)) := by gcongr
  have hΓ1 : 1 ≤ Γ := le_trans (one_le_binRatio hQ r) hΓ
  nlinarith


theorem lintegral_sum_bins (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    (μ : Measure Quality) (f : Quality → ℝ≥0∞) :
    ∫⁻ u, f u ∂μ = ∑ r : Fin K, ∫⁻ u in binSet hK Q r, f u ∂μ := by
  have hU : (⋃ r, binSet hK Q r) = univ := by
    ext u; simp [binSet]
  have hdisj : Pairwise (Disjoint on binSet hK Q) := by
    intro a b hab
    exact Disjoint.preimage _ (disjoint_singleton.mpr hab)
  calc ∫⁻ u, f u ∂μ = ∫⁻ u in ⋃ r, binSet hK Q r, f u ∂μ := by rw [hU, Measure.restrict_univ]
    _ = ∑' r, ∫⁻ u in binSet hK Q r, f u ∂μ := lintegral_iUnion (measurableSet_binSet hK hQ) hdisj f
    _ = _ := tsum_fintype _

theorem clampQuality_val_of {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ((clampQuality t : Quality) : ℝ) = t := by
  simp only [clampQuality]; rw [min_eq_right h1, max_eq_right h0]

theorem mem_binSet_le (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    {r : Fin K} {u : Quality} (hu : u ∈ binSet hK Q r) : (u : ℝ) ≤ qhi Q r := by
  rw [binSet_eq hK hQ r] at hu
  rcases hu with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · rw [h]; exact profile_nonneg hQ _

theorem mem_binSet_gt (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    {r : Fin K} {u : Quality} (hu : u ∈ binSet hK Q r) (hr : 0 < r.1) : qlo Q r < (u : ℝ) := by
  rw [binSet_eq hK hQ r] at hu
  rcases hu with ⟨h, _⟩ | ⟨_, h⟩
  · exact h
  · omega

theorem mem_binSet_ge_of_lt (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    {r j : Fin K} (hrj : r < j) {u : Quality} (hu : u ∈ binSet hK Q j) : qhi Q r < (u : ℝ) := by
  have h1 := mem_binSet_gt hK hQ hu (by rw [Fin.lt_def] at hrj; omega)
  have h2 : qhi Q r ≤ qlo Q j := hQ.2.2 (Fin.le_iff_val_le_val.mpr (by
    simp; rw [Fin.lt_def] at hrj; omega))
  linarith

/-- The hinge bound: for every prior and every kink `c`, the quantile scheme loses at most the
factor `max_r binRatio`. -/
theorem hinge_bound (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    {F : ProbabilityMeasure Quality} {S : SignalingScheme F} {U : ProbabilityMeasure Quality}
    (hU : IsUniform01 U) (hJ : JointSpec hK Q F S U) (c : Quality) :
    directExpectation F (hinge c) ≤
      ENNReal.ofReal (maxBinRatio K Q) * indirectExpectation S (hinge c) := by
  classical
  set μ := (U : Measure Quality) with hμ
  set X : Quality → ℝ := fun u => ((quantile F u : Quality) : ℝ) with hXdef
  have hX0 : ∀ u, 0 ≤ X u := fun u => (quantile F u).2.1
  have hX1 : ∀ u, X u ≤ 1 := fun u => (quantile F u).2.2
  have hXm : Measurable X := measurable_subtype_coe.comp (measurable_quantile F)
  have hXmono : Monotone X := fun a b h => (quantile_mono F h)
  set xAt : ℝ → ℝ := fun t => X (clampQuality t) with hxAt
  have hle_bin : ∀ j : Fin K, ∀ u ∈ binSet hK Q j, X u ≤ xAt (qhi Q j) := by
    intro j u hu
    apply hXmono
    show (u : ℝ) ≤ ((clampQuality (qhi Q j) : Quality) : ℝ)
    rw [clampQuality_val_of (profile_nonneg hQ _) (profile_le_one hQ _)]
    exact mem_binSet_le hK hQ hu
  have hge_bin : ∀ r j : Fin K, r < j → ∀ u ∈ binSet hK Q j, xAt (qhi Q r) ≤ X u := by
    intro r j hrj u hu
    apply hXmono
    show ((clampQuality (qhi Q r) : Quality) : ℝ) ≤ (u : ℝ)
    rw [clampQuality_val_of (profile_nonneg hQ _) (profile_le_one hQ _)]
    exact (mem_binSet_ge_of_lt hK hQ hrj hu).le
  -- bin quantities
  set J := binSet hK Q with hJdef
  have hJm : ∀ j, MeasurableSet (J j) := measurableSet_binSet hK hQ
  set w : Fin K → ℝ := fun j => qhi Q j - qlo Q j with hwdef
  have hμJ : ∀ j, μ (J j) = ENNReal.ofReal (w j) := uniform_binSet hK hQ hU
  have hw0 : ∀ j, 0 ≤ w j := fun j => by simp only [hwdef]; linarith [qlo_le_qhi hQ j]
  set N : Fin K → ℝ≥0∞ := fun j => ∫⁻ u in J j, ENNReal.ofReal (max (c : ℝ) (X u)) ∂μ with hNdef
  set I : Fin K → ℝ≥0∞ := fun j => ∫⁻ u in J j, ENNReal.ofReal (X u) ∂μ with hIdef
  have hNle : ∀ j, N j ≤ μ (J j) := by
    intro j
    calc N j ≤ ∫⁻ u in J j, 1 ∂μ := setLIntegral_mono measurable_const (fun u _ =>
          ENNReal.ofReal_le_one.mpr (max_le c.2.2 (hX1 u)))
      _ = μ (J j) := setLIntegral_one _
  have hIle : ∀ j, I j ≤ μ (J j) := by
    intro j
    calc I j ≤ ∫⁻ u in J j, 1 ∂μ := setLIntegral_mono measurable_const (fun u _ =>
          ENNReal.ofReal_le_one.mpr (hX1 u))
      _ = μ (J j) := setLIntegral_one _
  have hNfin : ∀ j, N j ≠ ∞ := fun j => ne_top_of_le_ne_top (measure_ne_top _ _) (hNle j)
  have hIfin : ∀ j, I j ≠ ∞ := fun j => ne_top_of_le_ne_top (measure_ne_top _ _) (hIle j)
  set n : Fin K → ℝ := fun j => (N j).toReal with hndef
  set i : Fin K → ℝ := fun j => (I j).toReal with hidef
  have hi0 : ∀ j, 0 ≤ i j := fun j => ENNReal.toReal_nonneg
  -- the two expectations as sums
  have hd : directExpectation F (hinge c) = ∑ j, N j := by
    rw [directExpectation_eq hK hJ (by unfold hinge; fun_prop), lintegral_sum_bins hK hQ]
    rfl
  have hi : indirectExpectation S (hinge c) = ∑ j, max (ENNReal.ofReal c * μ (J j)) (I j) := by
    rw [indirectExpectation_eq_sum hK hQ hJ]
    apply Finset.sum_congr rfl
    intro j _
    simp only [hinge]
    rw [ENNReal.ofReal_max, mul_max_of_nonneg _ _ zero_le, binMass_mul_mean hK hQ hJ j, mul_comm]
  -- reduce to reals
  have hNr : ∀ j, N j = ENNReal.ofReal (n j) := fun j => (ENNReal.ofReal_toReal (hNfin j)).symm
  have hIr : ∀ j, I j = ENNReal.ofReal (i j) := fun j => (ENNReal.ofReal_toReal (hIfin j)).symm
  have hreal : ∑ j, n j ≤ maxBinRatio K Q * ∑ j, max ((c : ℝ) * w j) (i j) := by
    -- bin facts
    have hbelow : ∀ j : Fin K, (∀ u ∈ J j, X u ≤ c) → n j = c * w j ∧ i j ≤ c * w j := by
      intro j hj
      have h1 : N j = ENNReal.ofReal c * μ (J j) := by
        show (∫⁻ u in J j, ENNReal.ofReal (max (c : ℝ) (X u)) ∂μ) = _
        rw [setLIntegral_congr_fun (hJm j) (g := fun _ => ENNReal.ofReal c)
          (fun u hu => by rw [max_eq_left (hj u hu)]), setLIntegral_const]
      have h2 : I j ≤ ENNReal.ofReal c * μ (J j) := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono measurable_const (fun u hu => ENNReal.ofReal_le_ofReal (hj u hu))
      constructor
      · simp only [hndef]; rw [h1, ENNReal.toReal_mul, hμJ, ENNReal.toReal_ofReal c.2.1,
          ENNReal.toReal_ofReal (hw0 j)]
      · have hfin2 : ENNReal.ofReal c * μ (J j) ≠ ∞ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
        have := ENNReal.toReal_mono hfin2 h2
        rwa [ENNReal.toReal_mul, hμJ, ENNReal.toReal_ofReal c.2.1,
          ENNReal.toReal_ofReal (hw0 j)] at this
    have habove : ∀ j : Fin K, ∀ b : ℝ, 0 ≤ b → (c : ℝ) ≤ b → (∀ u ∈ J j, b ≤ X u) →
        n j = i j ∧ b * w j ≤ i j := by
      intro j b hb0 hcb hj
      have h1 : N j = I j := by
        show (∫⁻ u in J j, ENNReal.ofReal (max (c : ℝ) (X u)) ∂μ) =
          ∫⁻ u in J j, ENNReal.ofReal (X u) ∂μ
        exact setLIntegral_congr_fun (hJm j) (fun u hu => by
          rw [max_eq_right (le_trans hcb (hj u hu))])
      have h2 : ENNReal.ofReal b * μ (J j) ≤ I j := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono (by fun_prop) (fun u hu => ENNReal.ofReal_le_ofReal (hj u hu))
      constructor
      · simp only [hndef, hidef]; rw [h1]
      · have := ENNReal.toReal_mono (hIfin j) h2
        rwa [ENNReal.toReal_mul, hμJ, ENNReal.toReal_ofReal hb0,
          ENNReal.toReal_ofReal (hw0 j)] at this
    have hΓ1 : 1 ≤ maxBinRatio K Q := one_le_maxBinRatio hK hQ
    have hsum0 : 0 ≤ ∑ j, max ((c : ℝ) * w j) (i j) :=
      Finset.sum_nonneg fun j _ => le_trans (hi0 j) (le_max_right _ _)
    by_cases hc0 : (c : ℝ) = 0
    · have : ∀ j, n j = max ((c : ℝ) * w j) (i j) := by
        intro j
        rw [hc0, zero_mul, max_eq_right (hi0 j)]
        exact (habove j 0 le_rfl (le_of_eq hc0) (fun u _ => hX0 u)).1
      rw [Finset.sum_congr rfl fun j _ => this j]
      nlinarith
    have hcpos : 0 < (c : ℝ) := lt_of_le_of_ne c.2.1 (Ne.symm hc0)
    by_cases hex : ∃ j : Fin K, (c : ℝ) ≤ xAt (qhi Q j)
    · set T := Finset.univ.filter (fun j : Fin K => (c : ℝ) ≤ xAt (qhi Q j))
      have hT : T.Nonempty := by
        obtain ⟨j, hj⟩ := hex; exact ⟨j, by simp [T, hj]⟩
      set r := T.min' hT
      have hrT : (c : ℝ) ≤ xAt (qhi Q r) := by
        have := T.min'_mem hT; simp only [T, Finset.mem_filter] at this; exact this.2
      set b := xAt (qhi Q r)
      have hb0 : 0 < b := lt_of_lt_of_le hcpos hrT
      apply real_assembly w n i hQ (fun j => rfl) c b _ r c.2.1 hrT hb0 (binRatio_le_max Q r)
      · intro j hjr
        have hnot : ¬ (c : ℝ) ≤ xAt (qhi Q j) := by
          intro h
          have := T.min'_le j (by simp [T, h])
          exact absurd hjr (not_lt.mpr this)
        exact hbelow j (fun u hu => le_trans (hle_bin j u hu) (not_le.mp hnot).le)
      · intro j hrj
        exact habove j b hb0.le hrT (hge_bin r j hrj)
      · -- the critical bin
        have hpt : ∀ u ∈ J r, ENNReal.ofReal b * ENNReal.ofReal (max (c : ℝ) (X u)) ≤
            ENNReal.ofReal (c * b) + ENNReal.ofReal (b - c) * ENNReal.ofReal (X u) := by
          intro u hu
          have hxu := hle_bin r u hu
          rw [← ENNReal.ofReal_mul hb0.le, ← ENNReal.ofReal_mul (by linarith),
            ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) (hX0 u))]
          apply ENNReal.ofReal_le_ofReal
          rcases le_total (c : ℝ) (X u) with h | h
          · rw [max_eq_right h]; nlinarith [hX0 u]
          · rw [max_eq_left h]; nlinarith [hX0 u]
        have hint : ENNReal.ofReal b * N r ≤
            ENNReal.ofReal (c * b) * μ (J r) + ENNReal.ofReal (b - c) * I r := by
          show ENNReal.ofReal b * (∫⁻ u in J r, ENNReal.ofReal (max (c : ℝ) (X u)) ∂μ) ≤
            ENNReal.ofReal (c * b) * μ (J r) +
              ENNReal.ofReal (b - c) * ∫⁻ u in J r, ENNReal.ofReal (X u) ∂μ
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← setLIntegral_const, ← lintegral_const_mul _ (by fun_prop),
            ← lintegral_add_left measurable_const]
          exact setLIntegral_mono (by fun_prop) hpt
        have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
           ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hIfin r)⟩) hint
        rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (measure_ne_top _ _)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hIfin r)),
          ENNReal.toReal_mul, ENNReal.toReal_mul, hμJ, ENNReal.toReal_ofReal hb0.le,
          ENNReal.toReal_ofReal (show (0 : ℝ) ≤ c * b by positivity),
          ENNReal.toReal_ofReal (show (0 : ℝ) ≤ b - c by linarith),
          ENNReal.toReal_ofReal (hw0 r)] at this
        simp only [hndef, hidef]
        linarith
    · push Not at hex
      have : ∀ j, n j = max ((c : ℝ) * w j) (i j) := by
        intro j
        obtain ⟨h1, h2⟩ := hbelow j (fun u hu => le_trans (hle_bin j u hu) (hex j).le)
        rw [h1, max_eq_left h2]
      rw [Finset.sum_congr rfl fun j _ => this j]
      nlinarith
  -- conclude
  rw [hd, hi]
  simp_rw [hNr, hIr, hμJ]
  have hmax : ∀ j, max (ENNReal.ofReal c * ENNReal.ofReal (w j)) (ENNReal.ofReal (i j)) =
      ENNReal.ofReal (max ((c : ℝ) * w j) (i j)) := by
    intro j; rw [← ENNReal.ofReal_mul c.2.1, ENNReal.ofReal_max]
  simp_rw [hmax]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => ENNReal.toReal_nonneg),
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ => le_trans (hi0 j) (le_max_right _ _)),
    ← ENNReal.ofReal_mul (le_trans zero_le_one (one_le_maxBinRatio hK hQ))]
  exact ENNReal.ofReal_le_ofReal hreal

end QuantileDisclosure

end

-- ===== Lambda =====
section
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal

namespace QuantileDisclosure

variable {K : ℕ}

/-! ### The map `λ_Γ` -/

theorem lambda_ge {Γ : ℝ} (hΓ : 1 ≤ Γ) (z : ℝ) : z ≤ lambda Γ z := by
  unfold lambda
  have := sq_nonneg (1 + Real.sqrt z)
  nlinarith

theorem lambda_mono {Γ : ℝ} (hΓ : 1 ≤ Γ) {z z' : ℝ} (h : z ≤ z') : lambda Γ z ≤ lambda Γ z' := by
  unfold lambda
  have hs : Real.sqrt z ≤ Real.sqrt z' := Real.sqrt_le_sqrt h
  have h0 := Real.sqrt_nonneg z
  have : (1 + Real.sqrt z) ^ 2 ≤ (1 + Real.sqrt z') ^ 2 := by nlinarith
  nlinarith

theorem lambda_strictMono {Γ : ℝ} (hΓ : 1 ≤ Γ) {z z' : ℝ} (h : z < z') :
    lambda Γ z < lambda Γ z' := by
  unfold lambda
  have hs : Real.sqrt z ≤ Real.sqrt z' := Real.sqrt_le_sqrt h.le
  have h0 := Real.sqrt_nonneg z
  have : (1 + Real.sqrt z) ^ 2 ≤ (1 + Real.sqrt z') ^ 2 := by nlinarith
  nlinarith

theorem lambda_strictMono_Γ {Γ Γ' : ℝ} (h : Γ < Γ') (z : ℝ) : lambda Γ z < lambda Γ' z := by
  unfold lambda
  have : 0 < (1 + Real.sqrt z) ^ 2 := by have := Real.sqrt_nonneg z; positivity
  nlinarith

/-! ### `Λ_n(Γ)` -/

theorem Lambda_zero (Γ : ℝ) : Lambda 0 Γ = 0 := rfl

theorem Lambda_succ (n : ℕ) (Γ : ℝ) : Lambda (n + 1) Γ = lambda Γ (Lambda n Γ) := by
  unfold Lambda; rw [Function.iterate_succ_apply']

theorem Lambda_nonneg {Γ : ℝ} (hΓ : 1 ≤ Γ) (n : ℕ) : 0 ≤ Lambda n Γ := by
  induction n with
  | zero => rw [Lambda_zero]
  | succ n ih => rw [Lambda_succ]; exact le_trans ih (lambda_ge hΓ _)

theorem Lambda_mono_n {Γ : ℝ} (hΓ : 1 ≤ Γ) : Monotone (fun n => Lambda n Γ) :=
  monotone_nat_of_le_succ fun n => by
    show Lambda n Γ ≤ Lambda (n + 1) Γ
    rw [Lambda_succ]; exact lambda_ge hΓ _

theorem Lambda_at_one (n : ℕ) : Lambda n 1 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Lambda_succ, ih]; simp [lambda]

theorem Lambda_one (Γ : ℝ) : Lambda 1 Γ = Γ - 1 := by
  rw [Lambda_succ, Lambda_zero]; simp [lambda]

theorem Lambda_le_Γ (n : ℕ) {Γ Γ' : ℝ} (hΓ : 1 ≤ Γ) (h : Γ ≤ Γ') : Lambda n Γ ≤ Lambda n Γ' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Lambda_succ, Lambda_succ]
    calc lambda Γ (Lambda n Γ) ≤ lambda Γ (Lambda n Γ') := lambda_mono hΓ ih
      _ ≤ lambda Γ' (Lambda n Γ') := by
          rcases eq_or_lt_of_le h with h' | h'
          · rw [h']
          · exact (lambda_strictMono_Γ h' _).le

theorem Lambda_lt_Γ (n : ℕ) {Γ Γ' : ℝ} (hΓ : 1 ≤ Γ) (h : Γ < Γ') :
    Lambda (n + 1) Γ < Lambda (n + 1) Γ' := by
  rw [Lambda_succ, Lambda_succ]
  calc lambda Γ (Lambda n Γ) ≤ lambda Γ (Lambda n Γ') := lambda_mono hΓ (Lambda_le_Γ n hΓ h.le)
    _ < lambda Γ' (Lambda n Γ') := lambda_strictMono_Γ h _

theorem Lambda_continuous (n : ℕ) : Continuous (Lambda n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have : Lambda (n + 1) = fun Γ => Lambda n Γ + (Γ - 1) * (1 + Real.sqrt (Lambda n Γ)) ^ 2 := by
      funext Γ; rw [Lambda_succ]; rfl
    rw [this]
    exact ih.add ((continuous_id.sub continuous_const).mul
      ((continuous_const.add (Real.continuous_sqrt.comp ih)).pow 2))

theorem Lambda_strictMonoOn (hK : 0 < K) : StrictMonoOn (Lambda K) (Ioi 1) := by
  intro Γ hΓ Γ' _ h
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  exact Lambda_lt_Γ n (le_of_lt hΓ) h

theorem Lambda_ge_sub (hK : 0 < K) {Γ : ℝ} (hΓ : 1 ≤ Γ) : Γ - 1 ≤ Lambda K Γ := by
  rw [← Lambda_one]; exact Lambda_mono_n hΓ hK

theorem lemma_D_1_main (hK : 0 < K) :
    ContinuousOn (Lambda K) (Set.Ioi 1) ∧
      StrictMonoOn (Lambda K) (Set.Ioi 1) ∧
      Lambda K 1 = 0 ∧
      Tendsto (Lambda K) atTop atTop := by
  refine ⟨(Lambda_continuous K).continuousOn, Lambda_strictMonoOn hK, Lambda_at_one K, ?_⟩
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  filter_upwards [eventually_ge_atTop 1] with Γ hΓ
  have := Lambda_ge_sub hK hΓ
  simp only [id]; linarith

/-! ### `Γ*` -/

theorem exists_gammaStar (hK : 0 < K) : ∃ Γ, IsGammaStar K Γ := by
  have h1 : Lambda K 1 ≤ 1 := by rw [Lambda_at_one]; norm_num
  have h2 : 1 ≤ Lambda K 2 := by have := Lambda_ge_sub hK (Γ := 2) (by norm_num); linarith
  obtain ⟨Γ, ⟨hΓ1, _⟩, hΓ⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num)
    (Lambda_continuous K).continuousOn ⟨h1, h2⟩
  refine ⟨Γ, lt_of_le_of_ne hΓ1 ?_, hΓ⟩
  rintro rfl
  rw [Lambda_at_one] at hΓ; norm_num at hΓ

theorem gammaStar_unique (hK : 0 < K) {Γ Γ' : ℝ} (h : IsGammaStar K Γ) (h' : IsGammaStar K Γ') :
    Γ' = Γ :=
  (Lambda_strictMonoOn hK).injOn h'.1 h.1 (h'.2.trans h.2.symm)

/-! ### The optimal profile -/

def Qstar (K : ℕ) (Γ : ℝ) : Fin (K + 1) → ℝ := fun i => 1 - Lambda (K - i.1) Γ

theorem Lambda_le_one (hK : 0 < K) {Γ : ℝ} (hΓ : IsGammaStar K Γ) {n : ℕ} (hn : n ≤ K) :
    Lambda n Γ ≤ 1 := by
  rw [← hΓ.2]; exact Lambda_mono_n hΓ.1.le hn

theorem Qstar_optimal (hK : 0 < K) {Γ : ℝ} (hΓ : IsGammaStar K Γ) :
    IsOptimalProfile K Γ (Qstar K Γ) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [Qstar, Nat.sub_zero, hΓ.2, sub_self]
  · simp only [Qstar, Nat.sub_self, Lambda_zero, sub_zero]
  · intro i j hij
    simp only [Qstar]
    have : K - j.1 ≤ K - i.1 := by have : i.1 ≤ j.1 := hij; omega
    linarith [Lambda_mono_n hΓ.1.le this]
  · intro r
    simp only [Qstar, sub_sub_cancel]
    have : K - r.1 = (K - (r.1 + 1)) + 1 := by omega
    rw [this, Lambda_succ]

theorem binRatio_Qstar (hK : 0 < K) {Γ : ℝ} (hΓ : IsGammaStar K Γ) (r : Fin K) :
    binRatio (Qstar K Γ) r = Γ := by
  rw [binRatio_eq]
  simp only [qhi, qlo, Qstar, sub_sub_cancel]
  have : K - r.1 = (K - (r.1 + 1)) + 1 := by omega
  rw [this, Lambda_succ]
  unfold lambda
  have hpos : 0 < (1 + Real.sqrt (Lambda (K - (r.1 + 1)) Γ)) ^ 2 := by
    have := Real.sqrt_nonneg (Lambda (K - (r.1 + 1)) Γ); positivity
  field_simp
  ring

theorem maxBinRatio_Qstar (hK : 0 < K) {Γ : ℝ} (hΓ : IsGammaStar K Γ) :
    maxBinRatio K (Qstar K Γ) = Γ := by
  unfold maxBinRatio
  have : Set.range (binRatio (Qstar K Γ) : Fin K → ℝ) = {Γ} := by
    ext t
    simp only [mem_range, mem_singleton_iff]
    constructor
    · rintro ⟨r, rfl⟩; exact binRatio_Qstar hK hΓ r
    · rintro rfl; exact ⟨⟨0, hK⟩, binRatio_Qstar hK hΓ _⟩
  rw [this, csSup_singleton]

/-! ### The min-max characterization -/

/-- Extension of a profile to all natural indices. -/
def Qext (Q : Fin (K + 1) → ℝ) (i : ℕ) : ℝ := if h : i < K + 1 then Q ⟨i, h⟩ else 1

theorem Qext_eq (Q : Fin (K + 1) → ℝ) {i : ℕ} (h : i < K + 1) : Qext Q i = Q ⟨i, h⟩ := by
  simp [Qext, h]

theorem maxBinRatio_lower (hK : 0 < K) {Γ : ℝ} (hΓ : IsGammaStar K Γ) {Q : Fin (K + 1) → ℝ}
    (hQ : IsQuantileProfile K Q) :
    Γ ≤ maxBinRatio K Q ∧ (maxBinRatio K Q = Γ → Q = Qstar K Γ) := by
  set M := maxBinRatio K Q with hM
  have hM1 : 1 ≤ M := one_le_maxBinRatio hK hQ
  set y : ℕ → ℝ := fun j => 1 - Qext Q (K - j) with hy
  have hy0 : y 0 = 0 := by simp only [hy, Nat.sub_zero, Qext_eq Q (Nat.lt_succ_self K), hQ.2.1]; ring
  have hyK : y K = 1 := by simp only [hy, Nat.sub_self, Qext_eq Q (Nat.zero_lt_succ K), hQ.1]; ring
  -- the step inequality
  have hstep : ∀ j, j < K → y (j + 1) ≤ lambda M (y j) := by
    intro j hj
    set r : Fin K := ⟨K - 1 - j, by omega⟩
    have hhi : qhi Q r = Qext Q (K - j) := by
      rw [Qext_eq Q (by omega)]; exact congrArg Q (Fin.ext (by simp [r]; omega))
    have hlo : qlo Q r = Qext Q (K - (j + 1)) := by
      rw [Qext_eq Q (by omega)]; exact congrArg Q (Fin.ext (by simp [r]; omega))
    have hb := binRatio_le_max Q r
    rw [binRatio_eq, hhi, hlo] at hb
    have hpos : 0 < (1 + Real.sqrt (1 - Qext Q (K - j))) ^ 2 := by
      have := Real.sqrt_nonneg (1 - Qext Q (K - j)); positivity
    have hw : Qext Q (K - j) - Qext Q (K - (j + 1)) ≤
        (M - 1) * (1 + Real.sqrt (1 - Qext Q (K - j))) ^ 2 := by
      have : (Qext Q (K - j) - Qext Q (K - (j + 1))) / (1 + Real.sqrt (1 - Qext Q (K - j))) ^ 2
          ≤ M - 1 := by linarith
      rwa [div_le_iff₀ hpos] at this
    simp only [hy, lambda]
    linarith
  -- comparison with the iterates
  have hcomp : ∀ j, j ≤ K → y j ≤ Lambda j M := by
    intro j
    induction j with
    | zero => intro _; rw [hy0, Lambda_zero]
    | succ j ih =>
      intro hj
      rw [Lambda_succ]
      exact le_trans (hstep j (by omega)) (lambda_mono hM1 (ih (by omega)))
  have hLM : 1 ≤ Lambda K M := by rw [← hyK]; exact hcomp K le_rfl
  have hge : Γ ≤ M := by
    by_contra hlt
    push Not at hlt
    rcases eq_or_lt_of_le hM1 with h1 | h1
    · rw [← h1, Lambda_at_one] at hLM; norm_num at hLM
    · have := Lambda_strictMonoOn hK h1 hΓ.1 hlt
      rw [hΓ.2] at this; linarith
  refine ⟨hge, fun heq => ?_⟩
  -- equality forces the iterates
  have hcompΓ : ∀ j, j ≤ K → y j ≤ Lambda j Γ := by
    intro j hj; rw [← heq]; exact hcomp j hj
  have hstepΓ : ∀ j, j < K → y (j + 1) ≤ lambda Γ (y j) := by
    intro j hj; rw [← heq]; exact hstep j hj
  have hall : ∀ j, j ≤ K → y j = Lambda j Γ := by
    intro j hj
    by_contra hne
    have hlt : y j < Lambda j Γ := lt_of_le_of_ne (hcompΓ j hj) hne
    have hprop : ∀ k, j ≤ k → k ≤ K → y k < Lambda k Γ := by
      intro k hjk
      induction k, hjk using Nat.le_induction with
      | base => intro _; exact hlt
      | succ k hjk ih =>
        intro hk
        rw [Lambda_succ]
        exact lt_of_le_of_lt (hstepΓ k (by omega)) (lambda_strictMono hΓ.1.le (ih (by omega)))
    have := hprop K hj le_rfl
    rw [hyK, hΓ.2] at this
    exact lt_irrefl _ this
  funext i
  have hi := hall (K - i.1) (by omega)
  simp only [hy, Qstar] at hi ⊢
  have : K - (K - i.1) = i.1 := by omega
  rw [this, Qext_eq Q i.2] at hi
  linarith

end QuantileDisclosure

end

open MeasureTheory Filter Topology
open scoped ENNReal
open QuantileDisclosure

theorem solution (K : ℕ) (hK : 0 < K) :
    ContinuousOn (Lambda K) (Set.Ioi 1) ∧
      StrictMonoOn (Lambda K) (Set.Ioi 1) ∧
      Lambda K 1 = 0 ∧
      Tendsto (Lambda K) atTop atTop :=
  lemma_D_1_main hK
