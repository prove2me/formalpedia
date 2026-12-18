-- Prove2me | solution 1 for QuantileDisclosure.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:12:01.441771+00:00
-- url     : https://prove2.me/submissions/07924da2-47c3-4404-9294-7e9d254c1d70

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

-- ===== Approx =====
section
noncomputable section
open MeasureTheory Set Function Finset
open scoped ENNReal NNReal

namespace QuantileDisclosure

section approx
variable (h : Quality → ℝ) (n : ℕ)

/-- grid values `y_k = h(k/n)` -/
def gy (k : ℕ) : ℝ := h (clampQuality ((k : ℝ) / n))
/-- slopes, with the terminal value `h(1)` -/
def gs (k : ℕ) : ℝ := if k < n then (n : ℝ) * (gy h n (k + 1) - gy h n k) else h qOne
/-- hinge weights -/
def galpha (k : ℕ) : ℝ := gs h n k - (if k = 0 then 0 else gs h n (k - 1))
/-- the hinge mixture -/
def gmix (x : Quality) : ℝ :=
  ∑ k ∈ range (n + 1), galpha h n k * hinge (clampQuality ((k : ℝ) / n)) x

end approx

theorem grid_val {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ((clampQuality ((k : ℝ) / n) : Quality) : ℝ) = (k : ℝ) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply clampQuality_val_of (by positivity)
  rw [div_le_one hn']; exact_mod_cast hk

theorem gy_n {h : Quality → ℝ} {n : ℕ} (hn : 0 < n) : gy h n n = h qOne := by
  unfold gy
  congr 1
  apply Subtype.ext
  rw [grid_val hn le_rfl]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [qOne, div_self this]

theorem gs_mono {h : Quality → ℝ} (hh : h ∈ H) {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k < n) :
    gs h n k ≤ gs h n (k + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold gs
  rw [if_pos hk]
  by_cases hk1 : k + 1 < n
  · rw [if_pos hk1]
    apply mul_le_mul_of_nonneg_left _ hn'.le
    -- convexity at three consecutive grid points
    have hconv := hh.2.2.1 (clampQuality ((k : ℝ) / n)) (clampQuality (((k + 2 : ℕ) : ℝ) / n))
      (clampQuality (((k + 1 : ℕ) : ℝ) / n)) (1 / 2) (by norm_num) (by norm_num) (by
        rw [grid_val hn (by omega), grid_val hn (by omega), grid_val hn (by omega)]
        push_cast; field_simp; ring)
    unfold gy
    have e2 : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [e2]
    linarith
  · rw [if_neg hk1]
    have hkn : k + 1 = n := by omega
    -- `h(x) ≥ x h(1)` at `x = (n-1)/n`
    have hlow := hh.2.2.2 (clampQuality ((k : ℝ) / n))
    rw [grid_val hn hk.le] at hlow
    unfold gy
    rw [hkn]
    have : gy h n n = h qOne := gy_n hn
    unfold gy at this
    rw [this]
    have hk' : (k : ℝ) = n - 1 := by
      have : ((k + 1 : ℕ) : ℝ) = n := by exact_mod_cast hkn
      push_cast at this; linarith
    rw [hk'] at hlow ⊢
    have : ((n : ℝ) - 1) / n * h qOne = h qOne - h qOne / n := by field_simp
    rw [this] at hlow
    have : (n : ℝ) * (h qOne - h (clampQuality ((↑n - 1) / ↑n))) ≤ (n : ℝ) * (h qOne / n) := by
      apply mul_le_mul_of_nonneg_left _ hn'.le; linarith
    rw [mul_div_cancel₀ _ hn'.ne'] at this
    exact this


theorem gs_mono' {h : Quality → ℝ} (hh : h ∈ H) {n : ℕ} (hn : 0 < n) {j k : ℕ} (hjk : j ≤ k)
    (hk : k ≤ n) : gs h n j ≤ gs h n k := by
  induction hjk with
  | refl => exact le_rfl
  | step hle ih => exact le_trans (ih (by omega)) (gs_mono hh hn _ (by omega))

theorem gy_mono {h : Quality → ℝ} (hh : h ∈ H) {n : ℕ} (hn : 0 < n) {j k : ℕ} (hjk : j ≤ k)
    (hk : k ≤ n) : gy h n j ≤ gy h n k := by
  apply hh.2.1
  show ((clampQuality ((j : ℝ) / n) : Quality) : ℝ) ≤ ((clampQuality ((k : ℝ) / n) : Quality) : ℝ)
  rw [grid_val hn (by omega), grid_val hn hk]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  gcongr

theorem gs_zero_nonneg {h : Quality → ℝ} (hh : h ∈ H) {n : ℕ} (hn : 0 < n) : 0 ≤ gs h n 0 := by
  unfold gs
  rw [if_pos hn]
  have := gy_mono hh hn (Nat.zero_le 1) hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast at this ⊢
  nlinarith

theorem galpha_nonneg {h : Quality → ℝ} (hh : h ∈ H) {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k ≤ n) :
    0 ≤ galpha h n k := by
  unfold galpha
  split_ifs with h0
  · subst h0; simpa using gs_zero_nonneg hh hn
  · have := gs_mono hh hn (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at this
    linarith

theorem sum_galpha (h : Quality → ℝ) (n j : ℕ) :
    ∑ k ∈ range (j + 1), galpha h n k = gs h n j := by
  induction j with
  | zero => simp [galpha]
  | succ j ih =>
    rw [sum_range_succ, ih]; unfold galpha; simp

theorem gs_div {h : Quality → ℝ} {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) :
    gs h n k / n = gy h n (k + 1) - gy h n k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold gs; rw [if_pos hk]; field_simp

theorem sum_galpha_mul (h : Quality → ℝ) {n : ℕ} (hn : 0 < n) (j : ℕ) (hj : j < n) :
    ∑ k ∈ range (j + 1), galpha h n k * ((k : ℝ) / n) =
      gs h n j * (j / n) - gy h n j + gy h n 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, ih (by omega)]
    have hd := gs_div (h := h) hn (show j < n by omega)
    unfold galpha
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    push_cast
    field_simp at hd ⊢
    linarith

theorem sum_galpha_mul_all {h : Quality → ℝ} {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ range (n + 1), galpha h n k * ((k : ℝ) / n) = gy h n 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ, sum_galpha_mul h hn m (by omega)]
  have hd := gs_div (h := h) hn (show m < m + 1 by omega)
  have hgn := gy_n (h := h) hn
  unfold galpha
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  unfold gs at hd ⊢
  simp only [lt_irrefl, if_false, show m < m + 1 by omega, if_true] at hd ⊢
  have hn' : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  push_cast at hd hgn hn' ⊢
  field_simp at hd ⊢
  linarith

theorem gmix_eval {h : Quality → ℝ} {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : j < n) (x : Quality)
    (hx1 : (j : ℝ) / n ≤ x) (hx2 : (x : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / n) :
    gmix h n x = gy h n j + gs h n j * ((x : ℝ) - j / n) := by
  unfold gmix
  rw [← sum_range_add_sum_Ico _ (show j + 1 ≤ n + 1 by omega)]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ k ∈ range (j + 1), galpha h n k * hinge (clampQuality ((k : ℝ) / n)) x =
      ∑ k ∈ range (j + 1), galpha h n k * (x : ℝ) := by
    apply sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    unfold hinge
    rw [grid_val hn (by omega), max_eq_right]
    exact le_trans (by gcongr; exact_mod_cast Nat.lt_succ_iff.mp hk) hx1
  have h2 : ∑ k ∈ Ico (j + 1) (n + 1), galpha h n k * hinge (clampQuality ((k : ℝ) / n)) x =
      ∑ k ∈ Ico (j + 1) (n + 1), galpha h n k * ((k : ℝ) / n) := by
    apply sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    unfold hinge
    rw [grid_val hn (by omega), max_eq_left]
    exact le_trans hx2 (by gcongr; exact_mod_cast hk.1)
  rw [h1, h2, ← sum_mul, sum_galpha]
  have h3 := sum_range_add_sum_Ico (fun k => galpha h n k * ((k : ℝ) / n))
    (show j + 1 ≤ n + 1 by omega)
  rw [sum_galpha_mul_all hn, sum_galpha_mul h hn j hj] at h3
  linarith

theorem gs_le_top {h : Quality → ℝ} (hh : h ∈ H) {n : ℕ} (hn : 0 < n) (j : ℕ) (hj : j ≤ n) :
    gs h n j ≤ h qOne := by
  have := gs_mono' hh hn hj le_rfl
  unfold gs at this; simp only [lt_irrefl, if_false] at this; exact this

/-- Uniform approximation of `h ∈ H` by the hinge mixture `gmix h n`. -/
theorem gmix_approx {h : Quality → ℝ} (hh : h ∈ H) {n : ℕ} (hn : 0 < n) (x : Quality) :
    |gmix h n x - h x| ≤ h qOne / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- locate `x` in a grid cell
  set j := min (⌊(x : ℝ) * n⌋₊) (n - 1) with hjdef
  have hj : j < n := by omega
  have hx1 : (j : ℝ) / n ≤ x := by
    rw [div_le_iff₀ hn']
    have : (j : ℝ) ≤ ⌊(x : ℝ) * n⌋₊ := by exact_mod_cast min_le_left _ _
    have := Nat.floor_le (show 0 ≤ (x : ℝ) * n from mul_nonneg x.2.1 hn'.le)
    linarith
  have hx2 : (x : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / n := by
    rw [le_div_iff₀ hn']
    rcases le_total (⌊(x : ℝ) * n⌋₊) (n - 1) with h | h
    · rw [hjdef, min_eq_left h]
      push_cast; exact (Nat.lt_floor_add_one ((x : ℝ) * n)).le
    · rw [hjdef, min_eq_right h]
      have : n - 1 + 1 = n := by omega
      rw [this]; nlinarith [x.2.2]
  rw [gmix_eval hn hj x hx1 hx2]
  have hgs0 : 0 ≤ gs h n j := le_trans (gs_zero_nonneg hh hn) (gs_mono' hh hn (Nat.zero_le j) hj.le)
  have hgsd := gs_div (h := h) hn hj
  have hgtop := gs_le_top hh hn j hj.le
  -- `h x` lies between consecutive grid values
  have hlo : gy h n j ≤ h x := by
    apply hh.2.1
    show ((clampQuality ((j : ℝ) / n) : Quality) : ℝ) ≤ (x : ℝ)
    rw [grid_val hn hj.le]; exact hx1
  have hhi : h x ≤ gy h n (j + 1) := by
    apply hh.2.1
    show (x : ℝ) ≤ ((clampQuality (((j + 1 : ℕ) : ℝ) / n) : Quality) : ℝ)
    rw [grid_val hn hj]; exact hx2
  have hcell : (x : ℝ) - j / n ≤ 1 / n := by
    have : ((j + 1 : ℕ) : ℝ) / n = j / n + 1 / n := by push_cast; ring
    linarith
  have hlin : gs h n j * ((x : ℝ) - j / n) ≤ gs h n j / n := by
    calc gs h n j * ((x : ℝ) - j / n) ≤ gs h n j * (1 / n) := by
          apply mul_le_mul_of_nonneg_left hcell hgs0
      _ = gs h n j / n := by ring
  have hlin0 : 0 ≤ gs h n j * ((x : ℝ) - j / n) := mul_nonneg hgs0 (by linarith)
  have hdiv : gs h n j / n ≤ h qOne / n := by gcongr
  rw [abs_le]
  constructor <;> linarith


theorem H_measurable {h : Quality → ℝ} (hh : h ∈ H) : Measurable h := hh.2.1.measurable

theorem H_nonneg {h : Quality → ℝ} (hh : h ∈ H) (x : Quality) : 0 ≤ h x := hh.1 x

theorem H_le_top {h : Quality → ℝ} (hh : h ∈ H) (x : Quality) : h x ≤ h qOne :=
  hh.2.1 (show x ≤ qOne from x.2.2)

theorem integrable_bounded (μ : Measure Quality) [IsProbabilityMeasure μ] {f : Quality → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

theorem lintegral_ofReal_eq (μ : Measure Quality) [IsProbabilityMeasure μ] {f : Quality → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) (h0 : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal (∫ x, f x ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_bounded μ hf C hC)
    (Filter.Eventually.of_forall h0)).symm

theorem hinge_measurable (c : Quality) : Measurable (hinge c) := by
  unfold hinge; fun_prop

theorem hinge_abs (c x : Quality) : |hinge c x| ≤ 1 := by
  unfold hinge
  rw [abs_of_nonneg (le_trans c.2.1 (le_max_left _ _))]
  exact max_le c.2.2 x.2.2

theorem hinge_nonneg (c x : Quality) : 0 ≤ hinge c x :=
  le_trans c.2.1 (le_max_left _ _)

/-- Reduction to extremal (hinge) functions, in inequality form (cf. Lemma 4.6). -/
theorem hinge_to_H (F G : Measure Quality) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hc : ∀ c : Quality, ∫⁻ x, ENNReal.ofReal (hinge c x) ∂F ≤
      ENNReal.ofReal Γ * ∫⁻ x, ENNReal.ofReal (hinge c x) ∂G)
    {h : Quality → ℝ} (hh : h ∈ H) :
    ∫⁻ x, ENNReal.ofReal (h x) ∂F ≤ ENNReal.ofReal Γ * ∫⁻ x, ENNReal.ofReal (h x) ∂G := by
  set M := h qOne
  have hM : 0 ≤ M := H_nonneg hh qOne
  have hhabs : ∀ x, |h x| ≤ M := fun x => by
    rw [abs_of_nonneg (H_nonneg hh x)]; exact H_le_top hh x
  rw [lintegral_ofReal_eq F (H_measurable hh) M hhabs (H_nonneg hh),
    lintegral_ofReal_eq G (H_measurable hh) M hhabs (H_nonneg hh), ← ENNReal.ofReal_mul hΓ]
  apply ENNReal.ofReal_le_ofReal
  -- real hinge inequalities
  have hcR : ∀ c : Quality, ∫ x, hinge c x ∂F ≤ Γ * ∫ x, hinge c x ∂G := by
    intro c
    have := hc c
    rw [lintegral_ofReal_eq F (hinge_measurable c) 1 (hinge_abs c) (hinge_nonneg c),
      lintegral_ofReal_eq G (hinge_measurable c) 1 (hinge_abs c) (hinge_nonneg c),
      ← ENNReal.ofReal_mul hΓ, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hΓ
        (integral_nonneg (hinge_nonneg c)))] at this
    exact this
  have hint : ∀ (μ : Measure Quality) [IsProbabilityMeasure μ] (c : Quality),
      Integrable (hinge c) μ := fun μ _ c => integrable_bounded μ (hinge_measurable c) 1 (hinge_abs c)
  -- the mixture inequality
  have hmix : ∀ n : ℕ, 0 < n → ∫ x, gmix h n x ∂F ≤ Γ * ∫ x, gmix h n x ∂G := by
    intro n hn
    unfold gmix
    rw [integral_finsetSum _ (fun k _ => (hint F _).const_mul _),
      integral_finsetSum _ (fun k _ => (hint G _).const_mul _), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    rw [integral_const_mul, integral_const_mul]
    have := galpha_nonneg hh hn k (by rw [Finset.mem_range] at hk; omega)
    calc galpha h n k * ∫ x, hinge (clampQuality ((k : ℝ) / n)) x ∂F
        ≤ galpha h n k * (Γ * ∫ x, hinge (clampQuality ((k : ℝ) / n)) x ∂G) :=
          mul_le_mul_of_nonneg_left (hcR _) this
      _ = Γ * (galpha h n k * ∫ x, hinge (clampQuality ((k : ℝ) / n)) x ∂G) := by ring
  have hmixint : ∀ (μ : Measure Quality) [IsProbabilityMeasure μ] (n : ℕ),
      Integrable (gmix h n) μ := by
    intro μ _ n
    unfold gmix
    exact integrable_finsetSum _ (fun k _ => (hint μ _).const_mul _)
  have hhint : ∀ (μ : Measure Quality) [IsProbabilityMeasure μ], Integrable h μ :=
    fun μ _ => integrable_bounded μ (H_measurable hh) M hhabs
  -- comparison with `h`
  have hcmp : ∀ (μ : Measure Quality) [IsProbabilityMeasure μ] (n : ℕ), 0 < n →
      |∫ x, gmix h n x ∂μ - ∫ x, h x ∂μ| ≤ M / n := by
    intro μ _ n hn
    rw [← integral_sub (hmixint μ n) (hhint μ)]
    calc |∫ x, (gmix h n x - h x) ∂μ| = ‖∫ x, (gmix h n x - h x) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ M / n * μ.real Set.univ := by
        apply norm_integral_le_of_norm_le_const
        exact Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact gmix_approx hh hn x
      _ = M / n := by simp
  by_contra hcon
  push Not at hcon
  set δ := ∫ x, h x ∂F - Γ * ∫ x, h x ∂G
  have hδ : 0 < δ := by simp only [δ]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((Γ + 1) * M / δ)
  have hn0 : 0 < n := by
    have : 0 ≤ (Γ + 1) * M / δ := by positivity
    exact_mod_cast lt_of_le_of_lt this hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h1 := abs_le.mp (hcmp F n hn0)
  have h2 := abs_le.mp (hcmp G n hn0)
  have h3 := hmix n hn0
  have hbound : (Γ + 1) * (M / n) < δ := by
    rw [div_lt_iff₀ hδ] at hn
    rw [mul_div_assoc', div_lt_iff₀ hn']; linarith
  nlinarith

end QuantileDisclosure

end

-- ===== Rdd =====
section
noncomputable section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace QuantileDisclosure

variable {K : ℕ}

/-- `h_{v,D} ∈ H` (Lemma 4.1). -/
theorem pprReal_mem_H (v : Valuation) (hv : IsLinearValuation v) (D : ProbabilityMeasure Quality) :
    postedPriceRevenueReal v D ∈ H := by
  have hfin := postedPriceRevenue_ne_top v hv.2.2 D
  refine ⟨fun x => ENNReal.toReal_nonneg, ?_, ?_, ?_⟩
  · intro x y hxy
    exact ENNReal.toReal_mono (hfin y) (postedPriceRevenue_mono v hv D hxy)
  · intro x y z t ht0 ht1 hz
    unfold postedPriceRevenueReal
    have h := postedPriceRevenue_convex v hv D x y z t ht0 ht1 hz
    have := ENNReal.toReal_mono (by
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin x),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin y)⟩) h
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin x))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin y)), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (by linarith)] at this
  · intro x
    unfold postedPriceRevenueReal
    have := ENNReal.toReal_mono (hfin x) (postedPriceRevenue_lower v hv D x)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal x.2.1] at this

theorem directExpectation_ppr (v : Valuation) (hv : IsLinearValuation v)
    (F D : ProbabilityMeasure Quality) :
    directExpectation F (postedPriceRevenueReal v D) = optimalRevenue v F D := by
  rw [optimalRevenue_eq v hv]
  unfold directExpectation postedPriceRevenueReal
  congr 1; ext x
  exact ENNReal.ofReal_toReal (postedPriceRevenue_ne_top v hv.2.2 D x)

theorem indirectExpectation_ppr {F : ProbabilityMeasure Quality} (v : Valuation)
    (hv : IsLinearValuation v) (D : ProbabilityMeasure Quality) (S : SignalingScheme F) :
    indirectExpectation S (postedPriceRevenueReal v D) = schemeRevenue v D S := by
  rw [schemeRevenue_eq v hv]
  unfold indirectExpectation postedPriceRevenueReal
  congr 1; ext s
  exact ENNReal.ofReal_toReal (postedPriceRevenue_ne_top v hv.2.2 D _)

/-- The economic ratio is dominated by the disclosure-design ratio. -/
theorem worstCaseRatio_le_gamma (Φ : DisclosurePolicy) : worstCaseRatio Φ ≤ gamma Φ H := by
  unfold worstCaseRatio gamma
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun F => iSup_le fun D => ?_
  unfold policyRevenue
  rw [← directExpectation_ppr v hv F D, ← indirectExpectation_ppr v hv D (Φ F)]
  exact le_trans (le_iSup (fun F' => directExpectation F' (postedPriceRevenueReal v D) /
      indirectExpectation (Φ F') (postedPriceRevenueReal v D)) F)
    (le_iSup₂ (f := fun h (_ : h ∈ H) => ⨆ F,
      directExpectation F h / indirectExpectation (Φ F) h) _ (pprReal_mem_H v hv D))

theorem indirectExpectation_eq_map {F : ProbabilityMeasure Quality} (S : SignalingScheme F)
    {h : Quality → ℝ} (hh : Measurable h) :
    indirectExpectation S h = ∫⁻ x, ENNReal.ofReal (h x)
      ∂((S.signalLaw : Measure ℝ).map (posteriorMean S)) := by
  unfold indirectExpectation
  rw [lintegral_map (by fun_prop) (measurable_posteriorMean S)]

/-- Upper bound of Theorem 4.2(ii): `Γ(Φ | H) ≤ max_r binRatio`. -/
theorem gamma_le_maxBinRatio (hK : 0 < K) (Q : Fin (K + 1) → ℝ) (Φ : DisclosurePolicy)
    (hΦ : IsKQuantilePolicy hK Q Φ) : gamma Φ H ≤ ENNReal.ofReal (maxBinRatio K Q) := by
  have hQ := hΦ.1
  have hΓ0 : 0 ≤ maxBinRatio K Q := le_trans zero_le_one (one_le_maxBinRatio hK hQ)
  unfold gamma
  refine iSup_le fun h => iSup_le fun hh => iSup_le fun F => ?_
  obtain ⟨U, hU, hJ⟩ := hΦ.2 F
  set S := Φ F
  have : IsProbabilityMeasure ((S.signalLaw : Measure ℝ).map (posteriorMean S)) :=
    Measure.isProbabilityMeasure_map (measurable_posteriorMean S).aemeasurable
  have key := hinge_to_H (F : Measure Quality) ((S.signalLaw : Measure ℝ).map (posteriorMean S))
    (maxBinRatio K Q) hΓ0 (fun c => by
      have := hinge_bound hK hQ hU hJ c
      rw [indirectExpectation_eq_map S (hinge_measurable c)] at this
      exact this) hh
  rw [← indirectExpectation_eq_map S (H_measurable hh)] at key
  apply ENNReal.div_le_of_le_mul
  exact key

theorem worstCaseRatio_le_maxBinRatio (hK : 0 < K) (Q : Fin (K + 1) → ℝ) (Φ : DisclosurePolicy)
    (hΦ : IsKQuantilePolicy hK Q Φ) : worstCaseRatio Φ ≤ ENNReal.ofReal (maxBinRatio K Q) :=
  le_trans (worstCaseRatio_le_gamma Φ) (gamma_le_maxBinRatio hK Q Φ hΦ)

end QuantileDisclosure

end

-- ===== Ex43 =====
section
noncomputable section
open MeasureTheory Set Function
open scoped ENNReal NNReal

namespace QuantileDisclosure

theorem hingeValuation_coe (θ ω : Quality) :
    (hingeValuation θ ω : ℝ) = (θ : ℝ) * (1 - (ω : ℝ)) + (ω : ℝ) := by
  unfold hingeValuation
  rw [Real.coe_toNNReal _ (by nlinarith [θ.2.1, θ.2.2, ω.2.1, ω.2.2])]

theorem hingeValuation_linear : IsLinearValuation hingeValuation := by
  refine ⟨fun θ => ⟨1 - (θ : ℝ), θ, fun ω => by rw [hingeValuation_coe]; ring⟩, ?_, ?_⟩
  · intro θ a b hab
    have : (hingeValuation θ a : ℝ) ≤ hingeValuation θ b := by
      rw [hingeValuation_coe, hingeValuation_coe]
      have : (a : ℝ) ≤ b := hab
      nlinarith [θ.2.2]
    exact_mod_cast this
  · intro ω a b hab
    have : (hingeValuation a ω : ℝ) ≤ hingeValuation b ω := by
      rw [hingeValuation_coe, hingeValuation_coe]
      have : (a : ℝ) ≤ b := hab
      nlinarith [ω.2.2]
    exact_mod_cast this

theorem qZero_ne_qOne : qZero ≠ qOne := by
  intro h; have := congrArg Subtype.val h; simp [qZero, qOne] at this

open Classical in
/-- Measure of any set under a law supported on `{0,1}`. -/
theorem bernoulli_apply {c : Quality} {D : ProbabilityMeasure Quality} (hD : IsBernoulli01 c D)
    (A : Set Quality) :
    (D : Measure Quality) A =
      (if qZero ∈ A then ENNReal.ofReal (1 - c) else 0) + (if qOne ∈ A then ENNReal.ofReal c else 0) := by
  obtain ⟨h1, h0, h01⟩ := hD
  have hcompl : (D : Measure Quality) ({qZero, qOne} : Set Quality)ᶜ = 0 := by
    rw [measure_compl (by measurability) (measure_ne_top _ _), h01, measure_univ, tsub_self]
  have hA : (D : Measure Quality) A = (D : Measure Quality) (A ∩ {qZero, qOne}) := by
    apply le_antisymm
    · calc (D : Measure Quality) A ≤ (D : Measure Quality) (A ∩ {qZero, qOne} ∪ ({qZero, qOne})ᶜ) := by
            apply measure_mono; intro x hx
            by_cases h : x ∈ ({qZero, qOne} : Set Quality)
            · left; exact ⟨hx, h⟩
            · right; exact h
        _ ≤ _ + _ := measure_union_le _ _
        _ = _ := by rw [hcompl, add_zero]
    · exact measure_mono inter_subset_left
  rw [hA]
  have hne := qZero_ne_qOne
  by_cases ha : qZero ∈ A <;> by_cases hb : qOne ∈ A
  · have : A ∩ {qZero, qOne} = {qZero, qOne} := by
      ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl) <;> simp_all
    rw [this, if_pos ha, if_pos hb, Set.insert_eq, measure_union (disjoint_singleton.mpr hne)
      (measurableSet_singleton _), h0, h1]
  · have : A ∩ {qZero, qOne} = {qZero} := by
      ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · rfl
        · exact absurd hx hb
      · rintro rfl; exact ⟨ha, Or.inl rfl⟩
    rw [this, if_pos ha, if_neg hb, h0, add_zero]
  · have : A ∩ {qZero, qOne} = {qOne} := by
      ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · exact absurd hx ha
        · rfl
      · rintro rfl; exact ⟨hb, Or.inr rfl⟩
    rw [this, if_neg ha, if_pos hb, h1, zero_add]
  · have : A ∩ {qZero, qOne} = ∅ := by
      ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false,
        iff_false, not_and]
      rintro hx (rfl | rfl)
      · exact ha hx
      · exact hb hx
    rw [this, if_neg ha, if_neg hb, measure_empty, add_zero]

theorem example43_ppr (c : Quality) (hc0 : 0 < (c : ℝ)) (hc1 : (c : ℝ) < 1)
    (D : ProbabilityMeasure Quality) (hD : IsBernoulli01 c D) (x : Quality) :
    postedPriceRevenue hingeValuation D x = ENNReal.ofReal (hinge c x) := by
  have hv0 : (hingeValuation qZero x : ℝ) = x := by rw [hingeValuation_coe]; simp [qZero]
  have hv1 : (hingeValuation qOne x : ℝ) = 1 := by rw [hingeValuation_coe]; simp [qOne]
  unfold postedPriceRevenue hinge
  apply le_antisymm
  · apply iSup_le
    intro p
    rw [bernoulli_apply hD]
    simp only [mem_ofPred_eq]
    by_cases h0 : p ≤ hingeValuation qZero x
    · -- everyone buys at most; revenue ≤ p ≤ x
      have hp : (p : ℝ) ≤ x := by rw [← hv0]; exact_mod_cast h0
      have h1 : p ≤ hingeValuation qOne x := by
        have : (p : ℝ) ≤ hingeValuation qOne x := by rw [hv1]; linarith [x.2.2]
        exact_mod_cast this
      rw [if_pos h0, if_pos h1, ← ENNReal.ofReal_add (by linarith) c.2.1, sub_add_cancel,
        ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (le_trans hp (le_max_right _ _))
    · rw [if_neg h0, zero_add]
      by_cases h1 : p ≤ hingeValuation qOne x
      · have hp : (p : ℝ) ≤ 1 := by rw [← hv1]; exact_mod_cast h1
        rw [if_pos h1, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        calc (p : ℝ) * c ≤ 1 * c := by gcongr
          _ ≤ _ := by rw [one_mul]; exact le_max_left _ _
      · rw [if_neg h1, mul_zero]; exact zero_le
  · rw [ENNReal.ofReal_max]
    apply max_le
    · -- price 1 sells to type 1
      refine le_trans ?_ (le_iSup _ (1 : ℝ≥0))
      rw [bernoulli_apply hD]
      simp only [mem_ofPred_eq]
      have h1 : (1 : ℝ≥0) ≤ hingeValuation qOne x := by
        have : ((1 : ℝ≥0) : ℝ) ≤ hingeValuation qOne x := by rw [hv1]; simp
        exact_mod_cast this
      rw [if_pos h1, ENNReal.coe_one, one_mul]
      exact le_add_self
    · -- price x sells to everyone
      refine le_trans ?_ (le_iSup _ (Real.toNNReal x))
      rw [bernoulli_apply hD]
      simp only [mem_ofPred_eq]
      have h0 : Real.toNNReal x ≤ hingeValuation qZero x := by
        rw [Real.toNNReal_le_iff_le_coe, hv0]
      have h1 : Real.toNNReal x ≤ hingeValuation qOne x := by
        rw [Real.toNNReal_le_iff_le_coe, hv1]; exact x.2.2
      rw [if_pos h0, if_pos h1, ← ENNReal.ofReal_add (by linarith) c.2.1, sub_add_cancel,
        ENNReal.ofReal_one, mul_one]
      rfl

end QuantileDisclosure

end

-- ===== LowerBound =====
section
noncomputable section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace QuantileDisclosure

variable {K : ℕ}

/-- Two-point law `(1-p) δ₀ + p δ₁`. -/
def bernMeasure (p : ℝ) : Measure Quality :=
  ENNReal.ofReal (1 - p) • Measure.dirac qZero + ENNReal.ofReal p • Measure.dirac qOne

theorem bernMeasure_apply (p : ℝ) {A : Set Quality} (hA : MeasurableSet A) :
    bernMeasure p A = ENNReal.ofReal (1 - p) * A.indicator 1 qZero +
      ENNReal.ofReal p * A.indicator 1 qOne := by
  simp only [bernMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hA]

theorem bernMeasure_univ {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : bernMeasure p univ = 1 := by
  rw [bernMeasure_apply p MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0, sub_add_cancel, ENNReal.ofReal_one]

def bernPM (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : ProbabilityMeasure Quality :=
  ⟨bernMeasure p, ⟨bernMeasure_univ h0 h1⟩⟩

theorem bernPM_coe {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ((bernPM p h0 h1 : ProbabilityMeasure Quality) : Measure Quality) = bernMeasure p := rfl

theorem lintegral_bern (p : ℝ) (g : Quality → ℝ≥0∞) :
    ∫⁻ ω, g ω ∂(bernMeasure p) =
      ENNReal.ofReal (1 - p) * g qZero + ENNReal.ofReal p * g qOne := by
  simp only [bernMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul]

theorem isBernoulli_bernPM (c : Quality) : IsBernoulli01 c (bernPM c c.2.1 c.2.2) := by
  have hne := qZero_ne_qOne
  refine ⟨?_, ?_, ?_⟩ <;> rw [bernPM_coe]
  · rw [bernMeasure_apply _ (measurableSet_singleton _),
      indicator_of_notMem (show qZero ∉ ({qOne} : Set Quality) from hne),
      indicator_of_mem (mem_singleton _)]
    simp
  · rw [bernMeasure_apply _ (measurableSet_singleton _),
      indicator_of_notMem (show qOne ∉ ({qZero} : Set Quality) from hne.symm),
      indicator_of_mem (mem_singleton _)]
    simp
  · rw [bernMeasure_apply _ (by measurability),
      indicator_of_mem (show qZero ∈ ({qZero, qOne} : Set Quality) by simp),
      indicator_of_mem (show qOne ∈ ({qZero, qOne} : Set Quality) by simp)]
    simp only [Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by linarith [c.2.2]) c.2.1, sub_add_cancel, ENNReal.ofReal_one]

/-- The prior with an atom `a` at `0` and `1-a` at `1`. -/
def bernPrior (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : ProbabilityMeasure Quality :=
  bernPM (1 - a) (by linarith) (by linarith)

theorem bernPrior_coe {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    ((bernPrior a h0 h1 : ProbabilityMeasure Quality) : Measure Quality) = bernMeasure (1 - a) :=
  rfl

theorem cdfRight_bern {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    cdfRight (bernPrior a h0 h1) x = a := by
  unfold cdfRight
  rw [bernPrior_coe, bernMeasure_apply _ (measurableSet_le measurable_subtype_coe measurable_const),
    indicator_of_mem (show qZero ∈ {ω : Quality | (ω : ℝ) ≤ x} by
      simp only [mem_ofPred_eq, qZero]; exact hx0),
    indicator_of_notMem (show qOne ∉ {ω : Quality | (ω : ℝ) ≤ x} by
      simp only [mem_ofPred_eq, qOne, not_le]; exact hx1)]
  simp only [Pi.one_apply, mul_one, mul_zero, add_zero, sub_sub_cancel]
  exact ENNReal.toReal_ofReal h0

theorem quantile_bern_low {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (u : Quality) (hu : (u : ℝ) ≤ a) :
    quantile (bernPrior a h0 h1) u = qZero := by
  unfold quantile
  apply Subtype.ext
  simp only [clampQuality, qZero]
  apply max_eq_left
  refine le_trans (min_le_right _ _) (csInf_le ⟨0, fun x hx => hx.1.1⟩ ⟨⟨le_rfl, zero_le_one⟩, ?_⟩)
  rw [cdfRight_bern h0 h1 le_rfl zero_lt_one]; exact hu

theorem quantile_bern_high {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (u : Quality) (hu : a < (u : ℝ)) :
    quantile (bernPrior a h0 h1) u = qOne := by
  unfold quantile
  apply Subtype.ext
  have hS : {x : ℝ | x ∈ Icc (0:ℝ) 1 ∧ (u : ℝ) ≤ cdfRight (bernPrior a h0 h1) x} = {1} := by
    ext x
    simp only [mem_ofPred_eq, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hux⟩
      by_contra hne
      have hlt : x < 1 := lt_of_le_of_ne hx1 hne
      rw [cdfRight_bern h0 h1 hx0 hlt] at hux; linarith
    · rintro rfl
      refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [cdfRight_one]; exact u.2.2
  simp only [clampQuality, qOne]
  rw [hS, csInf_singleton]; norm_num

theorem hinge_qZero (c : Quality) : hinge c qZero = c := by
  simp only [hinge, qZero]; exact max_eq_left c.2.1

theorem hinge_qOne (c : Quality) : hinge c qOne = 1 := by
  simp only [hinge, qOne]; exact max_eq_right c.2.2

/-- Optimal revenue on the two-point instance. -/
theorem opt_bern {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (c : Quality) (hc0 : 0 < (c : ℝ))
    (hc1 : (c : ℝ) < 1) (D : ProbabilityMeasure Quality) (hD : IsBernoulli01 c D) :
    optimalRevenue hingeValuation (bernPrior a h0 h1) D = ENNReal.ofReal (a * c + (1 - a)) := by
  rw [optimalRevenue_eq _ hingeValuation_linear, bernPrior_coe, lintegral_bern,
    example43_ppr c hc0 hc1 D hD, example43_ppr c hc0 hc1 D hD, hinge_qZero, hinge_qOne,
    sub_sub_cancel, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_mul h0,
    ← ENNReal.ofReal_add (mul_nonneg h0 c.2.1) (by linarith)]

/-- Revenue of any `K`-quantile policy on the two-point instance whose atom boundary
`a = Q_{r+1} - c (Q_{r+1} - Q_r)` lies in bin `r`. -/
theorem rev_bern (hK : 0 < K) {Q : Fin (K + 1) → ℝ} {Φ : DisclosurePolicy}
    (hΦ : IsKQuantilePolicy hK Q Φ) (r : Fin K) (c : Quality) (hc0 : 0 < (c : ℝ))
    (hc1 : (c : ℝ) < 1) (D : ProbabilityMeasure Quality) (hD : IsBernoulli01 c D)
    {a : ℝ} (ha : a = qhi Q r - c * (qhi Q r - qlo Q r)) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    policyRevenue hingeValuation (bernPrior a h0 h1) D Φ =
      ENNReal.ofReal (c * qhi Q r + (1 - qhi Q r)) := by
  classical
  have hQ := hΦ.1
  set F := bernPrior a h0 h1 with hF
  set S := Φ F with hSdef
  obtain ⟨U, hU, hJ⟩ := hΦ.2 F
  set μ := (U : Measure Quality) with hμ
  set q := qhi Q r with hq
  have hq0 : 0 ≤ q := profile_nonneg hQ _
  have hq1 : q ≤ 1 := profile_le_one hQ _
  have hlo : qlo Q r ≤ q := qlo_le_qhi hQ r
  have hloa : qlo Q r ≤ a := by rw [ha]; nlinarith [c.2.2]
  have haq : a ≤ q := by rw [ha]; nlinarith [c.2.1]
  -- revenue is the indirect expectation of the hinge
  have hrev : policyRevenue hingeValuation F D Φ = indirectExpectation S (hinge c) := by
    unfold policyRevenue indirectExpectation
    rw [schemeRevenue_eq _ hingeValuation_linear]
    exact lintegral_congr fun s => example43_ppr c hc0 hc1 D hD _
  rw [hrev, indirectExpectation_eq_sum hK hQ hJ]
  set X : Quality → ℝ := fun u => ((quantile F u : Quality) : ℝ) with hXdef
  have hX1 : ∀ u, X u ≤ 1 := fun u => (quantile F u).2.2
  have hXlow : ∀ u : Quality, (u : ℝ) ≤ a → X u = 0 := by
    intro u hu; simp only [hXdef, hF]; rw [quantile_bern_low h0 h1 u hu]; rfl
  have hXhigh : ∀ u : Quality, a < (u : ℝ) → X u = 1 := by
    intro u hu; simp only [hXdef, hF]; rw [quantile_bern_high h0 h1 u hu]; rfl
  set J := binSet hK Q with hJdef
  have hJm : ∀ j, MeasurableSet (J j) := measurableSet_binSet hK hQ
  set I : Fin K → ℝ≥0∞ := fun j => ∫⁻ u in J j, ENNReal.ofReal (X u) ∂μ with hIdef
  have hmax : ∀ j, μ (J j) *
      ENNReal.ofReal (hinge c (meanOf (S.posterior (signalCode j) : Measure Quality))) =
      max (ENNReal.ofReal c * μ (J j)) (I j) := by
    intro j
    simp only [hinge]
    rw [ENNReal.ofReal_max, mul_max_of_nonneg _ _ zero_le, binMass_mul_mean hK hQ hJ j, mul_comm]
  -- the comparison function
  set Y : Quality → ℝ≥0∞ := fun u =>
    ENNReal.ofReal c + {u : Quality | q < (u : ℝ)}.indicator (fun _ => ENNReal.ofReal (1 - c)) u
    with hYdef
  have hYm : MeasurableSet {u : Quality | q < (u : ℝ)} :=
    measurableSet_lt measurable_const measurable_subtype_coe
  have hYlow : ∀ u : Quality, (u : ℝ) ≤ q → Y u = ENNReal.ofReal c := by
    intro u hu
    simp only [hYdef]
    rw [indicator_of_notMem (show u ∉ {u : Quality | q < (u : ℝ)} by
      simp only [mem_ofPred_eq, not_lt]; exact hu), add_zero]
  have hYhigh : ∀ u : Quality, q < (u : ℝ) → Y u = 1 := by
    intro u hu
    simp only [hYdef]
    rw [indicator_of_mem (show u ∈ {u : Quality | q < (u : ℝ)} from hu),
      ← ENNReal.ofReal_add c.2.1 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
  have hbin : ∀ j, max (ENNReal.ofReal c * μ (J j)) (I j) = ∫⁻ u in J j, Y u ∂μ := by
    intro j
    rcases lt_trichotomy j r with hjr | hjr | hjr
    · -- below the critical bin: quality is 0
      have hjq : qhi Q j ≤ qlo Q r := hQ.2.2 (Fin.le_iff_val_le_val.mpr (by
        simp; rw [Fin.lt_def] at hjr; omega))
      have hIj : I j = 0 := by
        simp only [hIdef]
        rw [setLIntegral_congr_fun (hJm j) (g := fun _ => 0) (fun u hu => by
          rw [hXlow u (le_trans (mem_binSet_le hK hQ hu) (le_trans hjq hloa)),
            ENNReal.ofReal_zero]), lintegral_zero]
      rw [hIj, max_eq_left zero_le, setLIntegral_congr_fun (hJm j)
        (g := fun _ => ENNReal.ofReal c) (fun u hu => hYlow u (le_trans (mem_binSet_le hK hQ hu)
          (le_trans hjq hlo))), setLIntegral_const]
    · -- the critical bin
      subst hjr
      have hIr : I j ≤ ENNReal.ofReal c * μ (J j) := by
        have hpt : ∀ u ∈ J j, ENNReal.ofReal (X u) ≤
            {u : Quality | a < (u : ℝ) ∧ (u : ℝ) ≤ q}.indicator 1 u := by
          intro u hu
          by_cases hua : (u : ℝ) ≤ a
          · rw [hXlow u hua, ENNReal.ofReal_zero]; exact zero_le
          · rw [indicator_of_mem (show u ∈ {u : Quality | a < (u : ℝ) ∧ (u : ℝ) ≤ q} from
              ⟨not_le.mp hua, mem_binSet_le hK hQ hu⟩), Pi.one_apply]
            exact ENNReal.ofReal_le_one.mpr (hX1 u)
        have hmeas : MeasurableSet {u : Quality | a < (u : ℝ) ∧ (u : ℝ) ≤ q} :=
          (measurableSet_lt measurable_const measurable_subtype_coe).inter
            (measurableSet_le measurable_subtype_coe measurable_const)
        calc I j ≤ ∫⁻ u in J j, {u : Quality | a < (u : ℝ) ∧ (u : ℝ) ≤ q}.indicator 1 u ∂μ :=
              setLIntegral_mono (measurable_one.indicator hmeas) hpt
          _ ≤ ∫⁻ u, {u : Quality | a < (u : ℝ) ∧ (u : ℝ) ≤ q}.indicator 1 u ∂μ :=
              setLIntegral_le_lintegral _ _
          _ = μ {u : Quality | a < (u : ℝ) ∧ (u : ℝ) ≤ q} := lintegral_indicator_one hmeas
          _ = ENNReal.ofReal (q - a) := hU a q h0 haq hq1
          _ = ENNReal.ofReal c * μ (J j) := by
              rw [uniform_binSet hK hQ hU j, ← ENNReal.ofReal_mul c.2.1, ha]
              congr 1; simp only [hq]; ring
      rw [max_eq_left hIr, setLIntegral_congr_fun (hJm j)
        (g := fun _ => ENNReal.ofReal c) (fun u hu => hYlow u (mem_binSet_le hK hQ hu)),
        setLIntegral_const]
    · -- above the critical bin: quality is 1
      have hgt : ∀ u ∈ J j, q < (u : ℝ) := fun u hu => mem_binSet_ge_of_lt hK hQ hjr hu
      have hIj : I j = μ (J j) := by
        simp only [hIdef]
        rw [setLIntegral_congr_fun (hJm j) (g := fun _ => 1) (fun u hu => by
          rw [hXhigh u (lt_of_le_of_lt haq (hgt u hu)), ENNReal.ofReal_one]), setLIntegral_one]
      rw [hIj, max_eq_right (by
          calc ENNReal.ofReal c * μ (J j) ≤ 1 * μ (J j) := by
                gcongr; exact ENNReal.ofReal_le_one.mpr c.2.2
            _ = μ (J j) := one_mul _),
        setLIntegral_congr_fun (hJm j) (g := fun _ => 1) (fun u hu => hYhigh u (hgt u hu)),
        setLIntegral_one]
  rw [Finset.sum_congr rfl fun j _ => hmax j, Finset.sum_congr rfl fun j _ => hbin j,
    ← lintegral_sum_bins hK hQ μ Y]
  simp only [hYdef]
  rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_const hYm,
    measure_univ, mul_one]
  have hset : {u : Quality | q < (u : ℝ)} = {u : Quality | q < (u : ℝ) ∧ (u : ℝ) ≤ 1} := by
    ext u; simp only [mem_ofPred_eq]; exact ⟨fun h => ⟨h, u.2.2⟩, fun h => h.1⟩
  rw [hset, hU q 1 hq0 hq1 le_rfl, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add c.2.1 (mul_nonneg (by linarith) (by linarith))]
  congr 1; ring

/-- The ratio on the two-point instance with boundary `a = Q_{r+1} - c w_r`. -/
theorem ratio_bern (hK : 0 < K) {Q : Fin (K + 1) → ℝ} {Φ : DisclosurePolicy}
    (hΦ : IsKQuantilePolicy hK Q Φ) (r : Fin K) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ (v : Valuation) (F D : ProbabilityMeasure Quality),
      IsLinearValuation v ∧
      optimalRevenue v F D / policyRevenue v F D Φ =
        ENNReal.ofReal (((qhi Q r - c * (qhi Q r - qlo Q r)) * c +
          (1 - (qhi Q r - c * (qhi Q r - qlo Q r)))) / (c * qhi Q r + (1 - qhi Q r))) := by
  have hQ := hΦ.1
  have hq0 : 0 ≤ qhi Q r := profile_nonneg hQ _
  have hq1 : qhi Q r ≤ 1 := profile_le_one hQ _
  have hlo0 : 0 ≤ qlo Q r := profile_nonneg hQ _
  have hlo : qlo Q r ≤ qhi Q r := qlo_le_qhi hQ r
  set a := qhi Q r - c * (qhi Q r - qlo Q r) with ha
  have h0 : 0 ≤ a := by rw [ha]; nlinarith
  have h1 : a ≤ 1 := by rw [ha]; nlinarith
  let cq : Quality := ⟨c, hc0.le, hc1.le⟩
  refine ⟨hingeValuation, bernPrior a h0 h1, bernPM c hc0.le hc1.le, hingeValuation_linear, ?_⟩
  rw [opt_bern h0 h1 cq hc0 hc1 _ (isBernoulli_bernPM cq),
    rev_bern hK hΦ r cq hc0 hc1 _ (isBernoulli_bernPM cq) ha h0 h1,
    ← ENNReal.ofReal_div_of_pos (by nlinarith)]

/-- Algebra: the optimal choice of `c` attains `binRatio` when `Q_{r+1} < 1`. -/
theorem ratio_opt_c (q w : ℝ) (hq : q < 1) :
    let t := Real.sqrt (1 - q)
    let c := t / (1 + t)
    ((q - c * w) * c + (1 - (q - c * w))) / (c * q + (1 - q)) = 1 + w / (1 + t) ^ 2 := by
  intro t c
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht2 : t ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hqt : q = 1 - t ^ 2 := by linarith
  have hden : c * q + (1 - q) = t := by
    simp only [c]; rw [hqt]; field_simp; ring
  rw [hden]
  simp only [c]
  rw [hqt]
  field_simp
  ring

theorem lemma_4_3_main (hK : 0 < K) (Q : Fin (K + 1) → ℝ)
    (Φ : DisclosurePolicy) (hΦ : IsKQuantilePolicy hK Q Φ) (r : Fin K) :
    (qhi Q r < 1 →
      ∃ (v : Valuation) (F D : ProbabilityMeasure Quality),
        IsLinearValuation v ∧
        optimalRevenue v F D / policyRevenue v F D Φ = ENNReal.ofReal (binRatio Q r)) ∧
    (qhi Q r = 1 →
      ∀ ε : ℝ, 0 < ε → ε < qhi Q r - qlo Q r →
        ∃ (v : Valuation) (F D : ProbabilityMeasure Quality),
          IsLinearValuation v ∧
          ENNReal.ofReal (1 + qhi Q r - qlo Q r - ε) <
            optimalRevenue v F D / policyRevenue v F D Φ) := by
  constructor
  · intro hq
    set t := Real.sqrt (1 - qhi Q r) with htdef
    have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
    have hc0 : 0 < t / (1 + t) := by positivity
    have hc1 : t / (1 + t) < 1 := by rw [div_lt_one (by linarith)]; linarith
    obtain ⟨v, F, D, hv, heq⟩ := ratio_bern hK hΦ r (t / (1 + t)) hc0 hc1
    refine ⟨v, F, D, hv, ?_⟩
    rw [heq, binRatio_eq]
    congr 1
    exact ratio_opt_c (qhi Q r) (qhi Q r - qlo Q r) hq
  · intro hq ε hε hεw
    set w := qhi Q r - qlo Q r with hw
    have hw0 : 0 < w := by linarith
    set c := ε / (2 * w) with hcdef
    have hc0 : 0 < c := by positivity
    have hcw : c * w = ε / 2 := by simp only [hcdef]; field_simp
    have hc1 : c < 1 := by
      rw [hcdef, div_lt_one (by positivity)]; linarith
    obtain ⟨v, F, D, hv, heq⟩ := ratio_bern hK hΦ r c hc0 hc1
    refine ⟨v, F, D, hv, ?_⟩
    rw [heq]
    have hval : ((qhi Q r - c * w) * c + (1 - (qhi Q r - c * w))) / (c * qhi Q r + (1 - qhi Q r))
        = 1 + w - ε / 2 := by
      rw [hq, div_eq_iff (by simp; exact hc0.ne')]
      rw [hcw]; nlinarith [hcw]
    rw [hval]
    apply (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
    linarith

/-- Every bin ratio is a lower bound for the worst-case ratio. -/
theorem binRatio_le_worstCaseRatio (hK : 0 < K) (Q : Fin (K + 1) → ℝ)
    (Φ : DisclosurePolicy) (hΦ : IsKQuantilePolicy hK Q Φ) (r : Fin K) :
    ENNReal.ofReal (binRatio Q r) ≤ worstCaseRatio Φ := by
  have hQ := hΦ.1
  have hwr : ∀ (v : Valuation) (F D : ProbabilityMeasure Quality), IsLinearValuation v →
      optimalRevenue v F D / policyRevenue v F D Φ ≤ worstCaseRatio Φ := by
    intro v F D hv
    unfold worstCaseRatio
    exact le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le F (le_iSup_of_le D le_rfl)))
  have hq1 : qhi Q r ≤ 1 := profile_le_one hQ _
  rcases lt_or_eq_of_le hq1 with hq | hq
  · obtain ⟨v, F, D, hv, heq⟩ := (lemma_4_3_main hK Q Φ hΦ r).1 hq
    rw [← heq]; exact hwr v F D hv
  · have hlo : qlo Q r ≤ qhi Q r := qlo_le_qhi hQ r
    have hbr : binRatio Q r = 1 + qhi Q r - qlo Q r := by
      rw [binRatio_eq, hq]; simp; ring
    rw [hbr]
    apply le_of_forall_lt
    intro b hb
    have hbtop : b ≠ ⊤ := ne_top_of_lt hb
    have hb' : b.toReal < 1 + qhi Q r - qlo Q r :=
      (ENNReal.toReal_lt_toReal hbtop ENNReal.ofReal_ne_top).mpr hb |>.trans_le
        (by rw [ENNReal.toReal_ofReal (by linarith)])
    rcases lt_or_eq_of_le hlo with hw | hw
    · -- positive width: choose ε small
      set ε := min ((qhi Q r - qlo Q r) / 2) ((1 + qhi Q r - qlo Q r - b.toReal) / 2) with hε
      have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
      have hεw : ε < qhi Q r - qlo Q r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      obtain ⟨v, F, D, hv, hlt⟩ := (lemma_4_3_main hK Q Φ hΦ r).2 hq ε hε0 hεw
      refine lt_of_lt_of_le ?_ (le_trans hlt.le (hwr v F D hv))
      rw [← ENNReal.ofReal_toReal hbtop]
      have hm1 : ε ≤ (qhi Q r - qlo Q r) / 2 := min_le_left _ _
      have hm2 : ε ≤ (1 + qhi Q r - qlo Q r - b.toReal) / 2 := min_le_right _ _
      apply (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
      linarith
    · -- zero width: any instance has ratio 1
      obtain ⟨v, F, D, hv, heq⟩ := ratio_bern hK hΦ r (1 / 2) (by norm_num) (by norm_num)
      refine lt_of_lt_of_le ?_ (le_trans (le_of_eq heq.symm) (hwr v F D hv))
      have e1 : qlo Q r = 1 := hw.trans hq
      simp only [hq, e1] at hb ⊢
      norm_num at hb ⊢
      exact hb

theorem maxBinRatio_le_worstCaseRatio (hK : 0 < K) (Q : Fin (K + 1) → ℝ)
    (Φ : DisclosurePolicy) (hΦ : IsKQuantilePolicy hK Q Φ) :
    ENNReal.ofReal (maxBinRatio K Q) ≤ worstCaseRatio Φ := by
  have hne : (Set.range (binRatio Q : Fin K → ℝ)).Nonempty := ⟨_, ⟨⟨0, hK⟩, rfl⟩⟩
  obtain ⟨r, hr⟩ := hne.csSup_mem (Set.finite_range _)
  unfold maxBinRatio
  rw [← hr]
  exact binRatio_le_worstCaseRatio hK Q Φ hΦ r

theorem theorem_3_4_main (hK : 0 < K) (Q : Fin (K + 1) → ℝ)
    (Φ : DisclosurePolicy) (hΦ : IsKQuantilePolicy hK Q Φ) :
    worstCaseRatio Φ = ENNReal.ofReal (maxBinRatio K Q) :=
  le_antisymm (worstCaseRatio_le_maxBinRatio hK Q Φ hΦ) (maxBinRatio_le_worstCaseRatio hK Q Φ hΦ)

end QuantileDisclosure

end

-- ===== Exist =====
section
noncomputable section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace QuantileDisclosure

variable {K : ℕ}

/-! ### The uniform law on `[0,1]` -/

def unifMeasure : Measure Quality := (volume.restrict (Icc (0:ℝ) 1)).map clampQuality

theorem unifMeasure_apply {A : Set Quality} (hA : MeasurableSet A) :
    unifMeasure A = volume (clampQuality ⁻¹' A ∩ Icc (0:ℝ) 1) := by
  rw [unifMeasure, Measure.map_apply measurable_clampQuality hA,
    Measure.restrict_apply (measurable_clampQuality hA)]

theorem unifMeasure_univ : unifMeasure univ = 1 := by
  rw [unifMeasure_apply MeasurableSet.univ, preimage_univ, univ_inter, Real.volume_Icc]; simp

instance unifMeasure_prob : IsProbabilityMeasure unifMeasure := ⟨unifMeasure_univ⟩

def unifPM : ProbabilityMeasure Quality := ⟨unifMeasure, unifMeasure_prob⟩

theorem isUniform_unifPM : IsUniform01 unifPM := by
  intro a b ha hab hb
  show unifMeasure _ = _
  have hm : MeasurableSet {u : Quality | a < (u : ℝ) ∧ (u : ℝ) ≤ b} :=
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_le measurable_subtype_coe measurable_const)
  rw [unifMeasure_apply hm]
  have : clampQuality ⁻¹' {u : Quality | a < (u : ℝ) ∧ (u : ℝ) ≤ b} ∩ Icc (0:ℝ) 1 = Ioc a b := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_preimage, mem_ofPred_eq, mem_Ioc]
    constructor
    · rintro ⟨⟨h2, h3⟩, h0, h1⟩
      rw [clampQuality_val_of h0 h1] at h2 h3; exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩
      have h0 : 0 ≤ t := by linarith
      have h1 : t ≤ 1 := by linarith
      rw [clampQuality_val_of h0 h1]; exact ⟨⟨h2, h3⟩, h0, h1⟩
  rw [this, Real.volume_Ioc]

theorem uniform_le {U : ProbabilityMeasure Quality} (hU : IsUniform01 U) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : (U : Measure Quality) {u | (u : ℝ) ≤ t} = ENNReal.ofReal t := by
  apply le_antisymm
  · calc (U : Measure Quality) {u | (u : ℝ) ≤ t}
        ≤ (U : Measure Quality) ({u | (u : ℝ) = 0} ∪ {u | 0 < (u : ℝ) ∧ (u : ℝ) ≤ t}) := by
          apply measure_mono
          intro u (hu : (u : ℝ) ≤ t)
          rcases eq_or_lt_of_le u.2.1 with h | h
          · left; exact h.symm
          · right; exact ⟨h, hu⟩
      _ ≤ _ := measure_union_le _ _
      _ = ENNReal.ofReal t := by rw [uniform_zero hU, zero_add, hU 0 t le_rfl h0 h1, sub_zero]
  · calc ENNReal.ofReal t = ENNReal.ofReal (t - 0) := by rw [sub_zero]
      _ = (U : Measure Quality) {u | 0 < (u : ℝ) ∧ (u : ℝ) ≤ t} := (hU 0 t le_rfl h0 h1).symm
      _ ≤ _ := measure_mono (fun u hu => hu.2)

/-! ### The distribution function and the quantile transform -/

theorem cdfRight_nonneg (F : ProbabilityMeasure Quality) (x : ℝ) : 0 ≤ cdfRight F x :=
  ENNReal.toReal_nonneg

theorem cdfRight_le_one (F : ProbabilityMeasure Quality) (x : ℝ) : cdfRight F x ≤ 1 := by
  unfold cdfRight
  have : (F : Measure Quality) {ω : Quality | (ω : ℝ) ≤ x} ≤ 1 := prob_le_one
  have := ENNReal.toReal_mono ENNReal.one_ne_top this
  simpa using this

theorem cdfRight_mono (F : ProbabilityMeasure Quality) : Monotone (cdfRight F) := by
  intro x y hxy
  unfold cdfRight
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (fun ω (h : (ω : ℝ) ≤ x) => show (ω : ℝ) ≤ y from le_trans h hxy))

theorem cdfRight_of_one_le (F : ProbabilityMeasure Quality) {x : ℝ} (hx : 1 ≤ x) :
    cdfRight F x = 1 := by
  unfold cdfRight
  have : {ω : Quality | (ω : ℝ) ≤ x} = univ := by
    ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]; linarith [ω.2.2]
  rw [this, measure_univ]; simp

theorem cdfRight_right_cont (F : ProbabilityMeasure Quality) (x u : ℝ)
    (h : ∀ ε > 0, u ≤ cdfRight F (x + ε)) : u ≤ cdfRight F x := by
  rcases lt_or_ge u 0 with hu | hu
  · exact le_trans hu.le (cdfRight_nonneg F x)
  set s : ℕ → Set Quality := fun n => {ω | (ω : ℝ) ≤ x + 1 / ((n : ℝ) + 1)} with hsdef
  have hanti : Antitone s := by
    intro n m hnm ω hω
    simp only [hsdef, mem_ofPred_eq] at hω ⊢
    have : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      gcongr
    linarith
  have hinter : ⋂ n, s n = {ω : Quality | (ω : ℝ) ≤ x} := by
    ext ω
    simp only [hsdef, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hc)
      have := h n
      linarith
    · intro h n
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hmeas := Antitone.measure_iInter (μ := (F : Measure Quality)) hanti
    (fun n => (measurableSet_le measurable_subtype_coe measurable_const).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩
  rw [hinter] at hmeas
  unfold cdfRight
  rw [hmeas]
  have hle : ENNReal.ofReal u ≤ ⨅ n, (F : Measure Quality) (s n) := by
    refine le_iInf fun n => ?_
    have := h (1 / ((n : ℝ) + 1)) (by positivity)
    unfold cdfRight at this
    exact ENNReal.ofReal_le_of_le_toReal this
  have hfin : (⨅ n, (F : Measure Quality) (s n)) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top _ (s 0)) (iInf_le _ 0)
  calc u = (ENNReal.ofReal u).toReal := (ENNReal.toReal_ofReal hu).symm
    _ ≤ _ := ENNReal.toReal_mono hfin hle

theorem quantile_le_of_le_cdf (F : ProbabilityMeasure Quality) (u : Quality) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (h : (u : ℝ) ≤ cdfRight F x) :
    ((quantile F u : Quality) : ℝ) ≤ x := by
  have hs : sInf {y : ℝ | y ∈ Icc 0 1 ∧ (u : ℝ) ≤ cdfRight F y} ≤ x :=
    csInf_le ⟨0, fun y hy => hy.1.1⟩ ⟨⟨hx0, hx1⟩, h⟩
  show max 0 (min 1 (sInf {y : ℝ | y ∈ Icc 0 1 ∧ (u : ℝ) ≤ cdfRight F y})) ≤ x
  exact max_le hx0 (le_trans (min_le_right _ _) hs)

theorem le_cdf_of_quantile_le (F : ProbabilityMeasure Quality) (u : Quality) {x : ℝ}
    (h : ((quantile F u : Quality) : ℝ) ≤ x) : (u : ℝ) ≤ cdfRight F x := by
  rcases le_or_gt 1 x with hx | hx
  · rw [cdfRight_of_one_le F hx]; exact u.2.2
  have hS : ({y : ℝ | y ∈ Icc 0 1 ∧ (u : ℝ) ≤ cdfRight F y}).Nonempty :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [cdfRight_one]; exact u.2.2⟩
  have hq : ((quantile F u : Quality) : ℝ) =
      max 0 (min 1 (sInf {y : ℝ | y ∈ Icc 0 1 ∧ (u : ℝ) ≤ cdfRight F y})) := rfl
  have hsx : sInf {y : ℝ | y ∈ Icc 0 1 ∧ (u : ℝ) ≤ cdfRight F y} ≤ x := by
    rw [hq] at h
    have h1 := le_trans (le_max_right _ _) h
    rcases min_le_iff.mp h1 with h2 | h2
    · linarith
    · exact h2
  apply cdfRight_right_cont F x u
  intro ε hε
  obtain ⟨y, hyS, hy⟩ := exists_lt_of_csInf_lt hS (show _ < x + ε by linarith)
  exact le_trans hyS.2 (cdfRight_mono F hy.le)

/-- The quantile transform: `F⁻¹` pushes a uniform law forward to `F`. -/
theorem quantile_transform (F : ProbabilityMeasure Quality) {U : ProbabilityMeasure Quality}
    (hU : IsUniform01 U) : (U : Measure Quality).map (quantile F) = F := by
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0:ℝ)) (b := 1))
  haveI : IsProbabilityMeasure ((U : Measure Quality).map (quantile F)) :=
    Measure.isProbabilityMeasure_map (measurable_quantile F).aemeasurable
  have hkey : ((U : Measure Quality).map (quantile F)).map Subtype.val =
      (F : Measure Quality).map Subtype.val := by
    apply Measure.ext_of_Iic
    intro x
    rw [Measure.map_apply measurable_subtype_coe measurableSet_Iic,
      Measure.map_apply measurable_subtype_coe measurableSet_Iic,
      Measure.map_apply (measurable_quantile F) (measurable_subtype_coe measurableSet_Iic)]
    show (U : Measure Quality) {u | ((quantile F u : Quality) : ℝ) ≤ x} =
      (F : Measure Quality) {ω | (ω : ℝ) ≤ x}
    rcases lt_or_ge x 0 with hx | hx
    · have e1 : {u : Quality | ((quantile F u : Quality) : ℝ) ≤ x} = ∅ := by
        ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        linarith [(quantile F u).2.1]
      have e2 : {ω : Quality | (ω : ℝ) ≤ x} = ∅ := by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        linarith [ω.2.1]
      rw [e1, e2, measure_empty, measure_empty]
    rcases le_or_gt 1 x with hx1 | hx1
    · have e1 : {u : Quality | ((quantile F u : Quality) : ℝ) ≤ x} = univ := by
        ext u; simp only [mem_ofPred_eq, mem_univ, iff_true]
        linarith [(quantile F u).2.2]
      have e2 : {ω : Quality | (ω : ℝ) ≤ x} = univ := by
        ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
        linarith [ω.2.2]
      rw [e1, e2, measure_univ, measure_univ]
    · have e : {u : Quality | ((quantile F u : Quality) : ℝ) ≤ x} =
          {u : Quality | (u : ℝ) ≤ cdfRight F x} := by
        ext u
        exact ⟨le_cdf_of_quantile_le F u, quantile_le_of_le_cdf F u hx hx1.le⟩
      rw [e, uniform_le hU (cdfRight_nonneg F x) (cdfRight_le_one F x)]
      unfold cdfRight
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  ext B hB
  have h1 := congrArg (fun μ : Measure ℝ => μ (Subtype.val '' B)) hkey
  rw [hemb.map_apply, hemb.map_apply] at h1
  simpa only [preimage_image_eq _ Subtype.val_injective] using h1

/-! ### The comonotone quantile scheme -/

def jointFun (hK : 0 < K) (Q : Fin (K + 1) → ℝ) (F : ProbabilityMeasure Quality) :
    Quality → Quality × ℝ :=
  fun u => (quantile F u, signalCode (quantileBin hK Q u))

theorem measurable_jointFun (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    (F : ProbabilityMeasure Quality) : Measurable (jointFun hK Q F) :=
  (measurable_quantile F).prodMk ((measurable_of_countable (signalCode (K := K))).comp (measurable_quantileBin hK hQ))

def jointLaw (hK : 0 < K) (Q : Fin (K + 1) → ℝ) (F : ProbabilityMeasure Quality) :
    Measure (Quality × ℝ) :=
  unifMeasure.map (jointFun hK Q F)

instance jointLaw_finite (hK : 0 < K) (Q : Fin (K + 1) → ℝ) (F : ProbabilityMeasure Quality) :
    IsFiniteMeasure (jointLaw hK Q F) := by
  unfold jointLaw; infer_instance

theorem jointLaw_prob (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    (F : ProbabilityMeasure Quality) : IsProbabilityMeasure (jointLaw hK Q F) :=
  Measure.isProbabilityMeasure_map (measurable_jointFun hK hQ F).aemeasurable

theorem jointLaw_fst (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    (F : ProbabilityMeasure Quality) : (jointLaw hK Q F).fst = F := by
  rw [Measure.fst, jointLaw, Measure.map_map measurable_fst (measurable_jointFun hK hQ F)]
  exact quantile_transform F (U := unifPM) isUniform_unifPM

theorem jointLaw_compProd (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    (F : ProbabilityMeasure Quality) :
    (F : Measure Quality) ⊗ₘ (jointLaw hK Q F).condKernel = jointLaw hK Q F := by
  conv_rhs => rw [← (jointLaw hK Q F).disintegrate (jointLaw hK Q F).condKernel]
  rw [jointLaw_fst hK hQ F]

theorem jointLaw_rect (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    (F : ProbabilityMeasure Quality) {B : Set Quality} (hB : MeasurableSet B) {D : Set ℝ}
    (hD : MeasurableSet D) :
    ∫⁻ ω in B, (jointLaw hK Q F).condKernel ω D ∂(F : Measure Quality) =
      jointLaw hK Q F (B ×ˢ D) := by
  rw [← Measure.compProd_apply_prod hB hD, jointLaw_compProd hK hQ F]

def quantileScheme (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    (F : ProbabilityMeasure Quality) : SignalingScheme F :=
  haveI := jointLaw_prob hK hQ F
  { signal := (jointLaw hK Q F).condKernel
    signal_markov := inferInstance
    signalLaw := ⟨(jointLaw hK Q F).snd, inferInstance⟩
    signalLaw_spec := by
      intro D hD
      show (jointLaw hK Q F).snd D = _
      rw [Measure.snd_apply hD, ← Set.univ_prod, ← jointLaw_rect hK hQ F MeasurableSet.univ hD,
        Measure.restrict_univ]
    posterior := fun s => ⟨((jointLaw hK Q F).map Prod.swap).condKernel s, inferInstance⟩
    posterior_measurable :=
      (((jointLaw hK Q F).map Prod.swap).condKernel.measurable).subtype_mk
    bayes_spec := by
      intro B hB D hD
      show ∫⁻ s in D, ((jointLaw hK Q F).map Prod.swap).condKernel s B
          ∂((jointLaw hK Q F).snd) = _
      rw [jointLaw_rect hK hQ F hB hD, ← Measure.fst_map_swap,
        ← Measure.compProd_apply_prod hD hB, Measure.disintegrate,
        Measure.map_apply measurable_swap (hD.prod hB), Set.preimage_swap_prod] }

theorem quantileScheme_spec (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q)
    (F : ProbabilityMeasure Quality) : IsComonotoneQuantileScheme hK Q F (quantileScheme hK hQ F) := by
  refine ⟨unifPM, isUniform_unifPM, fun B hB D hD => ?_⟩
  show ∫⁻ ω in B, (jointLaw hK Q F).condKernel ω D ∂(F : Measure Quality) = unifMeasure _
  rw [jointLaw_rect hK hQ F hB hD, jointLaw, Measure.map_apply (measurable_jointFun hK hQ F)
    (hB.prod hD)]
  rfl

/-- Every quantile profile is realized by a `K`-quantile policy. -/
theorem exists_quantile_policy (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q) :
    ∃ Φ : DisclosurePolicy, IsKQuantilePolicy hK Q Φ :=
  ⟨fun F => quantileScheme hK hQ F, hQ, fun F => quantileScheme_spec hK hQ F⟩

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

-- ===== Final =====
section
noncomputable section
open MeasureTheory Set Function
open scoped ENNReal NNReal

namespace QuantileDisclosure

variable {K : ℕ}

theorem gamma_eq_maxBinRatio (hK : 0 < K) (Q : Fin (K + 1) → ℝ) (Φ : DisclosurePolicy)
    (hΦ : IsKQuantilePolicy hK Q Φ) : gamma Φ H = ENNReal.ofReal (maxBinRatio K Q) :=
  le_antisymm (gamma_le_maxBinRatio hK Q Φ hΦ)
    (by rw [← theorem_3_4_main hK Q Φ hΦ]; exact worstCaseRatio_le_gamma Φ)

theorem maxBinRatio_nonneg (hK : 0 < K) {Q : Fin (K + 1) → ℝ} (hQ : IsQuantileProfile K Q) :
    0 ≤ maxBinRatio K Q := le_trans zero_le_one (one_le_maxBinRatio hK hQ)

/-- The infimum over `K`-quantile policies of a functional equal to `maxBinRatio`. -/
theorem iInf_policies (hK : 0 < K) {Γ : ℝ} (hΓ : IsGammaStar K Γ)
    (J : DisclosurePolicy → ℝ≥0∞)
    (hJ : ∀ Q Φ, IsKQuantilePolicy hK Q Φ → J Φ = ENNReal.ofReal (maxBinRatio K Q)) :
    (⨅ Φ : KQuantilePolicies K hK, J Φ.1) = ENNReal.ofReal Γ := by
  apply le_antisymm
  · obtain ⟨Φ, hΦ⟩ := exists_quantile_policy hK (Qstar_optimal hK hΓ).1
    have h1 := iInf_le (fun Φ : KQuantilePolicies K hK => J Φ.1) ⟨Φ, ⟨_, hΦ⟩⟩
    rw [hJ _ Φ hΦ, maxBinRatio_Qstar hK hΓ] at h1
    exact h1
  · refine le_iInf fun Φ => ?_
    obtain ⟨Q, hΦ⟩ := Φ.2
    rw [hJ Q Φ.1 hΦ]
    exact ENNReal.ofReal_le_ofReal (maxBinRatio_lower hK hΓ hΦ.1).1

theorem eq_Qstar_of (hK : 0 < K) {Γ : ℝ} (hΓ : IsGammaStar K Γ) {Q : Fin (K + 1) → ℝ}
    (hQ : IsQuantileProfile K Q) (h : ENNReal.ofReal (maxBinRatio K Q) = ENNReal.ofReal Γ) :
    Q = Qstar K Γ := by
  have := (ENNReal.ofReal_eq_ofReal_iff (maxBinRatio_nonneg hK hQ) (by linarith [hΓ.1])).mp h
  exact (maxBinRatio_lower hK hΓ hQ).2 this

theorem theorem_4_2_main (hK : 0 < K) :
    ∃ (Γ : ℝ) (Qs : Fin (K + 1) → ℝ),
      IsGammaStar K Γ ∧
      (∀ Γ' : ℝ, IsGammaStar K Γ' → Γ' = Γ) ∧
      IsOptimalProfile K Γ Qs ∧
      rdd (KQuantilePolicies K hK) H = ENNReal.ofReal Γ ∧
      (∃ Φ : DisclosurePolicy,
        IsKQuantilePolicy hK Qs Φ ∧ gamma Φ H = ENNReal.ofReal Γ) ∧
      (∀ (Q : Fin (K + 1) → ℝ) (Φ : DisclosurePolicy),
        IsKQuantilePolicy hK Q Φ →
          gamma Φ H = ENNReal.ofReal (maxBinRatio K Q)) ∧
      ∀ (Q : Fin (K + 1) → ℝ) (Φ : DisclosurePolicy),
        IsKQuantilePolicy hK Q Φ →
        gamma Φ H = rdd (KQuantilePolicies K hK) H → Q = Qs := by
  obtain ⟨Γ, hΓ⟩ := exists_gammaStar hK
  have hrdd : rdd (KQuantilePolicies K hK) H = ENNReal.ofReal Γ :=
    iInf_policies hK hΓ (fun Φ => gamma Φ H) (fun Q Φ hΦ => gamma_eq_maxBinRatio hK Q Φ hΦ)
  refine ⟨Γ, Qstar K Γ, hΓ, fun Γ' h' => gammaStar_unique hK hΓ h', Qstar_optimal hK hΓ, hrdd,
    ?_, fun Q Φ hΦ => gamma_eq_maxBinRatio hK Q Φ hΦ, ?_⟩
  · obtain ⟨Φ, hΦ⟩ := exists_quantile_policy hK (Qstar_optimal hK hΓ).1
    exact ⟨Φ, hΦ, by rw [gamma_eq_maxBinRatio hK _ Φ hΦ, maxBinRatio_Qstar hK hΓ]⟩
  · intro Q Φ hΦ h
    rw [gamma_eq_maxBinRatio hK Q Φ hΦ, hrdd] at h
    exact eq_Qstar_of hK hΓ hΦ.1 h

theorem theorem_3_1_main (hK : 0 < K) :
    ∃ (Γ : ℝ) (Q : Fin (K + 1) → ℝ),
      IsGammaStar K Γ ∧
      (∀ Γ' : ℝ, IsGammaStar K Γ' → Γ' = Γ) ∧
      IsOptimalProfile K Γ Q ∧
      rqd (KQuantilePolicies K hK) = ENNReal.ofReal Γ ∧
      (∃ Φ : DisclosurePolicy,
        IsKQuantilePolicy hK Q Φ ∧ worstCaseRatio Φ = ENNReal.ofReal Γ) ∧
      ∀ (Q' : Fin (K + 1) → ℝ) (Φ : DisclosurePolicy),
        IsKQuantilePolicy hK Q' Φ →
        worstCaseRatio Φ = rqd (KQuantilePolicies K hK) → Q' = Q := by
  obtain ⟨Γ, hΓ⟩ := exists_gammaStar hK
  have hrqd : rqd (KQuantilePolicies K hK) = ENNReal.ofReal Γ :=
    iInf_policies hK hΓ worstCaseRatio (fun Q Φ hΦ => theorem_3_4_main hK Q Φ hΦ)
  refine ⟨Γ, Qstar K Γ, hΓ, fun Γ' h' => gammaStar_unique hK hΓ h', Qstar_optimal hK hΓ, hrqd,
    ?_, ?_⟩
  · obtain ⟨Φ, hΦ⟩ := exists_quantile_policy hK (Qstar_optimal hK hΓ).1
    exact ⟨Φ, hΦ, by rw [theorem_3_4_main hK _ Φ hΦ, maxBinRatio_Qstar hK hΓ]⟩
  · intro Q Φ hΦ h
    rw [theorem_3_4_main hK Q Φ hΦ, hrqd] at h
    exact eq_Qstar_of hK hΓ hΦ.1 h

end QuantileDisclosure

end

open MeasureTheory
open scoped ENNReal
open QuantileDisclosure

theorem solution (K : ℕ) (hK : 0 < K) :
    ∃ (Γ : ℝ) (Qstar : Fin (K + 1) → ℝ),
      IsGammaStar K Γ ∧
      (∀ Γ' : ℝ, IsGammaStar K Γ' → Γ' = Γ) ∧
      IsOptimalProfile K Γ Qstar ∧
      rdd (KQuantilePolicies K hK) H = ENNReal.ofReal Γ ∧
      (∃ Φ : DisclosurePolicy,
        IsKQuantilePolicy hK Qstar Φ ∧ gamma Φ H = ENNReal.ofReal Γ) ∧
      (∀ (Q : Fin (K + 1) → ℝ) (Φ : DisclosurePolicy),
        IsKQuantilePolicy hK Q Φ →
          gamma Φ H = ENNReal.ofReal (maxBinRatio K Q)) ∧
      ∀ (Q : Fin (K + 1) → ℝ) (Φ : DisclosurePolicy),
        IsKQuantilePolicy hK Q Φ →
        gamma Φ H = rdd (KQuantilePolicies K hK) H → Q = Qstar :=
  theorem_4_2_main hK
