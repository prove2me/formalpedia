-- Prove2me | solution 1 for BlottoFPTAS.Main.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:34:12.913343+00:00
-- url     : https://prove2.me/submissions/1ce2ac0b-d164-41b3-82d9-c4f392ca92c7

import Mathlib
import Definitions.hex_e7.hex_4c.Def_BlottoFPTAS_Main_Game

open MeasureTheory BlottoFPTAS.Main

/-- `h(s, t) = ½ (1{t < s} + 1{t ≤ s})`. -/
lemma blotto_share_eq (s t : ℝ) :
    share s t = (1 / 2 : ℝ) * (Set.indicator {t' : ℝ | t' < s} 1 t +
      Set.indicator {t' : ℝ | t' ≤ s} 1 t) := by
  unfold share
  rcases lt_trichotomy t s with h | h | h
  · simp [h, h.le]; norm_num
  · subst h; simp
  · simp [not_lt.mpr h.le, h.ne, not_le.mpr h]

lemma blotto_share_swap (s t : ℝ) : share t s = 1 - share s t := by
  unfold share
  rcases lt_trichotomy t s with h | h | h
  · simp [h, not_lt.mpr h.le, h.ne]
  · subst h; simp; norm_num
  · simp [h, not_lt.mpr h.le, h.ne]

lemma blotto_share_nonneg (s t : ℝ) : 0 ≤ share s t := by
  unfold share; split_ifs <;> norm_num

lemma blotto_share_le_one (s t : ℝ) : share s t ≤ 1 := by
  unfold share; split_ifs <;> norm_num

lemma blotto_measurable_share : Measurable (fun p : ℝ × ℝ => share p.1 p.2) := by
  unfold share
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
    (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const
      measurable_const)

lemma blotto_measurable_payoff {n : ℕ} (w : Fin n → ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => payoff w p.1 p.2) := by
  unfold payoff
  refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
  exact blotto_measurable_share.comp (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) => (p.1 i, p.2 i))
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

lemma blotto_payoff_abs_le {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) (hsum : ∑ i, v i = 1)
    (z x : Fin n → ℝ) : |payoff v z x| ≤ 1 := by
  unfold payoff
  rw [abs_le]; constructor
  · have : 0 ≤ ∑ i, v i * share (z i) (x i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hv i).le (blotto_share_nonneg _ _)
    linarith
  · calc ∑ i, v i * share (z i) (x i) ≤ ∑ i, v i * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (blotto_share_le_one _ _) (hv i).le
      _ = 1 := by simp [hsum]

lemma blotto_marginalCDF_le_cdfDist {n : ℕ} (μ ν : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (i : Fin n) (t : ℝ) :
    |marginalCDF μ i t - marginalCDF ν i t| ≤ cdfDist μ ν := by
  have hb : ∀ j, BddAbove (Set.range fun t => |marginalCDF μ j t - marginalCDF ν j t|) := by
    intro j
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    unfold marginalCDF
    have h1 := (prob_le_one (μ := μ) (s := {x | x j ≤ t}))
    have h2 := (prob_le_one (μ := ν) (s := {x | x j ≤ t}))
    have a1 : (μ {x | x j ≤ t}).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
    have a2 : (ν {x | x j ≤ t}).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h2)
    rw [abs_le]; constructor <;> linarith [ENNReal.toReal_nonneg (a := μ {x | x j ≤ t}),
      ENNReal.toReal_nonneg (a := ν {x | x j ≤ t})]
  exact (le_ciSup (hb i) t).trans
    (le_ciSup (f := fun j => ⨆ t, |marginalCDF μ j t - marginalCDF ν j t|)
      (Set.finite_range _).bddAbove i)

lemma blotto_cdfDist_nonneg {n : ℕ} (μ ν : Measure (Fin n → ℝ)) : 0 ≤ cdfDist μ ν :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _

/-- The left limit `F(s⁻) = μ(X_i < s)` is also within `d(μ, ν)`. -/
lemma blotto_leftCDF_le_cdfDist {n : ℕ} (μ ν : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (i : Fin n) (s : ℝ) :
    |μ.real {y | y i < s} - ν.real {y | y i < s}| ≤ cdfDist μ ν := by
  set A : ℕ → Set (Fin n → ℝ) := fun k => {y | y i ≤ s - 1 / ((k : ℝ) + 1)}
  have hmono : Monotone A := by
    intro k l hkl y hy
    simp only [A, Set.mem_ofPred_eq] at hy ⊢
    have : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)
    linarith
  have hU : (⋃ k, A k) = {y | y i < s} := by
    ext y
    simp only [A, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro hy
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
      exact ⟨k, by linarith⟩
  have lim : ∀ (m : Measure (Fin n → ℝ)) [IsProbabilityMeasure m],
      Filter.Tendsto (fun k => m.real (A k)) Filter.atTop (nhds (m.real {y | y i < s})) := by
    intro m _
    have h := tendsto_measure_iUnion_atTop (μ := m) hmono
    rw [hU] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top m _)).comp h
  have hlim := ((lim μ).sub (lim ν)).abs
  refine le_of_tendsto' hlim fun k => ?_
  exact blotto_marginalCDF_le_cdfDist μ ν i _

/-- `∫ h(s, X_i) dμ = ½ (μ(X_i < s) + μ(X_i ≤ s))`. -/
lemma blotto_integral_share_left {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (i : Fin n) (s : ℝ) :
    ∫ y, share s (y i) ∂μ = (1 / 2 : ℝ) * (μ.real {y | y i < s} + μ.real {y | y i ≤ s}) := by
  have h1 : MeasurableSet {y : Fin n → ℝ | y i < s} :=
    measurableSet_lt (measurable_pi_apply i) measurable_const
  have h2 : MeasurableSet {y : Fin n → ℝ | y i ≤ s} :=
    measurableSet_le (measurable_pi_apply i) measurable_const
  have e : (fun y : Fin n → ℝ => share s (y i)) = fun y => (1 / 2 : ℝ) *
      (Set.indicator {y : Fin n → ℝ | y i < s} 1 y + Set.indicator {y : Fin n → ℝ | y i ≤ s} 1 y) := by
    funext y
    rw [blotto_share_eq]
    rfl
  rw [e, integral_const_mul, integral_add ((integrable_const 1).indicator h1)
    ((integrable_const 1).indicator h2), integral_indicator_one h1, integral_indicator_one h2]

/-- Core estimate: `|∫ h(s, X_i) dμ − ∫ h(s, X_i) dν| ≤ d(μ, ν)`. -/
lemma blotto_integral_share_left_diff {n : ℕ} (μ ν : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (i : Fin n) (s : ℝ) :
    |∫ y, share s (y i) ∂μ - ∫ y, share s (y i) ∂ν| ≤ cdfDist μ ν := by
  rw [blotto_integral_share_left, blotto_integral_share_left]
  have h1 := blotto_leftCDF_le_cdfDist μ ν i s
  have h2 := blotto_marginalCDF_le_cdfDist μ ν i s
  unfold marginalCDF at h2
  rw [← measureReal_def, ← measureReal_def] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma blotto_integral_share_right_diff {n : ℕ} (μ ν : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (i : Fin n) (s : ℝ) :
    |∫ y, share (y i) s ∂μ - ∫ y, share (y i) s ∂ν| ≤ cdfDist μ ν := by
  have hm : Measurable (fun y : Fin n → ℝ => share s (y i)) :=
    blotto_measurable_share.comp (f := fun y : Fin n → ℝ => (s, y i))
      (measurable_const.prodMk (measurable_pi_apply i))
  have hi : ∀ (m : Measure (Fin n → ℝ)) [IsProbabilityMeasure m],
      ∫ y, share (y i) s ∂m = 1 - ∫ y, share s (y i) ∂m := by
    intro m _
    simp_rw [blotto_share_swap s]
    rw [integral_sub (integrable_const 1) (Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [blotto_share_nonneg s (y i)], blotto_share_le_one _ _⟩))]
    simp
  rw [hi μ, hi ν, ← abs_neg]
  convert blotto_integral_share_left_diff μ ν i s using 2
  ring

lemma blotto_integrable_bounded {α : Type*} [MeasurableSpace α] (m : Measure α) [IsFiniteMeasure m]
    {f : α → ℝ} (hf : Measurable f) (hb : ∀ a, |f a| ≤ 1) : Integrable f m :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun a => by
    rw [Real.norm_eq_abs]; exact hb a)

/-- Replacing `μ` by `ν` against a fixed pure allocation `z` moves the payoff by at most
`d(μ, ν)`, in either role. -/
lemma blotto_pure_diff {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) (hsum : ∑ i, v i = 1)
    (μ ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (z : Fin n → ℝ) :
    |∫ y, payoff v z y ∂μ - ∫ y, payoff v z y ∂ν| ≤ cdfDist μ ν ∧
    |∫ y, payoff v y z ∂μ - ∫ y, payoff v y z ∂ν| ≤ cdfDist μ ν := by
  have hint : ∀ (m : Measure (Fin n → ℝ)) [IsProbabilityMeasure m] (g : ℝ → ℝ → ℝ),
      (Measurable fun p : ℝ × ℝ => g p.1 p.2) → (∀ a b, |g a b| ≤ 1) → ∀ (i : Fin n),
      Integrable (fun y : Fin n → ℝ => v i * g (z i) (y i)) m := by
    intro m _ g hg hb i
    refine (blotto_integrable_bounded m ?_ fun y => hb (z i) (y i)).const_mul (v i)
    exact hg.comp (f := fun y : Fin n → ℝ => (z i, y i))
      (measurable_const.prodMk (measurable_pi_apply i))
  have hint2 : ∀ (m : Measure (Fin n → ℝ)) [IsProbabilityMeasure m] (g : ℝ → ℝ → ℝ),
      (Measurable fun p : ℝ × ℝ => g p.1 p.2) → (∀ a b, |g a b| ≤ 1) → ∀ (i : Fin n),
      Integrable (fun y : Fin n → ℝ => v i * g (y i) (z i)) m := by
    intro m _ g hg hb i
    refine (blotto_integrable_bounded m ?_ fun y => hb (y i) (z i)).const_mul (v i)
    exact hg.comp (f := fun y : Fin n → ℝ => (y i, z i))
      ((measurable_pi_apply i).prodMk measurable_const)
  have hsb : ∀ a b, |share a b| ≤ 1 := fun a b => by
    rw [abs_le]; exact ⟨by linarith [blotto_share_nonneg a b], blotto_share_le_one a b⟩
  have key : ∀ (a b : Fin n → ℝ), (∀ i, |a i - b i| ≤ cdfDist μ ν) →
      |∑ i, v i * a i - ∑ i, v i * b i| ≤ cdfDist μ ν := by
    intro a b hab
    rw [← Finset.sum_sub_distrib]
    calc |∑ i, (v i * a i - v i * b i)| ≤ ∑ i, |v i * a i - v i * b i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, v i * |a i - b i| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_sub, abs_mul, abs_of_pos (hv i)]
      _ ≤ ∑ i, v i * cdfDist μ ν :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hab i) (hv i).le
      _ = cdfDist μ ν := by rw [← Finset.sum_mul, hsum, one_mul]
  unfold payoff
  constructor
  · rw [integral_finsetSum _ fun i _ => hint μ share blotto_measurable_share hsb i,
      integral_finsetSum _ fun i _ => hint ν share blotto_measurable_share hsb i]
    simp_rw [integral_const_mul]
    exact key _ _ fun i => blotto_integral_share_left_diff μ ν i (z i)
  · rw [integral_finsetSum _ fun i _ => hint2 μ share blotto_measurable_share hsb i,
      integral_finsetSum _ fun i _ => hint2 ν share blotto_measurable_share hsb i]
    simp_rw [integral_const_mul]
    exact key _ _ fun i => blotto_integral_share_right_diff μ ν i (z i)

/-- Integrating a pointwise bound against a fixed probability measure `ρ`, in either slot of the
product. -/
lemma blotto_prod_diff {n : ℕ} (ρ μ ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (hF : Measurable F) (hb : ∀ p, |F p| ≤ 1) (D : ℝ) :
    ((∀ x, |∫ y, F (x, y) ∂μ - ∫ y, F (x, y) ∂ν| ≤ D) →
      |∫ p, F p ∂(ρ.prod μ) - ∫ p, F p ∂(ρ.prod ν)| ≤ D) ∧
    ((∀ y, |∫ x, F (x, y) ∂μ - ∫ x, F (x, y) ∂ν| ≤ D) →
      |∫ p, F p ∂(μ.prod ρ) - ∫ p, F p ∂(ν.prod ρ)| ≤ D) := by
  have hI : ∀ (m₁ m₂ : Measure (Fin n → ℝ)) [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂],
      Integrable F (m₁.prod m₂) := fun m₁ m₂ _ _ => blotto_integrable_bounded _ hF hb
  have fin : ∀ (g h : (Fin n → ℝ) → ℝ), Integrable g ρ → Integrable h ρ →
      (∀ x, |g x - h x| ≤ D) → |∫ x, g x ∂ρ - ∫ x, h x ∂ρ| ≤ D := by
    intro g h hg hh hgh
    rw [← integral_sub hg hh, ← Real.norm_eq_abs]
    have := norm_integral_le_of_norm_le_const (μ := ρ) (f := fun x => g x - h x) (C := D)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hgh x)
    simpa using this
  constructor
  · intro h
    rw [integral_prod _ (hI ρ μ), integral_prod _ (hI ρ ν)]
    exact fin _ _ (hI ρ μ).integral_prod_left (hI ρ ν).integral_prod_left h
  · intro h
    rw [integral_prod_symm _ (hI μ ρ), integral_prod_symm _ (hI ν ρ)]
    exact fin _ _ (hI μ ρ).integral_prod_right (hI ν ρ).integral_prod_right h

lemma blotto_iSup_le_add {ι : Type*} (f g : ι → ℝ) (hg : BddAbove (Set.range g)) (δ : ℝ)
    (hδ : 0 ≤ δ) (h : ∀ i, f i ≤ g i + δ) : (⨆ i, f i) ≤ (⨆ i, g i) + δ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Real.iSup_of_isEmpty, hδ]
  · exact ciSup_le fun i => (h i).trans (add_le_add_left (le_ciSup hg i) δ)

/-- Part (i) of Lemma 2.1, all four roles. -/
lemma blotto_part_i {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) (hsum : ∑ i, v i = 1)
    (ρ μ ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    |expUA v ρ μ - expUA v ρ ν| ≤ cdfDist μ ν ∧
    |expUB v ρ μ - expUB v ρ ν| ≤ cdfDist μ ν ∧
    |expUA v μ ρ - expUA v ν ρ| ≤ cdfDist μ ν ∧
    |expUB v μ ρ - expUB v ν ρ| ≤ cdfDist μ ν := by
  have hA := blotto_prod_diff ρ μ ν (fun p => payoff v p.1 p.2) (blotto_measurable_payoff v)
    (fun p => blotto_payoff_abs_le v hv hsum _ _) (cdfDist μ ν)
  have hB := blotto_prod_diff ρ μ ν (fun p => payoff v p.2 p.1)
    ((blotto_measurable_payoff v).comp measurable_swap)
    (fun p => blotto_payoff_abs_le v hv hsum _ _) (cdfDist μ ν)
  have hP := blotto_pure_diff v hv hsum μ ν
  unfold expUA expUB uA uB
  exact ⟨hA.1 fun x => (hP x).1, hB.1 fun x => (hP x).2, hA.2 fun y => (hP y).2,
    hB.2 fun y => (hP y).1⟩

lemma blotto_pure_bdd {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) (hsum : ∑ i, v i = 1)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] (f : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hf : ∀ z y, f z y = payoff v z y ∨ f z y = payoff v y z) (S : Set (Fin n → ℝ)) :
    BddAbove (Set.range fun z : S => ∫ y, f z.1 y ∂μ) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨z, rfl⟩
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => f z.1 y) (C := 1)
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]
      rcases hf z.1 y with e | e <;> rw [e] <;> exact blotto_payoff_abs_le v hv hsum _ _)
  simp at h
  exact (le_abs_self _).trans h

theorem solution {n : ℕ} (_hn : 1 ≤ n) (v : Fin n → ℝ) (hv : ∀ i, 0 < v i)
    (hsum : ∑ i, v i = 1) :
    (∀ ρ μ ν : Measure (Fin n → ℝ), IsProbabilityMeasure ρ → IsProbabilityMeasure μ →
        IsProbabilityMeasure ν →
        |expUA v ρ μ - expUA v ρ ν| ≤ cdfDist μ ν ∧
        |expUB v ρ μ - expUB v ρ ν| ≤ cdfDist μ ν ∧
        |expUA v μ ρ - expUA v ν ρ| ≤ cdfDist μ ν ∧
        |expUB v μ ρ - expUB v ν ρ| ≤ cdfDist μ ν) ∧
    (∀ (b : ℝ) (μA μB μA' μB' : Measure (Fin n → ℝ)) (δA δB : ℝ),
        IsProbabilityMeasure μA → IsProbabilityMeasure μB →
        IsProbabilityMeasure μA' → IsProbabilityMeasure μB' →
        cdfDist μA μA' ≤ δA → cdfDist μB μB' ≤ δB →
        regA v μA' μB' ≤ regA v μA μB + δA + 2 * δB ∧
        regB v b μA' μB' ≤ regB v b μA μB + δB + 2 * δA) := by
  refine ⟨fun ρ μ ν _ _ _ => blotto_part_i v hv hsum ρ μ ν, ?_⟩
  intro b μA μB μA' μB' δA δB _ _ _ _ hdA hdB
  have hA0 : 0 ≤ δA := (blotto_cdfDist_nonneg _ _).trans hdA
  have hB0 : 0 ≤ δB := (blotto_cdfDist_nonneg _ _).trans hdB
  -- expected payoffs: change μA (third/fourth role, ρ = μB'), then μB (first/second, ρ = μA)
  have e1 := blotto_part_i v hv hsum μB' μA μA'
  have e2 := blotto_part_i v hv hsum μA μB μB'
  constructor
  · have hsup : (⨆ x : X n 1, pureUA v x.1 μB') ≤ (⨆ x : X n 1, pureUA v x.1 μB) + δB := by
      refine blotto_iSup_le_add _ _ ?_ δB hB0 fun x => ?_
      · exact blotto_pure_bdd v hv hsum μB (fun z y => payoff v z y) (fun _ _ => Or.inl rfl) _
      · have := (blotto_pure_diff v hv hsum μB μB' x.1).1
        unfold pureUA uA
        rw [abs_le] at this
        linarith [this.1, this.2]
    unfold regA
    have a1 := e1.2.2.1
    have a2 := e2.1
    rw [abs_le] at a1 a2
    linarith [a1.1, a1.2, a2.1, a2.2]
  · have hsup : (⨆ y : X n b, pureUB v μA' y.1) ≤ (⨆ y : X n b, pureUB v μA y.1) + δA := by
      refine blotto_iSup_le_add _ _ ?_ δA hA0 fun y => ?_
      · exact blotto_pure_bdd v hv hsum μA (fun z x => payoff v z x) (fun _ _ => Or.inl rfl) _
      · have := (blotto_pure_diff v hv hsum μA μA' y.1).1
        unfold pureUB uB
        rw [abs_le] at this
        linarith [this.1, this.2]
    unfold regB
    have a1 := e1.2.2.2
    have a2 := e2.2.1
    rw [abs_le] at a1 a2
    linarith [a1.1, a1.2, a2.1, a2.2]
