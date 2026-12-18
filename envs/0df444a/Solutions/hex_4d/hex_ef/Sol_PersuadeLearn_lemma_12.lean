-- Prove2me | solution 1 for PersuadeLearn.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:10:32.597567+00:00
-- url     : https://prove2.me/submissions/022dc4ad-832e-45da-a64c-2360e0f3bcd7

import Mathlib
import Definitions.hex_5a.hex_95.Def_PersuadeLearn_Greedy
import Definitions.hex_95.hex_b3.Def_PersuadeLearn_GridD
import Definitions.hex_45.hex_29.Def_PersuadeLearn_DeltaStar
import Definitions.hex_13.hex_60.Def_PersuadeLearn_Interval
import Definitions.hex_77.hex_af.Def_PersuadeLearn_Kernels
import Definitions.hex_ee.hex_84.Def_PersuadeLearn_BlackwellPreserving

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

/-- The clipped Radon–Nikodym density of `ν` with respect to `μ`, with values in `[0, 1]`. -/
noncomputable def clipDens (ν μ : Measure Belief) (x : Belief) : ℝ :=
  min 1 ((ν.rnDeriv μ x).toReal)

lemma measurable_clipDens (ν μ : Measure Belief) : Measurable (clipDens ν μ) :=
  measurable_const.min (Measure.measurable_rnDeriv ν μ).ennreal_toReal

lemma clipDens_mem (ν μ : Measure Belief) (x : Belief) :
    0 ≤ clipDens ν μ x ∧ clipDens ν μ x ≤ 1 :=
  ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left _ _⟩

/-- A sub-measure of a finite measure is that measure with the clipped density. -/
lemma withDensity_clipDens {μ ν : Measure Belief} [IsFiniteMeasure μ] (h : ν ≤ μ) :
    μ.withDensity (fun x => ENNReal.ofReal (clipDens ν μ x)) = ν := by
  have hac : ν ≪ μ := Measure.absolutelyContinuous_of_le h
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_of_le μ h
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq ν μ hac]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_le_one_of_le h, Measure.rnDeriv_lt_top ν μ] with x hx hxt
  unfold clipDens
  rw [min_eq_right (by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hx
    simpa using this)]
  exact ENNReal.ofReal_toReal hxt.ne

/-- `μ` with a real density `d` (used for `0 ≤ d ≤ 1`). -/
noncomputable def wd (μ : Measure Belief) (d : Belief → ℝ) : Measure Belief :=
  μ.withDensity (fun x => ENNReal.ofReal (d x))

lemma wd_clipDens {μ ν : Measure Belief} [IsFiniteMeasure μ] (h : ν ≤ μ) :
    wd μ (clipDens ν μ) = ν := withDensity_clipDens h

section
variable {μ : Measure Belief} [IsFiniteMeasure μ] {d d' : Belief → ℝ}

lemma wd_le_of_le (hd' : ∀ x, d x ≤ d' x) : wd μ d ≤ wd μ d' :=
  withDensity_mono (Filter.Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (hd' x))

lemma wd_one : wd μ (fun _ => 1) = μ := by
  simp [wd]

lemma wd_le (hd1 : ∀ x, d x ≤ 1) : wd μ d ≤ μ := by
  conv_rhs => rw [← wd_one (μ := μ)]
  exact wd_le_of_le hd1

lemma isFiniteMeasure_wd (hd1 : ∀ x, d x ≤ 1) : IsFiniteMeasure (wd μ d) :=
  isFiniteMeasure_of_le μ (wd_le hd1)

lemma wd_add (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x) (hd'0 : ∀ x, 0 ≤ d' x) :
    wd μ (fun x => d x + d' x) = wd μ d + wd μ d' := by
  unfold wd
  have : (fun x => ENNReal.ofReal (d x + d' x)) =
      (fun x => ENNReal.ofReal (d x)) + (fun x => ENNReal.ofReal (d' x)) := by
    funext x; simp [ENNReal.ofReal_add (hd0 x) (hd'0 x)]
  rw [this, withDensity_add_left (f := fun x => ENNReal.ofReal (d x)) hd.ennreal_ofReal]

lemma wd_sub (hd : Measurable d) (hd' : Measurable d') (hd0 : ∀ x, 0 ≤ d x)
    (hdd' : ∀ x, d x ≤ d' x) (hd1 : ∀ x, d x ≤ 1) :
    wd μ d' - wd μ d = wd μ (fun x => d' x - d x) := by
  have h : wd μ d' = wd μ (fun x => d' x - d x) + wd μ d := by
    rw [← wd_add (d := fun x => d' x - d x) (hd'.sub hd) (fun x => sub_nonneg.2 (hdd' x)) hd0]
    congr 1; funext x; ring
  have := isFiniteMeasure_wd (μ := μ) hd1
  rw [h, Measure.add_sub_cancel]

/-- Integral against `wd μ d`. -/
lemma integral_wd (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x) (g : Belief → ℝ) :
    ∫ x, g x ∂(wd μ d) = ∫ x, d x * g x ∂μ := by
  unfold wd
  have : (fun x => ENNReal.ofReal (d x)) = fun x => ((Real.toNNReal (d x) : NNReal) : ENNReal) :=
    rfl
  rw [this, integral_withDensity_eq_integral_smul (f := fun x => Real.toNNReal (d x))
    (measurable_real_toNNReal.comp hd)]
  congr 1
  funext x
  simp [NNReal.smul_def, Real.coe_toNNReal _ (hd0 x)]

lemma mass_wd (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x) (hd1 : ∀ x, d x ≤ 1) :
    mass (wd μ d) = ∫ x, d x ∂μ := by
  have := isFiniteMeasure_wd (μ := μ) hd1
  have h := integral_wd (μ := μ) hd hd0 (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one] at h
  simpa [mass] using h

lemma firstMoment_wd (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x) :
    firstMoment (wd μ d) = ∫ x, d x * (x : ℝ) ∂μ :=
  integral_wd hd hd0 _

lemma integrable_dens (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x) (hd1 : ∀ x, d x ≤ 1) :
    Integrable d μ :=
  Integrable.of_bound hd.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hd0 x)]; exact hd1 x)

lemma integrable_dens_mul (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x) (hd1 : ∀ x, d x ≤ 1) :
    Integrable (fun x : Belief => d x * (x : ℝ)) μ :=
  Integrable.of_bound (hd.mul measurable_subtype_coe).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd0 x), abs_of_nonneg x.2.1]
      exact mul_le_one₀ (hd1 x) x.2.1 x.2.2)

end

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

/-! ### The quantile cutoff of a finite measure on `[0, 1]` -/

/-- The set `{x : ℝ | m ≤ μ([0, x])}` whose infimum is the `m`-quantile. -/
def quantSet (μ : Measure Belief) (m : ℝ) : Set ℝ :=
  {x : ℝ | ENNReal.ofReal m ≤ μ {y : Belief | (y : ℝ) ≤ x}}

/-- The cutoff (quantile) of mass `m`: `-1` if `m ≤ 0`, `2` if `m ≥ |μ|`, and otherwise
`inf {x : m ≤ μ([0, x])}`. -/
noncomputable def cutoff (μ : Measure Belief) (m : ℝ) : ℝ :=
  if m ≤ 0 then -1 else if mass μ ≤ m then 2 else sInf (quantSet μ m)

lemma measurableSet_le_real (x : ℝ) : MeasurableSet {y : Belief | (y : ℝ) ≤ x} :=
  measurableSet_le measurable_subtype_coe measurable_const

lemma measurableSet_lt_real (x : ℝ) : MeasurableSet {y : Belief | (y : ℝ) < x} :=
  measurableSet_lt measurable_subtype_coe measurable_const

lemma measurableSet_eq_real (x : ℝ) : MeasurableSet {y : Belief | (y : ℝ) = x} :=
  measurableSet_eq_fun measurable_subtype_coe measurable_const

lemma quantSet_mono_right (μ : Measure Belief) (m : ℝ) {x x' : ℝ} (hx : x ∈ quantSet μ m)
    (hxx' : x ≤ x') : x' ∈ quantSet μ m := by
  simp only [quantSet, Set.mem_ofPred_eq] at hx ⊢
  exact le_trans hx (measure_mono fun y (hy : (y : ℝ) ≤ x) => le_trans hy hxx')

lemma mass_eq (μ : Measure Belief) [IsFiniteMeasure μ] : ENNReal.ofReal (mass μ) = μ Set.univ := by
  simp [mass, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]

section cutoff
variable (μ : Measure Belief) [IsFiniteMeasure μ] (m : ℝ)

lemma one_mem_quantSet (hm : m ≤ mass μ) : (1 : ℝ) ∈ quantSet μ m := by
  have : {y : Belief | (y : ℝ) ≤ 1} = Set.univ := Set.eq_univ_of_forall fun y => y.2.2
  simp only [quantSet, Set.mem_ofPred_eq, this, ← mass_eq]
  exact ENNReal.ofReal_le_ofReal hm

lemma quantSet_bddBelow (hm : 0 < m) : BddBelow (quantSet μ m) := by
  refine ⟨0, fun x hx => ?_⟩
  by_contra h
  push Not at h
  have : {y : Belief | (y : ℝ) ≤ x} = ∅ := Set.eq_empty_of_forall_notMem fun y hy =>
    absurd (lt_of_le_of_lt (y.2.1) (lt_of_le_of_lt hy h)) (lt_irrefl _)
  simp only [quantSet, Set.mem_ofPred_eq, this, measure_empty, nonpos_iff_eq_zero,
    ENNReal.ofReal_eq_zero] at hx
  linarith

variable {μ m}

lemma cutoff_mem_Icc (hm0 : 0 < m) (hm1 : m < mass μ) : cutoff μ m ∈ Set.Icc (0 : ℝ) 1 := by
  have hc : cutoff μ m = sInf (quantSet μ m) := by
    simp [cutoff, not_le.2 hm0, not_le.2 hm1]
  rw [hc]
  refine ⟨le_csInf ⟨1, one_mem_quantSet μ m hm1.le⟩ fun x hx => ?_,
    csInf_le (quantSet_bddBelow μ m hm0) (one_mem_quantSet μ m hm1.le)⟩
  by_contra h
  push Not at h
  have : {y : Belief | (y : ℝ) ≤ x} = ∅ := Set.eq_empty_of_forall_notMem fun y hy =>
    absurd (lt_of_le_of_lt (y.2.1) (lt_of_le_of_lt hy h)) (lt_irrefl _)
  simp only [quantSet, Set.mem_ofPred_eq, this, measure_empty, nonpos_iff_eq_zero,
    ENNReal.ofReal_eq_zero] at hx
  linarith

/-- The cutoff charges at least mass `m` on `[0, c]`. -/
lemma le_measure_le_cutoff (hm0 : 0 < m) (hm1 : m < mass μ) :
    ENNReal.ofReal m ≤ μ {y : Belief | (y : ℝ) ≤ cutoff μ m} := by
  have hc : cutoff μ m = sInf (quantSet μ m) := by
    simp [cutoff, not_le.2 hm0, not_le.2 hm1]
  set c := cutoff μ m
  have hne : (quantSet μ m).Nonempty := ⟨1, one_mem_quantSet μ m hm1.le⟩
  have hbdd := quantSet_bddBelow μ m hm0
  -- every `c + 1/(n+1)` lies in the quantile set
  have hmem : ∀ n : ℕ, c + 1 / ((n : ℝ) + 1) ∈ quantSet μ m := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨x, hx, hxlt⟩ := exists_lt_of_csInf_lt hne (show sInf (quantSet μ m) <
      c + 1 / ((n : ℝ) + 1) by rw [← hc]; linarith)
    exact quantSet_mono_right μ m hx hxlt.le
  have hinter : {y : Belief | (y : ℝ) ≤ c} =
      ⋂ n : ℕ, {y : Belief | (y : ℝ) ≤ c + 1 / ((n : ℝ) + 1)} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hy n
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hy
      by_contra h
      push Not at h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
      have := hy n
      linarith
  have hanti : Antitone fun n : ℕ => {y : Belief | (y : ℝ) ≤ c + 1 / ((n : ℝ) + 1)} := by
    intro i j hij y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    have : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    linarith
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (s := fun n : ℕ => {y : Belief | (y : ℝ) ≤ c + 1 / ((n : ℝ) + 1)})
    (fun n => (measurableSet_le_real (c + 1 / ((n : ℝ) + 1))).nullMeasurableSet) hanti
    ⟨0, measure_ne_top μ _⟩
  rw [hinter]
  exact ge_of_tendsto' ht fun n => hmem n

/-- Strictly below the cutoff there is at most mass `m`. -/
lemma measure_lt_cutoff_le (hm0 : 0 < m) (hm1 : m < mass μ) :
    μ {y : Belief | (y : ℝ) < cutoff μ m} ≤ ENNReal.ofReal m := by
  have hc : cutoff μ m = sInf (quantSet μ m) := by
    simp [cutoff, not_le.2 hm0, not_le.2 hm1]
  set c := cutoff μ m
  have hbdd := quantSet_bddBelow μ m hm0
  have hnot : ∀ x, x < c → μ {y : Belief | (y : ℝ) ≤ x} < ENNReal.ofReal m := by
    intro x hx
    by_contra h
    push Not at h
    have : c ≤ x := by rw [hc]; exact csInf_le hbdd h
    linarith
  have hunion : {y : Belief | (y : ℝ) < c} =
      ⋃ n : ℕ, {y : Belief | (y : ℝ) ≤ c - 1 / ((n : ℝ) + 1)} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hmono : Monotone fun n : ℕ => {y : Belief | (y : ℝ) ≤ c - 1 / ((n : ℝ) + 1)} := by
    intro i j hij y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    have : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    linarith
  rw [hunion, hmono.measure_iUnion]
  exact iSup_le fun n => (hnot _ (by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith)).le

end cutoff

/-! ### The lower part of mass `m` -/

/-- Fraction of the atom at the cutoff that belongs to the lower part. -/
noncomputable def lowFrac (μ : Measure Belief) (m : ℝ) : ℝ :=
  if μ.real {y : Belief | (y : ℝ) = cutoff μ m} = 0 then 0
  else (m - μ.real {y : Belief | (y : ℝ) < cutoff μ m}) /
    μ.real {y : Belief | (y : ℝ) = cutoff μ m}

/-- Density (w.r.t. `μ`) of the lower part of mass `m`: `1` below the cutoff, `lowFrac` at the
cutoff, `0` above. -/
noncomputable def lowDens (μ : Measure Belief) (m : ℝ) (y : Belief) : ℝ :=
  if (y : ℝ) < cutoff μ m then 1 else if (y : ℝ) = cutoff μ m then lowFrac μ m else 0

/-- The lower part of mass `m` of `μ` (the measure with CDF `min(F_μ, m)`). -/
noncomputable def lowPart (μ : Measure Belief) (m : ℝ) : Measure Belief := wd μ (lowDens μ m)

lemma measurable_lowDens (μ : Measure Belief) (m : ℝ) : Measurable (lowDens μ m) := by
  unfold lowDens
  exact Measurable.ite (measurableSet_lt_real _) measurable_const
    (Measurable.ite (measurableSet_eq_real _) measurable_const measurable_const)

section low
variable {μ : Measure Belief} [IsFiniteMeasure μ] {m : ℝ}

lemma cutoff_of_nonpos (hm : m ≤ 0) : cutoff μ m = -1 := by simp [cutoff, hm]

lemma cutoff_of_ge (hm0 : 0 < m) (hm : mass μ ≤ m) : cutoff μ m = 2 := by
  simp [cutoff, not_le.2 hm0, hm]

lemma mass_nonneg (μ : Measure Belief) : 0 ≤ mass μ := measureReal_nonneg

/-- Real-valued cutoff inequalities in the generic case. -/
lemma cutoff_real_bounds (hm0 : 0 < m) (hm1 : m < mass μ) :
    μ.real {y : Belief | (y : ℝ) < cutoff μ m} ≤ m ∧
      m ≤ μ.real {y : Belief | (y : ℝ) < cutoff μ m} +
        μ.real {y : Belief | (y : ℝ) = cutoff μ m} := by
  have h1 := measure_lt_cutoff_le hm0 hm1
  have h2 := le_measure_le_cutoff hm0 hm1
  have hsplit : {y : Belief | (y : ℝ) ≤ cutoff μ m} =
      {y : Belief | (y : ℝ) < cutoff μ m} ∪ {y : Belief | (y : ℝ) = cutoff μ m} := by
    ext y; simp [le_iff_lt_or_eq]
  have hdisj : Disjoint {y : Belief | (y : ℝ) < cutoff μ m} {y : Belief | (y : ℝ) = cutoff μ m} :=
    Set.disjoint_left.2 fun y h1 h2 => by
      simp only [Set.mem_ofPred_eq] at h1 h2; linarith
  constructor
  · rw [measureReal_def]
    exact (ENNReal.toReal_le_of_le_ofReal hm0.le h1)
  · rw [hsplit, measure_union hdisj (measurableSet_eq_real _)] at h2
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _)]
    exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _,
      measure_ne_top _ _⟩)).1 h2

lemma lowFrac_mem (hm0 : 0 < m) (hm1 : m < mass μ) :
    0 ≤ lowFrac μ m ∧ lowFrac μ m ≤ 1 := by
  obtain ⟨h1, h2⟩ := cutoff_real_bounds (μ := μ) hm0 hm1
  unfold lowFrac
  split_ifs with he
  · simp
  · have hpos : 0 < μ.real {y : Belief | (y : ℝ) = cutoff μ m} :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm he)
    exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩

lemma lowDens_mem (m : ℝ) (y : Belief) : 0 ≤ lowDens μ m y ∧ lowDens μ m y ≤ 1 := by
  unfold lowDens
  split_ifs with h1 h2
  · simp
  · rcases le_or_gt m 0 with hm | hm
    · rw [cutoff_of_nonpos hm] at h2; linarith [y.2.1]
    · rcases le_or_gt (mass μ) m with hm' | hm'
      · rw [cutoff_of_ge hm hm'] at h2; linarith [y.2.2]
      · exact lowFrac_mem hm hm'
  · simp

lemma lowPart_le (m : ℝ) : lowPart μ m ≤ μ := wd_le fun y => (lowDens_mem m y).2

lemma isFiniteMeasure_lowPart (m : ℝ) : IsFiniteMeasure (lowPart μ m) :=
  isFiniteMeasure_of_le μ (lowPart_le m)

lemma lowDens_of_nonpos (hm : m ≤ 0) (y : Belief) : lowDens μ m y = 0 := by
  have h1 : ¬ (y : ℝ) < -1 := by linarith [y.2.1]
  have h2 : ¬ (y : ℝ) = -1 := by linarith [y.2.1]
  simp [lowDens, cutoff_of_nonpos hm, h1, h2]

lemma lowDens_of_ge (hm0 : 0 < m) (hm : mass μ ≤ m) (y : Belief) : lowDens μ m y = 1 := by
  have h1 : (y : ℝ) < 2 := by linarith [y.2.2]
  simp [lowDens, cutoff_of_ge hm0 hm, h1]

lemma integral_lowDens (hm0 : 0 ≤ m) (hm1 : m ≤ mass μ) : ∫ y, lowDens μ m y ∂μ = m := by
  rcases eq_or_lt_of_le hm0 with rfl | hm0
  · simp [lowDens_of_nonpos (le_refl (0 : ℝ))]
  rcases eq_or_lt_of_le hm1 with hm1 | hm1
  · rw [show lowDens μ m = fun _ => 1 from funext (lowDens_of_ge hm0 hm1.ge)]
    simp [hm1, mass]
  obtain ⟨h1, h2⟩ := cutoff_real_bounds (μ := μ) hm0 hm1
  have hd : lowDens μ m = fun y => Set.indicator {y : Belief | (y : ℝ) < cutoff μ m} 1 y +
      lowFrac μ m * Set.indicator {y : Belief | (y : ℝ) = cutoff μ m} 1 y := by
    funext y
    unfold lowDens
    by_cases hy : (y : ℝ) < cutoff μ m
    · have : ¬ (y : ℝ) = cutoff μ m := ne_of_lt hy
      simp [hy, this]
    · by_cases hy' : (y : ℝ) = cutoff μ m
      · simp [hy, hy']
      · simp [hy, hy']
  have i1 : Integrable (fun y => Set.indicator {y : Belief | (y : ℝ) < cutoff μ m}
      (1 : Belief → ℝ) y) μ := (integrable_const (1 : ℝ)).indicator (measurableSet_lt_real _)
  have i2 : Integrable (fun y => lowFrac μ m * Set.indicator {y : Belief | (y : ℝ) = cutoff μ m}
      (1 : Belief → ℝ) y) μ :=
    ((integrable_const (1 : ℝ)).indicator (measurableSet_eq_real _)).const_mul _
  rw [hd, integral_add i1 i2, integral_const_mul, integral_indicator_one (measurableSet_lt_real _),
    integral_indicator_one (measurableSet_eq_real _)]
  unfold lowFrac
  split_ifs with he
  · rw [he] at h2; simp; linarith
  · field_simp; ring

lemma mass_lowPart (hm0 : 0 ≤ m) (hm1 : m ≤ mass μ) : mass (lowPart μ m) = m := by
  unfold lowPart
  rw [mass_wd (measurable_lowDens μ m) (fun y => (lowDens_mem m y).1)
    (fun y => (lowDens_mem m y).2), integral_lowDens hm0 hm1]

lemma cutoff_generic (hm0 : 0 < m) (hm1 : m < mass μ) :
    cutoff μ m = sInf (quantSet μ m) := by
  simp [cutoff, not_le.2 hm0, not_le.2 hm1]

lemma cutoff_mono {m m' : ℝ} (hmm' : m ≤ m') : cutoff μ m ≤ cutoff μ m' := by
  rcases le_or_gt m 0 with hm | hm
  · rw [cutoff_of_nonpos hm]
    rcases le_or_gt m' 0 with hm' | hm'
    · rw [cutoff_of_nonpos hm']
    rcases le_or_gt (mass μ) m' with hm'' | hm''
    · rw [cutoff_of_ge hm' hm'']; norm_num
    · linarith [(cutoff_mem_Icc (μ := μ) hm' hm'').1]
  rcases le_or_gt (mass μ) m with hm1 | hm1
  · rw [cutoff_of_ge hm hm1, cutoff_of_ge (lt_of_lt_of_le hm hmm') (le_trans hm1 hmm')]
  have hm' : 0 < m' := lt_of_lt_of_le hm hmm'
  rcases le_or_gt (mass μ) m' with hm'1 | hm'1
  · rw [cutoff_of_ge hm' hm'1]; linarith [(cutoff_mem_Icc (μ := μ) hm hm1).2]
  rw [cutoff_generic hm hm1, cutoff_generic hm' hm'1]
  exact csInf_le_csInf (quantSet_bddBelow μ m hm) ⟨1, one_mem_quantSet μ m' hm'1.le⟩
    fun x hx => le_trans (ENNReal.ofReal_le_ofReal hmm') hx

lemma lowFrac_mono {m m' : ℝ} (hmm' : m ≤ m') (hc : cutoff μ m = cutoff μ m') :
    lowFrac μ m ≤ lowFrac μ m' := by
  unfold lowFrac
  rw [hc]
  split_ifs with he
  · rfl
  · have hpos : 0 < μ.real {y : Belief | (y : ℝ) = cutoff μ m'} :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm he)
    exact div_le_div_of_nonneg_right (by linarith) hpos.le

lemma lowDens_mono {m m' : ℝ} (hmm' : m ≤ m') (y : Belief) :
    lowDens μ m y ≤ lowDens μ m' y := by
  have hc := cutoff_mono (μ := μ) hmm'
  rcases eq_or_lt_of_le hc with hc | hc
  · unfold lowDens
    rw [← hc]
    split_ifs
    · rfl
    · exact lowFrac_mono hmm' hc
    · rfl
  · -- strictly larger cutoff
    by_cases hy : (y : ℝ) < cutoff μ m
    · have : (y : ℝ) < cutoff μ m' := lt_trans hy hc
      simp [lowDens, hy, this]
    · by_cases hy' : (y : ℝ) = cutoff μ m
      · have : (y : ℝ) < cutoff μ m' := hy' ▸ hc
        calc lowDens μ m y ≤ 1 := (lowDens_mem m y).2
          _ = lowDens μ m' y := by simp [lowDens, this]
      · have : lowDens μ m y = 0 := by simp [lowDens, hy, hy']
        rw [this]; exact (lowDens_mem m' y).1

lemma lowPart_mono {m m' : ℝ} (hmm' : m ≤ m') : lowPart μ m ≤ lowPart μ m' :=
  wd_le_of_le (lowDens_mono hmm')

/-- Pointwise sign property of the lower part: below the cutoff the density is `1`, above it is
`0`. -/
lemma lowDens_sign (m : ℝ) (g : Belief → ℝ) (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1)
    (y : Belief) : (lowDens μ m y - g y) * ((y : ℝ) - cutoff μ m) ≤ 0 := by
  unfold lowDens
  split_ifs with h1 h2
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hg1 y]) (by linarith)
  · rw [h2]; simp
  · push Not at h1
    have : cutoff μ m < (y : ℝ) := lt_of_le_of_ne h1 (Ne.symm h2)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hg0 y]) (by linarith)

/-- Rearrangement: among densities `0 ≤ g ≤ 1` with the same total mass, the lower-part density
minimizes the first moment. -/
lemma lowDens_rearrangement (m : ℝ) (g : Belief → ℝ) (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    (hg1 : ∀ y, g y ≤ 1) (hmass : ∫ y, g y ∂μ = ∫ y, lowDens μ m y ∂μ) :
    ∫ y, lowDens μ m y * (y : ℝ) ∂μ ≤ ∫ y, g y * (y : ℝ) ∂μ := by
  have hl := measurable_lowDens μ m
  have il := integrable_dens_mul (μ := μ) hl (fun y => (lowDens_mem m y).1)
    (fun y => (lowDens_mem m y).2)
  have ig := integrable_dens_mul (μ := μ) hg hg0 hg1
  have il0 := integrable_dens (μ := μ) hl (fun y => (lowDens_mem m y).1)
    (fun y => (lowDens_mem m y).2)
  have ig0 := integrable_dens (μ := μ) hg hg0 hg1
  set c := cutoff μ m
  have key : ∫ y, (lowDens μ m y - g y) * ((y : ℝ) - c) ∂μ ≤ 0 :=
    integral_nonpos fun y => lowDens_sign m g hg0 hg1 y
  have hexp : ∀ y : Belief, (lowDens μ m y - g y) * ((y : ℝ) - c) =
      (lowDens μ m y * (y : ℝ) - g y * (y : ℝ)) - c * (lowDens μ m y - g y) := by
    intro y; ring
  simp_rw [hexp] at key
  have i1 : Integrable (fun y : Belief => lowDens μ m y * (y : ℝ) - g y * (y : ℝ)) μ := il.sub ig
  have i2 : Integrable (fun y : Belief => c * (lowDens μ m y - g y)) μ :=
    (il0.sub ig0).const_mul c
  rw [integral_sub i1 i2, integral_sub il ig, integral_const_mul,
    integral_sub il0 ig0, hmass, sub_self, mul_zero, sub_zero] at key
  linarith

end low

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

section
variable {μ : Measure Belief} [IsFiniteMeasure μ]

/-- `G(m) = ∫ y d(lowPart μ m)`. -/
noncomputable def lowMoment (μ : Measure Belief) (m : ℝ) : ℝ :=
  ∫ y, lowDens μ m y * (y : ℝ) ∂μ

lemma lowMoment_lipschitz {m m' : ℝ} (hm : 0 ≤ m) (hmm' : m ≤ m') (hm' : m' ≤ mass μ) :
    0 ≤ lowMoment μ m' - lowMoment μ m ∧ lowMoment μ m' - lowMoment μ m ≤ m' - m := by
  have h1 := integrable_dens_mul (μ := μ) (measurable_lowDens μ m')
    (fun y => (lowDens_mem m' y).1) (fun y => (lowDens_mem m' y).2)
  have h2 := integrable_dens_mul (μ := μ) (measurable_lowDens μ m)
    (fun y => (lowDens_mem m y).1) (fun y => (lowDens_mem m y).2)
  have h1' := integrable_dens (μ := μ) (measurable_lowDens μ m')
    (fun y => (lowDens_mem m' y).1) (fun y => (lowDens_mem m' y).2)
  have h2' := integrable_dens (μ := μ) (measurable_lowDens μ m)
    (fun y => (lowDens_mem m y).1) (fun y => (lowDens_mem m y).2)
  have e1 := integral_lowDens (μ := μ) (le_trans hm hmm') hm'
  have e2 := integral_lowDens (μ := μ) hm (le_trans hmm' hm')
  unfold lowMoment
  rw [← integral_sub h1 h2]
  constructor
  · refine integral_nonneg fun y => ?_
    have := lowDens_mono (μ := μ) hmm' y
    have := y.2.1
    show 0 ≤ lowDens μ m' y * (y : ℝ) - lowDens μ m y * (y : ℝ)
    nlinarith
  · have : ∫ y, (lowDens μ m' y * (y : ℝ) - lowDens μ m y * (y : ℝ)) ∂μ ≤
        ∫ y, (lowDens μ m' y - lowDens μ m y) ∂μ := by
      refine integral_mono (h1.sub h2) (h1'.sub h2') fun y => ?_
      have := lowDens_mono (μ := μ) hmm' y
      have := y.2.2
      have := y.2.1
      show lowDens μ m' y * (y : ℝ) - lowDens μ m y * (y : ℝ) ≤ lowDens μ m' y - lowDens μ m y
      nlinarith
    rw [integral_sub h1' h2', e1, e2] at this
    exact this

lemma lowMoment_continuousOn : ContinuousOn (lowMoment μ) (Set.Icc 0 (mass μ)) := by
  have hL : LipschitzOnWith 1 (lowMoment μ) (Set.Icc 0 (mass μ)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total x y with hxy | hxy
    · have := lowMoment_lipschitz (μ := μ) hx.1 hxy hy.2
      rw [abs_sub_comm, abs_of_nonneg this.1, abs_sub_comm, abs_of_nonneg (by linarith)]
      exact this.2
    · have := lowMoment_lipschitz (μ := μ) hy.1 hxy hx.2
      rw [abs_of_nonneg this.1, abs_of_nonneg (by linarith)]
      exact this.2
  exact hL.continuousOn

lemma lowMoment_zero : lowMoment μ 0 = 0 := by
  simp [lowMoment, lowDens_of_nonpos (μ := μ) (le_refl (0 : ℝ))]

lemma lowMoment_mass (h : 0 < mass μ) : lowMoment μ (mass μ) = firstMoment μ := by
  simp [lowMoment, lowDens_of_ge (μ := μ) h le_rfl, firstMoment]

/-- The slice density between the quantile levels `s` and `s + β`. -/
noncomputable def sliceDens (μ : Measure Belief) (s β : ℝ) (y : Belief) : ℝ :=
  lowDens μ (s + β) y - lowDens μ s y

lemma sliceDens_mem {s β : ℝ} (hβ : 0 ≤ β) (y : Belief) :
    0 ≤ sliceDens μ s β y ∧ sliceDens μ s β y ≤ 1 := by
  unfold sliceDens
  have := lowDens_mono (μ := μ) (show s ≤ s + β by linarith) y
  have := (lowDens_mem (μ := μ) (s + β) y).2
  have := (lowDens_mem (μ := μ) s y).1
  constructor <;> linarith

lemma measurable_sliceDens (μ : Measure Belief) (s β : ℝ) : Measurable (sliceDens μ s β) :=
  (measurable_lowDens μ _).sub (measurable_lowDens μ _)

/-- The slice of `μ` between the quantile levels `s` and `s + β` is an interval-shaped
sub-measure: it equals `μ` strictly between the two cutoffs and vanishes outside them. -/
lemma slice_shape (s β : ℝ) (hβ : 0 ≤ β) :
    (wd μ (sliceDens μ s β)).restrict
        {x : Belief | cutoff μ s < (x : ℝ) ∧ (x : ℝ) < cutoff μ (s + β)} =
      μ.restrict {x : Belief | cutoff μ s < (x : ℝ) ∧ (x : ℝ) < cutoff μ (s + β)} ∧
    wd μ (sliceDens μ s β)
        {x : Belief | (x : ℝ) < cutoff μ s ∨ cutoff μ (s + β) < (x : ℝ)} = 0 := by
  set I := {x : Belief | cutoff μ s < (x : ℝ) ∧ (x : ℝ) < cutoff μ (s + β)}
  set O := {x : Belief | (x : ℝ) < cutoff μ s ∨ cutoff μ (s + β) < (x : ℝ)}
  have hI : MeasurableSet I :=
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  have hO : MeasurableSet O :=
    (measurableSet_lt measurable_subtype_coe measurable_const).union
      (measurableSet_lt measurable_const measurable_subtype_coe)
  have hcs := cutoff_mono (μ := μ) (show s ≤ s + β by linarith)
  constructor
  · unfold wd
    rw [restrict_withDensity hI]
    conv_rhs => rw [← withDensity_one (μ := μ.restrict I)]
    refine withDensity_congr_ae ((ae_restrict_iff' hI).2 (Filter.Eventually.of_forall
      fun y hy => ?_))
    obtain ⟨h1, h2⟩ := hy
    have e1 : lowDens μ (s + β) y = 1 := by simp [lowDens, h2]
    have e2 : lowDens μ s y = 0 := by
      have : ¬ (y : ℝ) < cutoff μ s := not_lt.2 h1.le
      have : ¬ (y : ℝ) = cutoff μ s := ne_of_gt h1
      simp [lowDens, *]
    simp [sliceDens, e1, e2]
  · unfold wd
    rw [withDensity_apply _ hO]
    rw [setLIntegral_congr_fun hO (g := fun _ => 0) (fun y hy => ?_), lintegral_zero]
    rcases hy with hy | hy
    · have h1 : (y : ℝ) < cutoff μ (s + β) := lt_of_lt_of_le hy hcs
      simp [sliceDens, lowDens, hy, h1]
    · have h1 : ¬ (y : ℝ) < cutoff μ (s + β) := not_lt.2 hy.le
      have h2 : ¬ (y : ℝ) = cutoff μ (s + β) := ne_of_gt hy
      have h3 : ¬ (y : ℝ) < cutoff μ s := not_lt.2 (le_trans hcs hy.le)
      have h4 : ¬ (y : ℝ) = cutoff μ s := ne_of_gt (lt_of_le_of_lt hcs hy)
      simp [sliceDens, lowDens, h1, h2, h3, h4]

lemma mass_slice {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 ≤ β) (hsβ : s + β ≤ mass μ) :
    mass (wd μ (sliceDens μ s β)) = β := by
  rw [mass_wd (measurable_sliceDens μ s β) (fun y => (sliceDens_mem hβ y).1)
    (fun y => (sliceDens_mem hβ y).2)]
  unfold sliceDens
  have i1 := integrable_dens (μ := μ) (measurable_lowDens μ (s + β))
    (fun y => (lowDens_mem (s + β) y).1) (fun y => (lowDens_mem (s + β) y).2)
  have i2 := integrable_dens (μ := μ) (measurable_lowDens μ s)
    (fun y => (lowDens_mem s y).1) (fun y => (lowDens_mem s y).2)
  rw [integral_sub i1 i2, integral_lowDens (by linarith) hsβ,
    integral_lowDens hs (by linarith)]
  ring

lemma firstMoment_slice {s β : ℝ} (hβ : 0 ≤ β) :
    firstMoment (wd μ (sliceDens μ s β)) = lowMoment μ (s + β) - lowMoment μ s := by
  rw [firstMoment_wd (measurable_sliceDens μ s β) (fun y => (sliceDens_mem hβ y).1)]
  unfold sliceDens lowMoment
  have i1 := integrable_dens_mul (μ := μ) (measurable_lowDens μ (s + β))
    (fun y => (lowDens_mem (s + β) y).1) (fun y => (lowDens_mem (s + β) y).2)
  have i2 := integrable_dens_mul (μ := μ) (measurable_lowDens μ s)
    (fun y => (lowDens_mem s y).1) (fun y => (lowDens_mem s y).2)
  rw [← integral_sub i1 i2]
  congr 1; funext y; ring

lemma isIntervalMeasure_slice (l : ℝ) {s β : ℝ} (hβ : 0 ≤ β)
    (hF : firstMoment (wd μ (sliceDens μ s β)) = l * mass (wd μ (sliceDens μ s β))) :
    IsIntervalMeasure l μ (wd μ (sliceDens μ s β)) :=
  ⟨wd_le fun y => (sliceDens_mem hβ y).2, hF, cutoff μ s, cutoff μ (s + β),
    (slice_shape s β hβ).1, (slice_shape s β hβ).2⟩

/-- Lemma 5 (existence), in the form used in the proof of Theorem 1: if `μ̄ ≤ l` and some
sub-measure `ψ ≤ μ` of mass `β` satisfies `ψ̄ ≥ l`, then there is an interval measure of `μ` of
mass `β` (a quantile slice of `μ`). -/
theorem exists_interval_slice (l : ℝ) (hμ : firstMoment μ ≤ l * mass μ) (ψ : Measure Belief)
    (hψ : ψ ≤ μ) (hψIC : l * mass ψ ≤ firstMoment ψ) :
    ∃ s, 0 ≤ s ∧ s + mass ψ ≤ mass μ ∧
      IsIntervalMeasure l μ (wd μ (sliceDens μ s (mass ψ))) ∧
      mass (wd μ (sliceDens μ s (mass ψ))) = mass ψ := by
  set β := mass ψ with hβdef
  have hβ0 : 0 ≤ β := measureReal_nonneg
  have hfinψ : IsFiniteMeasure ψ := isFiniteMeasure_of_le μ hψ
  have hβμ : β ≤ mass μ := by
    simp only [hβdef, mass, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.1 hψ Set.univ)
  -- `φ(s) = F(slice) − l β`
  set φ : ℝ → ℝ := fun s => lowMoment μ (s + β) - lowMoment μ s - l * β
  have hφc : ContinuousOn φ (Set.Icc 0 (mass μ - β)) := by
    have h1 : ContinuousOn (fun s => lowMoment μ (s + β)) (Set.Icc 0 (mass μ - β)) :=
      lowMoment_continuousOn.comp (continuous_add_const β).continuousOn
        (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have h2 : ContinuousOn (lowMoment μ) (Set.Icc 0 (mass μ - β)) :=
      lowMoment_continuousOn.mono (fun s hs => ⟨hs.1, by linarith [hs.2]⟩)
    exact (h1.sub h2).sub continuousOn_const
  -- at `s = 0`: the bottom part has mean at most `l`
  have hφ0 : φ 0 ≤ 0 := by
    simp only [φ, zero_add, lowMoment_zero, sub_zero]
    rcases eq_or_lt_of_le (mass_nonneg μ) with hm | hm
    · have : β = 0 := le_antisymm (hm ▸ hβμ) hβ0
      rw [this]; simp [lowMoment_zero]
    set c := β / mass μ
    have hc0 : 0 ≤ c := div_nonneg hβ0 hm.le
    have hc1 : c ≤ 1 := (div_le_one hm).2 hβμ
    have hr := lowDens_rearrangement (μ := μ) β (fun _ => c) measurable_const (fun _ => hc0)
      (fun _ => hc1) (by
        rw [integral_lowDens hβ0 hβμ, integral_const, smul_eq_mul]
        simp only [c, mass] at hm ⊢
        field_simp)
    unfold lowMoment
    rw [integral_const_mul] at hr
    have : c * ∫ y, (y : ℝ) ∂μ ≤ c * (l * mass μ) := mul_le_mul_of_nonneg_left hμ hc0
    have e : c * (l * mass μ) = l * β := by simp only [c]; field_simp
    unfold firstMoment at this
    linarith
  -- at `s = |μ| − β`: the top part has mean at least `l`
  have hφ1 : 0 ≤ φ (mass μ - β) := by
    simp only [φ, sub_add_cancel]
    rcases eq_or_lt_of_le (mass_nonneg μ) with hm | hm
    · have hβz : β = 0 := le_antisymm (hm ▸ hβμ) hβ0
      rw [hβz, ← hm]; simp [lowMoment_zero]
    rw [lowMoment_mass hm]
    have hr := lowDens_rearrangement (μ := μ) (mass μ - β) (fun y => 1 - clipDens ψ μ y)
      (measurable_const.sub (measurable_clipDens ψ μ))
      (fun y => by linarith [(clipDens_mem ψ μ y).2])
      (fun y => by linarith [(clipDens_mem ψ μ y).1]) (by
        have ic := integrable_dens (μ := μ) (measurable_clipDens ψ μ)
          (fun y => (clipDens_mem ψ μ y).1) (fun y => (clipDens_mem ψ μ y).2)
        rw [integral_lowDens (by linarith) (by linarith), integral_sub (integrable_const 1) ic,
          integral_const, smul_eq_mul, mul_one]
        have := mass_wd (μ := μ) (measurable_clipDens ψ μ) (fun y => (clipDens_mem ψ μ y).1)
          (fun y => (clipDens_mem ψ μ y).2)
        rw [wd_clipDens hψ] at this
        rw [← this, hβdef]; simp [mass])
    have hFψ := firstMoment_wd (μ := μ) (measurable_clipDens ψ μ)
      (fun y => (clipDens_mem ψ μ y).1)
    rw [wd_clipDens hψ] at hFψ
    have ic := integrable_dens_mul (μ := μ) (measurable_clipDens ψ μ)
      (fun y => (clipDens_mem ψ μ y).1) (fun y => (clipDens_mem ψ μ y).2)
    have i1 : Integrable (fun y : Belief => (y : ℝ)) μ :=
      Integrable.of_bound measurable_subtype_coe.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg y.2.1]; exact y.2.2)
    have : ∫ y, (1 - clipDens ψ μ y) * (y : ℝ) ∂μ = firstMoment μ - firstMoment ψ := by
      rw [hFψ, firstMoment, ← integral_sub i1 ic]
      congr 1; funext y; ring
    unfold lowMoment at *
    rw [this] at hr
    linarith
  obtain ⟨s, hs, hφs⟩ := intermediate_value_Icc (by linarith) hφc ⟨hφ0, hφ1⟩
  have hFs : firstMoment (wd μ (sliceDens μ s β)) = l * mass (wd μ (sliceDens μ s β)) := by
    rw [firstMoment_slice hβ0, mass_slice hs.1 hβ0 (by linarith [hs.2])]
    simp only [φ] at hφs
    linarith
  exact ⟨s, hs.1, by linarith [hs.2], isIntervalMeasure_slice l hβ0 hFs,
    mass_slice hs.1 hβ0 (by linarith [hs.2])⟩

end

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

lemma integrable_coe (X : Measure Belief) [IsFiniteMeasure X] :
    Integrable (fun y : Belief => (y : ℝ)) X :=
  Integrable.of_bound measurable_subtype_coe.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg y.2.1]; exact y.2.2)

lemma firstMoment_eq_lintegral (X : Measure Belief) :
    firstMoment X = (∫⁻ x, ENNReal.ofReal (x : ℝ) ∂X).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => x.2.1)
    measurable_subtype_coe.aestronglyMeasurable

lemma firstMoment_nonneg (X : Measure Belief) : 0 ≤ firstMoment X :=
  integral_nonneg fun x => x.2.1

lemma lintegral_ofReal_probKernel {κ : Kernel Belief Belief} (hκ : IsProbKernel κ) (x : Belief) :
    ∫⁻ y, ENNReal.ofReal (y : ℝ) ∂(κ x) = ENNReal.ofReal (x : ℝ) := by
  haveI := hκ.1
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_coe _)
    (Filter.Eventually.of_forall fun y => y.2.1), hκ.2 x]

lemma firstMoment_bind (X : Measure Belief) {κ : Kernel Belief Belief} (hκ : IsProbKernel κ) :
    firstMoment (X.bind κ) = firstMoment X := by
  rw [firstMoment_eq_lintegral, firstMoment_eq_lintegral,
    Measure.lintegral_bind κ.aemeasurable (measurable_subtype_coe.ennreal_ofReal.aemeasurable)]
  simp_rw [lintegral_ofReal_probKernel hκ]

lemma bind_apply_univ (X : Measure Belief) (κ : Kernel Belief Belief) [IsMarkovKernel κ] :
    X.bind κ Set.univ = X Set.univ := by
  rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
  simp

lemma mass_bind (X : Measure Belief) (κ : Kernel Belief Belief) [IsMarkovKernel κ] :
    mass (X.bind κ) = mass X := by
  simp [mass, measureReal_def]

instance isFiniteMeasure_bind (X : Measure Belief) [IsFiniteMeasure X] (κ : Kernel Belief Belief)
    [IsMarkovKernel κ] : IsFiniteMeasure (X.bind κ) :=
  ⟨by rw [bind_apply_univ]; exact measure_lt_top X _⟩

lemma bind_add (X Y : Measure Belief) (κ : Kernel Belief Belief) :
    (X + Y).bind κ = X.bind κ + Y.bind κ :=
  Measure.comp_add (κ := κ)

lemma bind_smul (c : ENNReal) (X : Measure Belief) (κ : Kernel Belief Belief) :
    (c • X).bind κ = c • X.bind κ :=
  Measure.comp_smul (κ := κ) c

lemma bind_mono {X Y : Measure Belief} (h : X ≤ Y) (κ : Kernel Belief Belief) :
    X.bind κ ≤ Y.bind κ := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.bind_apply hs κ.aemeasurable, Measure.bind_apply hs κ.aemeasurable]
  exact lintegral_mono' h le_rfl

lemma bind_sub {X Y : Measure Belief} [IsFiniteMeasure X] (h : Y ≤ X) (κ : Kernel Belief Belief)
    [IsMarkovKernel κ] : (X - Y).bind κ = X.bind κ - Y.bind κ := by
  have hY : IsFiniteMeasure Y := isFiniteMeasure_of_le X h
  conv_rhs => rw [← Measure.sub_add_cancel_of_le h, bind_add]
  rw [Measure.add_sub_cancel]

lemma mass_add (X Y : Measure Belief) [IsFiniteMeasure X] [IsFiniteMeasure Y] :
    mass (X + Y) = mass X + mass Y := by
  simp [mass, measureReal_add_apply]

lemma firstMoment_add (X Y : Measure Belief) [IsFiniteMeasure X] [IsFiniteMeasure Y] :
    firstMoment (X + Y) = firstMoment X + firstMoment Y := by
  unfold firstMoment
  rw [integral_add_measure (integrable_coe X) (integrable_coe Y)]

lemma mass_sub {X Y : Measure Belief} [IsFiniteMeasure X] (h : Y ≤ X) :
    mass (X - Y) = mass X - mass Y := by
  have hY : IsFiniteMeasure Y := isFiniteMeasure_of_le X h
  have : mass X = mass (X - Y) + mass Y := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le h]
    exact mass_add _ _
  linarith

lemma firstMoment_sub {X Y : Measure Belief} [IsFiniteMeasure X] (h : Y ≤ X) :
    firstMoment (X - Y) = firstMoment X - firstMoment Y := by
  have hY : IsFiniteMeasure Y := isFiniteMeasure_of_le X h
  have : firstMoment X = firstMoment (X - Y) + firstMoment Y := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le h]
    exact firstMoment_add _ _
  linarith

lemma mass_smul (c : ENNReal) (hc : c ≠ ⊤) (X : Measure Belief) :
    mass (c • X) = c.toReal * mass X := by
  simp [mass, measureReal_def, ENNReal.toReal_mul]

lemma firstMoment_smul (c : ENNReal) (X : Measure Belief) :
    firstMoment (c • X) = c.toReal * firstMoment X := by
  simp [firstMoment, integral_smul_measure]

lemma mass_dirac (x : Belief) : mass (Measure.dirac x) = 1 := by simp [mass]

lemma firstMoment_dirac (x : Belief) : firstMoment (Measure.dirac x) = x := by
  simp [firstMoment]

/-- `(A + X) - (B + Y) = (A - B) + (X - Y)` for sub-measures. -/
lemma add_sub_add {A B X Y : Measure Belief} [IsFiniteMeasure A] [IsFiniteMeasure X]
    (hB : B ≤ A) (hY : Y ≤ X) : (A + X) - (B + Y) = (A - B) + (X - Y) := by
  have hBf : IsFiniteMeasure B := isFiniteMeasure_of_le A hB
  have hYf : IsFiniteMeasure Y := isFiniteMeasure_of_le X hY
  have : A + X = ((A - B) + (X - Y)) + (B + Y) := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le hB, ← Measure.sub_add_cancel_of_le hY]
    rw [add_add_add_comm]
  rw [this, Measure.add_sub_cancel]

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

/-! ### One-sided closeness of measures (total variation style) -/

/-- `Near A B ε`: `A ≤ B + E` for a finite measure `E` of mass at most `ε`. -/
def Near (A B : Measure Belief) (ε : ℝ) : Prop :=
  ∃ E : Measure Belief, IsFiniteMeasure E ∧ A ≤ B + E ∧ mass E ≤ ε

lemma mass_nonneg'' (X : Measure Belief) : 0 ≤ mass X := measureReal_nonneg

lemma mass_mono {A C : Measure Belief} [IsFiniteMeasure C] (h : A ≤ C) : mass A ≤ mass C := by
  haveI : IsFiniteMeasure A := isFiniteMeasure_of_le C h
  simp only [mass, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top C _) (Measure.le_iff'.1 h _)

lemma firstMoment_mono {A C : Measure Belief} [IsFiniteMeasure C] (h : A ≤ C) :
    firstMoment A ≤ firstMoment C := by
  haveI : IsFiniteMeasure A := isFiniteMeasure_of_le C h
  have : C = (C - A) + A := (Measure.sub_add_cancel_of_le h).symm
  rw [this, firstMoment_add]
  linarith [firstMoment_nonneg (C - A)]

lemma firstMoment_le_mass (A : Measure Belief) [IsFiniteMeasure A] : firstMoment A ≤ mass A := by
  have := fm_le_of_ae_le' (X := A) (c := 1) (Filter.Eventually.of_forall fun x => x.2.2)
  linarith
where
  fm_le_of_ae_le' {X : Measure Belief} [IsFiniteMeasure X] {c : ℝ}
      (h : ∀ᵐ x : Belief ∂X, (x : ℝ) ≤ c) : firstMoment X ≤ c * mass X := by
    unfold firstMoment
    calc ∫ x, (x : ℝ) ∂X ≤ ∫ _x, c ∂X :=
          integral_mono_ae (integrable_coe X) (integrable_const c) h
      _ = c * mass X := by simp [mass, mul_comm]

lemma Near.of_le {A B : Measure Belief} (h : A ≤ B) : Near A B 0 :=
  ⟨0, inferInstance, by simpa using h, by simp [mass]⟩

lemma Near.mono {A B : Measure Belief} {ε δ : ℝ} (h : Near A B ε) (hεδ : ε ≤ δ) : Near A B δ := by
  obtain ⟨E, hE, h1, h2⟩ := h
  exact ⟨E, hE, h1, h2.trans hεδ⟩

lemma Near.trans {A B C : Measure Belief} {ε δ : ℝ} (h1 : Near A B ε) (h2 : Near B C δ) :
    Near A C (ε + δ) := by
  obtain ⟨E, hE, hAB, hm⟩ := h1
  obtain ⟨E', hE', hBC, hm'⟩ := h2
  refine ⟨E' + E, inferInstance, ?_, ?_⟩
  · calc A ≤ B + E := hAB
      _ ≤ C + E' + E := add_le_add hBC le_rfl
      _ = C + (E' + E) := add_assoc _ _ _
  · rw [mass_add]; linarith

lemma Near.mass_le {A B : Measure Belief} [IsFiniteMeasure B] {ε : ℝ} (h : Near A B ε) :
    mass A ≤ mass B + ε := by
  obtain ⟨E, hE, hAB, hm⟩ := h
  have := mass_mono hAB
  rw [mass_add] at this; linarith

lemma Near.fm_le {A B : Measure Belief} [IsFiniteMeasure B] {ε : ℝ} (h : Near A B ε) :
    firstMoment A ≤ firstMoment B + ε := by
  obtain ⟨E, hE, hAB, hm⟩ := h
  have := firstMoment_mono hAB
  rw [firstMoment_add] at this
  linarith [firstMoment_le_mass E]

lemma Near.bind {A B : Measure Belief} {ε : ℝ} (h : Near A B ε) (κ : Kernel Belief Belief)
    [IsMarkovKernel κ] : Near (A.bind κ) (B.bind κ) ε := by
  obtain ⟨E, hE, hAB, hm⟩ := h
  refine ⟨E.bind κ, inferInstance, ?_, by rw [mass_bind]; exact hm⟩
  rw [← bind_add]; exact bind_mono hAB κ

/-- Subtraction: `A - B` is near `A' - B'` if `A` is near `A'` and `B'` is near `B`. -/
lemma Near.sub {A A' B B' : Measure Belief} [IsFiniteMeasure A'] {ε δ : ℝ} (h1 : Near A A' ε)
    (h2 : Near B' B δ) (hB' : B' ≤ A') : Near (A - B) (A' - B') (ε + δ) := by
  obtain ⟨E, hE, hAA, hm⟩ := h1
  obtain ⟨E', hE', hBB, hm'⟩ := h2
  haveI : IsFiniteMeasure B' := isFiniteMeasure_of_le A' hB'
  refine ⟨E + E', inferInstance, ?_, by rw [mass_add]; linarith⟩
  refine Measure.sub_le_of_le_add ?_
  calc A ≤ A' + E := hAA
    _ = (A' - B') + B' + E := by rw [Measure.sub_add_cancel_of_le hB']
    _ ≤ (A' - B') + (B + E') + E := add_le_add (add_le_add le_rfl hBB) le_rfl
    _ = (A' - B') + (E + E') + B := by ac_rfl

/-! ### Cutoffs are antitone in the measure -/

lemma quantSet_subset {X Y : Measure Belief} (h : X ≤ Y) (m : ℝ) :
    quantSet X m ⊆ quantSet Y m := by
  intro x hx
  have h' : X {y : Belief | (y : ℝ) ≤ x} ≤ Y {y : Belief | (y : ℝ) ≤ x} := Measure.le_iff'.1 h _
  exact le_trans hx h'

lemma cutoff_le_of_le {X Y : Measure Belief} [IsFiniteMeasure Y] (h : X ≤ Y) (m : ℝ) :
    cutoff Y m ≤ cutoff X m := by
  haveI : IsFiniteMeasure X := isFiniteMeasure_of_le Y h
  have hmXY : mass X ≤ mass Y := mass_mono h
  rcases le_or_gt m 0 with hm | hm
  · rw [cutoff_of_nonpos hm, cutoff_of_nonpos hm]
  rcases le_or_gt (mass Y) m with hY | hY
  · rw [cutoff_of_ge hm hY, cutoff_of_ge hm (hmXY.trans hY)]
  rcases le_or_gt (mass X) m with hX | hX
  · rw [cutoff_of_ge hm hX]
    linarith [(cutoff_mem_Icc (μ := Y) hm hY).2]
  rw [cutoff_generic hm hY, cutoff_generic hm hX]
  exact csInf_le_csInf (quantSet_bddBelow Y m hm) ⟨1, one_mem_quantSet X m hX.le⟩ (quantSet_subset h m)

/-! ### The key lemma: lower parts are Lipschitz in the measure -/

lemma wd_wd (Y : Measure Belief) {g d : Belief → ℝ} (hg : Measurable g) (hd : Measurable d)
    (hg0 : ∀ x, 0 ≤ g x) : wd (wd Y g) d = wd Y (fun x => g x * d x) := by
  unfold wd
  rw [← withDensity_mul Y hg.ennreal_ofReal hd.ennreal_ofReal]
  congr 1; funext x
  simp [ENNReal.ofReal_mul (hg0 x)]

/-- Generic comparison: densities with `d_A ≤ d_B + d_α` a.e. and `∫ d_B ≤ ∫ d_A`. -/
lemma dens_near (Y : Measure Belief) [IsFiniteMeasure Y] {dA dB dα : Belief → ℝ}
    (mA : Measurable dA) (mB : Measurable dB) (mα : Measurable dα)
    (hA0 : ∀ x, 0 ≤ dA x) (hA1 : ∀ x, dA x ≤ 1) (hB0 : ∀ x, 0 ≤ dB x) (hB1 : ∀ x, dB x ≤ 1)
    (hα0 : ∀ x, 0 ≤ dα x) (hα1 : ∀ x, dα x ≤ 1)
    (hpt : ∀ᵐ x ∂Y, dA x ≤ dB x + dα x) (hint : ∫ x, dB x ∂Y ≤ ∫ x, dA x ∂Y) :
    Near (wd Y dA) (wd Y dB) (mass (wd Y dα)) ∧ Near (wd Y dB) (wd Y dA) (mass (wd Y dα)) := by
  haveI := isFiniteMeasure_wd (μ := Y) hα1
  constructor
  · refine ⟨wd Y dα, inferInstance, ?_, le_rfl⟩
    rw [← wd_add mB hB0 hα0]
    exact withDensity_mono (by
      filter_upwards [hpt] with x hx
      exact ENNReal.ofReal_le_ofReal hx)
  · set dE : Belief → ℝ := fun x => max (dB x - dA x) 0 with hdE
    have mE : Measurable dE := (mB.sub mA).max measurable_const
    have hE0 : ∀ x, 0 ≤ dE x := fun x => le_max_right _ _
    have hE1 : ∀ x, dE x ≤ 1 := fun x => max_le (by linarith [hB1 x, hA0 x]) zero_le_one
    haveI := isFiniteMeasure_wd (μ := Y) hE1
    refine ⟨wd Y dE, inferInstance, ?_, ?_⟩
    · rw [← wd_add mA hA0 hE0]
      exact wd_le_of_le fun x => by simp only [hdE]; linarith [le_max_left (dB x - dA x) 0]
    · rw [mass_wd mE hE0 hE1, mass_wd mα hα0 hα1]
      have iA := integrable_dens (μ := Y) mA hA0 hA1
      have iB := integrable_dens (μ := Y) mB hB0 hB1
      have iα := integrable_dens (μ := Y) mα hα0 hα1
      have iF : Integrable (fun x => max (dA x - dB x) 0) Y :=
        Integrable.of_bound ((mA.sub mB).max measurable_const).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
            exact max_le (by linarith [hA1 x, hB0 x]) zero_le_one)
      have e : ∀ x, dE x = (dB x - dA x) + max (dA x - dB x) 0 := fun x => by
        simp only [hdE]
        rcases le_total (dB x - dA x) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      rw [integral_congr_ae (Filter.Eventually.of_forall e),
        integral_add (f := fun x => dB x - dA x) (g := fun x => max (dA x - dB x) 0) (iB.sub iA) iF,
        integral_sub iB iA]
      have : ∫ x, max (dA x - dB x) 0 ∂Y ≤ ∫ x, dα x ∂Y := by
        refine integral_mono_ae iF iα ?_
        filter_upwards [hpt] with x hx
        exact max_le (by linarith) (hα0 x)
      linarith

lemma mass_lowPart_clamp (μ : Measure Belief) [IsFiniteMeasure μ] (m : ℝ) :
    mass (lowPart μ m) = max 0 (min m (mass μ)) := by
  rcases le_or_gt m 0 with hm | hm
  · have : lowPart μ m = 0 := by
      simp [lowPart, wd, lowDens_of_nonpos (μ := μ) hm]
    rw [this, max_eq_left (min_le_of_left_le hm)]; simp [mass]
  rcases le_or_gt (mass μ) m with hM | hM
  · have : lowPart μ m = μ := by
      have e : lowDens μ m = fun _ => 1 := funext (lowDens_of_ge hm hM)
      rw [lowPart, e, wd_one]
    rw [this, min_eq_right hM, max_eq_right (mass_nonneg'' μ)]
  · rw [mass_lowPart hm.le hM.le, min_eq_left hM.le, max_eq_right hm.le]

lemma lowDens_pt {X Y : Measure Belief} [IsFiniteMeasure Y] (h : X ≤ Y) (m : ℝ) {g : Belief → ℝ}
    (g0 : ∀ x, 0 ≤ g x) (g1 : ∀ x, g x ≤ 1) (x : Belief)
    (hx : ¬((x : ℝ) = cutoff Y m ∧ (x : ℝ) = cutoff X m)) :
    lowDens Y m x ≤ g x * lowDens X m x + (1 - g x) := by
  haveI : IsFiniteMeasure X := isFiniteMeasure_of_le Y h
  have hcut := cutoff_le_of_le h m
  have hX1 : (x : ℝ) < cutoff X m → lowDens X m x = 1 := fun h' => by simp [lowDens, h']
  have hY0 : cutoff Y m < (x : ℝ) → lowDens Y m x = 0 := fun h' => by
    simp [lowDens, not_lt.2 h'.le, h'.ne']
  have hYle := (lowDens_mem (μ := Y) m x).2
  have hB0 : 0 ≤ g x * lowDens X m x := mul_nonneg (g0 x) (lowDens_mem m x).1
  rcases lt_trichotomy (x : ℝ) (cutoff Y m) with hlt | heq | hgt
  · rw [hX1 (lt_of_lt_of_le hlt hcut)]; linarith
  · have : (x : ℝ) < cutoff X m := lt_of_le_of_ne (heq ▸ hcut) (fun h' => hx ⟨heq, h'⟩)
    rw [hX1 this]; linarith
  · rw [hY0 hgt]; linarith [g1 x]

lemma lowPart_near_of_le {X Y : Measure Belief} [IsFiniteMeasure Y] (h : X ≤ Y) (m : ℝ) :
    Near (lowPart Y m) (lowPart X m) (mass Y - mass X) ∧
      Near (lowPart X m) (lowPart Y m) (mass Y - mass X) := by
  haveI : IsFiniteMeasure X := isFiniteMeasure_of_le Y h
  set g := clipDens X Y with hg
  have mg : Measurable g := measurable_clipDens X Y
  have g0 : ∀ x, 0 ≤ g x := fun x => (clipDens_mem X Y x).1
  have g1 : ∀ x, g x ≤ 1 := fun x => (clipDens_mem X Y x).2
  have wg : wd Y g = X := wd_clipDens h
  have hB : lowPart X m = wd Y (fun x => g x * lowDens X m x) := by
    have := wd_wd Y mg (measurable_lowDens X m) g0
    rw [wg] at this
    exact this
  have hα : Y - X = wd Y (fun x => 1 - g x) := by
    have := wd_sub (μ := Y) mg measurable_const g0 g1 g1
    rwa [wd_one, wg] at this
  have hmα : mass (wd Y (fun x => 1 - g x)) = mass Y - mass X := by
    rw [← hα, mass_sub h]
  have mB : Measurable fun x => g x * lowDens X m x := mg.mul (measurable_lowDens _ m)
  have hB0 : ∀ x, 0 ≤ g x * lowDens X m x := fun x => mul_nonneg (g0 x) (lowDens_mem m x).1
  have hB1 : ∀ x, g x * lowDens X m x ≤ 1 := fun x =>
    mul_le_one₀ (g1 x) (lowDens_mem m x).1 (lowDens_mem m x).2
  -- pointwise inequality
  have hpt : ∀ᵐ x ∂Y, lowDens Y m x ≤ g x * lowDens X m x + (1 - g x) := by
    by_cases hp : ∃ p : Belief, (p : ℝ) = cutoff Y m ∧ (p : ℝ) = cutoff X m
    swap
    · exact Filter.Eventually.of_forall fun x =>
        lowDens_pt h m g0 g1 x (fun hx => hp ⟨x, hx⟩)
    obtain ⟨p, hpY, hpX⟩ := hp
    have hne : ∀ x : Belief, x ≠ p → ¬((x : ℝ) = cutoff Y m ∧ (x : ℝ) = cutoff X m) :=
      fun x hxp hx => hxp (Subtype.ext (hx.1.trans hpY.symm))
    by_cases hYp : Y {p} = 0
    · have : ∀ᵐ x ∂Y, x ≠ p := by
        rw [ae_iff]; simpa using hYp
      filter_upwards [this] with x hx
      exact lowDens_pt h m g0 g1 x (hne x hx)
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hxp : x ≠ p
    · exact lowDens_pt h m g0 g1 x (hne x hxp)
    push Not at hxp
    subst hxp
    -- the atom
    have hset : ∀ μ : Measure Belief, μ {y : Belief | (y : ℝ) = (x : ℝ)} = μ {x} := fun μ => by
      congr 1; ext y; simp [Subtype.ext_iff]
    have hXp : X {x} = ENNReal.ofReal (g x) * Y {x} := by
      rw [← wg, wd, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
    have hYpos : 0 < Y.real {x} := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos hYp (measure_ne_top Y _)
    have hXr : X.real {x} = g x * Y.real {x} := by
      simp only [measureReal_def, hXp, ENNReal.toReal_mul, ENNReal.toReal_ofReal (g0 x)]
    -- generic masses
    have hc01 : cutoff X m ≠ -1 ∧ cutoff X m ≠ 2 := by
      constructor <;> intro hc <;> rw [hc] at hpX <;> linarith [x.2.1, x.2.2]
    have hm0 : 0 < m := by
      by_contra hm; push Not at hm; exact hc01.1 (cutoff_of_nonpos hm)
    have hmX : m < mass X := by
      by_contra hm; push Not at hm; exact hc01.2 (cutoff_of_ge hm0 hm)
    have hmY : m < mass Y := lt_of_lt_of_le hmX (mass_mono h)
    have hsetR : ∀ μ : Measure Belief, μ.real {y : Belief | (y : ℝ) = (x : ℝ)} = μ.real {x} :=
      fun μ => by rw [measureReal_def, measureReal_def, hset]
    have hdY : lowDens Y m x = (m - Y.real {y : Belief | (y : ℝ) < (x : ℝ)}) / Y.real {x} := by
      rw [lowDens, if_neg (by rw [← hpY]; exact lt_irrefl _), if_pos hpY, lowFrac, ← hpY,
        hsetR, if_neg hYpos.ne']
    have hdX : lowDens X m x = if X.real {x} = 0 then 0 else
        (m - X.real {y : Belief | (y : ℝ) < (x : ℝ)}) / X.real {x} := by
      rw [lowDens, if_neg (by rw [← hpX]; exact lt_irrefl _), if_pos hpX, lowFrac, ← hpX,
        hsetR]
    have hXle : X.real {y : Belief | (y : ℝ) < (x : ℝ)} ≤ Y.real {y : Belief | (y : ℝ) < (x : ℝ)} := by
      simp only [measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top Y _) (Measure.le_iff'.1 h _)
    have hXle' : X.real {x} ≤ Y.real {x} := by
      simp only [measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top Y _) (Measure.le_iff'.1 h _)
    by_cases hX0 : X.real {x} = 0
    · have hg0 : g x = 0 := by
        rw [hX0] at hXr
        rcases mul_eq_zero.1 hXr.symm with h' | h'
        · exact h'
        · exact absurd h' hYpos.ne'
      rw [hg0]; simp only [zero_mul, zero_add, sub_zero]
      exact (lowDens_mem (μ := Y) m x).2
    · rw [hdY, hdX, if_neg hX0, hXr]
      have hgx : 0 < g x := by
        rcases (g0 x).lt_or_eq with h' | h'
        · exact h'
        · rw [← h', zero_mul] at hXr; exact absurd hXr hX0
      rw [div_le_iff₀ hYpos]
      field_simp
      nlinarith
  have hint : ∫ x, g x * lowDens X m x ∂Y ≤ ∫ x, lowDens Y m x ∂Y := by
    rw [← mass_wd mB hB0 hB1, ← hB, ← mass_wd (measurable_lowDens Y m)
      (fun x => (lowDens_mem m x).1) (fun x => (lowDens_mem m x).2), ← lowPart,
      mass_lowPart_clamp, mass_lowPart_clamp]
    exact max_le_max le_rfl (min_le_min le_rfl (mass_mono h))
  have := dens_near (dα := fun x => 1 - g x) Y (measurable_lowDens Y m) mB
    (measurable_const.sub mg)
    (fun x => (lowDens_mem m x).1) (fun x => (lowDens_mem m x).2) hB0 hB1
    (fun x => by linarith [g1 x]) (fun x => by linarith [g0 x]) hpt hint
  rw [← lowPart, ← hB, hmα] at this
  exact this

/-- Lower parts of nearby measures are near. -/
lemma lowPart_near {μ μ' : Measure Belief} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {ε : ℝ}
    (h1 : Near μ μ' ε) (h2 : Near μ' μ ε) (m : ℝ) :
    Near (lowPart μ m) (lowPart μ' m) (3 * ε) := by
  obtain ⟨E, hE, hle, hmE⟩ := h2
  have hY1 : μ ≤ μ + E := Measure.le_add_right le_rfl
  have k1 := (lowPart_near_of_le hY1 m).2
  have k2 := (lowPart_near_of_le hle m).1
  have hm1 := h1.mass_le
  rw [mass_add] at k1 k2
  have := k1.trans k2
  refine this.mono ?_
  linarith

lemma lowPart_near_m (μ : Measure Belief) [IsFiniteMeasure μ] (m m' : ℝ) :
    Near (lowPart μ m) (lowPart μ m') |m - m'| := by
  haveI := isFiniteMeasure_lowPart (μ := μ) m
  haveI := isFiniteMeasure_lowPart (μ := μ) m'
  rcases le_total m m' with h | h
  · exact (Near.of_le (lowPart_mono h)).mono (abs_nonneg _)
  · refine ⟨lowPart μ m - lowPart μ m', inferInstance, ?_, ?_⟩
    · rw [add_comm, Measure.sub_add_cancel_of_le (lowPart_mono h)]
    · rw [mass_sub (lowPart_mono h), mass_lowPart_clamp, mass_lowPart_clamp,
        abs_of_nonneg (by linarith)]
      have : ∀ a b c : ℝ, b ≤ a → max 0 (min a c) - max 0 (min b c) ≤ a - b := by
        intro a b c hab
        have h0 : min a c ≤ min b c + (a - b) := by
          rcases le_total b c with h2 | h2
          · rw [min_eq_left h2]; linarith [min_le_left a c]
          · rw [min_eq_right h2]; linarith [min_le_right a c]
        have : max 0 (min a c) ≤ max 0 (min b c) + (a - b) :=
          max_le (by linarith [le_max_left 0 (min b c)])
            (by linarith [le_max_right 0 (min b c)])
        linarith
      exact this m m' (mass μ) h

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

/-- The point `0 ∈ [0, 1]`. -/
abbrev b0 : Belief := ⟨0, le_refl 0, zero_le_one⟩

/-- The chain order: the preorder on finite measures generated by
(i) sub-measures `X ≤ Y`, (ii) mean-preserving spreads of a part, `A + X ⪯ A + κ ∘ X`,
(iii) moving mass sitting at `0` to an arbitrary measure of the same mass. -/
inductive ChainLE : Measure Belief → Measure Belief → Prop
  | refl (μ : Measure Belief) : IsFiniteMeasure μ → ChainLE μ μ
  | trans {μ ν ρ : Measure Belief} : ChainLE μ ν → ChainLE ν ρ → ChainLE μ ρ
  | sub {μ ν : Measure Belief} : IsFiniteMeasure ν → μ ≤ ν → ChainLE μ ν
  | mps (A X : Measure Belief) (κ : Kernel Belief Belief) : IsFiniteMeasure A →
      IsFiniteMeasure X → IsProbKernel κ → ChainLE (A + X) (A + X.bind κ)
  | zeroUp (A C : Measure Belief) : IsFiniteMeasure A → IsFiniteMeasure C →
      ChainLE (A + C Set.univ • Measure.dirac b0) (A + C)

lemma ChainLE.finite {μ ν : Measure Belief} (h : ChainLE μ ν) :
    IsFiniteMeasure μ ∧ IsFiniteMeasure ν := by
  induction h with
  | refl μ hμ => exact ⟨hμ, hμ⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sub hν hle => exact ⟨isFiniteMeasure_of_le _ hle, hν⟩
  | mps A X κ hA hX hκ =>
    haveI := hκ.1
    exact ⟨inferInstance, inferInstance⟩
  | zeroUp A C hA hC =>
    haveI : IsFiniteMeasure (C Set.univ • Measure.dirac b0) :=
      ⟨by simp [measure_lt_top]⟩
    exact ⟨inferInstance, inferInstance⟩

/-! ### Riesz decomposition -/

lemma riesz {A B ν : Measure Belief} [IsFiniteMeasure A] [IsFiniteMeasure B] (h : ν ≤ A + B) :
    ∃ νA νB, νA ≤ A ∧ νB ≤ B ∧ ν = νA + νB := by
  refine ⟨wd A (clipDens ν (A + B)), wd B (clipDens ν (A + B)),
    wd_le fun x => (clipDens_mem _ _ x).2, wd_le fun x => (clipDens_mem _ _ x).2, ?_⟩
  conv_lhs => rw [← wd_clipDens h]
  unfold wd
  rw [withDensity_add_measure]

/-- A sub-measure of `c δ_x` is a multiple of `δ_x`. -/
lemma le_smul_dirac {ν : Measure Belief} {c : ENNReal} {x : Belief}
    (h : ν ≤ c • Measure.dirac x) : ν = ν Set.univ • Measure.dirac x := by
  have h0 : ν {x}ᶜ = 0 := by
    refine le_antisymm ?_ zero_le
    calc ν {x}ᶜ ≤ (c • Measure.dirac x) {x}ᶜ := Measure.le_iff'.1 h _
      _ = 0 := by simp
  have : ν = ν.restrict {x} := (Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; convert h0 using 2; rfl)).symm
  rw [this, Measure.restrict_singleton]
  simp

/-- A probability measure on `[0, 1]` with mean `0` is `δ_0`. -/
lemma probKernel_zero {κ : Kernel Belief Belief} (hκ : IsProbKernel κ) : κ b0 = Measure.dirac b0 := by
  haveI := hκ.1
  have hmean : ∫ y, (y : ℝ) ∂(κ b0) = 0 := hκ.2 b0
  have hae : ∀ᵐ y : Belief ∂(κ b0), (y : ℝ) = 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun y => y.2.1) (integrable_coe (κ b0))).1 hmean
    filter_upwards [this] with y hy using hy
  have hae' : ∀ᵐ y : Belief ∂(κ b0), y ∈ ({b0} : Set Belief) := by
    filter_upwards [hae] with y hy
    exact Subtype.ext hy
  have : κ b0 = (κ b0).restrict {b0} := (Measure.restrict_eq_self_of_ae_mem hae').symm
  rw [this, Measure.restrict_singleton]
  have h1 : κ b0 {b0} = 1 := by
    rw [← measure_univ (μ := κ b0)]
    refine measure_congr ?_
    filter_upwards [hae'] with y hy
    exact propext (iff_of_true hy trivial)
  rw [h1, one_smul]


lemma fin_smul (C : Measure Belief) [IsFiniteMeasure C] {r : ENNReal} (hr : r ≠ ⊤) :
    IsFiniteMeasure (r • C) :=
  ⟨by simp [ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hr) (measure_lt_top C _)]⟩

lemma smul_sub_smul (C : Measure Belief) [IsFiniteMeasure C] {r s : ENNReal} (hrs : r ≤ s)
    (hs : s ≠ ⊤) : s • C - r • C = (s - r) • C := by
  have hr : r ≠ ⊤ := ne_top_of_le_ne_top hs hrs
  haveI := fin_smul C hr
  have : s • C = (s - r) • C + r • C := by
    rw [← add_smul, tsub_add_cancel_of_le hrs]
  rw [this, Measure.add_sub_cancel]

/-! ### Transport of feasible sub-measures along the chain order -/

theorem chain_transport {a b : Measure Belief} (h : ChainLE a b) :
    ∀ φ : Measure Belief, φ ≤ a → ∃ ψ : Measure Belief, ψ ≤ b ∧ mass ψ = mass φ ∧
      firstMoment φ ≤ firstMoment ψ ∧ ChainLE (a - φ) (b - ψ) := by
  induction h with
  | refl μ hμ =>
    intro φ hφ
    exact ⟨φ, hφ, rfl, le_rfl, ChainLE.refl _ inferInstance⟩
  | trans _ _ ih1 ih2 =>
    intro φ hφ
    obtain ⟨ψ1, h1, hm1, hf1, hc1⟩ := ih1 φ hφ
    obtain ⟨ψ2, h2, hm2, hf2, hc2⟩ := ih2 ψ1 h1
    exact ⟨ψ2, h2, hm2.trans hm1, hf1.trans hf2, hc1.trans hc2⟩
  | @sub μ ν hν hle =>
    intro φ hφ
    refine ⟨φ, hφ.trans hle, rfl, le_rfl, ChainLE.sub inferInstance ?_⟩
    haveI : IsFiniteMeasure φ := isFiniteMeasure_of_le ν (hφ.trans hle)
    refine Measure.sub_le_of_le_add ?_
    rw [Measure.sub_add_cancel_of_le (hφ.trans hle)]
    exact hle
  | mps A X κ hA hX hκ =>
    intro φ hφ
    haveI := hκ.1
    obtain ⟨φA, φX, hφA, hφX, rfl⟩ := riesz hφ
    haveI : IsFiniteMeasure φA := isFiniteMeasure_of_le A hφA
    haveI : IsFiniteMeasure φX := isFiniteMeasure_of_le X hφX
    refine ⟨φA + φX.bind κ, add_le_add hφA (bind_mono hφX κ), ?_, ?_, ?_⟩
    · rw [mass_add, mass_add, mass_bind]
    · rw [firstMoment_add, firstMoment_add, firstMoment_bind _ hκ]
    · rw [add_sub_add hφA hφX, add_sub_add hφA (bind_mono hφX κ), ← bind_sub hφX]
      exact ChainLE.mps _ _ κ inferInstance inferInstance hκ
  | zeroUp A C hA hC =>
    intro φ hφ
    set c := C Set.univ with hc
    have hcT : c ≠ ⊤ := measure_ne_top C _
    haveI := fin_smul (Measure.dirac b0) hcT
    obtain ⟨φA, φ0, hφA, hφ0, rfl⟩ := riesz hφ
    haveI : IsFiniteMeasure φA := isFiniteMeasure_of_le A hφA
    set d := φ0 Set.univ with hd
    have hφ0d : φ0 = d • Measure.dirac b0 := le_smul_dirac hφ0
    have hdc : d ≤ c := by
      have := Measure.le_iff'.1 hφ0 Set.univ
      simpa using this
    set r := d / c with hr
    have hr1 : r ≤ 1 := ENNReal.div_le_of_le_mul (by simpa using hdc)
    have hrT : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hr1
    have hrc : r * c = d := by
      by_cases hc0 : c = 0
      · have : d = 0 := le_antisymm (hc0 ▸ hdc) zero_le
        rw [hc0, this, mul_zero]
      · exact ENNReal.div_mul_cancel hc0 hcT
    haveI := fin_smul C hrT
    haveI : IsFiniteMeasure φ0 := isFiniteMeasure_of_le _ hφ0
    have hrC : r • C ≤ C := by
      refine Measure.le_iff'.2 fun s => ?_
      simp only [Measure.smul_apply, smul_eq_mul]
      calc r * C s ≤ 1 * C s := mul_le_mul_left hr1 _
        _ = C s := one_mul _
    refine ⟨φA + r • C, add_le_add hφA hrC, ?_, ?_, ?_⟩
    · rw [mass_add, mass_add, mass_smul _ hrT, hφ0d, mass_smul _ (ne_top_of_le_ne_top hcT hdc),
        mass_dirac, mul_one]
      congr 1
      simp only [mass, measureReal_def]
      rw [← hc, ← ENNReal.toReal_mul, hrc]
    · rw [firstMoment_add, firstMoment_add, firstMoment_smul, hφ0d, firstMoment_smul,
        firstMoment_dirac]
      simp only [mul_zero, add_zero]
      exact le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg (firstMoment_nonneg C))
    · rw [add_sub_add hφA hφ0, add_sub_add hφA hrC]
      have e1 : C - r • C = (1 - r) • C := by
        have := smul_sub_smul C hr1 ENNReal.one_ne_top
        rwa [one_smul] at this
      have e2 : c • Measure.dirac b0 - φ0 = ((1 - r) • C) Set.univ • Measure.dirac b0 := by
        rw [hφ0d, smul_sub_smul _ hdc hcT, Measure.smul_apply, smul_eq_mul, ENNReal.sub_mul
          (fun _ _ => hcT), one_mul, hrc]
      rw [e1, e2]
      exact ChainLE.zeroUp _ _ inferInstance (fin_smul C (by simp))

/-! ### Blackwell order preserving kernels preserve the chain order -/

lemma isProbKernel_id : IsProbKernel (Kernel.id : Kernel Belief Belief) :=
  ⟨inferInstance, fun x => by simp [Kernel.id_apply]⟩

lemma blackwell_scale {σ : Kernel Belief Belief} (hσ : IsProbKernel σ)
    (hB : IsBlackwellPreserving σ) (X : Measure Belief) [IsFiniteMeasure X]
    {κ : Kernel Belief Belief} (hκ : IsProbKernel κ) :
    ∃ κ', IsProbKernel κ' ∧ (X.bind σ).bind κ' = (X.bind κ).bind σ := by
  haveI := hσ.1
  haveI := hκ.1
  by_cases hX : X = 0
  · subst hX
    refine ⟨Kernel.id, isProbKernel_id, ?_⟩
    simp [Measure.bind]
  · set c := X Set.univ
    have hc0 : c ≠ 0 := by simpa [c] using hX
    have hcT : c ≠ ⊤ := measure_ne_top X _
    obtain ⟨X₀, hX₀⟩ : ∃ X₀, X₀ = c⁻¹ • X := ⟨_, rfl⟩
    haveI : IsProbabilityMeasure X₀ := ⟨by
      simp [hX₀, ENNReal.inv_mul_cancel hc0 hcT, c]⟩
    haveI : IsProbabilityMeasure (X₀.bind κ) := ⟨by rw [bind_apply_univ]; exact measure_univ⟩
    obtain ⟨κ', hκ', h'⟩ := hB X₀ (X₀.bind κ) inferInstance inferInstance ⟨κ, hκ, rfl⟩
    refine ⟨κ', hκ', ?_⟩
    have hX' : X = c • X₀ := by
      simp [hX₀, smul_smul, ENNReal.mul_inv_cancel hc0 hcT]
    clear_value c
    subst hX'
    rw [bind_smul, bind_smul, bind_smul, bind_smul, h']

theorem chain_bind {σ : Kernel Belief Belief} (hσ : IsProbKernel σ)
    (hB : IsBlackwellPreserving σ) {a b : Measure Belief} (h : ChainLE a b) :
    ChainLE (a.bind σ) (b.bind σ) := by
  haveI := hσ.1
  induction h with
  | refl μ hμ => exact ChainLE.refl _ inferInstance
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | @sub μ ν hν hle => exact ChainLE.sub inferInstance (bind_mono hle σ)
  | mps A X κ hA hX hκ =>
    haveI := hκ.1
    obtain ⟨κ', hκ', h'⟩ := blackwell_scale hσ hB X hκ
    rw [bind_add, bind_add, ← h']
    exact ChainLE.mps _ _ κ' inferInstance inferInstance hκ'
  | zeroUp A C hA hC =>
    rw [bind_add, bind_add, bind_smul, Measure.dirac_bind σ.measurable, probKernel_zero hσ]
    have := ChainLE.zeroUp (A.bind σ) (C.bind σ) inferInstance inferInstance
    rwa [bind_apply_univ] at this

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

/-! ### Small facts about masses, moments and normalization -/

lemma eq_zero_of_mass_eq_zero {X : Measure Belief} [IsFiniteMeasure X] (h : mass X = 0) :
    X = 0 := by
  have : X Set.univ = 0 := by
    simp only [mass, measureReal_def] at h
    rcases (ENNReal.toReal_eq_zero_iff _).1 h with h | h
    · exact h
    · exact absurd h (measure_ne_top X _)
  exact Measure.measure_univ_eq_zero.1 this

lemma mass_nonneg' (X : Measure Belief) : 0 ≤ mass X := measureReal_nonneg

lemma mass_pos_of_ne_zero {X : Measure Belief} [IsFiniteMeasure X] (h : X ≠ 0) : 0 < mass X := by
  rcases (mass_nonneg' X).lt_or_eq with h' | h'
  · exact h'
  · exact absurd (eq_zero_of_mass_eq_zero h'.symm) h

lemma univ_eq_of_mass_eq {X Y : Measure Belief} [IsFiniteMeasure X] [IsFiniteMeasure Y]
    (h : mass X = mass Y) : X Set.univ = Y Set.univ := by
  simp only [mass, measureReal_def] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top X _) (measure_ne_top Y _)).1 h

lemma ofReal_mass (X : Measure Belief) [IsFiniteMeasure X] :
    ENNReal.ofReal (mass X) = X Set.univ := by
  simp [mass, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top X _)]

lemma fm_le_of_ae_le {X : Measure Belief} [IsFiniteMeasure X] {c : ℝ}
    (h : ∀ᵐ x : Belief ∂X, (x : ℝ) ≤ c) : firstMoment X ≤ c * mass X := by
  unfold firstMoment
  calc ∫ x, (x : ℝ) ∂X ≤ ∫ _x, c ∂X := integral_mono_ae (integrable_coe X) (integrable_const c) h
    _ = c * mass X := by simp [mass, mul_comm]

lemma fm_ge_of_ae_ge {X : Measure Belief} [IsFiniteMeasure X] {c : ℝ}
    (h : ∀ᵐ x : Belief ∂X, c ≤ (x : ℝ)) : c * mass X ≤ firstMoment X := by
  unfold firstMoment
  calc c * mass X = ∫ _x, c ∂X := by simp [mass, mul_comm]
    _ ≤ ∫ x, (x : ℝ) ∂X := integral_mono_ae (integrable_const c) (integrable_coe X) h

/-- If `X` lives on `[a, 1]` and has mean at most `a`, it lives on `{a}`. -/
lemma ae_le_of_fm_le {X : Measure Belief} [IsFiniteMeasure X] {a : ℝ}
    (h : ∀ᵐ x : Belief ∂X, a ≤ (x : ℝ)) (hF : firstMoment X ≤ a * mass X) : ∀ᵐ x : Belief ∂X, (x : ℝ) ≤ a := by
  have hint : Integrable (fun x : Belief => (x : ℝ) - a) X := (integrable_coe X).sub (integrable_const a)
  have h0 : 0 ≤ᵐ[X] fun x : Belief => (x : ℝ) - a := by
    filter_upwards [h] with x hx
    simp only [Pi.zero_apply]; linarith
  have hI : ∫ x, ((x : ℝ) - a) ∂X = 0 := by
    rw [integral_sub (integrable_coe X) (integrable_const a)]
    have : ∫ _x : Belief, a ∂X = a * mass X := by simp [mass, mul_comm]
    rw [this]
    have h1 := fm_ge_of_ae_ge h
    unfold firstMoment at hF h1
    linarith
  have := (integral_eq_zero_iff_of_nonneg_ae h0 hint).1 hI
  filter_upwards [this] with x hx
  simp only [Pi.zero_apply] at hx
  linarith

lemma eq_smul_dirac_of_ae {X : Measure Belief} {x : Belief} (h : ∀ᵐ y ∂X, y = x) :
    X = X Set.univ • Measure.dirac x := by
  have hae : ∀ᵐ y ∂X, y ∈ ({x} : Set Belief) := h
  have h1 : X = X.restrict {x} := (Measure.restrict_eq_self_of_ae_mem hae).symm
  have h2 : X {x} = X Set.univ := by
    refine measure_congr ?_
    filter_upwards [hae] with y hy
    exact propext (iff_of_true hy trivial)
  conv_lhs => rw [h1]
  rw [Measure.restrict_singleton, h2]

/-- Normalization of a finite measure. -/
noncomputable def nrm (Y : Measure Belief) : Measure Belief := (Y Set.univ)⁻¹ • Y

lemma nrm_prob (Y : Measure Belief) [IsFiniteMeasure Y] (hY : Y ≠ 0) :
    IsProbabilityMeasure (nrm Y) := by
  have hc0 : Y Set.univ ≠ 0 := by simpa using hY
  exact ⟨by simp [nrm, ENNReal.inv_mul_cancel hc0 (measure_ne_top Y _)]⟩

lemma fm_nrm (Y : Measure Belief) : firstMoment (nrm Y) = firstMoment Y / mass Y := by
  rw [nrm, firstMoment_smul, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

lemma ofReal_mass_smul_nrm (Y : Measure Belief) [IsFiniteMeasure Y] :
    ENNReal.ofReal (mass Y) • nrm Y = Y := by
  rw [ofReal_mass, nrm, smul_smul]
  by_cases hY : Y = 0
  · simp [hY]
  · have hc0 : Y Set.univ ≠ 0 := by simpa using hY
    rw [ENNReal.mul_inv_cancel hc0 (measure_ne_top Y _), one_smul]

lemma ae_of_smul {X : Measure Belief} {c : ENNReal} {p : Belief → Prop} (h : ∀ᵐ x : Belief ∂X, p x) :
    ∀ᵐ x ∂(c • X), p x :=
  Measure.ae_smul_measure h c

/-! ### Combinations of two probability measures and a Dirac mass -/

lemma ofReal_ne_top' (c : ℝ) : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top

lemma fin_comb (P Q : Measure Belief) [IsFiniteMeasure P] [IsFiniteMeasure Q] (c1 c2 c3 : ℝ)
    (x : Belief) : IsFiniteMeasure (ENNReal.ofReal c1 • P + ENNReal.ofReal c2 • Q +
      ENNReal.ofReal c3 • Measure.dirac x) := by
  haveI := fin_smul P (ofReal_ne_top' c1)
  haveI := fin_smul Q (ofReal_ne_top' c2)
  haveI := fin_smul (Measure.dirac x) (ofReal_ne_top' c3)
  infer_instance

lemma univ_comb (P Q : Measure Belief) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {c1 c2 c3 : ℝ} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (x : Belief) :
    (ENNReal.ofReal c1 • P + ENNReal.ofReal c2 • Q + ENNReal.ofReal c3 • Measure.dirac x)
      Set.univ = ENNReal.ofReal (c1 + c2 + c3) := by
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.ofReal_add (by linarith) h3, ENNReal.ofReal_add h1 h2]

lemma fm_comb (P Q : Measure Belief) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {c1 c2 c3 : ℝ} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (x : Belief) :
    firstMoment (ENNReal.ofReal c1 • P + ENNReal.ofReal c2 • Q +
      ENNReal.ofReal c3 • Measure.dirac x) =
      c1 * firstMoment P + c2 * firstMoment Q + c3 * x := by
  haveI := fin_smul P (ofReal_ne_top' c1)
  haveI := fin_smul Q (ofReal_ne_top' c2)
  haveI := fin_smul (Measure.dirac x) (ofReal_ne_top' c3)
  rw [firstMoment_add, firstMoment_add, firstMoment_smul, firstMoment_smul, firstMoment_smul,
    firstMoment_dirac, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2,
    ENNReal.toReal_ofReal h3]

/-! ### The spread kernel -/

/-- The interval `[p, q]` as a subset of `[0, 1]`. -/
def spS (p q : ℝ) : Set Belief := {x | p ≤ (x : ℝ) ∧ (x : ℝ) ≤ q}

lemma measurableSet_spS (p q : ℝ) : MeasurableSet (spS p q) :=
  (measurableSet_le measurable_const measurable_subtype_coe).inter
    (measurableSet_le measurable_subtype_coe measurable_const)

noncomputable def spW1 (p q : ℝ) : Belief → ℝ :=
  (spS p q).indicator fun x => (q - (x : ℝ)) / (q - p)

noncomputable def spW2 (p q : ℝ) : Belief → ℝ :=
  (spS p q).indicator fun x => ((x : ℝ) - p) / (q - p)

noncomputable def spW3 (p q : ℝ) : Belief → ℝ := (spS p q)ᶜ.indicator fun _ => 1

lemma measurable_spW1 (p q : ℝ) : Measurable (spW1 p q) :=
  ((measurable_const.sub measurable_subtype_coe).div_const _).indicator (measurableSet_spS p q)

lemma measurable_spW2 (p q : ℝ) : Measurable (spW2 p q) :=
  ((measurable_subtype_coe.sub measurable_const).div_const _).indicator (measurableSet_spS p q)

lemma measurable_spW3 (p q : ℝ) : Measurable (spW3 p q) :=
  measurable_const.indicator (measurableSet_spS p q).compl

noncomputable def spreadFun (P Q : Measure Belief) (p q : ℝ) (x : Belief) : Measure Belief :=
  ENNReal.ofReal (spW1 p q x) • P + ENNReal.ofReal (spW2 p q x) • Q +
    ENNReal.ofReal (spW3 p q x) • Measure.dirac x

/-- The spread kernel: a point `x ∈ [p, q]` is split between `P` (mean `p`) and `Q` (mean `q`)
with mean `x`; points outside `[p, q]` stay put. -/
noncomputable def spreadK (P Q : Measure Belief) (p q : ℝ) : Kernel Belief Belief where
  toFun := spreadFun P Q p q
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [spreadFun, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    refine (((measurable_spW1 p q).ennreal_ofReal.mul_const _).add
      ((measurable_spW2 p q).ennreal_ofReal.mul_const _)).add ?_
    exact (measurable_spW3 p q).ennreal_ofReal.mul
      ((Measure.measurable_coe hs).comp Measure.measurable_dirac)

lemma spreadK_apply (P Q : Measure Belief) (p q : ℝ) (x : Belief) :
    spreadK P Q p q x = spreadFun P Q p q x := rfl

lemma spW_in {p q : ℝ} {x : Belief} (hx : x ∈ spS p q) :
    spW1 p q x = (q - x) / (q - p) ∧ spW2 p q x = (x - p) / (q - p) ∧ spW3 p q x = 0 := by
  simp [spW1, spW2, spW3, hx]

lemma spW_out {p q : ℝ} {x : Belief} (hx : x ∉ spS p q) :
    spW1 p q x = 0 ∧ spW2 p q x = 0 ∧ spW3 p q x = 1 := by
  simp [spW1, spW2, spW3, hx]

theorem spreadK_prob (P Q : Measure Belief) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p q : ℝ} (hp : firstMoment P = p) (hq : firstMoment Q = q) (hpq : p < q) :
    IsProbKernel (spreadK P Q p q) := by
  have hqp : 0 < q - p := sub_pos.2 hpq
  have key : ∀ x : Belief, IsProbabilityMeasure (spreadK P Q p q x) ∧
      ∫ y, (y : ℝ) ∂(spreadK P Q p q x) = x := by
    intro x
    rw [spreadK_apply, spreadFun]
    by_cases hx : x ∈ spS p q
    · obtain ⟨e1, e2, e3⟩ := spW_in hx
      have hx' : p ≤ (x : ℝ) ∧ (x : ℝ) ≤ q := hx
      have h1 : 0 ≤ (q - x) / (q - p) := div_nonneg (by linarith) hqp.le
      have h2 : 0 ≤ ((x : ℝ) - p) / (q - p) := div_nonneg (by linarith) hqp.le
      rw [e1, e2, e3]
      refine ⟨⟨?_⟩, ?_⟩
      · rw [univ_comb P Q h1 h2 le_rfl]
        rw [show (q - x) / (q - p) + ((x : ℝ) - p) / (q - p) + 0 = 1 by
          field_simp; ring]
        simp
      · have := fm_comb P Q h1 h2 (le_refl (0 : ℝ)) x
        unfold firstMoment at this hp hq
        rw [this, hp, hq]
        field_simp; ring
    · obtain ⟨e1, e2, e3⟩ := spW_out hx
      rw [e1, e2, e3]
      refine ⟨⟨?_⟩, ?_⟩
      · rw [univ_comb P Q le_rfl le_rfl zero_le_one]; simp
      · have := fm_comb P Q (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) zero_le_one x
        unfold firstMoment at this
        rw [this]; ring
  exact ⟨⟨fun x => (key x).1⟩, fun x => (key x).2⟩

theorem spreadK_bind (P Q : Measure Belief) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p q : ℝ} (hpq : p < q) (X : Measure Belief) [IsFiniteMeasure X]
    (hX : ∀ᵐ x : Belief ∂X, p ≤ (x : ℝ) ∧ (x : ℝ) ≤ q) :
    X.bind (spreadK P Q p q) =
      ENNReal.ofReal ((q * mass X - firstMoment X) / (q - p)) • P +
      ENNReal.ofReal ((firstMoment X - p * mass X) / (q - p)) • Q := by
  have hqp : 0 < q - p := sub_pos.2 hpq
  have hXS : ∀ᵐ x : Belief ∂X, x ∈ spS p q := hX
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  simp only [spreadK_apply, spreadFun, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have hcongr : ∀ᵐ x : Belief ∂X, ENNReal.ofReal (spW1 p q x) * P s + ENNReal.ofReal (spW2 p q x) * Q s +
      ENNReal.ofReal (spW3 p q x) * Measure.dirac x s =
      ENNReal.ofReal ((q - x) / (q - p)) * P s + ENNReal.ofReal (((x : ℝ) - p) / (q - p)) * Q s := by
    filter_upwards [hXS] with x hx
    obtain ⟨e1, e2, e3⟩ := spW_in hx
    rw [e1, e2, e3]; simp
  rw [lintegral_congr_ae hcongr]
  have m1 : Measurable fun x : Belief => (q - (x : ℝ)) / (q - p) :=
    (measurable_const.sub measurable_subtype_coe).div_const _
  have m2 : Measurable fun x : Belief => ((x : ℝ) - p) / (q - p) :=
    (measurable_subtype_coe.sub measurable_const).div_const _
  rw [lintegral_add_left (m1.ennreal_ofReal.mul_const _), lintegral_mul_const _ m1.ennreal_ofReal,
    lintegral_mul_const _ m2.ennreal_ofReal]
  have i1 : Integrable (fun x : Belief => (q - (x : ℝ)) / (q - p)) X :=
    ((integrable_const q).sub (integrable_coe X)).div_const _
  have i2 : Integrable (fun x : Belief => ((x : ℝ) - p) / (q - p)) X :=
    ((integrable_coe X).sub (integrable_const p)).div_const _
  have n1 : 0 ≤ᵐ[X] fun x : Belief => (q - (x : ℝ)) / (q - p) := by
    filter_upwards [hX] with x hx
    exact div_nonneg (by linarith [hx.2]) hqp.le
  have n2 : 0 ≤ᵐ[X] fun x : Belief => ((x : ℝ) - p) / (q - p) := by
    filter_upwards [hX] with x hx
    exact div_nonneg (by linarith [hx.1]) hqp.le
  rw [← ofReal_integral_eq_lintegral_ofReal i1 n1, ← ofReal_integral_eq_lintegral_ofReal i2 n2]
  have j1 : ∫ x, (q - (x : ℝ)) / (q - p) ∂X = (q * mass X - firstMoment X) / (q - p) := by
    rw [integral_div, integral_sub (integrable_const q) (integrable_coe X)]
    simp [mass, firstMoment, mul_comm]
  have j2 : ∫ x, ((x : ℝ) - p) / (q - p) ∂X = (firstMoment X - p * mass X) / (q - p) := by
    rw [integral_div, integral_sub (integrable_coe X) (integrable_const p)]
    simp [mass, firstMoment, mul_comm]
  rw [j1, j2]

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

/-! ### Basic facts about the greedy mass `g(μ)` -/

section
variable {l : ℝ} {μ : Measure Belief} [IsFiniteMeasure μ]

lemma isIC_zero (l : ℝ) : IsIC l (0 : Measure Belief) := by
  simp [IsIC, mass, firstMoment]

lemma gm_set_bdd : BddAbove {m | ∃ ν : Measure Belief, ν ≤ μ ∧ IsIC l ν ∧ mass ν = m} :=
  ⟨mass μ, by rintro _ ⟨ν, h, -, rfl⟩; exact mass_mono h⟩

lemma gm_set_ne : {m | ∃ ν : Measure Belief, ν ≤ μ ∧ IsIC l ν ∧ mass ν = m}.Nonempty :=
  ⟨0, 0, Measure.zero_le _, isIC_zero l, by simp [mass]⟩

lemma le_gm {ν : Measure Belief} (h : ν ≤ μ) (hIC : IsIC l ν) : mass ν ≤ greedyMass l μ :=
  le_csSup gm_set_bdd ⟨ν, h, hIC, rfl⟩

lemma gm_nonneg : 0 ≤ greedyMass l μ := by
  have := le_gm (l := l) (μ := μ) (ν := 0) (Measure.zero_le _) (isIC_zero l)
  simpa [mass] using this

lemma gm_le_of_forall {c : ℝ} (h : ∀ ν, ν ≤ μ → IsIC l ν → mass ν ≤ c) : greedyMass l μ ≤ c :=
  csSup_le gm_set_ne (by rintro _ ⟨ν, hν, hI, rfl⟩; exact h ν hν hI)

lemma gm_le_mass : greedyMass l μ ≤ mass μ :=
  gm_le_of_forall fun _ h _ => mass_mono h

lemma gm_eq_of_greedy {ν : Measure Belief} (h : IsGreedyMeasure l μ ν) :
    greedyMass l μ = mass ν :=
  le_antisymm (gm_le_of_forall h.2.2.1) (le_gm h.1 h.2.1)

end

/-! ### Weak duality -/

/-- The potential `Φ_c(ρ) = ∫ (1 + c (x − l))⁺ dρ`, as an extended nonnegative real. -/
noncomputable def phiE (l c : ℝ) (ρ : Measure Belief) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (1 + c * ((x : ℝ) - l)) ∂ρ

lemma measurable_phiFun (l c : ℝ) :
    Measurable fun x : Belief => ENNReal.ofReal (1 + c * ((x : ℝ) - l)) :=
  ((measurable_const.add (measurable_const.mul
    (measurable_subtype_coe.sub measurable_const)))).ennreal_ofReal

lemma integrable_affine (X : Measure Belief) [IsFiniteMeasure X] (c l : ℝ) :
    Integrable (fun x : Belief => 1 + c * ((x : ℝ) - l)) X :=
  (integrable_const 1).add (((integrable_coe X).sub (integrable_const l)).const_mul c)

lemma integral_affine (X : Measure Belief) [IsFiniteMeasure X] (c l : ℝ) :
    ∫ x, (1 + c * ((x : ℝ) - l)) ∂X = mass X + c * (firstMoment X - l * mass X) := by
  have e : (fun x : Belief => 1 + c * ((x : ℝ) - l)) = fun x : Belief => (1 - c * l) + c * (x : ℝ) := by
    funext x; ring
  rw [e, integral_add (integrable_const _) ((integrable_coe X).const_mul c), integral_const,
    integral_const_mul]
  simp only [mass, firstMoment, smul_eq_mul]
  ring

lemma ofReal_max0 (a : ℝ) : ENNReal.ofReal (max a 0) = ENNReal.ofReal a := by
  rcases le_total a 0 with h | h
  · simp [max_eq_right h, ENNReal.ofReal_of_nonpos h]
  · simp [max_eq_left h]

/-- Weak duality: `g(ρ) ≤ Φ_c(ρ)` for every `c ≥ 0`. -/
lemma gm_le_phiE {l c : ℝ} (hc : 0 ≤ c) (ρ : Measure Belief) [IsFiniteMeasure ρ] :
    ENNReal.ofReal (greedyMass l ρ) ≤ phiE l c ρ := by
  have key : ∀ ν, ν ≤ ρ → IsIC l ν → ENNReal.ofReal (mass ν) ≤ phiE l c ρ := by
    intro ν hν hIC
    have := isFiniteMeasure_of_le ρ hν
    calc ENNReal.ofReal (mass ν) ≤ ENNReal.ofReal (∫ x, (1 + c * ((x : ℝ) - l)) ∂ν) := by
          apply ENNReal.ofReal_le_ofReal
          rw [integral_affine]
          have : 0 ≤ c * (firstMoment ν - l * mass ν) := mul_nonneg hc (by unfold IsIC at hIC; linarith)
          linarith
      _ ≤ ENNReal.ofReal (∫ x, max (1 + c * ((x : ℝ) - l)) 0 ∂ν) :=
          ENNReal.ofReal_le_ofReal (integral_mono (integrable_affine ν c l)
            (integrable_affine ν c l).pos_part fun x => le_max_left _ _)
      _ = ∫⁻ x, ENNReal.ofReal (1 + c * ((x : ℝ) - l)) ∂ν := by
          rw [ofReal_integral_eq_lintegral_ofReal (integrable_affine ν c l).pos_part
            (Filter.Eventually.of_forall fun x => le_max_right _ _)]
          simp_rw [ofReal_max0]
      _ ≤ phiE l c ρ := lintegral_mono' hν le_rfl
  by_cases h0 : greedyMass l ρ ≤ 0
  · rw [ENNReal.ofReal_of_nonpos h0]; exact zero_le
  push Not at h0
  -- approximate the supremum
  by_contra hcon
  push Not at hcon
  have hfin : phiE l c ρ ≠ ⊤ := ne_top_of_lt hcon
  have hlt : (phiE l c ρ).toReal < greedyMass l ρ := by
    rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
    exact hcon
  obtain ⟨m, ⟨ν, hν, hIC, rfl⟩, hm⟩ := exists_lt_of_lt_csSup gm_set_ne hlt
  have := key ν hν hIC
  rw [← ENNReal.ofReal_toReal hfin] at this
  have := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 this
  linarith

/-! ### Existence of the greedy measure -/

section exist
variable {μ : Measure Belief} [IsFiniteMeasure μ]

/-- The top part of `μ` of mass `|μ| − s`. -/
noncomputable def topPart (μ : Measure Belief) (s : ℝ) : Measure Belief :=
  wd μ (fun x => 1 - lowDens μ s x)

lemma topDens_mem (s : ℝ) (x : Belief) : 0 ≤ 1 - lowDens μ s x ∧ 1 - lowDens μ s x ≤ 1 :=
  ⟨by linarith [(lowDens_mem (μ := μ) s x).2], by linarith [(lowDens_mem (μ := μ) s x).1]⟩

lemma measurable_topDens (s : ℝ) : Measurable fun x => 1 - lowDens μ s x :=
  measurable_const.sub (measurable_lowDens μ s)

lemma topPart_le (s : ℝ) : topPart μ s ≤ μ := wd_le fun x => (topDens_mem s x).2

instance isFiniteMeasure_topPart (s : ℝ) : IsFiniteMeasure (topPart μ s) :=
  isFiniteMeasure_of_le μ (topPart_le s)

lemma mass_topPart {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ mass μ) : mass (topPart μ s) = mass μ - s := by
  unfold topPart
  rw [mass_wd (measurable_topDens s) (fun x => (topDens_mem s x).1) (fun x => (topDens_mem s x).2),
    integral_sub (integrable_const 1) (integrable_dens (measurable_lowDens μ s)
      (fun y => (lowDens_mem s y).1) (fun y => (lowDens_mem s y).2)),
    integral_lowDens hs0 hs1]
  simp [mass]

lemma fm_topPart (s : ℝ) : firstMoment (topPart μ s) = firstMoment μ - lowMoment μ s := by
  unfold topPart lowMoment
  rw [firstMoment_wd (measurable_topDens s) (fun x => (topDens_mem s x).1)]
  have h1 := integrable_dens_mul (μ := μ) (measurable_lowDens μ s)
    (fun y => (lowDens_mem s y).1) (fun y => (lowDens_mem s y).2)
  simp_rw [sub_mul, one_mul]
  rw [integral_sub (integrable_coe μ) h1]
  rfl

lemma lowMoment_le_fm (s : ℝ) : lowMoment μ s ≤ firstMoment μ := by
  unfold lowMoment firstMoment
  apply integral_mono (integrable_dens_mul (measurable_lowDens μ s)
    (fun y => (lowDens_mem s y).1) (fun y => (lowDens_mem s y).2)) (integrable_coe μ)
  intro y
  have := (lowDens_mem (μ := μ) s y).2
  have := y.2.1
  nlinarith

lemma topPart_shape (s : ℝ) :
    (topPart μ s).restrict {x : Belief | cutoff μ s < (x : ℝ)} =
        μ.restrict {x : Belief | cutoff μ s < (x : ℝ)} ∧
      topPart μ s {x : Belief | (x : ℝ) < cutoff μ s} = 0 := by
  have hm1 : MeasurableSet {x : Belief | cutoff μ s < (x : ℝ)} :=
    measurableSet_lt measurable_const measurable_subtype_coe
  have hm2 : MeasurableSet {x : Belief | (x : ℝ) < cutoff μ s} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  constructor
  · unfold topPart wd
    rw [restrict_withDensity hm1]
    conv_rhs => rw [← withDensity_one (μ := μ.restrict _)]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hm1] with x hx
    show ENNReal.ofReal (1 - lowDens μ s x) = 1
    unfold lowDens
    rw [if_neg (by linarith), if_neg (by linarith)]
    simp
  · unfold topPart wd
    rw [withDensity_apply _ hm2, setLIntegral_congr_fun hm2 (g := fun _ => 0) (fun x hx => by
      show ENNReal.ofReal (1 - lowDens μ s x) = 0
      unfold lowDens; rw [if_pos (show (x:ℝ) < cutoff μ s from hx)]; simp)]
    simp

/-- Every finite measure has a greedy measure: the top part of `μ` cut at the smallest level
`s` for which it is incentive compatible. -/
theorem exists_greedy (l : ℝ) (μ : Measure Belief) [IsFiniteMeasure μ] :
    ∃ ν, IsGreedyMeasure l μ ν := by
  set M := mass μ with hMdef
  have hM : 0 ≤ M := mass_nonneg'' μ
  set h : ℝ → ℝ := fun s => firstMoment μ - lowMoment μ s - l * (M - s) with hhdef
  set I : Set ℝ := Set.Icc 0 M ∩ h ⁻¹' Set.Ici 0 with hIdef
  have hcont : ContinuousOn h (Set.Icc 0 M) :=
    (continuousOn_const.sub lowMoment_continuousOn).sub
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
  have hclosed : IsClosed I := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hMI : M ∈ I := ⟨⟨hM, le_rfl⟩, by
    show 0 ≤ firstMoment μ - lowMoment μ M - l * (M - M)
    have := lowMoment_le_fm (μ := μ) M
    simp only [sub_self, mul_zero, sub_zero]; linarith⟩
  have hbdd : BddBelow I := ⟨0, fun s hs => hs.1.1⟩
  set s := sInf I with hsdef
  have hs : s ∈ I := hclosed.csInf_mem ⟨M, hMI⟩ hbdd
  have hs2 : 0 ≤ firstMoment μ - lowMoment μ s - l * (M - s) := hs.2
  refine ⟨topPart μ s, topPart_le s, ?_, ?_, cutoff μ s, (topPart_shape s).1, (topPart_shape s).2⟩
  · unfold IsIC; rw [mass_topPart hs.1.1 hs.1.2, fm_topPart]; linarith
  · intro ν' hν' hIC
    rw [mass_topPart hs.1.1 hs.1.2]
    by_contra hlt
    push Not at hlt
    have hfin := isFiniteMeasure_of_le μ hν'
    set s' := M - mass ν' with hs'def
    have hs'0 : 0 ≤ s' := by have := mass_mono hν'; linarith
    have hs'M : s' ≤ M := by have := mass_nonneg'' ν'; linarith
    have hcm := measurable_clipDens ν' μ
    have hc0 := fun x => (clipDens_mem ν' μ x).1
    have hc1 := fun x => (clipDens_mem ν' μ x).2
    have hmassν : mass ν' = ∫ y, clipDens ν' μ y ∂μ := by
      rw [← mass_wd hcm hc0 hc1, wd_clipDens hν']
    have hfmν : firstMoment ν' = ∫ y, clipDens ν' μ y * (y : ℝ) ∂μ := by
      rw [← firstMoment_wd hcm hc0, wd_clipDens hν']
    have hre := lowDens_rearrangement (μ := μ) s' (fun x => 1 - clipDens ν' μ x)
      (measurable_const.sub hcm) (fun x => by linarith [hc1 x]) (fun x => by linarith [hc0 x])
      (by
        rw [integral_lowDens hs'0 hs'M, integral_sub (integrable_const 1)
          (integrable_dens hcm hc0 hc1), ← hmassν]
        simp [M, mass, hs'def])
    have e : ∫ y, (1 - clipDens ν' μ y) * (y : ℝ) ∂μ = firstMoment μ - firstMoment ν' := by
      simp_rw [sub_mul, one_mul]
      rw [integral_sub (integrable_coe μ) (integrable_dens_mul hcm hc0 hc1), hfmν]
      rfl
    rw [e] at hre
    have hs'I : s' ∈ I := ⟨⟨hs'0, hs'M⟩, by
      show 0 ≤ firstMoment μ - lowMoment μ s' - l * (M - s')
      unfold IsIC at hIC
      have : M - s' = mass ν' := by rw [hs'def]; ring
      unfold lowMoment at *
      rw [this]; linarith⟩
    have := csInf_le hbdd hs'I
    rw [← hsdef] at this
    linarith

end exist

/-- A greedy measure that is not all of `μ` has mean exactly `l`. -/
lemma greedy_fm_eq {l : ℝ} (hl : 0 ≤ l) {μ ν : Measure Belief} [IsFiniteMeasure μ]
    (h : IsGreedyMeasure l μ ν) (hlt : mass ν < mass μ) : firstMoment ν = l * mass ν := by
  have hfin := isFiniteMeasure_of_le μ h.1
  by_contra hne
  have hgt : l * mass ν < firstMoment ν := lt_of_le_of_ne h.2.1 (Ne.symm hne)
  set R := μ - ν with hRdef
  have hR : mass R = mass μ - mass ν := mass_sub h.1
  set d := firstMoment ν - l * mass ν with hd
  have hd0 : 0 < d := by linarith
  have hR0 : 0 ≤ l * mass R := mul_nonneg hl (mass_nonneg'' R)
  set ε := min 1 (d / (l * mass R + 1)) with hεdef
  have hε0 : 0 < ε := lt_min one_pos (div_pos hd0 (by linarith))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεd : ε * (l * mass R) ≤ d := by
    have h1 : ε ≤ d / (l * mass R + 1) := min_le_right _ _
    have h2 : d / (l * mass R + 1) * (l * mass R) ≤ d := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    calc ε * (l * mass R) ≤ d / (l * mass R + 1) * (l * mass R) :=
          mul_le_mul_of_nonneg_right h1 hR0
      _ ≤ d := h2
  have hsm : ENNReal.ofReal ε • R ≤ R := by
    intro A
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 hε1)
  have hle : ν + ENNReal.ofReal ε • R ≤ μ := by
    calc ν + ENNReal.ofReal ε • R ≤ ν + R := add_le_add le_rfl hsm
      _ = μ := by rw [hRdef, add_comm, Measure.sub_add_cancel_of_le h.1]
  have := fin_smul R (r := ENNReal.ofReal ε) ENNReal.ofReal_ne_top
  have hmass : mass (ν + ENNReal.ofReal ε • R) = mass ν + ε * mass R := by
    rw [mass_add, mass_smul _ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε0.le]
  have hfm : firstMoment (ν + ENNReal.ofReal ε • R) = firstMoment ν + ε * firstMoment R := by
    rw [firstMoment_add, firstMoment_smul, ENNReal.toReal_ofReal hε0.le]
  have hIC : IsIC l (ν + ENNReal.ofReal ε • R) := by
    unfold IsIC; rw [hmass, hfm]
    have := firstMoment_nonneg R
    nlinarith
  have := h.2.2.1 _ hle hIC
  rw [hmass] at this
  have hRpos : 0 < mass R := by linarith
  nlinarith

/-! ### Top-shaped measures are nested -/

/-- `T` is top-shaped in `ρ` with threshold `y`: `T = ρ` on `(y, 1]` and `T = 0` on `[0, y)`. -/
def TopShaped (ρ T : Measure Belief) (y : ℝ) : Prop :=
  T.restrict {x : Belief | y < (x : ℝ)} = ρ.restrict {x : Belief | y < (x : ℝ)} ∧
    T {x : Belief | (x : ℝ) < y} = 0

lemma measurableSet_Hi (y : ℝ) : MeasurableSet {x : Belief | y < (x : ℝ)} :=
  measurableSet_lt measurable_const measurable_subtype_coe

lemma measurableSet_Eq (y : ℝ) : MeasurableSet {x : Belief | (x : ℝ) = y} :=
  measurableSet_eq_fun measurable_subtype_coe measurable_const

lemma ae_ge_of_lo {T : Measure Belief} {y : ℝ} (h : T {x : Belief | (x : ℝ) < y} = 0) :
    ∀ᵐ x : Belief ∂T, y ≤ (x : ℝ) := by
  rw [ae_iff]; simpa using h

lemma restrict_Hi_of_lt {T : Measure Belief} {y y' : ℝ} (hlt : y' < y)
    (h : T {x : Belief | (x : ℝ) < y} = 0) :
    T.restrict {x : Belief | y' < (x : ℝ)} = T := by
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [ae_ge_of_lo h] with x hx
  show y' < (x : ℝ); linarith

lemma split_Hi_Eq {T : Measure Belief} {y : ℝ} (h : T {x : Belief | (x : ℝ) < y} = 0) :
    T = T.restrict {x : Belief | y < (x : ℝ)} + T.restrict {x : Belief | (x : ℝ) = y} := by
  rw [← Measure.restrict_union (by
      rw [Set.disjoint_left]; intro x hx hx'
      simp only [Set.mem_setOf_eq] at hx hx'; linarith) (measurableSet_Eq y)]
  symm
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [ae_ge_of_lo h] with x hx
  rcases lt_or_eq_of_le hx with h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1.symm

lemma restrict_Eq_le {T G : Measure Belief} {y : ℝ}
    (h : T {x : Belief | (x : ℝ) = y} ≤ G {x : Belief | (x : ℝ) = y}) :
    T.restrict {x : Belief | (x : ℝ) = y} ≤ G.restrict {x : Belief | (x : ℝ) = y} := by
  intro A
  rw [Measure.restrict_apply' (measurableSet_Eq y), Measure.restrict_apply' (measurableSet_Eq y)]
  by_cases hA : (A ∩ {x : Belief | (x : ℝ) = y}).Nonempty
  · obtain ⟨x0, hx0A, hx0⟩ := hA
    have : A ∩ {x : Belief | (x : ℝ) = y} = {x : Belief | (x : ℝ) = y} := by
      ext x; constructor
      · exact fun hx => hx.2
      · intro hx
        refine ⟨?_, hx⟩
        have : x = x0 := Subtype.ext (by simp only [Set.mem_setOf_eq] at hx hx0; rw [hx, hx0])
        rw [this]; exact hx0A
    rw [this]; exact h
  · rw [Set.not_nonempty_iff_eq_empty.1 hA]; simp

lemma eq_of_le_of_mass_le {G T : Measure Belief} [IsFiniteMeasure T] (h : G ≤ T)
    (hm : mass T ≤ mass G) : T = G := by
  have hfin := isFiniteMeasure_of_le T h
  have h1 : mass (T - G) = 0 := by
    rw [mass_sub h]; linarith [mass_mono h]
  have := eq_zero_of_mass_eq_zero h1
  rw [← Measure.sub_add_cancel_of_le h, this, zero_add]

/-- Two top-shaped sub-measures of `ρ` are nested according to their masses. -/
theorem top_le_top {ρ T G : Measure Belief} [IsFiniteMeasure ρ] {y0 y' : ℝ} (hT : T ≤ ρ)
    (hG : G ≤ ρ) (hTs : TopShaped ρ T y0) (hGs : TopShaped ρ G y') (hm : mass T ≤ mass G) :
    T ≤ G := by
  have hTf := isFiniteMeasure_of_le ρ hT
  have hGf := isFiniteMeasure_of_le ρ hG
  rcases lt_trichotomy y' y0 with hlt | heq | hgt
  · rw [← restrict_Hi_of_lt hlt hTs.2]
    calc T.restrict {x : Belief | y' < (x : ℝ)} ≤ ρ.restrict {x : Belief | y' < (x : ℝ)} :=
          Measure.restrict_mono le_rfl hT
      _ = G.restrict {x : Belief | y' < (x : ℝ)} := hGs.1.symm
      _ ≤ G := Measure.restrict_le_self
  · subst heq
    rw [split_Hi_Eq hTs.2, split_Hi_Eq hGs.2, hTs.1, hGs.1]
    refine add_le_add le_rfl (restrict_Eq_le ?_)
    have e1 := congrArg (fun X : Measure Belief => X Set.univ) (split_Hi_Eq hTs.2)
    have e2 := congrArg (fun X : Measure Belief => X Set.univ) (split_Hi_Eq hGs.2)
    simp only [Measure.add_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      hTs.1, hGs.1] at e1 e2
    have hm' : T Set.univ ≤ G Set.univ := by
      simp only [mass, measureReal_def] at hm
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 hm
    rw [e1, e2] at hm'
    have hne : ρ.restrict {x : Belief | y' < (x : ℝ)} Set.univ ≠ ⊤ := measure_ne_top _ _
    simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hne hm'
    exact (ENNReal.add_le_add_iff_left hne).1 hm'
  · have hGT : G ≤ T := by
      rw [← restrict_Hi_of_lt hgt hGs.2]
      calc G.restrict {x : Belief | y0 < (x : ℝ)} ≤ ρ.restrict {x : Belief | y0 < (x : ℝ)} :=
            Measure.restrict_mono le_rfl hG
        _ = T.restrict {x : Belief | y0 < (x : ℝ)} := hTs.1.symm
        _ ≤ T := Measure.restrict_le_self
    rw [eq_of_le_of_mass_le hGT hm]

lemma greedy_topShaped {l : ℝ} {μ ν : Measure Belief} (h : IsGreedyMeasure l μ ν) :
    ∃ y, TopShaped μ ν y := h.2.2.2

/-- The greedy measure is unique. -/
theorem greedy_unique {l : ℝ} {μ ν₁ ν₂ : Measure Belief} [IsFiniteMeasure μ]
    (h1 : IsGreedyMeasure l μ ν₁) (h2 : IsGreedyMeasure l μ ν₂) : ν₁ = ν₂ := by
  have e : mass ν₁ = mass ν₂ := by rw [← gm_eq_of_greedy h1, ← gm_eq_of_greedy h2]
  obtain ⟨y1, hy1⟩ := h1.2.2.2
  obtain ⟨y2, hy2⟩ := h2.2.2.2
  exact le_antisymm (top_le_top h1.1 h2.1 hy1 hy2 e.le) (top_le_top h2.1 h1.1 hy2 hy1 e.ge)

/-- An incentive-compatible top-shaped sub-measure lies below the greedy measure. -/
theorem topShaped_le_greedy {l : ℝ} {ρ T G : Measure Belief} [IsFiniteMeasure ρ] {y : ℝ}
    (hT : T ≤ ρ) (hTs : TopShaped ρ T y) (hIC : IsIC l T) (hG : IsGreedyMeasure l ρ G) :
    T ≤ G := by
  obtain ⟨y', hy'⟩ := hG.2.2.2
  exact top_le_top hT hG.1 hTs hy' (hG.2.2.1 T hT hIC)

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

/-! ### Index arithmetic on a well-formed grid -/

section grid
variable {Γ : Grid}

lemma z_lt_iff (hΓ : Γ.WF) {i k : ℤ} (hi : i ∈ Γ.idx) (hk : k ∈ Γ.idx) :
    (Γ.z i : ℝ) < Γ.z k ↔ i < k := by
  rw [Subtype.coe_lt_coe]; exact hΓ.2.lt_iff_lt hi hk

lemma z_le_iff (hΓ : Γ.WF) {i k : ℤ} (hi : i ∈ Γ.idx) (hk : k ∈ Γ.idx) :
    (Γ.z i : ℝ) ≤ Γ.z k ↔ i ≤ k := by
  rw [Subtype.coe_le_coe]; exact hΓ.2.le_iff_le hi hk

lemma z_inj (hΓ : Γ.WF) {i k : ℤ} (hi : i ∈ Γ.idx) (hk : k ∈ Γ.idx) (h : Γ.z i = Γ.z k) :
    i = k := hΓ.2.injOn hi hk h

lemma idx_between (hΓ : Γ.WF) {i k m : ℤ} (hi : i ∈ Γ.idx) (hk : k ∈ Γ.idx) (h1 : i ≤ m)
    (h2 : m ≤ k) : m ∈ Γ.idx := hΓ.1.out hi hk ⟨h1, h2⟩

/-- Random-walk weights at an interior index. -/
noncomputable def pW (Γ : Grid) (i : ℤ) : ℝ :=
  ((Γ.z (i + 1) : ℝ) - Γ.z i) / ((Γ.z (i + 1) : ℝ) - Γ.z (i - 1))

noncomputable def qW (Γ : Grid) (i : ℤ) : ℝ :=
  ((Γ.z i : ℝ) - Γ.z (i - 1)) / ((Γ.z (i + 1) : ℝ) - Γ.z (i - 1))

lemma interior_lt (hΓ : Γ.WF) {i : ℤ} (hi : i ∈ Γ.idx) (hint : Γ.IsInterior i) :
    (Γ.z (i - 1) : ℝ) < Γ.z i ∧ (Γ.z i : ℝ) < Γ.z (i + 1) :=
  ⟨(z_lt_iff hΓ hint.1 hi).2 (by omega), (z_lt_iff hΓ hi hint.2).2 (by omega)⟩

lemma weights (hΓ : Γ.WF) {i : ℤ} (hi : i ∈ Γ.idx) (hint : Γ.IsInterior i) :
    0 ≤ pW Γ i ∧ 0 ≤ qW Γ i ∧ pW Γ i + qW Γ i = 1 ∧
      pW Γ i * Γ.z (i - 1) + qW Γ i * Γ.z (i + 1) = Γ.z i := by
  obtain ⟨h1, h2⟩ := interior_lt hΓ hi hint
  have hd : (0 : ℝ) < (Γ.z (i + 1) : ℝ) - Γ.z (i - 1) := by linarith
  unfold pW qW
  refine ⟨div_nonneg (by linarith) hd.le, div_nonneg (by linarith) hd.le, ?_, ?_⟩
  · rw [← add_div, div_eq_one_iff_eq hd.ne']; ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']; ring

open Classical in
lemma rwStep_eq (i : ℤ) : rwStep Γ i = if Γ.IsInterior i then
    ENNReal.ofReal (pW Γ i) • Measure.dirac (Γ.z (i - 1)) +
      ENNReal.ofReal (qW Γ i) • Measure.dirac (Γ.z (i + 1))
    else Measure.dirac (Γ.z i) := rfl

open Classical in
lemma lintegral_rwStep (i : ℤ) {f : Belief → ENNReal} (hf : Measurable f) :
    ∫⁻ y, f y ∂(rwStep Γ i) = if Γ.IsInterior i then
      ENNReal.ofReal (pW Γ i) * f (Γ.z (i - 1)) + ENNReal.ofReal (qW Γ i) * f (Γ.z (i + 1))
      else f (Γ.z i) := by
  rw [rwStep_eq]
  split_ifs
  · rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac]; rfl
  · rw [lintegral_dirac]

open Classical in
lemma rwStep_apply (i : ℤ) {A : Set Belief} (hA : MeasurableSet A) :
    rwStep Γ i A = if Γ.IsInterior i then
      ENNReal.ofReal (pW Γ i) * Measure.dirac (Γ.z (i - 1)) A +
        ENNReal.ofReal (qW Γ i) * Measure.dirac (Γ.z (i + 1)) A
      else Measure.dirac (Γ.z i) A := by
  rw [rwStep_eq]
  split_ifs <;> simp [Measure.add_apply, Measure.smul_apply]

/-- `σ(z_i)` puts no mass on `A` when its support points avoid `A`. -/
lemma rwStep_null (i : ℤ) {A : Set Belief} (hA : MeasurableSet A)
    (h : (Γ.IsInterior i → Γ.z (i - 1) ∉ A ∧ Γ.z (i + 1) ∉ A) ∧
      (¬ Γ.IsInterior i → Γ.z i ∉ A)) : rwStep Γ i A = 0 := by
  rw [rwStep_apply i hA]
  split_ifs with hint
  · simp [Measure.dirac_apply' _ hA, (h.1 hint).1, (h.1 hint).2]
  · simp [Measure.dirac_apply' _ hA, h.2 hint]

/-! ### Measures carried by the grid -/

lemma ae_pts {X : Measure Belief} (h : X Γ.ptsᶜ = 0) :
    ∀ᵐ x : Belief ∂X, ∃ i ∈ Γ.idx, Γ.z i = x := by
  rw [ae_iff]
  convert h using 2
  ext x; simp [Grid.pts]

lemma null_of_pts {X : Measure Belief} (h : X Γ.ptsᶜ = 0) {A : Set Belief}
    (hA : ∀ i ∈ Γ.idx, Γ.z i ∈ A → X {Γ.z i} = 0) : X A = 0 := by
  have hsub : A ⊆ Γ.ptsᶜ ∪ ⋃ i : ℤ, {x : Belief | i ∈ Γ.idx ∧ Γ.z i ∈ A ∧ x = Γ.z i} := by
    intro x hx
    by_cases hp : x ∈ Γ.pts
    · obtain ⟨i, hi, rfl⟩ := hp
      exact Or.inr (Set.mem_iUnion.2 ⟨i, hi, hx, rfl⟩)
    · exact Or.inl hp
  refine measure_mono_null hsub (measure_union_null h (measure_iUnion_null fun i => ?_))
  by_cases hi : i ∈ Γ.idx ∧ Γ.z i ∈ A
  · have : {x : Belief | i ∈ Γ.idx ∧ Γ.z i ∈ A ∧ x = Γ.z i} = {Γ.z i} := by
      ext x; simp [hi.1, hi.2]
    rw [this]; exact hA i hi.1 hi.2
  · have : {x : Belief | i ∈ Γ.idx ∧ Γ.z i ∈ A ∧ x = Γ.z i} = ∅ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h' => hi ⟨h'.1, h'.2.1⟩
    rw [this]; simp

end grid

/-! ### The discount bound -/

lemma gridD_ge_one (Γ : Grid) (l : ℝ) : 1 ≤ gridD Γ l := le_max_left _ _

lemma delta_le_one {Γ : Grid} {l δ : ℝ} (hδ : ENNReal.ofReal δ ≤ (gridD Γ l)⁻¹) : δ ≤ 1 := by
  have : (gridD Γ l)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (gridD_ge_one Γ l)
  exact ENNReal.ofReal_le_one.1 (hδ.trans this)

lemma delta_ratio {Γ : Grid} {l δ : ℝ} (hδ0 : 0 < δ) (hδ : ENNReal.ofReal δ ≤ (gridD Γ l)⁻¹)
    {j : ℤ} (hj : j ∈ Γ.idx) (hj1 : j - 1 ∈ Γ.idx) (hz : (Γ.z j : ℝ) < l) :
    δ * ((l - Γ.z (j - 1)) / (l - Γ.z j)) ≤ 1 := by
  have hD : ENNReal.ofReal ((l - Γ.z (j - 1)) / (l - Γ.z j)) ≤ gridD Γ l :=
    le_max_of_le_right (le_iSup₂_of_le (f := fun j (_ : j ∈ {j : ℤ | j ∈ Γ.idx ∧ j - 1 ∈ Γ.idx ∧
      (Γ.z j : ℝ) < l}) => ENNReal.ofReal ((l - Γ.z (j - 1)) / (l - Γ.z j))) j ⟨hj, hj1, hz⟩
      le_rfl)
  have hD1 : gridD Γ l ≠ 0 := (lt_of_lt_of_le one_pos (gridD_ge_one Γ l)).ne'
  have hDt : gridD Γ l ≠ ⊤ := by
    intro h
    rw [h, ENNReal.inv_top] at hδ
    have := ENNReal.ofReal_eq_zero.1 (le_antisymm hδ zero_le)
    linarith
  have : ENNReal.ofReal (δ * ((l - Γ.z (j - 1)) / (l - Γ.z j))) ≤ 1 := by
    rw [ENNReal.ofReal_mul hδ0.le]
    calc ENNReal.ofReal δ * ENNReal.ofReal ((l - Γ.z (j - 1)) / (l - Γ.z j))
        ≤ (gridD Γ l)⁻¹ * gridD Γ l := mul_le_mul' hδ hD
      _ = 1 := ENNReal.inv_mul_cancel hD1 hDt
  exact ENNReal.ofReal_le_one.1 this

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

section
variable {Γ : Grid} {l : ℝ}

lemma ofReal_mul_ofReal_max (p a : ℝ) (hp : 0 ≤ p) :
    ENNReal.ofReal p * ENNReal.ofReal a = ENNReal.ofReal (p * max a 0) := by
  rw [← ofReal_max0 a, ← ENNReal.ofReal_mul hp]

lemma ae_le_of_null {X : Measure Belief} {c : ℝ} (h : X {x : Belief | c < (x : ℝ)} = 0) :
    ∀ᵐ x : Belief ∂X, (x : ℝ) ≤ c := by
  rw [ae_iff]; simpa using h

/-- The real inequality behind case 1 of Lemma 12, at an interior index. -/
lemma pw_real (hΓ : Γ.WF) {i j : ℤ} (hi : i ∈ Γ.idx) (hj : j ∈ Γ.idx) (hj1 : j + 1 ∈ Γ.idx)
    (hint : Γ.IsInterior i) :
    pW Γ i * max ((Γ.z (i - 1) : ℝ) - Γ.z (j + 1)) 0 +
      qW Γ i * max ((Γ.z (i + 1) : ℝ) - Γ.z (j + 1)) 0 ≤ max ((Γ.z i : ℝ) - Γ.z j) 0 := by
  obtain ⟨hp, hq, hpq, hm⟩ := weights hΓ hi hint
  obtain ⟨h1, h2⟩ := interior_lt hΓ hi hint
  have hzj : (Γ.z j : ℝ) < Γ.z (j + 1) := (z_lt_iff hΓ hj hj1).2 (by omega)
  rcases lt_trichotomy i (j + 1) with hlt | heq | hgt
  · have : (Γ.z (i + 1) : ℝ) ≤ Γ.z (j + 1) := (z_le_iff hΓ hint.2 hj1).2 (by omega)
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    simp only [mul_zero, add_zero]; exact le_max_right _ _
  · have e1 : i - 1 = j := by omega
    have e2 : j + 1 = i := by omega
    have h1' : (Γ.z j : ℝ) < Γ.z i := by rw [← e1]; exact h1
    rw [e1, e2, max_eq_right (by linarith), max_eq_left (by linarith), mul_zero, zero_add]
    have hd : (0 : ℝ) < (Γ.z (i + 1) : ℝ) - Γ.z (i - 1) := by linarith
    have hqd : qW Γ i * ((Γ.z (i + 1) : ℝ) - Γ.z (i - 1)) = (Γ.z i : ℝ) - Γ.z (i - 1) := by
      unfold qW; field_simp
    rw [e1] at hqd h1
    calc qW Γ i * ((Γ.z (i + 1) : ℝ) - Γ.z i)
        ≤ qW Γ i * ((Γ.z (i + 1) : ℝ) - Γ.z j) := mul_le_mul_of_nonneg_left (by linarith) hq
      _ = (Γ.z i : ℝ) - Γ.z j := hqd
      _ ≤ _ := le_max_left _ _
  · have : (Γ.z (j + 1) : ℝ) ≤ Γ.z (i - 1) := (z_le_iff hΓ hj1 hint.1).2 (by omega)
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    have : pW Γ i * ((Γ.z (i - 1) : ℝ) - Γ.z (j + 1)) + qW Γ i * ((Γ.z (i + 1) : ℝ) - Γ.z (j + 1))
        = (Γ.z i : ℝ) - Γ.z (j + 1) := by
      rw [← hm]; linear_combination (-(Γ.z (j + 1) : ℝ)) * hpq
    rw [this]; exact le_trans (by linarith) (le_max_left _ _)

lemma measurable_ofReal_sub (c : ℝ) : Measurable fun y : Belief => ENNReal.ofReal ((y : ℝ) - c) :=
  (measurable_subtype_coe.sub measurable_const).ennreal_ofReal

/-- Pointwise kernel inequality behind case 1 of Lemma 12. -/
lemma pw_enn (hΓ : Γ.WF) {i j : ℤ} (hi : i ∈ Γ.idx) (hj : j ∈ Γ.idx) (hj1 : j + 1 ∈ Γ.idx)
    (hzl : (Γ.z (j + 1) : ℝ) < l) :
    ∫⁻ y, ENNReal.ofReal (1 + 1 / (l - Γ.z (j + 1)) * ((y : ℝ) - l)) ∂(rwStep Γ i) ≤
      ENNReal.ofReal ((l - Γ.z j) / (l - Γ.z (j + 1))) *
        ENNReal.ofReal (1 + 1 / (l - Γ.z j) * ((Γ.z i : ℝ) - l)) := by
  have hzj : (Γ.z j : ℝ) < Γ.z (j + 1) := (z_lt_iff hΓ hj hj1).2 (by omega)
  have hK0 : (0 : ℝ) < l - Γ.z (j + 1) := by linarith
  have hL0 : (0 : ℝ) < l - Γ.z j := by linarith
  have e1 : (fun y : Belief => ENNReal.ofReal (1 + 1 / (l - Γ.z (j + 1)) * ((y : ℝ) - l))) =
      fun y : Belief =>
        ENNReal.ofReal (1 / (l - Γ.z (j + 1))) * ENNReal.ofReal ((y : ℝ) - Γ.z (j + 1)) := by
    funext y
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp; ring
  have e2 : ENNReal.ofReal ((l - Γ.z j) / (l - Γ.z (j + 1))) *
      ENNReal.ofReal (1 + 1 / (l - Γ.z j) * ((Γ.z i : ℝ) - l)) =
      ENNReal.ofReal (1 / (l - Γ.z (j + 1))) * ENNReal.ofReal ((Γ.z i : ℝ) - Γ.z j) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp; ring
  rw [e1, lintegral_const_mul _ (measurable_ofReal_sub _), e2]
  refine mul_le_mul' le_rfl ?_
  rw [lintegral_rwStep i (measurable_ofReal_sub _)]
  split_ifs with hint
  · obtain ⟨hp, hq, -, -⟩ := weights hΓ hi hint
    rw [ofReal_mul_ofReal_max _ _ hp, ofReal_mul_ofReal_max _ _ hq,
      ← ENNReal.ofReal_add (mul_nonneg hp (le_max_right _ _)) (mul_nonneg hq (le_max_right _ _)),
      ← ofReal_max0 ((Γ.z i : ℝ) - Γ.z j)]
    exact ENNReal.ofReal_le_ofReal (pw_real hΓ hi hj hj1 hint)
  · exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Case 1 of Lemma 12: the lowest point `z_j` of the greedy measure has a successor below `l`;
then `g(σ ∘ μ) ≤ (l − z_j)/(l − z_{j+1}) g(μ)`. -/
theorem l12_case1 (hΓ : Γ.WF) {σ : Kernel Belief Belief} (hσ : IsRandomWalkKernel Γ σ)
    {μ ν : Measure Belief} [IsFiniteMeasure μ] (hμ : μ Γ.ptsᶜ = 0) (hν : ν ≤ μ)
    (hfm : firstMoment ν = l * mass ν) {j : ℤ} (hj : j ∈ Γ.idx) (hj1 : j + 1 ∈ Γ.idx)
    (hzl : (Γ.z (j + 1) : ℝ) < l) (hνc : ν {x : Belief | (x : ℝ) < Γ.z j} = 0)
    (hRc : (μ - ν) {x : Belief | (Γ.z j : ℝ) < x} = 0) :
    greedyMass l (μ.bind σ) ≤ (l - Γ.z j) / (l - Γ.z (j + 1)) * mass ν := by
  haveI := hσ.1.1
  have hνf := isFiniteMeasure_of_le μ hν
  have hzj : (Γ.z j : ℝ) < Γ.z (j + 1) := (z_lt_iff hΓ hj hj1).2 (by omega)
  have hK0 : (0 : ℝ) < l - Γ.z (j + 1) := by linarith
  have hL0 : (0 : ℝ) < l - Γ.z j := by linarith
  have step1 : phiE l (1 / (l - Γ.z j)) μ ≤ ENNReal.ofReal (mass ν) := by
    have hsplit : μ = ν + (μ - ν) := by rw [add_comm, Measure.sub_add_cancel_of_le hν]
    unfold phiE
    rw [hsplit, lintegral_add_measure]
    have h0 : ∫⁻ x, ENNReal.ofReal (1 + 1 / (l - Γ.z j) * ((x : ℝ) - l)) ∂(μ - ν) = 0 := by
      have : (fun x : Belief => ENNReal.ofReal (1 + 1 / (l - Γ.z j) * ((x : ℝ) - l))) =ᵐ[μ - ν]
          0 := by
        filter_upwards [ae_le_of_null hRc] with x hx
        simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero]
        have : 1 / (l - Γ.z j) * ((x : ℝ) - l) ≤ 1 / (l - Γ.z j) * ((Γ.z j : ℝ) - l) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have e : 1 / (l - Γ.z j) * ((Γ.z j : ℝ) - l) = -1 := by field_simp; ring
        linarith
      rw [lintegral_congr_ae this]; simp
    have h1 : ∫⁻ x, ENNReal.ofReal (1 + 1 / (l - Γ.z j) * ((x : ℝ) - l)) ∂ν =
        ENNReal.ofReal (∫ x, (1 + 1 / (l - Γ.z j) * ((x : ℝ) - l)) ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_affine ν _ l)]
      filter_upwards [ae_ge_of_lo hνc] with x hx
      have : 1 / (l - Γ.z j) * ((Γ.z j : ℝ) - l) ≤ 1 / (l - Γ.z j) * ((x : ℝ) - l) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e : 1 / (l - Γ.z j) * ((Γ.z j : ℝ) - l) = -1 := by field_simp; ring
      show (0 : ℝ) ≤ 1 + 1 / (l - Γ.z j) * ((x : ℝ) - l)
      linarith
    rw [h0, add_zero, h1, integral_affine, hfm, sub_self, mul_zero, add_zero]
  have step2 : phiE l (1 / (l - Γ.z (j + 1))) (μ.bind σ) ≤
      ENNReal.ofReal ((l - Γ.z j) / (l - Γ.z (j + 1))) * phiE l (1 / (l - Γ.z j)) μ := by
    unfold phiE
    rw [Measure.lintegral_bind σ.aemeasurable (measurable_phiFun l _).aemeasurable,
      ← lintegral_const_mul _ (measurable_phiFun l _)]
    apply lintegral_mono_ae
    filter_upwards [ae_pts hμ] with x hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [hσ.2 i hi]
    exact pw_enn hΓ hi hj hj1 hzl
  have := (gm_le_phiE (l := l) (c := 1 / (l - Γ.z (j + 1))) (by positivity) (μ.bind σ)).trans
    (step2.trans (mul_le_mul' le_rfl step1))
  rw [← ENNReal.ofReal_mul (by positivity)] at this
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (mass_nonneg'' ν))).1 this

lemma bind_null {X : Measure Belief} {κ : Kernel Belief Belief} {A : Set Belief}
    (hA : MeasurableSet A) (h : ∀ᵐ x ∂X, κ x A = 0) : X.bind κ A = 0 := by
  rw [Measure.bind_apply hA κ.aemeasurable, lintegral_congr_ae (g := fun _ => 0) h]
  simp

lemma null_of_le {X Y : Measure Belief} (h : X ≤ Y) {A : Set Belief} (hA : Y A = 0) : X A = 0 :=
  le_antisymm ((Measure.le_iff'.1 h A).trans hA.le) zero_le

/-- Core of case 2 of Lemma 12, with the three null-set facts as hypotheses. -/
theorem l12_case2_core {σ : Kernel Belief Belief} (hσ : IsProbKernel σ)
    {μ ν : Measure Belief} [IsFiniteMeasure μ] (hν : ν ≤ μ) (hfm : firstMoment ν = l * mass ν)
    {y0 zj : ℝ} (hy0 : y0 ≤ zj)
    (hA : (ν.bind σ) {x : Belief | (x : ℝ) < y0} = 0)
    (hB : ((μ - ν).bind σ) {x : Belief | y0 < (x : ℝ) ∧ (x : ℝ) ≤ zj} = 0)
    (hC : ((μ - ν).bind σ) {x : Belief | zj < (x : ℝ) ∧ (x : ℝ) < l} = 0) :
    greedyMass l (μ.bind σ) ≤ mass ν + greedyMass l ((μ - ν).bind σ) := by
  haveI := hσ.1
  have hνf := isFiniteMeasure_of_le μ hν
  set R := μ - ν with hRdef
  have hRf : IsFiniteMeasure R := isFiniteMeasure_of_le μ Measure.sub_le
  have hμR : μ = ν + R := by rw [hRdef, add_comm, Measure.sub_add_cancel_of_le hν]
  have hbind : μ.bind σ = ν.bind σ + R.bind σ := by rw [hμR, bind_add]
  obtain ⟨G, hG⟩ := exists_greedy l (μ.bind σ)
  have hGf := isFiniteMeasure_of_le _ hG.1
  set T0 := ν.bind σ + (R.bind σ).restrict {x : Belief | zj < (x : ℝ)} with hT0
  have hT0le : T0 ≤ μ.bind σ := by
    rw [hbind]; exact add_le_add le_rfl Measure.restrict_le_self
  have hTs : TopShaped (μ.bind σ) T0 y0 := by
    constructor
    · rw [hT0, hbind, Measure.restrict_add, Measure.restrict_add,
        Measure.restrict_restrict (measurableSet_Hi y0)]
      congr 1
      have hset : {x : Belief | y0 < (x : ℝ)} ∩ {x : Belief | zj < (x : ℝ)} =
          {x : Belief | zj < (x : ℝ)} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨lt_of_le_of_lt hy0 h, h⟩
      rw [hset]
      apply Measure.restrict_congr_set
      rw [ae_eq_set]
      constructor
      · apply measure_mono_null _ (measure_empty (μ := R.bind σ))
        intro x hx
        simp only [Set.mem_diff, Set.mem_setOf_eq, not_lt] at hx
        exact (by linarith [hx.1, hx.2] : False).elim
      · apply measure_mono_null _ hB
        intro x hx
        simp only [Set.mem_diff, Set.mem_setOf_eq, not_lt] at hx
        exact hx
    · rw [hT0, Measure.add_apply, hA, zero_add,
        Measure.restrict_apply (measurableSet_lt measurable_subtype_coe measurable_const)]
      apply measure_mono_null _ (measure_empty (μ := R.bind σ))
      intro x hx
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq] at hx
      linarith [hx.1, hx.2]
  have hIC : IsIC l T0 := by
    unfold IsIC
    rw [hT0, mass_add, firstMoment_add, mass_bind, firstMoment_bind _ hσ, hfm]
    have : l * mass ((R.bind σ).restrict {x : Belief | zj < (x : ℝ)}) ≤
        firstMoment ((R.bind σ).restrict {x : Belief | zj < (x : ℝ)}) := by
      apply fm_ge_of_ae_ge
      rw [ae_restrict_iff' (measurableSet_Hi zj)]
      have : ∀ᵐ x : Belief ∂(R.bind σ), ¬ (zj < (x : ℝ) ∧ (x : ℝ) < l) := by
        rw [ae_iff]; simpa using hC
      filter_upwards [this] with x hx hx'
      push Not at hx
      exact hx hx'
    linarith
  have hT0G : T0 ≤ G := topShaped_le_greedy hT0le hTs hIC hG
  have hνG : ν.bind σ ≤ G := le_trans (Measure.le_add_right le_rfl) hT0G
  have hψ : G - ν.bind σ ≤ R.bind σ :=
    Measure.sub_le_of_le_add (by rw [add_comm, ← hbind]; exact hG.1)
  have hmass : mass (G - ν.bind σ) = mass G - mass ν := by rw [mass_sub hνG, mass_bind]
  have hfmψ : firstMoment (G - ν.bind σ) = firstMoment G - firstMoment ν := by
    rw [firstMoment_sub hνG, firstMoment_bind _ hσ]
  have hICψ : IsIC l (G - ν.bind σ) := by
    unfold IsIC; rw [hmass, hfmψ, hfm]; have := hG.2.1; unfold IsIC at this; linarith
  have h1 := le_gm hψ hICψ
  rw [gm_eq_of_greedy hG]
  linarith

lemma mset_lt (c : ℝ) : MeasurableSet {x : Belief | (x : ℝ) < c} :=
  measurableSet_lt measurable_subtype_coe measurable_const

lemma mset_le (c : ℝ) : MeasurableSet {x : Belief | (x : ℝ) ≤ c} :=
  measurableSet_le measurable_subtype_coe measurable_const

/-- Case 2 of Lemma 12: the lowest point `z_j` of the greedy measure has no successor below `l`;
then `g(σ ∘ μ) ≤ g(μ) + g(σ ∘ (μ − ν))`. Uses the parity of the support. -/
theorem l12_case2 (hΓ : Γ.WF) {σ : Kernel Belief Belief} (hσ : IsRandomWalkKernel Γ σ)
    {μ ν : Measure Belief} [IsFiniteMeasure μ] (hμ : μ Γ.ptsᶜ = 0) {C : Set Belief}
    (hC : μ Cᶜ = 0) (hν : ν ≤ μ) (hfm : firstMoment ν = l * mass ν) {j : ℤ} (hj : j ∈ Γ.idx)
    (hpar : Γ.IsInterior j → Γ.IsInterior (j - 1) → Γ.z (j - 1) ∉ C)
    (hcase : ¬ (j + 1 ∈ Γ.idx ∧ (Γ.z (j + 1) : ℝ) < l))
    (hνc : ν {x : Belief | (x : ℝ) < Γ.z j} = 0)
    (hRc : (μ - ν) {x : Belief | (Γ.z j : ℝ) < x} = 0) :
    greedyMass l (μ.bind σ) ≤ mass ν + greedyMass l ((μ - ν).bind σ) := by
  have hνpts : ν Γ.ptsᶜ = 0 := null_of_le hν hμ
  have hRpts : (μ - ν) Γ.ptsᶜ = 0 := null_of_le Measure.sub_le hμ
  have hRC : (μ - ν) Cᶜ = 0 := null_of_le Measure.sub_le hC
  have aeν : ∀ᵐ x : Belief ∂ν, ∃ i ∈ Γ.idx, Γ.z i = x ∧ j ≤ i := by
    filter_upwards [ae_pts hνpts, ae_ge_of_lo hνc] with x hx hx'
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨i, hi, rfl, (z_le_iff hΓ hj hi).1 hx'⟩
  have aeRC : ∀ᵐ x : Belief ∂(μ - ν), x ∈ C := by rw [ae_iff]; exact hRC
  have aeR : ∀ᵐ x : Belief ∂(μ - ν), ∃ i ∈ Γ.idx, Γ.z i = x ∧ i ≤ j ∧ Γ.z i ∈ C := by
    filter_upwards [ae_pts hRpts, ae_le_of_null hRc, aeRC] with x hx hx' hxC
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨i, hi, rfl, (z_le_iff hΓ hi hj).1 hx', hxC⟩
  have hCnull : ((μ - ν).bind σ) {x : Belief | (Γ.z j : ℝ) < x ∧ (x : ℝ) < l} = 0 := by
    apply bind_null ((measurableSet_Hi _).inter (mset_lt _))
    filter_upwards [aeR] with x hx
    obtain ⟨i, hi, rfl, hij, -⟩ := hx
    rw [hσ.2 i hi]
    apply rwStep_null i ((measurableSet_Hi _).inter (mset_lt _))
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, not_and, not_lt]
    refine ⟨fun hint => ⟨?_, ?_⟩, fun hint => ?_⟩
    · have : (Γ.z (i - 1) : ℝ) ≤ Γ.z j := (z_le_iff hΓ hint.1 hj).2 (by omega)
      intro h; linarith
    · rcases lt_or_eq_of_le hij with h | h
      · have : (Γ.z (i + 1) : ℝ) ≤ Γ.z j := (z_le_iff hΓ hint.2 hj).2 (by omega)
        intro h'; linarith
      · subst h
        intro _
        by_contra h'
        exact hcase ⟨hint.2, lt_of_not_ge h'⟩
    · have : (Γ.z i : ℝ) ≤ Γ.z j := (z_le_iff hΓ hi hj).2 hij
      intro h; linarith
  by_cases hint : Γ.IsInterior j
  · have hjm : j - 1 ∈ Γ.idx := hint.1
    have hy0 : (Γ.z (j - 1) : ℝ) ≤ Γ.z j := (z_le_iff hΓ hjm hj).2 (by omega)
    have hA : (ν.bind σ) {x : Belief | (x : ℝ) < Γ.z (j - 1)} = 0 := by
      apply bind_null (mset_lt _)
      filter_upwards [aeν] with x hx
      obtain ⟨i, hi, rfl, hji⟩ := hx
      rw [hσ.2 i hi]
      apply rwStep_null i (mset_lt _)
      simp only [Set.mem_setOf_eq, not_lt]
      refine ⟨fun hint' => ⟨?_, ?_⟩, fun _ => ?_⟩
      · exact (z_le_iff hΓ hjm hint'.1).2 (by omega)
      · exact (z_le_iff hΓ hjm hint'.2).2 (by omega)
      · exact (z_le_iff hΓ hjm hi).2 (by omega)
    have hB : ((μ - ν).bind σ) {x : Belief | (Γ.z (j - 1) : ℝ) < x ∧ (x : ℝ) ≤ Γ.z j} = 0 := by
      apply bind_null ((measurableSet_Hi _).inter (mset_le _))
      filter_upwards [aeR] with x hx
      obtain ⟨i, hi, rfl, hij, hiC⟩ := hx
      rw [hσ.2 i hi]
      apply rwStep_null i ((measurableSet_Hi _).inter (mset_le _))
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, not_and, not_le]
      refine ⟨fun hint' => ⟨?_, ?_⟩, fun hint' => ?_⟩
      · have : (Γ.z (i - 1) : ℝ) ≤ Γ.z (j - 1) := (z_le_iff hΓ hint'.1 hjm).2 (by omega)
        intro h; linarith
      · rcases lt_trichotomy (i + 1) j with h | h | h
        · have : (Γ.z (i + 1) : ℝ) ≤ Γ.z (j - 1) := (z_le_iff hΓ hint'.2 hjm).2 (by omega)
          intro h'; linarith
        · have e : i = j - 1 := by omega
          subst e
          exact absurd hiC (hpar hint hint')
        · have e : i = j := by omega
          subst e
          intro _; exact (z_lt_iff hΓ hi hint'.2).2 (by omega)
      · have hne : i ≠ j := fun h => hint' (h ▸ hint)
        have : (Γ.z i : ℝ) ≤ Γ.z (j - 1) := (z_le_iff hΓ hi hjm).2 (by omega)
        intro h; linarith
    exact l12_case2_core hσ.1 hν hfm hy0 hA hB hCnull
  · have hA : (ν.bind σ) {x : Belief | (x : ℝ) < Γ.z j} = 0 := by
      apply bind_null (mset_lt _)
      filter_upwards [aeν] with x hx
      obtain ⟨i, hi, rfl, hji⟩ := hx
      rw [hσ.2 i hi]
      apply rwStep_null i (mset_lt _)
      simp only [Set.mem_setOf_eq, not_lt]
      refine ⟨fun hint' => ⟨?_, ?_⟩, fun _ => ?_⟩
      · have hne : i ≠ j := fun h => hint (h ▸ hint')
        exact (z_le_iff hΓ hj hint'.1).2 (by omega)
      · exact (z_le_iff hΓ hj hint'.2).2 (by omega)
      · exact (z_le_iff hΓ hj hi).2 hji
    have hB : ((μ - ν).bind σ) {x : Belief | (Γ.z j : ℝ) < x ∧ (x : ℝ) ≤ Γ.z j} = 0 := by
      apply measure_mono_null _ (measure_empty (μ := (μ - ν).bind σ))
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      exact (by linarith [hx.1, hx.2] : False).elim
    exact l12_case2_core hσ.1 hν hfm le_rfl hA hB hCnull

end

/-- Parity of a `Δ*(Γ)` measure: a carrier `C ⊆ Γ` such that two consecutive interior points are
never both in `C`. -/
lemma deltaStar_carrier {Γ : Grid} (hΓ : Γ.WF) {μ : Measure Belief} (hμ : DeltaStar Γ μ) :
    ∃ C : Set Belief, μ Cᶜ = 0 ∧ C ⊆ Γ.pts ∧ ∀ i ∈ Γ.idx, Γ.IsInterior i → Γ.z i ∈ C →
      Γ.IsInterior (i - 1) → Γ.z (i - 1) ∉ C := by
  rcases hμ.2 with h | h
  · refine ⟨Γ.evenPts, h, fun x ⟨k, hk, hx, _⟩ => ⟨k, hk, hx⟩, ?_⟩
    rintro i hi hint ⟨k, hk, hzk, hk'⟩ hint' ⟨m, hm, hzm, hm'⟩
    have e1 := z_inj hΓ hk hi hzk
    have e2 := z_inj hΓ hm hint.1 hzm
    subst e1; subst e2
    rcases hk' with ⟨a, ha⟩ | hk'
    · rcases hm' with ⟨b, hb⟩ | hm'
      · omega
      · exact hm' hint'
    · exact hk' hint
  · refine ⟨Γ.oddPts, h, fun x ⟨k, hk, hx, _⟩ => ⟨k, hk, hx⟩, ?_⟩
    rintro i hi hint ⟨k, hk, hzk, hk'⟩ hint' ⟨m, hm, hzm, hm'⟩
    have e1 := z_inj hΓ hk hi hzk
    have e2 := z_inj hΓ hm hint.1 hzm
    subst e1; subst e2
    rcases hk' with ⟨a, ha⟩ | hk'
    · rcases hm' with ⟨b, hb⟩ | hm'
      · omega
      · exact hm' hint'
    · exact hk' hint

/-- **Lemma 12** (arXiv:2407.13964v1, p. 27): for `μ ∈ Δ*(Γ)`, its greedy measure `ν`, and
`δ ≤ 1/D`, `δ g(σ ∘ μ) ≤ g(μ) + δ g(σ ∘ (μ − ν))`. -/
theorem lemma_12_proof (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (Γ : Grid) (hΓ : Γ.WF)
    (σ : Kernel Belief Belief) (hσ : IsRandomWalkKernel Γ σ) (μ : Measure Belief)
    (hμ : DeltaStar Γ μ) (δ : ℝ) (hδ0 : 0 < δ) (hδ : ENNReal.ofReal δ ≤ (gridD Γ l)⁻¹)
    (ν : Measure Belief) (hν : IsGreedyMeasure l μ ν) :
    δ * greedyMass l (μ.bind σ) ≤
      greedyMass l μ + δ * greedyMass l ((μ - ν).bind σ) := by
  haveI := hμ.1
  haveI := hσ.1.1
  have hνf := isFiniteMeasure_of_le μ hν.1
  have hRf : IsFiniteMeasure (μ - ν) := isFiniteMeasure_of_le μ Measure.sub_le
  have hδ1 := delta_le_one hδ
  have hgμ := gm_eq_of_greedy hν
  have g1 := gm_nonneg (l := l) (μ := μ.bind σ)
  have g2 := gm_nonneg (l := l) (μ := (μ - ν).bind σ)
  obtain ⟨C, hC, hCsub, hpar⟩ := deltaStar_carrier hΓ hμ
  have hμpts : μ Γ.ptsᶜ = 0 := measure_mono_null (Set.compl_subset_compl.2 hCsub) hC
  by_cases hfull : mass ν = mass μ
  · have : greedyMass l (μ.bind σ) ≤ greedyMass l μ := by
      rw [hgμ, hfull, ← mass_bind μ σ]; exact gm_le_mass
    nlinarith
  have hlt : mass ν < mass μ := lt_of_le_of_ne (mass_mono hν.1) hfull
  by_cases hzero : mass ν = 0
  · have h0 : ν = 0 := eq_zero_of_mass_eq_zero hzero
    rw [hgμ, hzero, h0, Measure.sub_zero]
    linarith
  have hpos : 0 < mass ν := lt_of_le_of_ne (mass_nonneg'' ν) (Ne.symm hzero)
  have hfm := greedy_fm_eq hl0.le hν hlt
  obtain ⟨y, hy⟩ := hν.2.2.2
  have hνpts : ν Γ.ptsᶜ = 0 := null_of_le hν.1 hμpts
  -- the grid threshold `j`
  classical
  set J : Set ℤ := {j | j ∈ Γ.idx ∧ (Γ.z j : ℝ) ≤ y ∧ μ {Γ.z j} ≠ 0} with hJdef
  have hJne : ∃ j, j ∈ J := by
    by_contra hJ
    push Not at hJ
    have hlow : μ {x : Belief | (x : ℝ) ≤ y} = 0 := by
      apply null_of_pts hμpts
      intro i hi hiy
      by_contra hne
      exact hJ i ⟨hi, hiy, hne⟩
    have hμeq : μ = μ.restrict {x : Belief | y < (x : ℝ)} := by
      symm; apply Measure.restrict_eq_self_of_ae_mem
      rw [ae_iff]; simpa using hlow
    have : μ ≤ ν := by
      calc μ = μ.restrict {x : Belief | y < (x : ℝ)} := hμeq
        _ = ν.restrict {x : Belief | y < (x : ℝ)} := hy.1.symm
        _ ≤ ν := Measure.restrict_le_self
    exact hfull (le_antisymm (mass_mono hν.1) (mass_mono this))
  have hJbdd : ∃ b : ℤ, ∀ j, j ∈ J → j ≤ b := by
    obtain ⟨i1, hi1, hν1⟩ : ∃ i ∈ Γ.idx, ν {Γ.z i} ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have : ν Set.univ = 0 := null_of_pts hνpts fun i hi _ => hcon i hi
      apply hzero; simp [mass, measureReal_def, this]
    have hy1 : y ≤ Γ.z i1 := by
      by_contra hlt'
      push Not at hlt'
      exact hν1 (measure_mono_null (fun x hx => by
        rw [Set.mem_singleton_iff] at hx; subst hx; exact hlt') hy.2)
    exact ⟨i1, fun j hj => (z_le_iff hΓ hj.1 hi1).1 (hj.2.1.trans hy1)⟩
  obtain ⟨j, hjJ, hjmax⟩ := Int.exists_greatest_of_bdd hJbdd hJne
  have hj : j ∈ Γ.idx := hjJ.1
  have hjy : (Γ.z j : ℝ) ≤ y := hjJ.2.1
  have hνc : ν {x : Belief | (x : ℝ) < Γ.z j} = 0 :=
    measure_mono_null (fun x hx => lt_of_lt_of_le hx hjy) hy.2
  have hRc : (μ - ν) {x : Belief | (Γ.z j : ℝ) < x} = 0 := by
    have hsub : {x : Belief | (Γ.z j : ℝ) < x} ⊆
        {x : Belief | (Γ.z j : ℝ) < x ∧ (x : ℝ) ≤ y} ∪ {x : Belief | y < (x : ℝ)} := by
      intro x hx
      by_cases h : (x : ℝ) ≤ y
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (lt_of_not_ge h)
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · apply null_of_le Measure.sub_le
      apply null_of_pts hμpts
      rintro i hi ⟨hji, hiy⟩
      by_contra hne
      have := hjmax i ⟨hi, hiy, hne⟩
      have := (z_lt_iff hΓ hj hi).1 hji
      omega
    · rw [Measure.sub_apply (measurableSet_Hi y) hν.1]
      have : ν {x : Belief | y < (x : ℝ)} = μ {x : Belief | y < (x : ℝ)} := by
        have := congrArg (fun X : Measure Belief => X Set.univ) hy.1
        simpa [Measure.restrict_apply MeasurableSet.univ] using this
      rw [this, tsub_self]
  have hjC : Γ.z j ∈ C := by
    by_contra h
    exact hjJ.2.2 (measure_mono_null (Set.singleton_subset_iff.2 h) hC)
  by_cases hcase : j + 1 ∈ Γ.idx ∧ (Γ.z (j + 1) : ℝ) < l
  · have h1 := l12_case1 hΓ hσ hμpts hν.1 hfm hj hcase.1 hcase.2 hνc hRc
    have h2 := delta_ratio hδ0 hδ (j := j + 1) hcase.1 (by simpa using hj) hcase.2
    simp only [add_sub_cancel_right] at h2
    rw [hgμ]
    have : δ * greedyMass l (μ.bind σ) ≤ mass ν := by
      calc δ * greedyMass l (μ.bind σ)
          ≤ δ * ((l - Γ.z j) / (l - Γ.z (j + 1)) * mass ν) := mul_le_mul_of_nonneg_left h1 hδ0.le
        _ = (δ * ((l - Γ.z j) / (l - Γ.z (j + 1)))) * mass ν := by ring
        _ ≤ 1 * mass ν := mul_le_mul_of_nonneg_right h2 (mass_nonneg'' ν)
        _ = mass ν := one_mul _
    nlinarith
  · have h1 := l12_case2 hΓ hσ hμpts hC hν.1 hfm hj
      (fun hint hint' => hpar j hj hint hjC hint') hcase hνc hRc
    rw [hgμ]
    nlinarith

end PersuadeLearn


open MeasureTheory ProbabilityTheory

open PersuadeLearn in
theorem solution (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (Γ : Grid) (hΓ : Γ.WF)
    (σ : Kernel Belief Belief) (hσ : IsRandomWalkKernel Γ σ) (μ : Measure Belief)
    (hμ : DeltaStar Γ μ) (δ : ℝ) (hδ0 : 0 < δ) (hδ : ENNReal.ofReal δ ≤ (gridD Γ l)⁻¹)
    (ν : Measure Belief) (hν : IsGreedyMeasure l μ ν) :
    δ * greedyMass l (μ.bind σ) ≤
      greedyMass l μ + δ * greedyMass l ((μ - ν).bind σ) :=
  lemma_12_proof l hl0 hl1 Γ hΓ σ hσ μ hμ δ hδ0 hδ ν hν
