-- Prove2me | solution 1 for PersuadeLearn.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:31:30.24682+00:00
-- url     : https://prove2.me/submissions/28ed8c56-9ff1-4c5f-9862-34b3a74221db

import Mathlib
import Definitions.hex_13.hex_60.Def_PersuadeLearn_Interval
import Definitions.hex_77.hex_af.Def_PersuadeLearn_Kernels
import Definitions.hex_f5.hex_c2.Def_PersuadeLearn_Stopping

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

/-- The slice measure `T_μ(s, s + β)`. -/
noncomputable def slice (μ : Measure Belief) (s β : ℝ) : Measure Belief := wd μ (sliceDens μ s β)

lemma slice_eq_sub (μ : Measure Belief) [IsFiniteMeasure μ] (s β : ℝ) (hβ : 0 ≤ β) :
    slice μ s β = lowPart μ (s + β) - lowPart μ s := by
  have := wd_sub (μ := μ) (measurable_lowDens μ s) (measurable_lowDens μ (s + β))
    (fun y => (lowDens_mem s y).1) (lowDens_mono (by linarith)) (fun y => (lowDens_mem s y).2)
  rw [lowPart, lowPart, this]; rfl

lemma Iic_eq (x : Belief) : Set.Iic x = {y : Belief | (y : ℝ) ≤ (x : ℝ)} := by
  ext y; simp [Subtype.coe_le_coe]

/-- The CDF of the lower part: `min (F_μ, m)`. -/
lemma lowPart_cdf (μ : Measure Belief) [IsFiniteMeasure μ] {m : ℝ} (hm : 0 ≤ m) (t : ℝ) :
    (lowPart μ m).real {y : Belief | (y : ℝ) ≤ t} = min (μ.real {y : Belief | (y : ℝ) ≤ t}) m := by
  haveI := isFiniteMeasure_lowPart (μ := μ) m
  rcases eq_or_lt_of_le hm with rfl | hm0
  · have : lowPart μ 0 = 0 := by
      simp [lowPart, wd, lowDens_of_nonpos (μ := μ) (le_refl (0 : ℝ))]
    rw [this, min_eq_right measureReal_nonneg]; simp
  rcases le_or_gt (mass μ) m with hM | hM
  · have : lowPart μ m = μ := by
      have e : lowDens μ m = fun _ => 1 := funext (lowDens_of_ge hm0 hM)
      rw [lowPart, e, wd_one]
    rw [this, min_eq_left]
    exact (measureReal_mono (Set.subset_univ _)).trans hM
  have hS := measurableSet_le_real t
  rcases lt_or_ge t (cutoff μ m) with ht | ht
  · -- below the cutoff the density is `1`
    have h1 : lowPart μ m {y : Belief | (y : ℝ) ≤ t} = μ {y : Belief | (y : ℝ) ≤ t} := by
      rw [lowPart, wd, withDensity_apply _ hS]
      rw [setLIntegral_congr_fun hS (g := fun _ => 1) (fun y hy => by
        simp [lowDens, lt_of_le_of_lt (show (y : ℝ) ≤ t from hy) ht])]
      simp
    have h2 : μ.real {y : Belief | (y : ℝ) ≤ t} ≤ m := by
      have hnot : t ∉ quantSet μ m := fun hq => by
        rw [cutoff_generic hm0 hM] at ht
        exact absurd (csInf_le (quantSet_bddBelow μ m hm0) hq) (not_le.2 ht)
      simp only [quantSet, Set.mem_ofPred_eq, not_le] at hnot
      rw [measureReal_def]
      exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).2
        hnot.le |>.trans (ENNReal.toReal_ofReal hm).le
    rw [measureReal_def, h1, ← measureReal_def, min_eq_left h2]
  · -- above the cutoff the density is `0`
    have hc : (lowPart μ m) {y : Belief | t < (y : ℝ)} = 0 := by
      rw [lowPart, wd, withDensity_apply _ (measurableSet_lt measurable_const measurable_subtype_coe)]
      rw [setLIntegral_congr_fun (measurableSet_lt measurable_const measurable_subtype_coe)
        (g := fun _ => 0) (fun y hy => by
          have hy' : cutoff μ m < (y : ℝ) := lt_of_le_of_lt ht hy
          simp [lowDens, not_lt.2 hy'.le, hy'.ne'])]
      simp
    have hcompl : {y : Belief | (y : ℝ) ≤ t}ᶜ = {y : Belief | t < (y : ℝ)} := by
      ext y; simp
    have h1 : (lowPart μ m).real {y : Belief | (y : ℝ) ≤ t} = m := by
      have e := mass_lowPart (μ := μ) hm hM.le
      rw [mass, ← measureReal_add_measureReal_compl hS, hcompl,
        measureReal_def _ {y : Belief | t < (y : ℝ)}, hc] at e
      simpa using e
    have h2 : m ≤ μ.real {y : Belief | (y : ℝ) ≤ t} := by
      have := le_measure_le_cutoff (μ := μ) hm0 hM
      have h3 : μ {y : Belief | (y : ℝ) ≤ cutoff μ m} ≤ μ {y : Belief | (y : ℝ) ≤ t} :=
        measure_mono fun y (hy : (y : ℝ) ≤ cutoff μ m) => le_trans hy ht
      rw [measureReal_def]
      have := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top μ _)).2
        (this.trans h3)
      rwa [ENNReal.toReal_ofReal hm] at this
    rw [h1, min_eq_right h2]

lemma real_le_of_le {X Y : Measure Belief} [IsFiniteMeasure Y] (h : X ≤ Y) (S : Set Belief) :
    X.real S ≤ Y.real S :=
  ENNReal.toReal_mono (measure_ne_top Y S) (Measure.le_iff'.1 h S)

lemma split_le (X : Measure Belief) [IsFiniteMeasure X] {t u : ℝ} (htu : t ≤ u) :
    X.real {y : Belief | (y : ℝ) ≤ u} =
      X.real {y : Belief | (y : ℝ) ≤ t} + X.real {y : Belief | t < (y : ℝ) ∧ (y : ℝ) ≤ u} := by
  rw [← measureReal_union]
  · congr 1; ext y; simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · intro hy; by_cases h : (y : ℝ) ≤ t
      · exact Or.inl h
      · exact Or.inr ⟨not_le.1 h, hy⟩
    · rintro (hy | hy)
      · exact hy.trans htu
      · exact hy.2
  · exact Set.disjoint_left.2 fun y h1 h2 => absurd h1 (not_le.2 h2.1)
  · exact (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_le measurable_subtype_coe measurable_const)

/-- **Representation.** Every interval measure is a quantile slice. -/
theorem interval_is_slice (l : ℝ) (μ ν : Measure Belief) [IsFiniteMeasure μ]
    (hν : IsIntervalMeasure l μ ν) :
    ∃ s, 0 ≤ s ∧ s + mass ν ≤ mass μ ∧ ν = slice μ s (mass ν) := by
  obtain ⟨hνμ, -, a, b, hin, hout⟩ := hν
  haveI : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hνμ
  obtain ⟨s, hsdef⟩ : ∃ s, s = μ.real {y : Belief | (y : ℝ) ≤ a} -
      ν.real {y : Belief | (y : ℝ) ≤ a} := ⟨_, rfl⟩
  have hβ : 0 ≤ mass ν := mass_nonneg'' ν
  have hs0 : 0 ≤ s := by rw [hsdef]; linarith [real_le_of_le hνμ {y : Belief | (y : ℝ) ≤ a}]
  have hout' : ν.real {y : Belief | (y : ℝ) < a ∨ b < (y : ℝ)} = 0 := by
    rw [measureReal_def, hout]; rfl
  have hlow : ∀ t, t < a → ν.real {y : Belief | (y : ℝ) ≤ t} = 0 := fun t ht => by
    refine le_antisymm ?_ measureReal_nonneg
    rw [← hout']
    exact measureReal_mono fun y (hy : (y : ℝ) ≤ t) => Or.inl (lt_of_le_of_lt hy ht)
  have hhigh : ∀ t, b ≤ t → ν.real {y : Belief | t < (y : ℝ)} = 0 := fun t ht => by
    refine le_antisymm ?_ measureReal_nonneg
    rw [← hout']
    exact measureReal_mono fun y (hy : t < (y : ℝ)) => Or.inr (lt_of_le_of_lt ht hy)
  have hmid : ∀ t, t < b → ν.real {y : Belief | a < (y : ℝ) ∧ (y : ℝ) ≤ t} =
      μ.real {y : Belief | a < (y : ℝ) ∧ (y : ℝ) ≤ t} := fun t ht => by
    have hS : MeasurableSet {y : Belief | a < (y : ℝ) ∧ (y : ℝ) ≤ t} :=
      (measurableSet_lt measurable_const measurable_subtype_coe).inter
        (measurableSet_le measurable_subtype_coe measurable_const)
    have e := congrArg (fun m : Measure Belief => m {y : Belief | a < (y : ℝ) ∧ (y : ℝ) ≤ t}) hin
    simp only [Measure.restrict_apply hS] at e
    have hsub : {y : Belief | a < (y : ℝ) ∧ (y : ℝ) ≤ t} ∩
        {x : Belief | a < (x : ℝ) ∧ (x : ℝ) < b} = {y : Belief | a < (y : ℝ) ∧ (y : ℝ) ≤ t} := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, h.1, lt_of_le_of_lt h.2 ht⟩⟩
    rw [hsub] at e
    rw [measureReal_def, measureReal_def, e]
  -- the CDF identity
  have key : ∀ t : ℝ, ν.real {y : Belief | (y : ℝ) ≤ t} =
      min (μ.real {y : Belief | (y : ℝ) ≤ t}) (s + mass ν) -
        min (μ.real {y : Belief | (y : ℝ) ≤ t}) s := by
    intro t
    have hGle : ν.real {y : Belief | (y : ℝ) ≤ t} ≤ mass ν := measureReal_mono (Set.subset_univ _)
    have hG0 : 0 ≤ ν.real {y : Belief | (y : ℝ) ≤ t} := measureReal_nonneg
    rcases lt_or_ge t a with hta | hat
    · have e1 := split_le μ hta.le
      have e2 := split_le ν hta.le
      have e3 := real_le_of_le hνμ {y : Belief | t < (y : ℝ) ∧ (y : ℝ) ≤ a}
      rw [hlow t hta] at e2 ⊢
      have hF : μ.real {y : Belief | (y : ℝ) ≤ t} ≤ s := by rw [hsdef]; linarith
      rw [min_eq_left (by linarith), min_eq_left hF]; ring
    rcases lt_or_ge t b with htb | hbt
    · have e1 := split_le μ hat
      have e2 := split_le ν hat
      rw [hmid t htb] at e2
      have hG : ν.real {y : Belief | (y : ℝ) ≤ t} = μ.real {y : Belief | (y : ℝ) ≤ t} - s := by
        rw [hsdef]; linarith
      rw [min_eq_left (by linarith), min_eq_right (by linarith), hG]
    · have e1 := split_le μ hat
      have e2 := split_le ν hat
      have e3 := real_le_of_le hνμ {y : Belief | a < (y : ℝ) ∧ (y : ℝ) ≤ t}
      have hcompl : {y : Belief | (y : ℝ) ≤ t}ᶜ = {y : Belief | t < (y : ℝ)} := by ext y; simp
      have e4 := measureReal_add_measureReal_compl (μ := ν) (measurableSet_le_real t)
      rw [hcompl, hhigh t hbt] at e4
      have hG : ν.real {y : Belief | (y : ℝ) ≤ t} = mass ν := by rw [mass]; linarith
      rw [min_eq_right (by rw [hsdef]; linarith), min_eq_right (by rw [hsdef]; linarith), hG]
      ring
  have huniv : {y : Belief | (y : ℝ) ≤ 1} = Set.univ := Set.eq_univ_of_forall fun y => y.2.2
  have hsM : s ≤ mass μ := by
    rw [hsdef, mass]
    have := measureReal_mono (μ := μ) (Set.subset_univ {y : Belief | (y : ℝ) ≤ a})
    linarith [measureReal_nonneg (μ := ν) (s := {y : Belief | (y : ℝ) ≤ a})]
  have hsβ : s + mass ν ≤ mass μ := by
    have k := key 1
    rw [huniv, ← mass, ← mass, min_eq_right hsM] at k
    by_contra hc; push Not at hc
    rw [min_eq_left hc.le] at k
    linarith
  refine ⟨s, hs0, hsβ, ?_⟩
  haveI := isFiniteMeasure_lowPart (μ := μ) s
  haveI := isFiniteMeasure_lowPart (μ := μ) (s + mass ν)
  have hle : lowPart μ s ≤ lowPart μ (s + mass ν) := lowPart_mono (by linarith)
  rw [slice_eq_sub μ s _ hβ]
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Iic_eq, Measure.sub_apply (measurableSet_le_real _) hle]
  have hfin : (lowPart μ (s + mass ν) - lowPart μ s) {y : Belief | (y : ℝ) ≤ (x : ℝ)} ≠ ⊤ := by
    rw [Measure.sub_apply (measurableSet_le_real _) hle]
    exact ne_top_of_le_ne_top (measure_ne_top _ _) tsub_le_self
  rw [← Measure.sub_apply (measurableSet_le_real _) hle]
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hfin).1 ?_
  rw [← measureReal_def, key, Measure.sub_apply (measurableSet_le_real _) hle,
    ENNReal.toReal_sub_of_le (Measure.le_iff'.1 hle _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def, lowPart_cdf μ (by linarith), lowPart_cdf μ hs0]

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

lemma lawX_succ (μ₁ : Measure Belief) (σ : ℕ → Kernel Belief Belief) (t : ℕ) (ht : 1 ≤ t) :
    lawX μ₁ σ (t + 1) = (lawX μ₁ σ t).bind (σ t) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

lemma isProb_lawX (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁] (σ : ℕ → Kernel Belief Belief)
    [∀ t, IsMarkovKernel (σ t)] : ∀ t, IsProbabilityMeasure (lawX μ₁ σ t)
  | 0 => by rw [lawX]; infer_instance
  | 1 => by rw [lawX]; infer_instance
  | (t + 2) => by
    haveI := isProb_lawX μ₁ σ (t + 1)
    rw [lawX]
    exact ⟨by rw [bind_apply_univ]; exact measure_univ⟩

lemma bind_congr_ae {X L : Measure Belief} (hXL : X ≤ L) {κ κ' : Kernel Belief Belief}
    (h : ∀ᵐ x ∂L, κ' x = κ x) : X.bind κ' = X.bind κ := by
  ext s hs
  rw [Measure.bind_apply hs κ'.aemeasurable, Measure.bind_apply hs κ.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_mono hXL h] with x hx
  rw [hx]

lemma natCast_le_of_succ {T : ℕ∞} {t : ℕ} (h : ((t + 1 : ℕ) : ℕ∞) ≤ T) : (t : ℕ∞) ≤ T :=
  le_trans (by exact_mod_cast Nat.le_succ t) h

lemma feas_le_lawX {l : ℝ} {μ₁ : Measure Belief} {σ : ℕ → Kernel Belief Belief}
    [∀ t, IsMarkovKernel (σ t)] {T : ℕ∞} {μ' ν' : ℕ → Measure Belief}
    (h : IsFeasibleSeq l μ₁ σ T μ' ν') :
    ∀ t : ℕ, 1 ≤ t → (t : ℕ∞) ≤ T → μ' t ≤ lawX μ₁ σ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro _; rw [h.1]; exact le_rfl
  | succ t ht ih =>
    intro hT
    rw [h.2.2 t ht hT, lawX_succ μ₁ σ t ht]
    exact (bind_mono Measure.sub_le _).trans (bind_mono (ih (natCast_le_of_succ hT)) _)

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

/-! ### Interval policies parametrized by quantiles -/

/-- Continuation measures of the slice policy with quantile parameters `p t = (s_t, β_t)`. -/
noncomputable def polMu (σ : ℕ → Kernel Belief Belief) (μ₁ : Measure Belief) (p : ℕ → ℝ × ℝ) :
    ℕ → Measure Belief
  | 0 => μ₁
  | 1 => μ₁
  | (t + 2) => (polMu σ μ₁ p (t + 1) - slice (polMu σ μ₁ p (t + 1)) (p (t + 1)).1
      (p (t + 1)).2).bind (σ (t + 1))

/-- Stopped measures of the slice policy. -/
noncomputable def polNu (σ : ℕ → Kernel Belief Belief) (μ₁ : Measure Belief) (p : ℕ → ℝ × ℝ)
    (t : ℕ) : Measure Belief :=
  slice (polMu σ μ₁ p t) (p t).1 (p t).2

lemma polMu_succ (σ : ℕ → Kernel Belief Belief) (μ₁ : Measure Belief) (p : ℕ → ℝ × ℝ) (t : ℕ)
    (ht : 1 ≤ t) : polMu σ μ₁ p (t + 1) = (polMu σ μ₁ p t - polNu σ μ₁ p t).bind (σ t) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

lemma slice_le (μ : Measure Belief) [IsFiniteMeasure μ] (s β : ℝ) : slice μ s β ≤ μ := by
  refine wd_le fun y => ?_
  unfold sliceDens
  linarith [(lowDens_mem (μ := μ) (s + β) y).2, (lowDens_mem (μ := μ) s y).1]

section
variable (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] (μ₁ : Measure Belief)
  [IsProbabilityMeasure μ₁]

lemma polMu_le_lawX (p : ℕ → ℝ × ℝ) : ∀ t, 1 ≤ t → polMu σ μ₁ p t ≤ lawX μ₁ σ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
    rw [polMu_succ σ μ₁ p t ht, lawX_succ μ₁ σ t ht]
    exact bind_mono (Measure.sub_le.trans ih) _

lemma polMu_fin (p : ℕ → ℝ × ℝ) (t : ℕ) : IsFiniteMeasure (polMu σ μ₁ p t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · show IsFiniteMeasure μ₁; infer_instance
  · haveI := isProb_lawX μ₁ σ t
    exact isFiniteMeasure_of_le _ (polMu_le_lawX σ μ₁ p t ht)

lemma polNu_fin (p : ℕ → ℝ × ℝ) (t : ℕ) : IsFiniteMeasure (polNu σ μ₁ p t) := by
  haveI := polMu_fin σ μ₁ p t
  exact isFiniteMeasure_of_le _ (slice_le _ _ _)

/-- The parameters define an interval policy. -/
def GoodP (l : ℝ) (T : ℕ∞) (p : ℕ → ℝ × ℝ) : Prop :=
  ∀ t, InHorizon T t → 0 ≤ (p t).2 ∧
    firstMoment (polNu σ μ₁ p t) = l * mass (polNu σ μ₁ p t)

lemma good_feasible (l : ℝ) (T : ℕ∞) (p : ℕ → ℝ × ℝ) (hp : GoodP σ μ₁ l T p) :
    IsFeasibleSeq l μ₁ σ T (polMu σ μ₁ p) (polNu σ μ₁ p) ∧
      IsIntervalSeq l T (polMu σ μ₁ p) (polNu σ μ₁ p) := by
  refine ⟨⟨rfl, fun t ht => ⟨?_, ?_⟩, fun t ht _ => polMu_succ σ μ₁ p t ht⟩, fun t ht => ?_⟩
  · haveI := polMu_fin σ μ₁ p t
    exact slice_le _ _ _
  · exact le_of_eq (hp t ht).2.symm
  · haveI := polMu_fin σ μ₁ p t
    exact isIntervalMeasure_slice l (hp t ht).1 (hp t ht).2

/-- Every interval policy is a slice policy with parameters in `[0, 1]²`. -/
lemma repr_seq (l : ℝ) (T : ℕ∞) (μ' ν' : ℕ → Measure Belief) (h : IsFeasibleSeq l μ₁ σ T μ' ν')
    (hI : IsIntervalSeq l T μ' ν') :
    ∃ p : ℕ → ℝ × ℝ, (∀ t, (p t).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (p t).2 ∈ Set.Icc (0 : ℝ) 1) ∧
      GoodP σ μ₁ l T p ∧ ∀ t, InHorizon T t → polNu σ μ₁ p t = ν' t := by
  have hex : ∀ t, ∃ q : ℝ × ℝ, (q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2 ∈ Set.Icc (0 : ℝ) 1) ∧
      (InHorizon T t → ν' t = slice (μ' t) q.1 q.2) := by
    intro t
    by_cases ht : InHorizon T t
    · haveI := isProb_lawX μ₁ σ t
      have hle := feas_le_lawX h t ht.1 ht.2
      haveI : IsFiniteMeasure (μ' t) := isFiniteMeasure_of_le _ hle
      obtain ⟨s, hs0, hsβ, heq⟩ := interval_is_slice l (μ' t) (ν' t) (hI t ht)
      have hM : mass (μ' t) ≤ 1 := by
        have := mass_mono hle
        rwa [show mass (lawX μ₁ σ t) = 1 by simp [mass]] at this
      have hβ := mass_nonneg'' (ν' t)
      exact ⟨(s, mass (ν' t)), ⟨⟨hs0, by linarith⟩, ⟨hβ, by linarith⟩⟩, fun _ => heq⟩
    · exact ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, fun h' => absurd h' ht⟩
  choose p hp using hex
  have hμ : ∀ t : ℕ, 1 ≤ t → (t : ℕ∞) ≤ T → polMu σ μ₁ p t = μ' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; exact h.1.symm
    | succ t ht ih =>
      intro hT
      have ih' := ih (natCast_le_of_succ hT)
      rw [polMu_succ σ μ₁ p t ht, h.2.2 t ht hT, polNu, ih',
        ← (hp t).2 ⟨ht, natCast_le_of_succ hT⟩]
  have hν : ∀ t, InHorizon T t → polNu σ μ₁ p t = ν' t := fun t ht => by
    rw [polNu, hμ t ht.1 ht.2, ← (hp t).2 ht]
  refine ⟨p, fun t => (hp t).1, fun t ht => ⟨((hp t).1.2).1, ?_⟩, hν⟩
  rw [hν t ht]
  exact (hI t ht).2.1

end

end PersuadeLearn


open MeasureTheory ProbabilityTheory Filter Topology

namespace PersuadeLearn

set_option linter.unusedSectionVars false

/-! ### Mass and value bounds for feasible sequences -/

/-- Stopped mass in period `t` (zero outside the horizon). -/
noncomputable def hm (T : ℕ∞) (ν : ℕ → Measure Belief) (t : ℕ) : ℝ :=
  if InHorizon T t then mass (ν t) else 0

lemma hm_nonneg (T : ℕ∞) (ν : ℕ → Measure Belief) (t : ℕ) : 0 ≤ hm T ν t := by
  unfold hm; split_ifs
  · exact mass_nonneg'' _
  · exact le_rfl

lemma mass_sum_le {l : ℝ} {μ₁ : Measure Belief} [IsProbabilityMeasure μ₁]
    {σ : ℕ → Kernel Belief Belief} [∀ t, IsMarkovKernel (σ t)] {T : ℕ∞}
    {μ ν : ℕ → Measure Belief} (h : IsFeasibleSeq l μ₁ σ T μ ν) (K : ℕ) :
    ∑ t ∈ Finset.range K, hm T ν t ≤ 1 := by
  let g : ℕ → ℝ := fun K => if InHorizon T K then mass (μ K) else 0
  have hg0 : ∀ K, 0 ≤ g K := fun K => by
    simp only [g]; split_ifs
    · exact mass_nonneg'' _
    · exact le_rfl
  have fin : ∀ t, InHorizon T t → IsFiniteMeasure (μ t) := fun t ht => by
    haveI := isProb_lawX μ₁ σ t
    exact isFiniteMeasure_of_le _ (feas_le_lawX h t ht.1 ht.2)
  have P : ∀ K, 1 ≤ K → ∑ t ∈ Finset.range K, hm T ν t + g K ≤ 1 := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base =>
      simp only [Finset.range_one, Finset.sum_singleton, hm, g]
      have h0 : ¬ InHorizon T 0 := fun h' => absurd h'.1 (by norm_num)
      rw [if_neg h0, zero_add]
      split_ifs
      · rw [h.1]; simp [mass]
      · exact zero_le_one
    | succ K hK ih =>
      rw [Finset.sum_range_succ]
      by_cases hK' : InHorizon T K
      · haveI := fin K hK'
        obtain ⟨hνle, -⟩ := h.2.1 K hK'
        haveI : IsFiniteMeasure (ν K) := isFiniteMeasure_of_le _ hνle
        have e1 : hm T ν K = mass (ν K) := by simp [hm, hK']
        have e2 : g K = mass (μ K) := by simp [g, hK']
        by_cases hK1 : InHorizon T (K + 1)
        · have e3 : g (K + 1) = mass (μ K) - mass (ν K) := by
            simp only [g, if_pos hK1]
            rw [h.2.2 K hK hK1.2, mass_bind, mass_sub hνle]
          rw [e1, e3]; rw [e2] at ih; linarith
        · have e3 : g (K + 1) = 0 := by simp [g, hK1]
          rw [e1, e3]; rw [e2] at ih
          linarith [mass_mono hνle]
      · have e1 : hm T ν K = 0 := by simp [hm, hK']
        have hK1 : ¬ InHorizon T (K + 1) := fun h' =>
          hK' ⟨hK, natCast_le_of_succ h'.2⟩
        have e3 : g (K + 1) = 0 := by simp [g, hK1]
        rw [e1, e3]; linarith [hg0 K]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · linarith [P K hK, hg0 K]

/-- Weights are nonincreasing along the horizon. -/
lemma w_anti {T : ℕ∞} {w : ℕ → ℝ} (hw : IsAdmissibleWeights T w) {K : ℕ} (hK : 1 ≤ K) :
    ∀ t, K ≤ t → (t : ℕ∞) ≤ T → w t ≤ w K := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ t ht ih =>
    intro hT
    exact (hw.2.1 t (hK.trans ht) hT).trans (ih (natCast_le_of_succ hT))

/-- The tail weight. -/
noncomputable def wtail (T : ℕ∞) (w : ℕ → ℝ) (K : ℕ) : ℝ := if (K : ℕ∞) ≤ T then w K else 0

lemma wtail_nonneg {T : ℕ∞} {w : ℕ → ℝ} (hw : IsAdmissibleWeights T w) {K : ℕ} (hK : 1 ≤ K) :
    0 ≤ wtail T w K := by
  unfold wtail; split_ifs with h
  · exact hw.1 K ⟨hK, h⟩
  · exact le_rfl

lemma wtail_tendsto {T : ℕ∞} {w : ℕ → ℝ} (hw : IsAdmissibleWeights T w) :
    Tendsto (wtail T w) atTop (𝓝 0) := by
  by_cases hT : T = ⊤
  · have : wtail T w = w := funext fun K => by simp [wtail, hT]
    rw [this]; exact hw.2.2 hT
  · obtain ⟨n, rfl⟩ := WithTop.ne_top_iff_exists.1 hT
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop n] with K hK
    have : ¬ ((K : ℕ∞) ≤ (n : ℕ∞)) := by
      intro h'; exact absurd (by exact_mod_cast h' : K ≤ n) (not_le.2 hK)
    show (0 : ℝ) = wtail (n : ℕ∞) w K
    rw [wtail, if_neg this]

/-- The summand of the value. -/
noncomputable def va (T : ℕ∞) (w : ℕ → ℝ) (ν : ℕ → Measure Belief) (t : ℕ) : ℝ :=
  if InHorizon T t then w t * mass (ν t) else 0

lemma va_nonneg {T : ℕ∞} {w : ℕ → ℝ} (hw : IsAdmissibleWeights T w) (ν : ℕ → Measure Belief)
    (t : ℕ) : 0 ≤ va T w ν t := by
  unfold va; split_ifs with h
  · exact mul_nonneg (hw.1 t h) (mass_nonneg'' _)
  · exact le_rfl

lemma va_le {T : ℕ∞} {w : ℕ → ℝ} (hw : IsAdmissibleWeights T w) (ν : ℕ → Measure Belief)
    {K : ℕ} (hK : 1 ≤ K) (t : ℕ) (ht : K ≤ t) : va T w ν t ≤ wtail T w K * hm T ν t := by
  unfold va hm
  split_ifs with h
  · have hKT : (K : ℕ∞) ≤ T := le_trans (by exact_mod_cast ht) h.2
    simp only [wtail, if_pos hKT]
    exact mul_le_mul_of_nonneg_right (w_anti hw hK t ht h.2) (mass_nonneg'' _)
  · simp

lemma seqValue_eq (T : ℕ∞) (w : ℕ → ℝ) (ν : ℕ → Measure Belief) :
    seqValue T w ν = ∑' t, va T w ν t := rfl

section
variable {l : ℝ} {μ₁ : Measure Belief} [IsProbabilityMeasure μ₁]
    {σ : ℕ → Kernel Belief Belief} [∀ t, IsMarkovKernel (σ t)] {T : ℕ∞} {w : ℕ → ℝ}
    {μ ν : ℕ → Measure Belief}

lemma va_summable (hw : IsAdmissibleWeights T w) (h : IsFeasibleSeq l μ₁ σ T μ ν) :
    Summable (va T w ν) := by
  refine summable_of_sum_range_le (c := wtail T w 1) (va_nonneg hw ν) fun N => ?_
  calc ∑ i ∈ Finset.range N, va T w ν i ≤ ∑ i ∈ Finset.range N, wtail T w 1 * hm T ν i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp [va, hm, InHorizon]
        · exact va_le hw ν le_rfl i hi
    _ = wtail T w 1 * ∑ i ∈ Finset.range N, hm T ν i := by rw [Finset.mul_sum]
    _ ≤ wtail T w 1 * 1 :=
        mul_le_mul_of_nonneg_left (mass_sum_le h N) (wtail_nonneg hw le_rfl)
    _ = wtail T w 1 := mul_one _

lemma value_le_partial (hw : IsAdmissibleWeights T w) (h : IsFeasibleSeq l μ₁ σ T μ ν) {K : ℕ}
    (hK : 1 ≤ K) : seqValue T w ν ≤ ∑ t ∈ Finset.range K, va T w ν t + wtail T w K := by
  rw [seqValue_eq, ← (va_summable hw h).sum_add_tsum_nat_add K]
  refine add_le_add le_rfl ?_
  refine Real.tsum_le_of_sum_range_le (fun i => va_nonneg hw ν _) fun N => ?_
  calc ∑ i ∈ Finset.range N, va T w ν (i + K) ≤
        ∑ i ∈ Finset.range N, wtail T w K * hm T ν (i + K) :=
        Finset.sum_le_sum fun i _ => va_le hw ν hK _ (by omega)
    _ = wtail T w K * ∑ i ∈ Finset.range N, hm T ν (K + i) := by
        rw [Finset.mul_sum]; simp only [add_comm]
    _ ≤ wtail T w K * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (wtail_nonneg hw hK)
        have e := Finset.sum_range_add (hm T ν) K N
        have h1 := mass_sum_le h (K + N)
        have h2 : 0 ≤ ∑ i ∈ Finset.range K, hm T ν i :=
          Finset.sum_nonneg fun i _ => hm_nonneg T ν i
        linarith
    _ = wtail T w K := mul_one _

lemma partial_le_value (hw : IsAdmissibleWeights T w) (h : IsFeasibleSeq l μ₁ σ T μ ν) (K : ℕ) :
    ∑ t ∈ Finset.range K, va T w ν t ≤ seqValue T w ν :=
  (va_summable hw h).sum_le_tsum _ (fun i _ => va_nonneg hw ν i)

lemma value_le_bound (hw : IsAdmissibleWeights T w) (h : IsFeasibleSeq l μ₁ σ T μ ν) :
    seqValue T w ν ≤ wtail T w 1 := by
  have := value_le_partial hw h (K := 1) le_rfl
  simp only [Finset.range_one, Finset.sum_singleton, va, InHorizon] at this
  simpa using this

end

/-! ### Convergence in the total-variation sense -/

/-- `A n → B` in total variation. -/
def Conv (A : ℕ → Measure Belief) (B : Measure Belief) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, Near (A n) B ε ∧ Near B (A n) ε

lemma conv_const (B : Measure Belief) : Conv (fun _ => B) B := fun ε hε =>
  Eventually.of_forall fun _ => ⟨(Near.of_le le_rfl).mono hε.le, (Near.of_le le_rfl).mono hε.le⟩

lemma Conv.bind {A : ℕ → Measure Belief} {B : Measure Belief} (h : Conv A B)
    (κ : Kernel Belief Belief) [IsMarkovKernel κ] :
    Conv (fun n => (A n).bind κ) (B.bind κ) := fun ε hε => by
  filter_upwards [h ε hε] with n hn
  exact ⟨hn.1.bind κ, hn.2.bind κ⟩

lemma Conv.sub {A C : ℕ → Measure Belief} {B D : Measure Belief}
    (hAf : ∀ n, IsFiniteMeasure (A n)) [IsFiniteMeasure B] (hA : Conv A B) (hC : Conv C D)
    (hCA : ∀ n, C n ≤ A n) (hDB : D ≤ B) : Conv (fun n => A n - C n) (B - D) := fun ε hε => by
  filter_upwards [hA (ε / 2) (by linarith), hC (ε / 2) (by linarith)] with n h1 h2
  haveI := hAf n
  refine ⟨(h1.1.sub h2.2 hDB).mono (by linarith), (h1.2.sub h2.1 (hCA n)).mono (by linarith)⟩

lemma Conv.mass {A : ℕ → Measure Belief} {B : Measure Belief}
    (hAf : ∀ n, IsFiniteMeasure (A n)) [IsFiniteMeasure B] (h : Conv A B) :
    Tendsto (fun n => mass (A n)) atTop (𝓝 (mass B)) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε / 2) (by linarith))
  refine ⟨N, fun n hn => ?_⟩
  haveI := hAf n
  have k1 := (hN n hn.le).1.mass_le
  have k2 := (hN n hn.le).2.mass_le
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

lemma Conv.fm {A : ℕ → Measure Belief} {B : Measure Belief}
    (hAf : ∀ n, IsFiniteMeasure (A n)) [IsFiniteMeasure B] (h : Conv A B) :
    Tendsto (fun n => firstMoment (A n)) atTop (𝓝 (firstMoment B)) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε / 2) (by linarith))
  refine ⟨N, fun n hn => ?_⟩
  haveI := hAf n
  have k1 := (hN n hn.le).1.fm_le
  have k2 := (hN n hn.le).2.fm_le
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

lemma conv_lowPart {A : ℕ → Measure Belief} {B : Measure Belief}
    (hAf : ∀ n, IsFiniteMeasure (A n)) [IsFiniteMeasure B] (h : Conv A B) {m : ℕ → ℝ} {m₀ : ℝ}
    (hm : Tendsto m atTop (𝓝 m₀)) : Conv (fun n => lowPart (A n) (m n)) (lowPart B m₀) := by
  intro ε hε
  have hm' := (Metric.tendsto_atTop.1 hm) (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := hm'
  filter_upwards [h (ε / 6) (by linarith), eventually_ge_atTop N] with n hn hnN
  haveI := hAf n
  have hd : |m n - m₀| < ε / 2 := by rw [← Real.dist_eq]; exact hN n hnN
  have k1 := (lowPart_near_m (A n) (m n) m₀).trans (lowPart_near hn.1 hn.2 m₀)
  have k2 := (lowPart_near hn.2 hn.1 m₀).trans (lowPart_near_m (A n) m₀ (m n))
  rw [abs_sub_comm] at k2
  exact ⟨k1.mono (by linarith), k2.mono (by linarith)⟩

lemma conv_slice {A : ℕ → Measure Belief} {B : Measure Belief}
    (hAf : ∀ n, IsFiniteMeasure (A n)) [IsFiniteMeasure B] (h : Conv A B) {s β : ℕ → ℝ}
    {s₀ β₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀)) (hβ : Tendsto β atTop (𝓝 β₀))
    (hβn : ∀ n, 0 ≤ β n) (hβ₀ : 0 ≤ β₀) :
    Conv (fun n => slice (A n) (s n) (β n)) (slice B s₀ β₀) := by
  have e : (fun n => slice (A n) (s n) (β n)) =
      fun n => lowPart (A n) (s n + β n) - lowPart (A n) (s n) := funext fun n => by
    haveI := hAf n; exact slice_eq_sub _ _ _ (hβn n)
  rw [e, slice_eq_sub B s₀ β₀ hβ₀]
  haveI := isFiniteMeasure_lowPart (μ := B) (s₀ + β₀)
  exact Conv.sub (fun n => by haveI := hAf n; exact isFiniteMeasure_lowPart _)
    (conv_lowPart hAf h (hs.add hβ)) (conv_lowPart hAf h hs)
    (fun n => by haveI := hAf n; exact lowPart_mono (by linarith [hβn n]))
    (lowPart_mono (by linarith))

end PersuadeLearn


open MeasureTheory ProbabilityTheory Filter Topology

namespace PersuadeLearn

set_option linter.unusedSectionVars false

section
variable (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] (μ₁ : Measure Belief)
  [IsProbabilityMeasure μ₁]

lemma pol_conv (P : ℕ → ℕ → ℝ × ℝ) (p : ℕ → ℝ × ℝ)
    (hP : ∀ t, Tendsto (fun n => P n t) atTop (𝓝 (p t))) (hβ : ∀ n t, 0 ≤ (P n t).2)
    (hβ' : ∀ t, 0 ≤ (p t).2) :
    ∀ t, Conv (fun n => polMu σ μ₁ (P n) t) (polMu σ μ₁ p t) ∧
      Conv (fun n => polNu σ μ₁ (P n) t) (polNu σ μ₁ p t) := by
  have hν : ∀ t, Conv (fun n => polMu σ μ₁ (P n) t) (polMu σ μ₁ p t) →
      Conv (fun n => polNu σ μ₁ (P n) t) (polNu σ μ₁ p t) := fun t h => by
    haveI := polMu_fin σ μ₁ p t
    exact conv_slice (fun n => polMu_fin σ μ₁ (P n) t) h
      ((continuous_fst.tendsto _).comp (hP t)) ((continuous_snd.tendsto _).comp (hP t))
      (fun n => hβ n t) (hβ' t)
  have hμ1 : ∀ t, Conv (fun n => polMu σ μ₁ (P n) (t + 1)) (polMu σ μ₁ p (t + 1)) := by
    intro t
    induction t with
    | zero => exact conv_const μ₁
    | succ t ih =>
      have ihν := hν (t + 1) ih
      haveI := polMu_fin σ μ₁ p (t + 1)
      exact (Conv.sub (fun n => polMu_fin σ μ₁ (P n) (t + 1)) ih ihν
        (fun n => by haveI := polMu_fin σ μ₁ (P n) (t + 1); exact slice_le _ _ _)
        (slice_le _ _ _)).bind (σ (t + 1))
  have hμ : ∀ t, Conv (fun n => polMu σ μ₁ (P n) t) (polMu σ μ₁ p t) := by
    intro t
    rcases t with _ | t
    · exact conv_const μ₁
    · exact hμ1 t
  exact fun t => ⟨hμ t, hν t (hμ t)⟩

theorem proposition_2_proof (l : ℝ) (T : ℕ∞) (w : ℕ → ℝ) (hw : IsAdmissibleWeights T w) :
    ∃ μ ν : ℕ → Measure Belief, IsFeasibleSeq l μ₁ σ T μ ν ∧ IsIntervalSeq l T μ ν ∧
      ∀ μ' ν' : ℕ → Measure Belief, IsFeasibleSeq l μ₁ σ T μ' ν' → IsIntervalSeq l T μ' ν' →
        seqValue T w ν' ≤ seqValue T w ν := by
  set S := {v | ∃ μ ν : ℕ → Measure Belief, IsFeasibleSeq l μ₁ σ T μ ν ∧
    IsIntervalSeq l T μ ν ∧ seqValue T w ν = v} with hS
  have hgood0 : GoodP σ μ₁ l T (fun _ => ((0 : ℝ), (0 : ℝ))) := fun t _ => by
    refine ⟨le_rfl, ?_⟩
    haveI := polMu_fin σ μ₁ (fun _ => ((0 : ℝ), (0 : ℝ))) t
    have : polNu σ μ₁ (fun _ => ((0 : ℝ), (0 : ℝ))) t = 0 := by
      rw [polNu, slice_eq_sub _ _ _ le_rfl, add_zero, Measure.sub_self]
    rw [this]; simp [firstMoment, mass]
  have hne : S.Nonempty := ⟨_, _, _, (good_feasible σ μ₁ l T _ hgood0).1,
    (good_feasible σ μ₁ l T _ hgood0).2, rfl⟩
  have hbdd : BddAbove S := ⟨wtail T w 1, by
    rintro v ⟨μ, ν, hf, -, rfl⟩; exact value_le_bound hw hf⟩
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup hne hbdd
  have hrep : ∀ n, ∃ q : ℕ → ℝ × ℝ,
      (∀ t, (q t).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (q t).2 ∈ Set.Icc (0 : ℝ) 1) ∧
      GoodP σ μ₁ l T q ∧ seqValue T w (polNu σ μ₁ q) = u n := by
    intro n
    obtain ⟨μ', ν', hf, hI, hv⟩ := huS n
    obtain ⟨q, hq, hg, hνq⟩ := repr_seq σ μ₁ l T μ' ν' hf hI
    refine ⟨q, hq, hg, ?_⟩
    rw [← hv, seqValue_eq, seqValue_eq]
    congr 1; funext t
    unfold va; split_ifs with ht
    · rw [hνq t ht]
    · rfl
  choose P hPK hPg hPv using hrep
  set Kset : Set (ℕ → ℝ × ℝ) :=
    Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) with hKset
  have hKc : IsCompact Kset := isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc
  obtain ⟨p, hpK, φ, hφ, hlim⟩ := hKc.tendsto_subseq (x := P) (fun n => by
    simp only [hKset, Set.mem_pi, Set.mem_univ, Set.mem_prod, forall_true_left]
    exact fun t => hPK n t)
  have hpb : ∀ t, (p t).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (p t).2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    have := hpK t (Set.mem_univ t)
    exact this
  have hPt : ∀ t, Tendsto (fun n => P (φ n) t) atTop (𝓝 (p t)) := fun t =>
    ((continuous_apply t).tendsto _).comp hlim
  have hconv := pol_conv σ μ₁ (fun n => P (φ n)) p hPt (fun n t => (hPK (φ n) t).2.1)
    (fun t => (hpb t).2.1)
  have hgood : GoodP σ μ₁ l T p := fun t ht => by
    refine ⟨(hpb t).2.1, ?_⟩
    haveI := polNu_fin σ μ₁ p t
    have h1 := (hconv t).2.fm (fun n => polNu_fin σ μ₁ (P (φ n)) t)
    have h2 := ((hconv t).2.mass (fun n => polNu_fin σ μ₁ (P (φ n)) t)).const_mul l
    have e : (fun n => firstMoment (polNu σ μ₁ (P (φ n)) t)) =
        fun n => l * mass (polNu σ μ₁ (P (φ n)) t) := funext fun n => (hPg (φ n) t ht).2
    rw [e] at h1
    exact tendsto_nhds_unique h1 h2
  obtain ⟨hfeas, hint⟩ := good_feasible σ μ₁ l T p hgood
  refine ⟨_, _, hfeas, hint, fun μ' ν' hf' hI' => ?_⟩
  have hv' : seqValue T w ν' ≤ sSup S := le_csSup hbdd ⟨μ', ν', hf', hI', rfl⟩
  refine hv'.trans ?_
  have hu' : Tendsto (fun n => u (φ n)) atTop (𝓝 (sSup S)) := hu.comp hφ.tendsto_atTop
  have hKb : ∀ K, 1 ≤ K → sSup S ≤ seqValue T w (polNu σ μ₁ p) + wtail T w K := by
    intro K hK1
    have hlimsum : Tendsto (fun n => ∑ t ∈ Finset.range K, va T w (polNu σ μ₁ (P (φ n))) t +
        wtail T w K) atTop
        (𝓝 (∑ t ∈ Finset.range K, va T w (polNu σ μ₁ p) t + wtail T w K)) := by
      refine Tendsto.add_const _ (tendsto_finset_sum _ fun t _ => ?_)
      unfold va
      split_ifs
      · haveI := polNu_fin σ μ₁ p t
        exact ((hconv t).2.mass (fun n => polNu_fin σ μ₁ (P (φ n)) t)).const_mul (w t)
      · exact tendsto_const_nhds
    have hle : ∀ n, u (φ n) ≤ ∑ t ∈ Finset.range K, va T w (polNu σ μ₁ (P (φ n))) t +
        wtail T w K := fun n => by
      rw [← hPv (φ n)]
      exact value_le_partial hw (good_feasible σ μ₁ l T (P (φ n)) (hPg (φ n))).1 hK1
    have := le_of_tendsto_of_tendsto' hu' hlimsum hle
    linarith [partial_le_value hw hfeas K]
  have hwt : Tendsto (fun K => seqValue T w (polNu σ μ₁ p) + wtail T w K) atTop
      (𝓝 (seqValue T w (polNu σ μ₁ p) + 0)) := tendsto_const_nhds.add (wtail_tendsto hw)
  rw [add_zero] at hwt
  exact ge_of_tendsto hwt ((eventually_ge_atTop 1).mono fun K hK => hKb K hK)

end

end PersuadeLearn


open MeasureTheory ProbabilityTheory

open PersuadeLearn in
theorem solution (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (μ₁ : Measure Belief)
    [IsProbabilityMeasure μ₁] (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)]
    (T : ℕ∞) (hσ : IsMartingaleKernels T σ) (w : ℕ → ℝ) (hw : IsAdmissibleWeights T w) :
    ∃ μ ν : ℕ → Measure Belief, IsFeasibleSeq l μ₁ σ T μ ν ∧ IsIntervalSeq l T μ ν ∧
      ∀ μ' ν' : ℕ → Measure Belief, IsFeasibleSeq l μ₁ σ T μ' ν' → IsIntervalSeq l T μ' ν' →
        seqValue T w ν' ≤ seqValue T w ν :=
  proposition_2_proof σ μ₁ l T w hw
