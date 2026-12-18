-- Prove2me | solution 1 for RobustTrust.mva_attains_every_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:13:55.857396+00:00
-- url     : https://prove2.me/submissions/6fea86ca-d41f-4924-ba7b-edd6001d411d

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
import Theorems.hex_47.hex_71.Thm_RobustTrust_mva_le_half
import Theorems.hex_84.hex_11.Thm_RobustTrust_mva_ge_inv_rank
open MeasureTheory ProbabilityTheory Set

namespace MvaAtt
open RobustTrust

variable {Ω : Type} [Fintype Ω]

lemma cont_coord (ω : Ω) : Continuous (fun a : Belief Ω => a.1 ω) :=
  (continuous_apply ω).comp continuous_subtype_val

lemma meas_coord (ω : Ω) : Measurable (fun a : Belief Ω => a.1 ω) := (cont_coord ω).measurable

lemma coord_mem (a : Belief Ω) (ω : Ω) : a.1 ω ∈ Icc (0:ℝ) 1 :=
  ⟨a.2.1 ω, by
    have h := a.2.2
    rw [← h]
    exact Finset.single_le_sum (fun i _ => a.2.1 i) (Finset.mem_univ ω)⟩

lemma integrable_coord (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) (c : ℝ) :
    Integrable (fun s : Belief Ω => s.1 ω - c) τ := by
  refine Integrable.sub ?_ (integrable_const c)
  refine Integrable.of_bound (meas_coord ω).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall (fun s => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(coord_mem s ω).1, (coord_mem s ω).2])

lemma integrable_coord0 (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) :
    Integrable (fun s : Belief Ω => s.1 ω) τ :=
  (integrable_coord τ ω 0).congr (Filter.Eventually.of_forall (fun s => by simp))

/-- Real value of the message law. -/
lemma msgLaw_real (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1)
    (β : ReportStrat Ω) (A : Set (Belief Ω)) (hA : MeasurableSet A) :
    (msgLaw τ α β A).toReal = α * (τ A).toReal + (1 - α) * ∫ s, (β.1 s A).toReal ∂τ := by
  haveI := β.2
  unfold msgLaw
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.bind_apply hA β.1.aemeasurable, smul_eq_mul, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.1,
      ENNReal.toReal_ofReal (by linarith [hα.2])]
    congr 2
    rw [integral_toReal]
    · exact (β.1.measurable_coe hA).aemeasurable
    · exact Filter.Eventually.of_forall (fun s => measure_lt_top _ _)
  · refine ne_top_of_le_ne_top (ENNReal.one_ne_top) ?_
    calc ∫⁻ s, β.1 s A ∂τ ≤ ∫⁻ _s, 1 ∂τ := lintegral_mono (fun s => prob_le_one)
      _ = 1 := by simp

/-- Uninformativeness in terms of the centred coordinates. -/
lemma uninf_iff (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (β : ReportStrat Ω) :
    IsUninformative τ α β μ₀ ↔ ∀ (ω : Ω) (A : Set (Belief Ω)), MeasurableSet A →
      α * ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ +
        (1 - α) * ∫ s, (s.1 ω - μ₀.1 ω) * (β.1 s A).toReal ∂τ = 0 := by
  haveI := β.2
  have key : ∀ (ω : Ω) (A : Set (Belief Ω)), MeasurableSet A →
      (∫ m in A, (μ₀.1 ω) ∂(msgLaw τ α β) -
        (α * ∫ s in A, s.1 ω ∂τ + (1 - α) * ∫ s, s.1 ω * (β.1 s A).toReal ∂τ)) =
      -(α * ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ +
        (1 - α) * ∫ s, (s.1 ω - μ₀.1 ω) * (β.1 s A).toReal ∂τ) := by
    intro ω A hA
    rw [setIntegral_const, smul_eq_mul, measureReal_def, msgLaw_real τ α hα β A hA]
    have hb : ∀ s, (β.1 s A).toReal ∈ Icc (0:ℝ) 1 := fun s =>
      ⟨ENNReal.toReal_nonneg, by
        have := prob_le_one (μ := β.1 s) (s := A)
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)⟩
    have i1 : Integrable (fun s : Belief Ω => s.1 ω * (β.1 s A).toReal) τ := by
      refine Integrable.of_bound ((meas_coord ω).mul
        (β.1.measurable_coe hA).ennreal_toReal).aestronglyMeasurable 1 ?_
      exact Filter.Eventually.of_forall (fun s => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coord_mem s ω).1,
          abs_of_nonneg (hb s).1]
        nlinarith [(coord_mem s ω).1, (coord_mem s ω).2, (hb s).1, (hb s).2])
    have i2 : Integrable (fun s : Belief Ω => (β.1 s A).toReal) τ := by
      refine Integrable.of_bound (β.1.measurable_coe hA).ennreal_toReal.aestronglyMeasurable 1 ?_
      exact Filter.Eventually.of_forall (fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb s).1]; exact (hb s).2)
    have e1 : ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ = ∫ s in A, s.1 ω ∂τ - (τ A).toReal * μ₀.1 ω := by
      rw [integral_sub, setIntegral_const, smul_eq_mul, measureReal_def]
      · exact (integrable_coord0 τ ω).integrableOn
      · exact integrable_const _
    have e2 : ∫ s, (s.1 ω - μ₀.1 ω) * (β.1 s A).toReal ∂τ =
        ∫ s, s.1 ω * (β.1 s A).toReal ∂τ - μ₀.1 ω * ∫ s, (β.1 s A).toReal ∂τ := by
      rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
      congr 1; funext s; ring
    rw [e1, e2]; ring
  constructor
  · intro h ω A hA
    have := key ω A hA
    rw [h.2 ω A hA, sub_self] at this
    linarith
  · intro h
    refine ⟨measurable_const, fun ω A hA => ?_⟩
    have := key ω A hA
    rw [h ω A hA, neg_zero] at this
    linarith

section Finite
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- uniform atomic measure on finitely many beliefs -/
noncomputable def τa (s : ι → Belief Ω) : Measure (Belief Ω) :=
  ∑ i, ENNReal.ofReal (1 / Fintype.card ι) • Measure.dirac (s i)

lemma τa_prob [Nonempty ι] (s : ι → Belief Ω) : IsProbabilityMeasure (τa s) := by
  constructor
  simp only [τa, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_one_div_cancel this, ENNReal.ofReal_one]

lemma int_τa (s : ι → Belief Ω) (f : Belief Ω → ℝ) :
    ∫ x, f x ∂(τa s) = ∑ i, (1 / (Fintype.card ι : ℝ)) * f (s i) := by
  unfold τa
  rw [integral_finsetSum_measure (fun i _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  congr 1; funext i
  rw [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity)]

lemma setint_τa (s : ι → Belief Ω) (f : Belief Ω → ℝ) (A : Set (Belief Ω)) (hA : MeasurableSet A) :
    ∫ x in A, f x ∂(τa s) = ∑ i, (1 / (Fintype.card ι : ℝ)) * A.indicator f (s i) := by
  rw [← integral_indicator hA, int_τa]

lemma ind_single (s : ι → Belief Ω) (hs : Function.Injective s) (f : Belief Ω → ℝ) (k : ι) :
    ∑ i, (1 / (Fintype.card ι : ℝ)) * ({s k} : Set (Belief Ω)).indicator f (s i) =
      (1 / (Fintype.card ι : ℝ)) * f (s k) := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    have : s i ∉ ({s k} : Set (Belief Ω)) := fun h => hik (hs h)
    simp [Set.indicator_of_notMem this]
  · simp

/-- column conditions from uninformativeness -/
lemma upper_cols (μ₀ : Belief Ω) [Nonempty ι] (s : ι → Belief Ω) (hs : Function.Injective s)
    (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1) (β : ReportStrat Ω)
    (hβ : @IsUninformative Ω _ (τa s) α β μ₀) :
    (∀ k ω, α * (s k).1 ω - α * μ₀.1 ω + (1 - α) * ∑ i, (β.1 (s i) {s k}).toReal *
        ((s i).1 ω - μ₀.1 ω) = 0) ∧
      ∀ i, ∑ k, (β.1 (s i) {s k}).toReal ≤ 1 := by
  haveI := τa_prob s
  haveI := β.2
  have hK : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  constructor
  · intro k ω
    have h := (uninf_iff μ₀ (τa s) α hα β).1 hβ ω {s k} (measurableSet_singleton _)
    rw [setint_τa _ _ _ (measurableSet_singleton _), ind_single s hs, int_τa] at h
    have e1 : ∑ i, (1 / (Fintype.card ι : ℝ)) * (((s i).1 ω - μ₀.1 ω) * (β.1 (s i) {s k}).toReal) =
        (1 / (Fintype.card ι : ℝ)) * ∑ i, (β.1 (s i) {s k}).toReal * ((s i).1 ω - μ₀.1 ω) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [e1] at h
    have : (1 / (Fintype.card ι : ℝ)) * (α * (s k).1 ω - α * μ₀.1 ω + (1 - α) * ∑ i,
        (β.1 (s i) {s k}).toReal * ((s i).1 ω - μ₀.1 ω)) = 0 := by
      rw [← h]; ring
    rcases mul_eq_zero.1 this with h0 | h0
    · exfalso; have : 0 < 1 / (Fintype.card ι : ℝ) := by positivity
      linarith
    · exact h0
  · intro i
    have hsum : ∑ k, β.1 (s i) {s k} = β.1 (s i) (Finset.univ.image s : Finset (Belief Ω)) := by
      rw [← MeasureTheory.sum_measure_singleton, Finset.sum_image (fun a _ b _ h => hs h)]
    rw [← ENNReal.toReal_sum (fun k _ => measure_ne_top _ _), hsum]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- a report kernel with prescribed transition matrix on the atoms -/
lemma lower_kernel (μ₀ : Belief Ω) [Nonempty ι] (s : ι → Belief Ω) (hs : Function.Injective s)
    (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1) (B : ι → ι → ℝ) (hB0 : ∀ i k, 0 ≤ B i k)
    (hB1 : ∀ i, ∑ k, B i k = 1)
    (hcol : ∀ k ω, α * ((s k).1 ω - μ₀.1 ω) + (1 - α) * ∑ i, B i k * ((s i).1 ω - μ₀.1 ω) = 0) :
    ∃ β : ReportStrat Ω, @IsUninformative Ω _ (τa s) α β μ₀ := by
  classical
  haveI := τa_prob s
  set K : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hKdef
  have hK : (0:ℝ) < K := by rw [hKdef]; exact_mod_cast Fintype.card_pos
  set g : ι → Belief Ω → ℝ := fun k x => ∑ i, ({s i} : Set (Belief Ω)).indicator (fun _ => B i k) x +
    ((range s)ᶜ).indicator (fun _ => 1 / K) x with hg
  have hgm : ∀ k, Measurable (g k) := by
    intro k
    refine (Finset.measurable_sum _ (fun i _ => measurable_const.indicator
      (measurableSet_singleton _))).add (measurable_const.indicator
      (finite_range s).measurableSet.compl)
  have hgat : ∀ i k, g k (s i) = B i k := by
    intro i k
    simp only [hg]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have : s i ∉ ({s j} : Set (Belief Ω)) := fun h => hji (hs h).symm
      simp [Set.indicator_of_notMem this]
    · simp
  have hg0 : ∀ k x, 0 ≤ g k x := by
    intro k x
    simp only [hg]
    refine add_nonneg (Finset.sum_nonneg (fun i _ => ?_)) ?_
    · by_cases h : x ∈ ({s i} : Set (Belief Ω))
      · rw [Set.indicator_of_mem h]; exact hB0 i k
      · rw [Set.indicator_of_notMem h]
    · by_cases h : x ∈ (range s)ᶜ
      · rw [Set.indicator_of_mem h]; positivity
      · rw [Set.indicator_of_notMem h]
  have hg1 : ∀ x, ∑ k, g k x = 1 := by
    intro x
    by_cases hx : x ∈ range s
    · obtain ⟨i, rfl⟩ := hx
      simp_rw [hgat]; exact hB1 i
    · have : ∀ k, g k x = 1 / K := by
        intro k
        simp only [hg]
        have h1 : ∀ i, x ∉ ({s i} : Set (Belief Ω)) := fun i h => hx ⟨i, h.symm⟩
        simp [Set.indicator_of_notMem (h1 _), Set.indicator_of_mem (show x ∈ (range s)ᶜ from hx)]
      simp_rw [this]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hKdef]
      field_simp
  let βf : Belief Ω → Measure (Belief Ω) :=
    fun x => ∑ k, ENNReal.ofReal (g k x) • Measure.dirac (s k)
  have hβapp : ∀ x A, βf x A = ∑ k, ENNReal.ofReal (g k x) * Measure.dirac (s k) A := by
    intro x A
    simp [βf, Measure.coe_finset_sum]
  have hβm : Measurable βf := by
    refine Measure.measurable_of_measurable_coe _ (fun A hA => ?_)
    simp_rw [hβapp]
    exact Finset.measurable_sum _ (fun k _ =>
      (ENNReal.measurable_ofReal.comp (hgm k)).mul_const _)
  let β' : Kernel (Belief Ω) (Belief Ω) := ⟨βf, hβm⟩
  have hmark : IsMarkovKernel β' := by
    refine ⟨fun x => ⟨?_⟩⟩
    show βf x univ = 1
    rw [hβapp]
    simp only [Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hg0 k x), hg1, ENNReal.ofReal_one]
  let β : ReportStrat Ω := ⟨β', hmark⟩
  refine ⟨β, (uninf_iff μ₀ (τa s) α hα β).2 fun ω A hA => ?_⟩
  have hreal : ∀ i, (β.1 (s i) A).toReal = ∑ k, B i k * A.indicator (fun _ => (1:ℝ)) (s k) := by
    intro i
    show (βf (s i) A).toReal = _
    rw [hβapp, ENNReal.toReal_sum (fun k _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _))]
    congr 1; funext k
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg0 k _), hgat]
    congr 1
    by_cases h : s k ∈ A
    · simp [Measure.dirac_apply' _ hA, Set.indicator_of_mem h]
    · simp [Measure.dirac_apply' _ hA, Set.indicator_of_notMem h]
  rw [setint_τa _ _ _ hA, int_τa]
  simp_rw [hreal]
  -- rearrange
  have e : ∀ i, A.indicator (fun s : Belief Ω => s.1 ω - μ₀.1 ω) (s i) =
      A.indicator (fun _ => (1:ℝ)) (s i) * ((s i).1 ω - μ₀.1 ω) := by
    intro i
    by_cases h : s i ∈ A
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  simp_rw [e]
  have key : α * ∑ i, 1 / K * (A.indicator (fun _ => (1:ℝ)) (s i) * ((s i).1 ω - μ₀.1 ω)) +
      (1 - α) * ∑ i, 1 / K * (((s i).1 ω - μ₀.1 ω) *
        ∑ k, B i k * A.indicator (fun _ => (1:ℝ)) (s k)) =
      1 / K * ∑ k, A.indicator (fun _ => (1:ℝ)) (s k) *
        (α * ((s k).1 ω - μ₀.1 ω) + (1 - α) * ∑ i, B i k * ((s i).1 ω - μ₀.1 ω)) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    · congr 1; funext i; ring
    · rw [Finset.sum_comm]; congr 1; funext k; congr 1; funext i; ring
  rw [key]
  simp_rw [hcol]
  simp

end Finite

section Family
variable {j : ℕ}

/-- coefficients of the atom directions in the basis `u_i` -/
def acoef (δ : ℝ) : Option (Option (Fin (j+2))) → Fin (j+2) → ℝ
  | none, i => if i = 0 then -(1 - δ) else 0
  | some none, i => if i = 0 then 1 else 0
  | some (some i'), i => if i' = 0 then (if i = 0 then -δ else -1) else (if i = i' then 1 else 0)

lemma acoef_R1 (δ : ℝ) (i : Fin (j+2)) :
    ∑ i', acoef δ (some (some i')) i + δ * acoef δ (some none) i = 0 := by
  by_cases hi : i = 0
  · subst hi
    simp only [acoef]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb, Ne.symm hb]
    · simp
  · simp only [acoef, hi, if_false, mul_zero, add_zero]
    have : ∀ i' : Fin (j+2), (if i' = 0 then (-1 : ℝ) else if i = i' then 1 else 0) =
        -(if i' = 0 then 1 else 0) + (if i' = i then 1 else 0) := by
      intro i'
      by_cases h0 : i' = 0
      · subst h0; simp [Ne.symm hi, hi]
      · by_cases h1 : i' = i
        · subst h1; simp [h0]
        · simp [h0, h1, Ne.symm h1]
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring

lemma acoef_R2 (δ : ℝ) (i : Fin (j+2)) :
    (1 - δ) * acoef δ (some none) i + acoef δ none i = 0 := by
  by_cases hi : i = 0 <;> simp [acoef, hi]

lemma acoef_struct (δ : ℝ) (c : Option (Option (Fin (j+2))) → ℝ)
    (h : ∀ i, ∑ o, c o * acoef δ o i = 0) :
    (∀ i', c (some (some i')) = c (some (some 0))) ∧
      c (some none) = δ * c (some (some 0)) + (1 - δ) * c none := by
  constructor
  · intro i'
    by_cases hi' : i' = 0
    · rw [hi']
    have := h i'
    rw [Fintype.sum_option, Fintype.sum_option] at this
    simp only [acoef, hi', if_false, mul_zero, zero_add] at this
    have e : ∀ i'' : Fin (j+2), c (some (some i'')) *
        (if i'' = 0 then (-1 : ℝ) else if i' = i'' then 1 else 0) =
        -(if i'' = 0 then c (some (some 0)) else 0) + (if i'' = i' then c (some (some i')) else 0) := by
      intro i''
      by_cases h0 : i'' = 0
      · subst h0; simp [Ne.symm hi', hi']
      · by_cases h1 : i'' = i'
        · subst h1; simp [h0]
        · simp [h0, h1, Ne.symm h1]
    simp_rw [e, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at this
    linarith
  · have := h 0
    rw [Fintype.sum_option, Fintype.sum_option] at this
    simp only [acoef, if_true] at this
    rw [Finset.sum_eq_single 0] at this
    · simp at this; linarith
    · intro b _ hb; simp [hb, Ne.symm hb]
    · simp

lemma acoef_abs (δ : ℝ) (hδ : δ ∈ Icc (0:ℝ) 1) (o : Option (Option (Fin (j+2)))) (i : Fin (j+2)) :
    |acoef δ o i| ≤ 1 := by
  obtain ⟨h0, h1⟩ := hδ
  rcases o with _ | _ | i'
  · simp only [acoef]; split_ifs <;> simp [abs_le] <;> constructor <;> linarith
  · simp only [acoef]; split_ifs <;> simp
  · simp only [acoef]; split_ifs <;> simp [abs_le] <;> constructor <;> linarith

lemma acoef_inj (δ : ℝ) (hδ : δ ∈ Icc (0:ℝ) 1) : Function.Injective (acoef (j := j) δ) := by
  obtain ⟨hd0, hd1⟩ := hδ
  intro o o' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h10 : (1 : Fin (j+2)) ≠ 0 := by simp
  rcases o with _ | _ | i <;> rcases o' with _ | _ | i'
  · rfl
  · simp [acoef] at h0; linarith
  · have hi := congrFun h i'
    by_cases hi' : i' = 0
    · subst hi'; simp [acoef, h10] at h1
    · simp [acoef, hi'] at hi
  · simp [acoef] at h0; linarith
  · rfl
  · have hi := congrFun h i'
    by_cases hi' : i' = 0
    · subst hi'; simp [acoef] at h0; linarith
    · simp [acoef, hi'] at hi
  · have hi := congrFun h i
    by_cases hi0 : i = 0
    · subst hi0; simp [acoef, h10] at h1
    · simp [acoef, hi0] at hi
  · have hi := congrFun h i
    by_cases hi0 : i = 0
    · subst hi0; simp [acoef] at h0; linarith
    · simp [acoef, hi0] at hi
  · by_cases hi0 : i = 0 <;> by_cases hi0' : i' = 0
    · subst hi0 hi0'; rfl
    · have hi := congrFun h i'
      subst hi0; simp [acoef, hi0'] at hi; norm_num at hi
    · have hi := congrFun h i
      subst hi0'; simp [acoef, hi0] at hi; norm_num at hi
    · have hi := congrFun h i
      simp [acoef, hi0, hi0'] at hi
      by_cases hii : i = i'
      · rw [hii]
      · simp [hii] at hi

end Family

section Dvec
variable {j : ℕ}

open Classical in
noncomputable def ucoord (e : Fin (j+3) ↪ Ω) (i : Fin (j+2)) : Ω → ℝ := fun ω =>
  (if ω = e i.castSucc then 1 else 0) - (if ω = e (Fin.last (j+2)) then 1 else 0)

noncomputable def Dvec (δ : ℝ) (e : Fin (j+3) ↪ Ω) (o : Option (Option (Fin (j+2)))) : Ω → ℝ :=
  fun ω => ∑ i, acoef δ o i * ucoord e i ω

lemma ucoord_at (e : Fin (j+3) ↪ Ω) (i i' : Fin (j+2)) :
    ucoord e i' (e i.castSucc) = if i = i' then 1 else 0 := by
  unfold ucoord
  have h1 : e i.castSucc ≠ e (Fin.last (j+2)) := fun h =>
    Fin.castSucc_ne_last i (e.injective h)
  have h2 : (e i.castSucc = e i'.castSucc) ↔ i = i' :=
    ⟨fun h => Fin.castSucc_injective _ (e.injective h), fun h => by rw [h]⟩
  simp only [h1, if_false, sub_zero]
  by_cases h : i = i'
  · simp [h]
  · rw [if_neg (fun hh => h (h2.1 hh)), if_neg h]

lemma D_at (δ : ℝ) (e : Fin (j+3) ↪ Ω) (o) (i : Fin (j+2)) :
    Dvec δ e o (e i.castSucc) = acoef δ o i := by
  unfold Dvec
  simp_rw [ucoord_at]
  simp

lemma ucoord_sum (e : Fin (j+3) ↪ Ω) (i : Fin (j+2)) : ∑ ω, ucoord e i ω = 0 := by
  classical
  unfold ucoord
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

lemma D_sum0 (δ : ℝ) (e : Fin (j+3) ↪ Ω) (o) : ∑ ω, Dvec δ e o ω = 0 := by
  unfold Dvec
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ucoord_sum, mul_zero, Finset.sum_const_zero]

lemma ucoord_abs (e : Fin (j+3) ↪ Ω) (i : Fin (j+2)) (ω : Ω) : |ucoord e i ω| ≤ 1 := by
  unfold ucoord
  have h1 : e i.castSucc ≠ e (Fin.last (j+2)) := fun h =>
    Fin.castSucc_ne_last i (e.injective h)
  by_cases ha : ω = e i.castSucc
  · subst ha; simp [h1]
  · by_cases hb : ω = e (Fin.last (j+2))
    · rw [if_neg ha, if_pos hb]; norm_num
    · rw [if_neg ha, if_neg hb]; norm_num

lemma D_abs (δ : ℝ) (hδ : δ ∈ Icc (0:ℝ) 1) (e : Fin (j+3) ↪ Ω) (o) (ω : Ω) :
    |Dvec δ e o ω| ≤ (j + 2 : ℝ) := by
  unfold Dvec
  calc |∑ i, acoef δ o i * ucoord e i ω| ≤ ∑ i, |acoef δ o i * ucoord e i ω| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (j+2), (1:ℝ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [abs_mul]
        nlinarith [acoef_abs δ hδ o i, ucoord_abs e i ω, abs_nonneg (acoef δ o i),
          abs_nonneg (ucoord e i ω)]
    _ = (j + 2 : ℝ) := by simp

lemma D_comb (δ : ℝ) (e : Fin (j+3) ↪ Ω) (c : Option (Option (Fin (j+2))) → ℝ) (ω : Ω) :
    ∑ o, c o * Dvec δ e o ω = ∑ i, (∑ o, c o * acoef δ o i) * ucoord e i ω := by
  unfold Dvec
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1; funext i; congr 1; funext o; ring

lemma D_rel (δ : ℝ) (e : Fin (j+3) ↪ Ω) (a b : ℝ) (ω : Ω) :
    ∑ o, (match o with
      | none => b
      | some none => δ * a + (1 - δ) * b
      | some (some _) => a) * Dvec δ e o ω = 0 := by
  rw [D_comb]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only
  have h1 := acoef_R1 δ i
  have h2 := acoef_R2 δ i
  have : ∑ x : Fin (j+2), a * acoef δ (some (some x)) i = a * ∑ x, acoef δ (some (some x)) i :=
    (Finset.mul_sum _ _ _).symm
  rw [this]
  have : b * acoef δ none i + ((δ * a + (1 - δ) * b) * acoef δ (some none) i +
      a * ∑ x, acoef δ (some (some x)) i) =
      a * (∑ x, acoef δ (some (some x)) i + δ * acoef δ (some none) i) +
        b * ((1 - δ) * acoef δ (some none) i + acoef δ none i) := by ring
  rw [this, h1, h2]; ring

lemma D_bary (δ : ℝ) (e : Fin (j+3) ↪ Ω) (ω : Ω) : ∑ o, Dvec δ e o ω = 0 := by
  have := D_rel δ e 1 1 ω
  have e2 : ∀ o : Option (Option (Fin (j+2))), (match o with
      | none => (1:ℝ)
      | some none => δ * 1 + (1 - δ) * 1
      | some (some _) => 1) = 1 := by
    intro o; rcases o with _ | _ | _ <;> simp
  simp_rw [e2, one_mul] at this
  exact this

lemma D_struct (δ : ℝ) (e : Fin (j+3) ↪ Ω) (c : Option (Option (Fin (j+2))) → ℝ)
    (h : ∀ ω, ∑ o, c o * Dvec δ e o ω = 0) :
    (∀ i', c (some (some i')) = c (some (some 0))) ∧
      c (some none) = δ * c (some (some 0)) + (1 - δ) * c none := by
  apply acoef_struct δ c
  intro i
  have := h (e i.castSucc)
  simp_rw [D_at] at this
  exact this

lemma D_inj (δ : ℝ) (hδ : δ ∈ Icc (0:ℝ) 1) (e : Fin (j+3) ↪ Ω) :
    Function.Injective (Dvec δ e) := by
  intro o o' h
  apply acoef_inj δ hδ
  funext i
  rw [← D_at δ e o i, ← D_at δ e o' i, h]

end Dvec

lemma rank_two (τ : Measure (Belief Ω)) (x y : Belief Ω) (hx : x ∈ adviserSupport τ)
    (hy : y ∈ adviserSupport τ) (hxy : x ≠ y) : 2 ≤ adviceRank τ := by
  set P := Submodule.span ℝ (Subtype.val '' adviserSupport τ) with hP
  have hxP : x.1 ∈ P := Submodule.subset_span ⟨x, hx, rfl⟩
  have hyP : y.1 ∈ P := Submodule.subset_span ⟨y, hy, rfl⟩
  have hli : LinearIndependent ℝ ![x.1, y.1] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hs : a + b = 0 := by
      have := congrArg (fun z : Ω → ℝ => ∑ ω, z ω) hab
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const_zero] at this
      rw [x.2.2, y.2.2] at this; linarith
    have hb : b = -a := by linarith
    subst hb
    have : a • (x.1 - y.1) = 0 := by
      rw [smul_sub]; rw [neg_smul] at hab; rw [← sub_eq_add_neg] at hab; exact hab
    rcases smul_eq_zero.1 this with h | h
    · exact ⟨h, by rw [h, neg_zero]⟩
    · exact absurd (Subtype.ext (sub_eq_zero.1 h)) hxy
  let F' : Fin 2 → P := ![⟨x.1, hxP⟩, ⟨y.1, hyP⟩]
  have hcomp : P.subtype ∘ F' = ![x.1, y.1] := by
    funext i; fin_cases i <;> rfl
  have hF' : LinearIndependent ℝ F' := LinearIndependent.of_comp P.subtype (by rw [hcomp]; exact hli)
  have := hF'.fintype_card_le_finrank
  unfold adviceRank
  simpa using this

section Points
variable {j : ℕ}

lemma atom_mem_support {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (s : ι → Belief Ω)
    (o : ι) : s o ∈ adviserSupport (τa s) := by
  unfold adviserSupport
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have h1 : (τa s) {s o} ≤ (τa s) U := measure_mono (singleton_subset_iff.2 (mem_of_mem_nhds hU))
  refine lt_of_lt_of_le ?_ h1
  have : ENNReal.ofReal (1 / Fintype.card ι) * Measure.dirac (s o) {s o} ≤ (τa s) {s o} := by
    unfold τa
    rw [Measure.coe_finset_sum, Finset.sum_apply]
    exact Finset.single_le_sum (f := fun i => (ENNReal.ofReal (1 / Fintype.card ι) •
      Measure.dirac (s i)) {s o}) (fun i _ => zero_le') (Finset.mem_univ o)
  refine lt_of_lt_of_le ?_ this
  rw [Measure.dirac_apply_of_mem (mem_singleton _), mul_one]
  exact ENNReal.ofReal_pos.2 (by positivity)

theorem family_mva (μ₀ : Belief Ω) (hμ₀ : ∀ ω, 0 < μ₀.1 ω) (e : Fin (j+3) ↪ Ω) (δ : ℝ)
    (hδ : δ ∈ Icc (0:ℝ) 1) (hδJ : (j + 2 : ℝ) ≤ 2 + δ * (j + 1)) :
    ∃ τ', IsAdviserInfo μ₀ τ' ∧ 2 ≤ adviceRank τ' ∧ mva τ' μ₀ = 1 / (2 + δ * (j + 1)) := by
  classical
  haveI : Nonempty Ω := ⟨e 0⟩
  obtain ⟨ω₀, -, hω₀⟩ := Finset.exists_min_image Finset.univ (fun ω => μ₀.1 ω) Finset.univ_nonempty
  set m := μ₀.1 ω₀ with hm
  have hm0 : 0 < m := hμ₀ ω₀
  set η : ℝ := m / (j + 2) with hη
  have hη0 : 0 < η := div_pos hm0 (by positivity)
  let sp : Option (Option (Fin (j+2))) → Belief Ω := fun o =>
    ⟨fun ω => μ₀.1 ω + η * Dvec δ e o ω, by
      constructor
      · intro ω
        have h1 := D_abs δ hδ e o ω
        have h2 := hω₀ ω (Finset.mem_univ _)
        have h3 : -(j + 2 : ℝ) ≤ Dvec δ e o ω := (abs_le.1 h1).1
        have h4 : η * (j + 2) = m := by rw [hη]; field_simp
        nlinarith
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, D_sum0, mul_zero, add_zero]
        exact μ₀.2.2⟩
  have hsp : ∀ o ω, (sp o).1 ω - μ₀.1 ω = η * Dvec δ e o ω := by
    intro o ω; show μ₀.1 ω + η * Dvec δ e o ω - μ₀.1 ω = _; ring
  have hinj : Function.Injective sp := by
    intro o o' h
    apply D_inj δ hδ e
    funext ω
    have := congrArg (fun z : Belief Ω => z.1 ω) h
    simp only [sp] at this
    have : η * Dvec δ e o ω = η * Dvec δ e o' ω := by linarith
    exact mul_left_cancel₀ hη0.ne' this
  haveI := τa_prob sp
  set K : ℝ := ((Fintype.card (Option (Option (Fin (j+2)))) : ℕ) : ℝ) with hK
  have hKpos : 0 < K := by rw [hK]; exact_mod_cast Fintype.card_pos
  refine ⟨τa sp, ⟨inferInstance, hμ₀, fun ω => ?_⟩, ?_, ?_⟩
  · rw [int_τa]
    have : ∀ o, 1 / K * (sp o).1 ω = 1 / K * μ₀.1 ω + (η / K) * Dvec δ e o ω := by
      intro o; show 1 / K * (μ₀.1 ω + η * Dvec δ e o ω) = _; ring
    simp_rw [← hK, this, Finset.sum_add_distrib, ← Finset.mul_sum, D_bary, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hK]
    field_simp
  · refine rank_two _ (sp none) (sp (some none)) (atom_mem_support sp _) (atom_mem_support sp _) ?_
    intro h; exact absurd (hinj h) (by simp)
  · set αd : ℝ := 1 / (2 + δ * (j + 1)) with hαd
    have hden : 0 < 2 + δ * (j + 1) := by nlinarith [hδ.1]
    have hαd0 : 0 < αd := by positivity
    have hαdJ : (j + 2 : ℝ) * αd ≤ 1 := by
      rw [hαd, mul_one_div, div_le_one hden]; exact hδJ
    have hαd1 : αd < 1 := by
      have : (1:ℝ) * αd < (j + 2) * αd := by
        apply mul_lt_mul_of_pos_right _ hαd0; linarith [show (0:ℝ) ≤ j from Nat.cast_nonneg j]
      linarith
    have hαdeq : αd * (2 + δ * (j + 1)) = 1 := by rw [hαd]; field_simp
    apply IsGreatest.csSup_eq
    constructor
    · -- lower bound: αd is attained
      refine ⟨⟨hαd0.le, hαd1.le⟩, ?_⟩
      let r1 : Option (Option (Fin (j+2))) → ℝ := fun k => match k with
        | none => 0
        | some none => 1 - (j + 2) * αd
        | some (some _) => αd
      let rQ : Option (Option (Fin (j+2))) → ℝ := fun k => match k with
        | none => αd
        | some none => 1 - αd
        | some (some _) => 0
      let G : Option (Option (Fin (j+2))) → Option (Option (Fin (j+2))) → ℝ := fun o k =>
        match o with
        | none => rQ k
        | some none => δ * r1 k + (1 - δ) * rQ k
        | some (some _) => r1 k
      let B : Option (Option (Fin (j+2))) → Option (Option (Fin (j+2))) → ℝ := fun o k =>
        (G o k - αd * (if o = k then 1 else 0)) / (1 - αd)
      have h1α : 0 < 1 - αd := by linarith
      have hd0 := hδ.1
      have hd1 := hδ.2
      have hGnn : ∀ o k, 0 ≤ G o k := by
        intro o k
        rcases o with _ | _ | i <;> rcases k with _ | _ | i' <;> simp only [G, r1, rQ] <;>
          nlinarith
      have hGdiag : ∀ o, αd ≤ G o o := by
        intro o
        rcases o with _ | _ | i <;> simp only [G, r1, rQ] <;> nlinarith
      have hGd : ∀ o k, 0 ≤ G o k - αd * (if o = k then 1 else 0) := by
        intro o k
        by_cases h : o = k
        · subst h; simp only [if_true, mul_one]; linarith [hGdiag o]
        · simp only [h, if_false, mul_zero, sub_zero]; exact hGnn o k
      have hrow : ∀ o, ∑ k, G o k = 1 := by
        intro o
        have hr1 : ∑ k, r1 k = 1 := by
          rw [Fintype.sum_option, Fintype.sum_option]; simp [r1]
        have hrQ : ∑ k, rQ k = 1 := by
          rw [Fintype.sum_option, Fintype.sum_option]; simp [rQ]
        rcases o with _ | _ | i
        · exact hrQ
        · show ∑ k, (δ * r1 k + (1 - δ) * rQ k) = 1
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr1, hrQ]; ring
        · exact hr1
      obtain ⟨β, hβ⟩ := lower_kernel μ₀ sp hinj αd ⟨hαd0.le, hαd1.le⟩ B
        (fun o k => div_nonneg (hGd o k) h1α.le)
        (fun o => by
          simp only [B]
          rw [← Finset.sum_div, Finset.sum_sub_distrib, hrow, ← Finset.mul_sum,
            Finset.sum_ite_eq, if_pos (Finset.mem_univ _), mul_one, div_self h1α.ne'])
        (fun k ω => by
          simp_rw [hsp]
          have hrel : ∑ o, G o k * Dvec δ e o ω = 0 := by
            refine (Finset.sum_congr rfl (fun o _ => ?_)).trans (D_rel δ e (r1 k) (rQ k) ω)
            rcases o with _ | _ | _ <;> rfl
          have hB : ∀ o, B o k * (η * Dvec δ e o ω) = η / (1 - αd) * (G o k * Dvec δ e o ω) -
              η / (1 - αd) * αd * ((if o = k then 1 else 0) * Dvec δ e o ω) := by
            intro o; simp only [B]; field_simp
          rw [Finset.sum_congr rfl (fun o _ => hB o), Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, hrel]
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          field_simp
          ring)
      exact ⟨β, hβ⟩
    · -- upper bound
      rintro α ⟨hα, β, hβ⟩
      obtain ⟨hcol, hrowB⟩ := upper_cols μ₀ sp hinj α hα β hβ
      set B : Option (Option (Fin (j+2))) → Option (Option (Fin (j+2))) → ℝ :=
        fun o k => (β.1 (sp o) {sp k}).toReal with hB
      have hB0 : ∀ o k, 0 ≤ B o k := fun o k => ENNReal.toReal_nonneg
      set G : Option (Option (Fin (j+2))) → Option (Option (Fin (j+2))) → ℝ :=
        fun o k => α * (if o = k then 1 else 0) + (1 - α) * B o k with hG
      have h1α : 0 ≤ 1 - α := by linarith [hα.2]
      have hG0 : ∀ o k, 0 ≤ G o k := fun o k => by
        simp only [hG]; have := hB0 o k; have := hα.1
        split_ifs <;> positivity
      have hGd : ∀ o, α ≤ G o o := fun o => by
        simp only [hG, if_true, mul_one]; have := hB0 o o; nlinarith
      have hGrow : ∀ o, ∑ k, G o k ≤ 1 := by
        intro o
        simp only [hG]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq,
          if_pos (Finset.mem_univ _)]
        have := hrowB o
        nlinarith
      have hstr : ∀ k, (∀ i', G (some (some i')) k = G (some (some 0)) k) ∧
          G (some none) k = δ * G (some (some 0)) k + (1 - δ) * G none k := by
        intro k
        apply D_struct δ e (fun o => G o k)
        intro ω
        have h := hcol k ω
        have e1 : α * (sp k).1 ω - α * μ₀.1 ω = α * (η * Dvec δ e k ω) := by
          rw [← hsp]; ring
        rw [e1] at h
        simp_rw [hsp] at h
        have : ∑ o, G o k * Dvec δ e o ω = α * Dvec δ e k ω +
            (1 - α) * ∑ o, B o k * Dvec δ e o ω := by
          simp only [hG]
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          · simp [ite_mul, Finset.sum_ite_eq']
          · rw [Finset.mul_sum]; congr 1; funext o; ring
        rw [this]
        have h' : η * (α * Dvec δ e k ω + (1 - α) * ∑ o, B o k * Dvec δ e o ω) = 0 := by
          simp only [hB]
          have e5 : ∑ o, (β.1 (sp o) {sp k}).toReal * (η * Dvec δ e o ω) =
              η * ∑ o, (β.1 (sp o) {sp k}).toReal * Dvec δ e o ω := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun o _ => by ring)
          linear_combination h - (1 - α) * e5
        rcases mul_eq_zero.1 h' with h0 | h0
        · exact absurd h0 hη0.ne'
        · exact h0
      -- inequalities
      have hA : ∀ i, α ≤ G (some (some 0)) (some (some i)) := fun i => by
        rw [← (hstr (some (some i))).1 i]; exact hGd _
      have hrow1 := hGrow (some (some 0))
      rw [Fintype.sum_option, Fintype.sum_option] at hrow1
      have hsumA : (j + 2 : ℝ) * α ≤ ∑ i, G (some (some 0)) (some (some i)) := by
        have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hA i)
        simpa [mul_comm] using this
      have hP1 : G (some (some 0)) (some none) ≤ 1 - (j + 2) * α := by
        have := hG0 (some (some 0)) none
        linarith
      have hrowQ := hGrow none
      rw [Fintype.sum_option, Fintype.sum_option] at hrowQ
      have hQ : G none (some none) ≤ 1 - α := by
        have h1 := hGd none
        have h2 : 0 ≤ ∑ i, G none (some (some i)) := Finset.sum_nonneg (fun i _ => hG0 _ _)
        linarith
      have hPP := hGd (some none)
      rw [(hstr (some none)).2] at hPP
      have hd0 := hδ.1; have hd1 := hδ.2
      have key : α * (2 + δ * (j + 1)) ≤ 1 := by nlinarith
      rw [hαd, le_div_iff₀ hden]; exact key

end Points

/-- two atoms: any information structure with two distinct posteriors -/
lemma two_atoms (μ₀ : Belief Ω) (hμ₀ : ∀ ω, 0 < μ₀.1 ω) (a b : Ω) (hab : a ≠ b) :
    ∃ τ', IsAdviserInfo μ₀ τ' ∧ 2 ≤ adviceRank τ' := by
  classical
  obtain ⟨ω₀, -, hω₀⟩ := Finset.exists_min_image Finset.univ (fun ω => μ₀.1 ω)
    ⟨a, Finset.mem_univ _⟩
  set η := μ₀.1 ω₀ with hη
  have hη0 : 0 < η := hμ₀ ω₀
  set v : Ω → ℝ := fun ω => (if ω = a then 1 else 0) - (if ω = b then 1 else 0) with hv
  have hvabs : ∀ ω, |v ω| ≤ 1 := by
    intro ω
    by_cases ha : ω = a
    · subst ha; simp [hv, hab]
    · by_cases hb : ω = b
      · subst hb; simp [hv, ha]
      · simp [hv, ha, hb]
  have hvsum : ∑ ω, v ω = 0 := by
    simp only [hv]; rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp
  let sp : Bool → Belief Ω := fun c =>
    ⟨fun ω => μ₀.1 ω + (if c then η else -η) * v ω, by
      constructor
      · intro ω
        have h1 := abs_le.1 (hvabs ω)
        have h2 := hω₀ ω (Finset.mem_univ _)
        split_ifs <;> nlinarith
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hvsum, mul_zero, add_zero]
        exact μ₀.2.2⟩
  have hinj : Function.Injective sp := by
    intro c c' h
    have := congrArg (fun z : Belief Ω => z.1 a) h
    simp only [sp, hv, if_true, if_neg hab, sub_zero, mul_one] at this
    cases c <;> cases c' <;> simp at this <;> first | rfl | (exfalso; linarith)
  haveI := τa_prob sp
  refine ⟨τa sp, ⟨inferInstance, hμ₀, fun ω => ?_⟩, ?_⟩
  · rw [int_τa]
    simp [sp]
    ring
  · exact rank_two _ (sp true) (sp false) (atom_mem_support sp _) (atom_mem_support sp _)
      (fun h => absurd (hinj h) (by simp))

theorem main (μ₀ : Belief Ω) (hμ₀ : ∀ ω, 0 < μ₀.1 ω) :
    ∀ α' ∈ Icc (1 / (Fintype.card Ω : ℝ)) (1 / 2),
      ∃ τ' : Measure (Belief Ω), IsAdviserInfo μ₀ τ' ∧ 2 ≤ adviceRank τ' ∧ mva τ' μ₀ = α' := by
  classical
  intro α' ⟨hlo, hhi⟩
  set N := Fintype.card Ω with hN
  have hne : Nonempty Ω := by
    by_contra h; rw [not_nonempty_iff] at h; have := μ₀.2.2; simp at this
  have hNpos : 0 < N := Fintype.card_pos
  have hNR : (0:ℝ) < N := by exact_mod_cast hNpos
  have hN2 : 2 ≤ N := by
    by_contra h
    have : N = 1 := by omega
    rw [this] at hlo; norm_num at hlo; linarith
  have hα'pos : 0 < α' := lt_of_lt_of_le (by positivity) hlo
  rcases Nat.lt_or_ge N 3 with h3 | h3
  · -- N = 2
    have hN2' : N = 2 := by omega
    have hα' : α' = 1 / 2 := by
      rw [hN2'] at hlo; norm_num at hlo; linarith
    have hcard : 1 < Fintype.card Ω := by omega
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hcard
    obtain ⟨τ', hτ', hR⟩ := two_atoms μ₀ hμ₀ a b hab
    refine ⟨τ', hτ', hR, ?_⟩
    have hRle : adviceRank τ' ≤ 2 := by
      unfold adviceRank
      calc Module.finrank ℝ (Submodule.span ℝ (Subtype.val '' adviserSupport τ'))
          ≤ Module.finrank ℝ (Ω → ℝ) := Submodule.finrank_le _
        _ = 2 := by rw [Module.finrank_fintype_fun_eq_card]; omega
    have hR2 : adviceRank τ' = 2 := le_antisymm hRle hR
    have h1 := RobustTrust.mva_le_half μ₀ τ' hτ' hR
    have h2 := RobustTrust.mva_ge_inv_rank μ₀ τ' hτ' hR
    rw [hR2] at h2
    rw [hα']; push_cast at h2; linarith
  · -- N ≥ 3: the Lemma 7 family
    set t := 1 / α' with ht
    have ht2 : 2 ≤ t := by rw [ht, le_div_iff₀ hα'pos]; linarith
    have htN : t ≤ N := by
      rw [ht, div_le_iff₀ hα'pos]
      rw [div_le_iff₀ hNR] at hlo; linarith
    set J := min ⌊t⌋₊ (N - 1) with hJ
    have hfl2 : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht2)
    have hJ2 : 2 ≤ J := le_min hfl2 (by omega)
    have hJN : J + 1 ≤ N := by omega
    have hJt : (J : ℝ) ≤ t := le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (by linarith))
    have htJ : t ≤ J + 1 := by
      rcases le_total ⌊t⌋₊ (N - 1) with h | h
      · have : J = ⌊t⌋₊ := min_eq_left h
        rw [this]; exact (Nat.lt_floor_add_one t).le
      · have : J = N - 1 := min_eq_right h
        rw [this]
        have : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [this]; linarith
    obtain ⟨j, hj⟩ : ∃ j, J = j + 2 := ⟨J - 2, by omega⟩
    have hjR : (J : ℝ) = j + 2 := by rw [hj]; push_cast; ring
    set δ := (t - 2) / (j + 1) with hδ
    have hj1 : (0:ℝ) < j + 1 := by positivity
    have hδI : δ ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) hj1.le, by
      rw [hδ, div_le_one hj1]; linarith⟩
    have hδt : 2 + δ * (j + 1) = t := by rw [hδ]; field_simp; ring
    have hδJ : (j + 2 : ℝ) ≤ 2 + δ * (j + 1) := by rw [hδt, ← hjR]; exact hJt
    let e : Fin (j+3) ↪ Ω :=
      (Fin.castLEEmb (by omega : j + 3 ≤ N)).trans (Fintype.equivFin Ω).symm.toEmbedding
    obtain ⟨τ', h1, h2, h3⟩ := family_mva μ₀ hμ₀ e δ hδI hδJ
    refine ⟨τ', h1, h2, ?_⟩
    rw [h3, hδt, ht, one_div_one_div]

end MvaAtt

open RobustTrust in
theorem solution {Ω : Type} [Fintype Ω] (μ₀ : Belief Ω)
    (hμ₀ : ∀ ω, 0 < μ₀.1 ω) :
    ∀ α' ∈ Icc (1 / (Fintype.card Ω : ℝ)) (1 / 2),
      ∃ τ' : Measure (Belief Ω),
        IsAdviserInfo μ₀ τ' ∧ 2 ≤ adviceRank τ' ∧ mva τ' μ₀ = α' :=
  MvaAtt.main μ₀ hμ₀
