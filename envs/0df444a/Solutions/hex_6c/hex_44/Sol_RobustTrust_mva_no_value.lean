-- Prove2me | solution 1 for RobustTrust.mva_no_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:29:59.733832+00:00
-- url     : https://prove2.me/submissions/e549e59f-444f-4ede-a9d2-726766876e4b

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
import Theorems.hex_93.hex_ac.Thm_RobustTrust_finite_worstCase
open MeasureTheory ProbabilityTheory Set

namespace MvaNoValue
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

lemma realb_mem (β : ReportStrat Ω) (s : Belief Ω) (A : Set (Belief Ω)) :
    (β.1 s A).toReal ∈ Icc (0:ℝ) 1 := by
  haveI := β.2
  exact ⟨ENNReal.toReal_nonneg, by
    have := prob_le_one (μ := β.1 s) (s := A)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)⟩

lemma comp_integral (ρ : Measure (Belief Ω)) [IsFiniteMeasure ρ] (β : ReportStrat Ω)
    (φ : Belief Ω → ℝ) (hφ : Measurable φ) (K : ℝ) (hK : ∀ x, |φ x| ≤ K) :
    ∫ m, φ m ∂(ρ.bind β.1) = ∫ s, ∫ m, φ m ∂(β.1 s) ∂ρ := by
  haveI := β.2
  have h1 : ρ.bind β.1 = (ρ ⊗ₘ β.1).snd := (Measure.snd_compProd ρ β.1).symm
  rw [h1, Measure.snd, integral_map measurable_snd.aemeasurable hφ.aestronglyMeasurable,
    Measure.integral_compProd]
  exact Integrable.of_bound (hφ.comp measurable_snd).aestronglyMeasurable K
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hK p.2)

lemma fin_smul (c : ℝ) (μ : Measure (Belief Ω)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal c • μ) :=
  by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- density measure -/
noncomputable def dens (τ : Measure (Belief Ω)) (ω : Ω) : Measure (Belief Ω) :=
  τ.withDensity (fun s => ENNReal.ofReal (s.1 ω))

lemma dens_apply (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) (A : Set (Belief Ω))
    (hA : MeasurableSet A) : (dens τ ω A).toReal = ∫ s in A, s.1 ω ∂τ := by
  unfold dens
  rw [withDensity_apply _ hA, integral_eq_lintegral_of_nonneg_ae]
  · exact Filter.Eventually.of_forall (fun s => (coord_mem s ω).1)
  · exact (meas_coord ω).aestronglyMeasurable

instance dens_finite (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) :
    IsFiniteMeasure (dens τ ω) := by
  unfold dens
  refine isFiniteMeasure_withDensity_ofReal ?_
  exact (integrable_coord0 τ ω).hasFiniteIntegral

lemma dens_integral (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) (φ : Belief Ω → ℝ) :
    ∫ s, φ s ∂(dens τ ω) = ∫ s, s.1 ω * φ s ∂τ := by
  unfold dens
  rw [integral_withDensity_eq_integral_toReal_smul₀ ((meas_coord ω).ennreal_ofReal.aemeasurable)
    (Filter.Eventually.of_forall (fun s => ENNReal.ofReal_lt_top))]
  congr 1; funext s
  rw [ENNReal.toReal_ofReal (coord_mem s ω).1, smul_eq_mul]

lemma bind_dens_apply (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) (β : ReportStrat Ω)
    (A : Set (Belief Ω)) (hA : MeasurableSet A) :
    ((dens τ ω).bind β.1 A).toReal = ∫ s, s.1 ω * (β.1 s A).toReal ∂τ := by
  haveI := β.2
  have : ((dens τ ω).bind β.1 A).toReal = ∫ m, A.indicator (fun _ => (1:ℝ)) m ∂((dens τ ω).bind β.1) := by
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  rw [this, comp_integral _ β _ (measurable_const.indicator hA) 1 (fun x => by
    by_cases hx : x ∈ A <;> simp [hx]), dens_integral]
  congr 1; funext s
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

lemma ext_fun (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (β : ReportStrat Ω) (hβ : IsUninformative τ α β μ₀) (ω : Ω)
    (φ : Belief Ω → ℝ) (hφ : Measurable φ) (K : ℝ) (hK : ∀ x, |φ x| ≤ K) :
    α * ∫ s, s.1 ω * φ s ∂τ + (1 - α) * ∫ s, s.1 ω * ∫ m, φ m ∂(β.1 s) ∂τ =
      μ₀.1 ω * (α * ∫ s, φ s ∂τ + (1 - α) * ∫ s, ∫ m, φ m ∂(β.1 s) ∂τ) := by
  haveI := β.2
  set ν₁ : Measure (Belief Ω) :=
    ENNReal.ofReal α • dens τ ω + ENNReal.ofReal (1 - α) • (dens τ ω).bind β.1 with hν₁
  set ν₂ : Measure (Belief Ω) := ENNReal.ofReal (μ₀.1 ω) • msgLaw τ α β with hν₂
  have hfin_bind : ∀ (ρ : Measure (Belief Ω)) [IsFiniteMeasure ρ], IsFiniteMeasure (ρ.bind β.1) :=
    fun ρ _ => by
      have : ρ.bind β.1 = (ρ ⊗ₘ β.1).snd := (Measure.snd_compProd ρ β.1).symm
      rw [this]; infer_instance
  haveI := hfin_bind (dens τ ω)
  haveI := hfin_bind τ
  have hq : msgLaw τ α β = ENNReal.ofReal α • τ + ENNReal.ofReal (1 - α) • τ.bind β.1 := rfl
  haveI := fin_smul α τ
  haveI := fin_smul (1 - α) (τ.bind β.1)
  haveI := fin_smul α (dens τ ω)
  haveI := fin_smul (1 - α) ((dens τ ω).bind β.1)
  haveI : IsFiniteMeasure (msgLaw τ α β) := by rw [hq]; infer_instance
  haveI := fin_smul (μ₀.1 ω) (msgLaw τ α β)
  haveI : IsFiniteMeasure ν₁ := by rw [hν₁]; infer_instance
  have heq : ν₁ = ν₂ := by
    ext A hA
    have h1 : ν₁ A ≠ ⊤ := measure_ne_top _ _
    have h2 : ν₂ A ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.toReal_eq_toReal_iff' h1 h2]
    have hpost := hβ.2 ω A hA
    rw [setIntegral_const, smul_eq_mul, measureReal_def] at hpost
    rw [hν₁, hν₂, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.1,
      ENNReal.toReal_ofReal (by linarith [hα.2]), ENNReal.toReal_ofReal (μ₀.2.1 ω),
      dens_apply τ ω A hA, bind_dens_apply τ ω β A hA]
    linarith
  have hint : ∀ (ρ : Measure (Belief Ω)) [IsFiniteMeasure ρ], Integrable φ ρ := fun ρ _ =>
    Integrable.of_bound hφ.aestronglyMeasurable K
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hK x)
  have hI := congrArg (fun ν => ∫ m, φ m ∂ν) heq
  simp only [hν₁, hν₂] at hI
  rw [integral_add_measure (by exact (hint _).smul_measure ENNReal.ofReal_ne_top)
    (by exact (hint _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, hq,
    integral_add_measure (by exact (hint _).smul_measure ENNReal.ofReal_ne_top)
    (by exact (hint _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hα.1, ENNReal.toReal_ofReal (by linarith [hα.2]),
    ENNReal.toReal_ofReal (μ₀.2.1 ω), dens_integral,
    comp_integral _ β φ hφ K hK, comp_integral _ β φ hφ K hK, dens_integral] at hI
  simpa [smul_eq_mul] using hI

/-! ### The feasible set -/

lemma zero_mem (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ]
    (hbar : ∀ ω, ∫ s, s.1 ω ∂τ = μ₀.1 ω) : ∃ β : ReportStrat Ω, IsUninformative τ 0 β μ₀ := by
  refine ⟨(⟨Kernel.const _ τ, inferInstance⟩ : ReportStrat Ω), ?_⟩
  refine (uninf_iff μ₀ τ 0 ⟨le_refl _, zero_le_one⟩ _).2 ?_
  intro ω A hA
  simp only [zero_mul, zero_add, sub_zero, one_mul, Kernel.const_apply]
  rw [integral_mul_const, integral_sub (integrable_coord0 τ ω) (integrable_const _), hbar ω]
  simp

/-- Mixture of two kernels. -/
noncomputable def mixK (t : ℝ) (κ η : Kernel (Belief Ω) (Belief Ω)) :
    Kernel (Belief Ω) (Belief Ω) :=
  ⟨fun x => ENNReal.ofReal t • κ x + ENNReal.ofReal (1 - t) • η x, by
    refine Measure.measurable_of_measurable_coe _ (fun A hA => ?_)
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact ((κ.measurable_coe hA).const_mul _).add ((η.measurable_coe hA).const_mul _)⟩

lemma mixK_apply (t : ℝ) (κ η : Kernel (Belief Ω) (Belief Ω)) (x : Belief Ω) :
    mixK t κ η x = ENNReal.ofReal t • κ x + ENNReal.ofReal (1 - t) • η x := rfl

lemma mixK_markov (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (κ η : Kernel (Belief Ω) (Belief Ω))
    [IsMarkovKernel κ] [IsMarkovKernel η] : IsMarkovKernel (mixK t κ η) := by
  constructor; intro x; constructor
  rw [mixK_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
    measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add ht.1
    (by linarith [ht.2])]
  simp

lemma mixK_real (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (κ η : Kernel (Belief Ω) (Belief Ω))
    [IsMarkovKernel κ] [IsMarkovKernel η] (x : Belief Ω) (A : Set (Belief Ω)) :
    (mixK t κ η x A).toReal = t * (κ x A).toReal + (1 - t) * (η x A).toReal := by
  rw [mixK_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.1,
    ENNReal.toReal_ofReal (by linarith [ht.2])]

lemma down_closed (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ]
    (α α' : ℝ) (h0 : 0 ≤ α) (hle : α ≤ α') (h1 : α' ≤ 1) (β' : ReportStrat Ω)
    (hβ' : IsUninformative τ α' β' μ₀) : ∃ β : ReportStrat Ω, IsUninformative τ α β μ₀ := by
  haveI := β'.2
  rcases eq_or_lt_of_le (le_trans hle h1) with h | h
  · subst h
    obtain rfl : α' = 1 := le_antisymm h1 hle
    exact ⟨β', hβ'⟩
  set t := (α' - α) / (1 - α) with ht
  have h1a : 0 < 1 - α := by linarith
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) h1a.le,
    (div_le_one h1a).2 (by linarith)⟩
  let κ : Kernel (Belief Ω) (Belief Ω) := Kernel.deterministic id measurable_id
  haveI : IsMarkovKernel (mixK t κ β'.1) := mixK_markov t htI κ β'.1
  refine ⟨(⟨mixK t κ β'.1, inferInstance⟩ : ReportStrat Ω), ?_⟩
  have hα'I : α' ∈ Icc (0:ℝ) 1 := ⟨le_trans h0 hle, h1⟩
  rw [uninf_iff μ₀ τ α' hα'I] at hβ'
  refine (uninf_iff μ₀ τ α ⟨h0, le_trans hle h1⟩ _).2 ?_
  intro ω A hA
  have e := hβ' ω A hA
  simp only
  have hdet : ∀ s, (κ s A).toReal = A.indicator (fun _ => (1:ℝ)) s := by
    intro s
    simp only [κ, Kernel.deterministic_apply, id]
    by_cases hs : s ∈ A <;> simp [hs, Measure.dirac_apply' _ hA]
  have hint1 : Integrable (fun s : Belief Ω => (s.1 ω - μ₀.1 ω) * (β'.1 s A).toReal) τ := by
    refine (integrable_coord τ ω _).mul_of_top_left ?_
    refine memLp_top_of_bound (β'.1.measurable_coe hA).ennreal_toReal.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun s => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (realb_mem β' s A).1]; exact (realb_mem β' s A).2
  have hint2 : Integrable (fun s : Belief Ω => A.indicator (fun s => s.1 ω - μ₀.1 ω) s) τ :=
    (integrable_coord τ ω _).indicator hA
  have hmix : ∫ s, (s.1 ω - μ₀.1 ω) * (mixK t κ β'.1 s A).toReal ∂τ =
      t * ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ +
        (1 - t) * ∫ s, (s.1 ω - μ₀.1 ω) * (β'.1 s A).toReal ∂τ := by
    simp_rw [mixK_real t htI κ β'.1, hdet]
    rw [← integral_indicator hA, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint2.const_mul _) (hint1.const_mul _)]
    congr 1; funext s
    by_cases hs : s ∈ A <;> simp [hs] <;> ring
  rw [hmix]
  have : α * ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ + (1 - α) * (t * ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ +
      (1 - t) * ∫ s, (s.1 ω - μ₀.1 ω) * (β'.1 s A).toReal ∂τ) =
      α' * ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ +
        (1 - α') * ∫ s, (s.1 ω - μ₀.1 ω) * (β'.1 s A).toReal ∂τ := by
    rw [ht]; field_simp; ring
  rw [this, e]

/-! ### Payoffs -/

lemma bdd_int (ρ : Measure (Belief Ω)) [IsFiniteMeasure ρ] (f : Belief Ω → ℝ) (hf : Measurable f)
    (K : ℝ) (hK : ∀ x, |f x| ≤ K) : Integrable f ρ :=
  Integrable.of_bound hf.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hK x)

noncomputable def Cw (D : DecisionProblem Ω) (ω : Ω) : ℝ := ∫ θ, ⨆ a, |D.u a ω θ| ∂(D.f ω)
noncomputable def Ctot (D : DecisionProblem Ω) : ℝ := ∑ ω, Cw D ω

section payoff
variable (D : DecisionProblem Ω) (hD : D.IsAdmissible)
include hD

lemma g_meas (σ : AgentStrat D) : Measurable (stratProfile D σ) := (finite_worstCase D hD).1 σ

lemma g_bound (σ : AgentStrat D) (m : Belief Ω) (ω : Ω) : |stratProfile D σ m ω| ≤ Cw D ω :=
  (finite_worstCase D hD).2.1 σ m ω

lemma g_coord_meas (σ : AgentStrat D) (ω : Ω) : Measurable (fun m => stratProfile D σ m ω) :=
  (measurable_pi_apply ω).comp (g_meas D hD σ)

lemma dot_bound (p : Belief Ω) (σ : AgentStrat D) (m : Belief Ω) :
    |dot p.1 (stratProfile D σ m)| ≤ Ctot D := by
  unfold dot Ctot
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  rw [abs_mul, abs_of_nonneg (coord_mem p ω).1]
  have := g_bound D hD σ m ω
  have h0 : 0 ≤ |stratProfile D σ m ω| := abs_nonneg _
  nlinarith [(coord_mem p ω).2]

omit hD in
lemma inner_meas (β : ReportStrat Ω) (F : Belief Ω × Belief Ω → ℝ) (hF : Measurable F) :
    Measurable (fun s => ∫ m, F (s, m) ∂(β.1 s)) := by
  haveI := β.2
  exact (StronglyMeasurable.integral_kernel_prod_right' (κ := β.1) hF.stronglyMeasurable).measurable

lemma payoffV_eq (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (β : ReportStrat Ω) (hβ : IsUninformative τ α β μ₀)
    (σ : AgentStrat D) :
    payoffV D τ α β σ = α * ∫ s, dot μ₀.1 (stratProfile D σ s) ∂τ +
      (1 - α) * ∫ s, ∫ m, dot μ₀.1 (stratProfile D σ m) ∂(β.1 s) ∂τ := by
  haveI := β.2
  set g := stratProfile D σ with hg
  have hgm := g_coord_meas D hD σ
  have hgb := g_bound D hD σ
  -- inner integrals
  have hin : ∀ (p : Ω → ℝ) (s : Belief Ω),
      ∫ m, dot p (g m) ∂(β.1 s) = ∑ ω, p ω * ∫ m, g m ω ∂(β.1 s) := by
    intro p s
    unfold dot
    rw [integral_finsetSum _ (fun ω _ => (bdd_int _ _ (hgm ω) _ (hgb · ω)).const_mul _)]
    simp_rw [integral_const_mul]
    rfl
  have hI : ∀ ω, Measurable (fun s => ∫ m, g m ω ∂(β.1 s)) := fun ω =>
    inner_meas β (fun p => g p.2 ω) ((hgm ω).comp measurable_snd)
  have hIb : ∀ ω s, |∫ m, g m ω ∂(β.1 s)| ≤ Cw D ω := by
    intro ω s
    have := norm_integral_le_of_norm_le_const (μ := β.1 s) (f := fun m => g m ω)
      (C := Cw D ω) (Filter.Eventually.of_forall fun m => by
        rw [Real.norm_eq_abs]; exact hgb m ω)
    simpa [Real.norm_eq_abs] using this
  have hK : ∀ ω, 0 ≤ Cw D ω := fun ω => le_trans (abs_nonneg _) (hgb μ₀ ω)
  have houter : ∀ (p : Belief Ω → Ω → ℝ), (∀ ω, Measurable (fun s => p s ω)) →
      (∀ s ω, |p s ω| ≤ 1) →
      ∫ s, ∑ ω, p s ω * ∫ m, g m ω ∂(β.1 s) ∂τ = ∑ ω, ∫ s, p s ω * ∫ m, g m ω ∂(β.1 s) ∂τ := by
    intro p hp hpb
    rw [integral_finsetSum]
    intro ω _
    refine bdd_int τ _ ((hp ω).mul (hI ω)) (Cw D ω)
      (fun s => ?_)
    rw [abs_mul]
    have := hpb s ω; have := hIb ω s; have := abs_nonneg (∫ m, g m ω ∂(β.1 s))
    nlinarith
  have hfirst : ∀ (p : Belief Ω → Ω → ℝ), (∀ ω, Measurable (fun s => p s ω)) →
      (∀ s ω, |p s ω| ≤ 1) →
      ∫ s, dot (p s) (g s) ∂τ = ∑ ω, ∫ s, p s ω * g s ω ∂τ := by
    intro p hp hpb
    unfold dot
    rw [integral_finsetSum]
    intro ω _
    refine bdd_int τ _ ((hp ω).mul (hgm ω)) (Cw D ω)
      (fun s => ?_)
    rw [abs_mul]
    have := hpb s ω; have := hgb s ω; have := abs_nonneg (g s ω)
    nlinarith
  have hpb1 : ∀ (s : Belief Ω) ω, |s.1 ω| ≤ 1 := fun s ω => by
    rw [abs_of_nonneg (coord_mem s ω).1]; exact (coord_mem s ω).2
  have hpb2 : ∀ (_s : Belief Ω) ω, |μ₀.1 ω| ≤ 1 := fun _ ω => hpb1 μ₀ ω
  have hm1 : ∀ ω, Measurable (fun s : Belief Ω => s.1 ω) := meas_coord
  have hm2 : ∀ ω, Measurable (fun _s : Belief Ω => μ₀.1 ω) := fun _ => measurable_const
  unfold payoffV
  have hx : ∫ s, ∫ m, dot s.1 (stratProfile D σ m) ∂(β.1 s) ∂τ =
      ∫ s, ∑ ω, s.1 ω * ∫ m, g m ω ∂(β.1 s) ∂τ :=
    integral_congr_ae (Filter.Eventually.of_forall fun s => hin s.1 s)
  rw [hx]
  simp_rw [hin]
  rw [hfirst (fun s => s.1) hm1 hpb1, hfirst (fun _ => μ₀.1) hm2 hpb2,
    houter (fun s => s.1) hm1 hpb1, houter (fun _ => μ₀.1) hm2 hpb2]
  simp_rw [integral_const_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  have e := ext_fun μ₀ τ α hα β hβ ω (fun m => g m ω) (hgm ω) (Cw D ω) (hgb · ω)
  linarith

lemma bdd_priv (μ₀ : Belief Ω) :
    BddAbove (Set.range fun σ' : PrivStrat D => privPayoff D σ' μ₀) := by
  refine ⟨Ctot D, ?_⟩
  rintro _ ⟨σ', rfl⟩
  let σc : AgentStrat D := ⟨σ'.1.comap Prod.snd measurable_snd, by
    haveI := σ'.2; exact Kernel.IsMarkovKernel.comap _ _⟩
  have : privPayoff D σ' μ₀ = dot μ₀.1 (stratProfile D σc μ₀) := rfl
  show privPayoff D σ' μ₀ ≤ _
  rw [this]
  exact le_trans (le_abs_self _) (dot_bound D hD μ₀ σc μ₀)

lemma payoffV_le (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (β : ReportStrat Ω) (hβ : IsUninformative τ α β μ₀)
    (σ : AgentStrat D) : payoffV D τ α β σ ≤ indirectU D μ₀ := by
  haveI := β.2
  rw [payoffV_eq D hD μ₀ τ α hα β hβ σ]
  have hle : ∀ m, dot μ₀.1 (stratProfile D σ m) ≤ indirectU D μ₀ := fun m =>
    le_ciSup (bdd_priv D hD μ₀) (privAt D σ m)
  have hm : Measurable (fun m => dot μ₀.1 (stratProfile D σ m)) := by
    unfold dot
    exact Finset.measurable_sum _ (fun ω _ => measurable_const.mul (g_coord_meas D hD σ ω))
  have hb : ∀ m, |dot μ₀.1 (stratProfile D σ m)| ≤ Ctot D := dot_bound D hD μ₀ σ
  have h1 : ∫ s, dot μ₀.1 (stratProfile D σ s) ∂τ ≤ indirectU D μ₀ := by
    calc _ ≤ ∫ _s, indirectU D μ₀ ∂τ := integral_mono (bdd_int τ _ hm _ hb) (integrable_const _) hle
      _ = indirectU D μ₀ := by simp
  have h2 : ∫ s, ∫ m, dot μ₀.1 (stratProfile D σ m) ∂(β.1 s) ∂τ ≤ indirectU D μ₀ := by
    have hin : ∀ s, ∫ m, dot μ₀.1 (stratProfile D σ m) ∂(β.1 s) ≤ indirectU D μ₀ := by
      intro s
      calc _ ≤ ∫ _m, indirectU D μ₀ ∂(β.1 s) :=
            integral_mono (bdd_int _ _ hm _ hb) (integrable_const _) hle
        _ = indirectU D μ₀ := by simp
    have hinm := inner_meas β (fun p => dot μ₀.1 (stratProfile D σ p.2)) (hm.comp measurable_snd)
    have hinb : ∀ s, |∫ m, dot μ₀.1 (stratProfile D σ m) ∂(β.1 s)| ≤ Ctot D := by
      intro s
      have := norm_integral_le_of_norm_le_const (μ := β.1 s)
        (f := fun m => dot μ₀.1 (stratProfile D σ m)) (C := Ctot D)
        (Filter.Eventually.of_forall fun m => by rw [Real.norm_eq_abs]; exact hb m)
      simpa [Real.norm_eq_abs] using this
    calc _ ≤ ∫ _s, indirectU D μ₀ ∂τ := integral_mono (bdd_int τ _ hinm _ hinb) (integrable_const _) hin
      _ = indirectU D μ₀ := by simp
  nlinarith [hα.1, hα.2]

lemma XY_bound (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (β : ReportStrat Ω)
    (σ : AgentStrat D) :
    |∫ s, dot s.1 (stratProfile D σ s) ∂τ| ≤ Ctot D ∧
      |∫ s, ∫ m, dot s.1 (stratProfile D σ m) ∂(β.1 s) ∂τ| ≤ Ctot D := by
  haveI := β.2
  constructor
  · have := norm_integral_le_of_norm_le_const (μ := τ)
      (f := fun s => dot s.1 (stratProfile D σ s)) (C := Ctot D)
      (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact dot_bound D hD s σ s)
    simpa [Real.norm_eq_abs] using this
  · have hin : ∀ s, ‖∫ m, dot s.1 (stratProfile D σ m) ∂(β.1 s)‖ ≤ Ctot D := by
      intro s
      have := norm_integral_le_of_norm_le_const (μ := β.1 s)
        (f := fun m => dot s.1 (stratProfile D σ m)) (C := Ctot D)
        (Filter.Eventually.of_forall fun m => by rw [Real.norm_eq_abs]; exact dot_bound D hD s σ m)
      simpa using this
    have := norm_integral_le_of_norm_le_const (μ := τ)
      (f := fun s => ∫ m, dot s.1 (stratProfile D σ m) ∂(β.1 s)) (C := Ctot D)
      (Filter.Eventually.of_forall hin)
    simpa [Real.norm_eq_abs] using this

lemma payoffV_lip (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α α' : ℝ)
    (β : ReportStrat Ω) (σ : AgentStrat D) :
    payoffV D τ α β σ ≤ payoffV D τ α' β σ + 2 * Ctot D * |α - α'| := by
  obtain ⟨h1, h2⟩ := XY_bound D hD τ β σ
  unfold payoffV
  set X := ∫ s, dot s.1 (stratProfile D σ s) ∂τ
  set Y := ∫ s, ∫ m, dot s.1 (stratProfile D σ m) ∂(β.1 s) ∂τ
  have : α * X + (1 - α) * Y - (α' * X + (1 - α') * Y) = (α - α') * (X - Y) := by ring
  have h3 : (α - α') * (X - Y) ≤ |α - α'| * (2 * Ctot D) := by
    calc (α - α') * (X - Y) ≤ |(α - α') * (X - Y)| := le_abs_self _
      _ = |α - α'| * |X - Y| := abs_mul _ _
      _ ≤ |α - α'| * (2 * Ctot D) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc |X - Y| ≤ |X| + |Y| := abs_sub _ _
          _ ≤ 2 * Ctot D := by linarith
  linarith

lemma payoffV_lower (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (β : ReportStrat Ω) (σ : AgentStrat D) :
    -Ctot D ≤ payoffV D τ α β σ := by
  obtain ⟨h1, h2⟩ := XY_bound D hD τ β σ
  unfold payoffV
  rw [abs_le] at h1 h2
  nlinarith [hα.1, hα.2, h1.1, h2.1]

end payoff

theorem main (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (hle : α ≤ mva τ μ₀)
    (D : DecisionProblem Ω) (hD : D.IsAdmissible) : valueOfAdvice D τ μ₀ α ≤ 0 := by
  obtain ⟨hprob, hpos, hbar⟩ := hτ
  set S := {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ β : ReportStrat Ω, IsUninformative τ α β μ₀} with hS
  have hmva : mva τ μ₀ = sSup S := rfl
  have h0S : (0:ℝ) ∈ S := ⟨⟨le_refl _, zero_le_one⟩, zero_mem μ₀ τ hbar⟩
  have hSb : BddAbove S := ⟨1, fun a ha => ha.1.2⟩
  -- approximants
  have happrox : ∀ δ > 0, ∃ a ∈ S, |α - a| < δ := by
    intro δ hδ
    obtain ⟨x, hxS, hx⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (show sSup S - δ < sSup S by linarith)
    rcases le_total α x with hax | hax
    · obtain ⟨β, hβ⟩ := hxS.2
      obtain ⟨β', hβ'⟩ := down_closed μ₀ τ α x hα.1 hax hxS.1.2 β hβ
      exact ⟨α, ⟨hα, β', hβ'⟩, by simpa using hδ⟩
    · refine ⟨x, hxS, ?_⟩
      rw [abs_of_nonneg (by linarith)]
      rw [hmva] at hle
      linarith
  obtain ⟨a₀⟩ := hD.1
  haveI : Nonempty (AgentStrat D) :=
    ⟨⟨Kernel.const _ (Measure.dirac a₀), inferInstance⟩⟩
  have hws : ∀ σ : AgentStrat D, worstCase D τ α σ ≤ indirectU D μ₀ := by
    intro σ
    apply le_of_forall_pos_lt_add
    intro ε hε
    have hC : 0 ≤ Ctot D := le_trans (abs_nonneg _) (dot_bound D hD μ₀ σ μ₀)
    obtain ⟨a, haS, ha⟩ := happrox (ε / (2 * Ctot D + 1)) (by positivity)
    obtain ⟨β, hβ⟩ := haS.2
    have hbdd : BddBelow (Set.range fun β : ReportStrat Ω => payoffV D τ α β σ) :=
      ⟨-Ctot D, by rintro _ ⟨β, rfl⟩; exact payoffV_lower D hD τ α hα β σ⟩
    calc worstCase D τ α σ ≤ payoffV D τ α β σ := ciInf_le hbdd β
      _ ≤ payoffV D τ a β σ + 2 * Ctot D * |α - a| := payoffV_lip D hD τ α a β σ
      _ ≤ indirectU D μ₀ + 2 * Ctot D * |α - a| := by
          linarith [payoffV_le D hD μ₀ τ a haS.1 β hβ σ]
      _ < indirectU D μ₀ + ε := by
          have : 2 * Ctot D * |α - a| ≤ 2 * Ctot D * (ε / (2 * Ctot D + 1)) :=
            mul_le_mul_of_nonneg_left ha.le (by positivity)
          have h2 : 2 * Ctot D * (ε / (2 * Ctot D + 1)) < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
          linarith
  unfold valueOfAdvice noAdviceValue optValue
  have := ciSup_le hws
  linarith

end MvaNoValue

theorem solution {Ω : Type} [Fintype Ω] (μ₀ : RobustTrust.Belief Ω) (τ : Measure (RobustTrust.Belief Ω))
    (hτ : RobustTrust.IsAdviserInfo μ₀ τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hle : α ≤ RobustTrust.mva τ μ₀)
    (D : RobustTrust.DecisionProblem Ω) (hD : D.IsAdmissible) :
    RobustTrust.valueOfAdvice D τ μ₀ α ≤ 0 :=
  MvaNoValue.main μ₀ τ hτ α hα hle D hD
