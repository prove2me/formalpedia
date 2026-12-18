-- Prove2me | solution 1 for RobustTrust.mva_le_half
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:20:30.297852+00:00
-- url     : https://prove2.me/submissions/64a3b1e9-947e-40be-8ade-d0ae11740aed

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

namespace MvaHalf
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

theorem main (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (hR : 2 ≤ adviceRank τ) : mva τ μ₀ ≤ 1 / 2 := by
  obtain ⟨hprob, hpos, hbar⟩ := hτ
  -- some coordinate is nondegenerate
  have hex : ∃ ω, ¬ ((fun s : Belief Ω => s.1 ω - μ₀.1 ω) =ᵐ[τ] 0) := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ᵐ s ∂τ, s = μ₀ := by
      have : ∀ᵐ s ∂τ, ∀ ω, s.1 ω - μ₀.1 ω = 0 := ae_all_iff.2 hcon
      filter_upwards [this] with s hs
      exact Subtype.ext (funext fun ω => by linarith [hs ω])
    have hsupp : adviserSupport τ ⊆ {μ₀} :=
      Measure.support_subset_of_isClosed isClosed_singleton hall
    have : adviceRank τ ≤ 1 := by
      unfold adviceRank
      calc Module.finrank ℝ (Submodule.span ℝ (Subtype.val '' adviserSupport τ))
          ≤ Module.finrank ℝ (Submodule.span ℝ ({μ₀.1} : Set (Ω → ℝ))) := by
            apply Submodule.finrank_mono
            apply Submodule.span_mono
            rintro x ⟨s, hs, rfl⟩
            rw [hsupp hs]; rfl
        _ ≤ 1 := (finrank_span_le_card ({μ₀.1} : Set (Ω → ℝ))).trans (by simp)
    omega
  obtain ⟨ω, hω⟩ := hex
  set h : Belief Ω → ℝ := fun s => s.1 ω - μ₀.1 ω with hh
  have hint : Integrable h τ := integrable_coord τ ω _
  have hzero : ∫ s, h s ∂τ = 0 := by
    rw [hh, integral_sub (integrable_coord τ ω 0 |>.congr (by simp)) (integrable_const _)]
    simp [hbar ω]
  set P : Set (Belief Ω) := {s | 0 < h s} with hP
  have hPm : MeasurableSet P := measurableSet_lt measurable_const ((meas_coord ω).sub measurable_const)
  set X := ∫ s in P, h s ∂τ with hX
  -- X > 0
  have hXpos : 0 < X := by
    have hXeq : X = ∫ s, max (h s) 0 ∂τ := by
      rw [hX, ← integral_indicator hPm]
      congr 1; funext s
      by_cases hs : 0 < h s
      · rw [indicator_of_mem (show s ∈ P from hs), max_eq_left hs.le]
      · rw [indicator_of_notMem (show s ∉ P from hs), max_eq_right (not_lt.1 hs)]
    rw [hXeq]
    have hnn : 0 ≤ᵐ[τ] fun s => max (h s) 0 := Filter.Eventually.of_forall (fun s => le_max_right _ _)
    have hi : Integrable (fun s => max (h s) 0) τ := hint.sup (integrable_zero _ _ _)
    rcases (integral_nonneg_of_ae hnn).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have h0 := (integral_eq_zero_iff_of_nonneg_ae hnn hi).1 heq.symm
      -- h ≤ 0 a.e. and ∫ h = 0 ⇒ h = 0 a.e.
      have hle : h ≤ᵐ[τ] 0 := by
        filter_upwards [h0] with s hs
        have : max (h s) 0 = 0 := hs
        exact (max_eq_right_iff.1 this)
      have hnn' : 0 ≤ᵐ[τ] fun s => - h s := by filter_upwards [hle] with s hs; simp at hs ⊢; linarith
      have := (integral_eq_zero_iff_of_nonneg_ae hnn' hint.neg).1 (by rw [integral_neg, hzero, neg_zero])
      apply hω
      filter_upwards [this] with s hs
      simpa using hs
  apply Real.sSup_le _ (by norm_num)
  rintro α ⟨hα, β, hβ⟩
  haveI := β.2
  have hE := (uninf_iff μ₀ τ α hα β).1 hβ ω P hPm
  set b : Belief Ω → ℝ := fun s => (β.1 s P).toReal with hb
  have hbI : ∀ s, b s ∈ Icc (0:ℝ) 1 := fun s =>
    ⟨ENNReal.toReal_nonneg, by
      have := prob_le_one (μ := β.1 s) (s := P)
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)⟩
  have hbm : Measurable b := (β.1.measurable_coe hPm).ennreal_toReal
  have hhb : Integrable (fun s => h s * b s) τ := by
    refine hint.mul_of_top_left ?_
    refine memLp_top_of_bound hbm.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun s => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hbI s).1]; exact (hbI s).2
  -- ∫ h b ≥ ∫ min(h,0) = -X
  have hmin : ∫ s, min (h s) 0 ∂τ = -X := by
    have : (fun s => min (h s) 0) = fun s => h s - max (h s) 0 := by
      funext s; rcases le_total (h s) 0 with hs | hs
      · rw [min_eq_left hs, max_eq_right hs]; ring
      · rw [min_eq_right hs, max_eq_left hs]; ring
    have hsup : Integrable (fun s => max (h s) 0) τ := hint.sup (integrable_zero _ _ _)
    rw [this, integral_sub hint hsup, hzero, hX,
      ← integral_indicator hPm, zero_sub]
    congr 2; funext s
    by_cases hs : 0 < h s
    · rw [indicator_of_mem (show s ∈ P from hs), max_eq_left hs.le]
    · rw [indicator_of_notMem (show s ∉ P from hs), max_eq_right (not_lt.1 hs)]
  have hge : -X ≤ ∫ s, h s * b s ∂τ := by
    rw [← hmin]
    have hinf : Integrable (fun s => min (h s) 0) τ := hint.inf (integrable_zero _ _ _)
    apply integral_mono hinf hhb
    intro s
    show min (h s) 0 ≤ h s * b s
    rcases le_total (h s) 0 with hs | hs
    · rw [min_eq_left hs]; nlinarith [(hbI s).1, (hbI s).2]
    · rw [min_eq_right hs]; exact mul_nonneg hs (hbI s).1
  have hE' : α * X + (1 - α) * ∫ s, h s * b s ∂τ = 0 := hE
  have h1a : 0 ≤ 1 - α := by linarith [hα.2]
  have : α * X ≤ (1 - α) * X := by nlinarith
  nlinarith

end MvaHalf

theorem solution {Ω : Type} [Fintype Ω] (μ₀ : RobustTrust.Belief Ω) (τ : Measure (RobustTrust.Belief Ω))
    (hτ : RobustTrust.IsAdviserInfo μ₀ τ) (hR : 2 ≤ RobustTrust.adviceRank τ) :
    RobustTrust.mva τ μ₀ ≤ 1 / 2 :=
  MvaHalf.main μ₀ τ hτ hR
