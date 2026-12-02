-- Prove2me | solution 1 for HighUncertHT.Game.theorem_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:32:48.183879+00:00
-- url     : https://prove2.me/submissions/362f6839-d59c-44b3-9638-62d297950021

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_5f.hex_d3.Def_HighUncertHT_Game_HJB
import Theorems.hex_75.hex_6b.Thm_MeasurableSelection_exists_measurable_argmax_usc
import Theorems.hex_3e.hex_e0.Thm_ProbabilityMeasureSpace_borelSpace

namespace HighUncertHT.Game
open MeasureTheory Filter Topology
open scoped ENNReal

namespace SelCore

variable {L : ℕ}

/-- Markov bound from the uniform fourth moment. -/
lemma tail_le (S : Setting L) {M : ℝ≥0∞} (hM : ∀ n ℓ, ∀ π ∈ S.cls n ℓ,
      ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(π : Measure ℝ) ≤ M)
    {n : ℕ} {ℓ : Fin L} {π : ProbabilityMeasure ℝ} (hπ : π ∈ S.cls n ℓ) {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (R ^ 4) * (π : Measure ℝ) (Set.Icc (-R) R)ᶜ ≤ M := by
  have hsub : (Set.Icc (-R) R)ᶜ ⊆ {x | ENNReal.ofReal (R ^ 4) ≤ ENNReal.ofReal (x ^ 4)} ∪ Set.Iio 0 := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
    by_cases h0 : x < 0
    · exact Or.inr h0
    · left
      push Not at h0
      rcases hx with hx | hx
      · linarith
      · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR.le hx.le 4)
  calc ENNReal.ofReal (R ^ 4) * (π : Measure ℝ) (Set.Icc (-R) R)ᶜ
      ≤ ENNReal.ofReal (R ^ 4) * ((π : Measure ℝ) {x | ENNReal.ofReal (R ^ 4) ≤ ENNReal.ofReal (x ^ 4)}
          + (π : Measure ℝ) (Set.Iio 0)) := by
        gcongr
        exact (measure_mono hsub).trans (measure_union_le _ _)
    _ = ENNReal.ofReal (R ^ 4) * (π : Measure ℝ) {x | ENNReal.ofReal (R ^ 4) ≤ ENNReal.ofReal (x ^ 4)} := by
        rw [S.cls_support n ℓ π hπ, add_zero]
    _ ≤ ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(π : Measure ℝ) :=
        mul_meas_ge_le_lintegral₀ (by fun_prop) _
    _ ≤ M := hM n ℓ π hπ

lemma isCompact_cls (S : Setting L) (n : ℕ) (ℓ : Fin L) : IsCompact (S.cls n ℓ) := by
  obtain ⟨M, hMtop, hM⟩ := S.moment4
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ S.cls n ℓ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    -- choose `R` with `M ≤ R^4 ε`
    obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ M ≤ ENNReal.ofReal (R ^ 4) * ε := by
      by_cases hεtop : ε = ⊤
      · refine ⟨1, le_rfl, ?_⟩
        rw [hεtop, ENNReal.mul_top (by simp)]; exact le_top
      · have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
        obtain ⟨R, hR⟩ := exists_nat_gt (M.toReal / ε.toReal)
        refine ⟨max R 1, le_max_right _ _, ?_⟩
        have h1 : M.toReal ≤ (max (R : ℝ) 1) ^ 4 * ε.toReal := by
          have : M.toReal / ε.toReal ≤ (max (R : ℝ) 1) ^ 4 := by
            calc M.toReal / ε.toReal ≤ max (R : ℝ) 1 := hR.le.trans (le_max_left _ _)
              _ ≤ (max (R : ℝ) 1) ^ 4 := by
                  have h := le_max_right (R : ℝ) 1
                  calc max (R : ℝ) 1 = (max (R : ℝ) 1) ^ 1 := (pow_one _).symm
                    _ ≤ _ := pow_le_pow_right₀ h (by norm_num)
          rwa [div_le_iff₀ hεr] at this
        rw [← ENNReal.ofReal_toReal hMtop, ← ENNReal.ofReal_toReal hεtop,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal h1
    refine ⟨Set.Icc (-R) R, isCompact_Icc, ?_⟩
    rintro _ ⟨π, hπ, rfl⟩
    have h := tail_le S hM hπ (by linarith : (0 : ℝ) < R)
    have hpos : ENNReal.ofReal (R ^ 4) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have := h.trans hR
    exact (ENNReal.mul_le_mul_iff_right hpos ENNReal.ofReal_ne_top).1 this
  have := isCompact_closure_of_isTightMeasureSet htight
  rwa [(S.cls_closed n ℓ).closure_eq] at this


/-- the fourth moment is integrable, with integral at most `M.toReal` -/
lemma integrable_pow4 {π : ProbabilityMeasure ℝ} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(π : Measure ℝ) ≤ M) :
    Integrable (fun x : ℝ => x ^ 4) (π : Measure ℝ) ∧ ∫ x, x ^ 4 ∂(π : Measure ℝ) ≤ M.toReal := by
  have hnn : 0 ≤ᵐ[(π : Measure ℝ)] fun x : ℝ => x ^ 4 :=
    Filter.Eventually.of_forall fun x => by positivity
  have hfin : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(π : Measure ℝ) < ⊤ := h.trans_lt hM.lt_top
  have hint : Integrable (fun x : ℝ => x ^ 4) (π : Measure ℝ) :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hnn).2 hfin⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn (by fun_prop)]
  exact ENNReal.toReal_mono hM h

lemma integrable_id_of {π : ProbabilityMeasure ℝ} (h4 : Integrable (fun x : ℝ => x ^ 4) (π : Measure ℝ)) :
    Integrable (fun x : ℝ => x) (π : Measure ℝ) := by
  refine ((integrable_const (1 : ℝ)).add h4).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  rcases le_or_gt |x| 1 with hx | hx
  · have : 0 ≤ x ^ 4 := by positivity
    simp only [Pi.add_apply]; linarith
  · have h1 : |x| ≤ |x| ^ 4 := by
      calc |x| = |x| ^ 1 := (pow_one _).symm
        _ ≤ |x| ^ 4 := pow_le_pow_right₀ hx.le (by norm_num)
    have h2 : |x| ^ 4 = x ^ 4 := by rw [pow_abs]; exact abs_of_nonneg (by positivity)
    simp only [Pi.add_apply]; linarith

lemma integrable_sq_of {π : ProbabilityMeasure ℝ} (h4 : Integrable (fun x : ℝ => x ^ 4) (π : Measure ℝ)) :
    Integrable (fun x : ℝ => x ^ 2) (π : Measure ℝ) := by
  refine ((integrable_const (1 : ℝ)).add h4).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (x ^ 2 - 1)]

/-- truncation of the identity at level `R` -/
noncomputable def trunc1 (R : ℝ) (hR : 0 ≤ R) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => max (min x R) (-R), by fun_prop⟩ (2 * R) (by
    intro x y
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    rw [abs_le]
    constructor <;>
    · simp only [min_def, max_def]; split_ifs <;> linarith)

/-- truncation of `x²` at level `R²` -/
noncomputable def trunc2 (R : ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => min (x ^ 2) (R ^ 2), by fun_prop⟩ (R ^ 2) (by
    intro x y
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    have hx := sq_nonneg x; have hy := sq_nonneg y
    rw [abs_le]
    constructor <;>
    · simp only [min_def]; split_ifs <;> nlinarith)

lemma trunc1_err (R : ℝ) (hR : 0 < R) (x : ℝ) : |x - trunc1 R hR.le x| ≤ x ^ 4 / R ^ 3 := by
  have hq : 0 ≤ x ^ 4 / R ^ 3 := by positivity
  show |x - max (min x R) (-R)| ≤ _
  rcases le_or_gt |x| R with hx | hx
  · rw [abs_le] at hx
    rw [min_eq_left hx.2, max_eq_left hx.1, sub_self, abs_zero]; exact hq
  · have h1 : |x - max (min x R) (-R)| ≤ |x| := by
      rcases le_or_gt 0 x with h0 | h0
      · rw [abs_of_nonneg h0] at hx ⊢
        rw [min_eq_right hx.le, max_eq_left (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_neg h0] at hx ⊢
        rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_neg (by linarith)]; linarith
    refine h1.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h2 : R ^ 3 ≤ |x| ^ 3 := pow_le_pow_left₀ hR.le hx.le 3
    have h3 : |x| ^ 4 = x ^ 4 := by rw [pow_abs]; exact abs_of_nonneg (by positivity)
    have h4 : 0 ≤ |x| := abs_nonneg x
    nlinarith

lemma trunc2_err (R : ℝ) (hR : 0 < R) (x : ℝ) : |x ^ 2 - trunc2 R x| ≤ x ^ 4 / R ^ 2 := by
  have hq : 0 ≤ x ^ 4 / R ^ 2 := by positivity
  show |x ^ 2 - min (x ^ 2) (R ^ 2)| ≤ _
  rcases le_or_gt (x ^ 2) (R ^ 2) with hx | hx
  · rw [min_eq_left hx, sub_self, abs_zero]; exact hq
  · rw [min_eq_right hx.le, abs_of_nonneg (by linarith), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg R, sq_nonneg x]

/-- uniform approximation of a moment functional by bounded continuous test functions -/
lemma continuousOn_moment (C : Set (ProbabilityMeasure ℝ)) (B : ℝ)
    (hB : ∀ π ∈ C, Integrable (fun x : ℝ => x ^ 4) (π : Measure ℝ) ∧ ∫ x, x ^ 4 ∂(π : Measure ℝ) ≤ B)
    (f : ℝ → ℝ) (hf : ∀ π ∈ C, Integrable f (π : Measure ℝ)) (k : ℕ)
    (T : ℕ → BoundedContinuousFunction ℝ ℝ)
    (hT : ∀ N : ℕ, ∀ x, |f x - T N x| ≤ x ^ 4 / ((N : ℝ) + 1) ^ k) (hk : 1 ≤ k) :
    ContinuousOn (fun π : ProbabilityMeasure ℝ => ∫ x, f x ∂(π : Measure ℝ)) C := by
  apply TendstoUniformlyOn.continuousOn (F := fun (N : ℕ) (π : ProbabilityMeasure ℝ) => ∫ x, T N x ∂(π : Measure ℝ)) (p := atTop)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hB0 : 0 ≤ max B 0 := le_max_right _ _
    obtain ⟨N0, hN0⟩ := exists_nat_gt (max B 0 / ε)
    filter_upwards [eventually_ge_atTop N0] with N hN π hπ
    obtain ⟨h4, h4B⟩ := hB π hπ
    have hTint : Integrable (fun x => T N x) (π : Measure ℝ) :=
      BoundedContinuousFunction.integrable _ (T N)
    rw [Real.dist_eq, ← integral_sub (hf π hπ) hTint]
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    calc |∫ x, (f x - T N x) ∂(π : Measure ℝ)| ≤ ∫ x, |f x - T N x| ∂(π : Measure ℝ) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, x ^ 4 / ((N : ℝ) + 1) ^ k ∂(π : Measure ℝ) := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
            (h4.div_const _) (Filter.Eventually.of_forall (hT N))
      _ = (∫ x, x ^ 4 ∂(π : Measure ℝ)) / ((N : ℝ) + 1) ^ k := integral_div _ _
      _ ≤ max B 0 / ((N : ℝ) + 1) := by
          apply div_le_div₀ hB0 (h4B.trans (le_max_left _ _)) hN1
          calc (N : ℝ) + 1 = ((N : ℝ) + 1) ^ 1 := (pow_one _).symm
            _ ≤ ((N : ℝ) + 1) ^ k := pow_le_pow_right₀ (by linarith [N.cast_nonneg (α := ℝ)]) hk
      _ < ε := by
          rw [div_lt_iff₀ hN1]
          rw [div_lt_iff₀ hε] at hN0
          have : (N0 : ℝ) ≤ N := by exact_mod_cast hN
          nlinarith
  · exact Filter.Eventually.frequently (Filter.Eventually.of_forall fun N =>
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (T N)).continuousOn)


lemma halfVar_eq {π : ProbabilityMeasure ℝ} (h1 : Integrable (fun x : ℝ => x) (π : Measure ℝ))
    (h2 : Integrable (fun x : ℝ => x ^ 2) (π : Measure ℝ)) :
    halfVar π = (1 / 2 : ℝ) * (∫ x, x ^ 2 ∂(π : Measure ℝ) - (mean π) ^ 2) := by
  unfold halfVar
  congr 1
  have e : (fun x : ℝ => (x - mean π) ^ 2) = fun x => x ^ 2 - 2 * mean π * x + mean π ^ 2 := by
    funext x; ring
  rw [e, integral_add (f := fun x => x ^ 2 - 2 * mean π * x) (g := fun _ => mean π ^ 2)
    (h2.sub (h1.const_mul _)) (integrable_const _),
    integral_sub (f := fun x => x ^ 2) (g := fun x => 2 * mean π * x) h2 (h1.const_mul _),
    integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  unfold mean
  ring

variable (S : Setting L)

lemma moments (n : ℕ) (ℓ : Fin L) : ∃ B : ℝ, ∀ π ∈ S.cls n ℓ,
    Integrable (fun x : ℝ => x ^ 4) (π : Measure ℝ) ∧ ∫ x, x ^ 4 ∂(π : Measure ℝ) ≤ B := by
  obtain ⟨M, hMtop, hM⟩ := S.moment4
  exact ⟨M.toReal, fun π hπ => integrable_pow4 hMtop (hM n ℓ π hπ)⟩

lemma continuousOn_mean (n : ℕ) (ℓ : Fin L) : ContinuousOn mean (S.cls n ℓ) := by
  obtain ⟨B, hB⟩ := moments S n ℓ
  exact continuousOn_moment (S.cls n ℓ) B hB (fun x => x)
    (fun π hπ => integrable_id_of (hB π hπ).1) 3
    (fun N => trunc1 ((N : ℝ) + 1) (by positivity))
    (fun N x => trunc1_err _ (by positivity) x) (by norm_num)

lemma continuousOn_halfVar (n : ℕ) (ℓ : Fin L) : ContinuousOn halfVar (S.cls n ℓ) := by
  obtain ⟨B, hB⟩ := moments S n ℓ
  have h2 : ContinuousOn (fun π : ProbabilityMeasure ℝ => ∫ x, x ^ 2 ∂(π : Measure ℝ)) (S.cls n ℓ) :=
    continuousOn_moment (S.cls n ℓ) B hB (fun x => x ^ 2)
      (fun π hπ => integrable_sq_of (hB π hπ).1) 2
      (fun N => trunc2 ((N : ℝ) + 1)) (fun N x => trunc2_err _ (by positivity) x) (by norm_num)
  have h := (continuousOn_const (c := (1 / 2 : ℝ))).mul (h2.sub ((continuousOn_mean S n ℓ).pow 2))
  refine h.congr fun π hπ => ?_
  exact halfVar_eq (integrable_id_of (hB π hπ).1) (integrable_sq_of (hB π hπ).1)

lemma continuousOn_drift (n : ℕ) (ℓ : Fin L) :
    ContinuousOn (fun π => drift π (S.μ ℓ) n) (S.cls n ℓ) := by
  unfold drift
  exact continuousOn_const.mul ((continuousOn_mean S n ℓ).sub continuousOn_const)

/-- `Hpre` is the maximum over the class, attained at a maximizer of the class. -/
lemma Hpre_eq_of_max (n : ℕ) (ℓ : Fin L) (v₁ v₂ : ℝ) (π₀ : ProbabilityMeasure ℝ)
    (h₀ : π₀ ∈ S.cls n ℓ)
    (hmax : ∀ π ∈ S.cls n ℓ, Hbar v₁ v₂ (drift π (S.μ ℓ) n) (halfVar π) ≤
      Hbar v₁ v₂ (drift π₀ (S.μ ℓ) n) (halfVar π₀)) :
    Hpre S n ℓ v₁ v₂ = Hbar v₁ v₂ (drift π₀ (S.μ ℓ) n) (halfVar π₀) := by
  unfold Hpre maxOverHull
  set c := Hbar v₁ v₂ (drift π₀ (S.μ ℓ) n) (halfVar π₀)
  apply IsGreatest.csSup_eq
  refine ⟨⟨(drift π₀ (S.μ ℓ) n, halfVar π₀), subset_closedConvexHull ⟨π₀, h₀, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hsub : S.Kn n ℓ ⊆ {p : ℝ × ℝ | Hbar v₁ v₂ p.1 p.2 ≤ c} := by
    rintro _ ⟨π, hπ, rfl⟩; exact hmax π hπ
  have hconv : Convex ℝ {p : ℝ × ℝ | Hbar v₁ v₂ p.1 p.2 ≤ c} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Hbar, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    have e1 := mul_le_mul_of_nonneg_left hx ha
    have e2 := mul_le_mul_of_nonneg_left hy hb
    have e3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    calc (a * x.1 + b * y.1) * v₁ + (a * x.2 + b * y.2) * v₂
        = a * (x.1 * v₁ + x.2 * v₂) + b * (y.1 * v₁ + y.2 * v₂) := by ring
      _ ≤ a * c + b * c := add_le_add e1 e2
      _ = c := e3
  have hclosed : IsClosed {p : ℝ × ℝ | Hbar v₁ v₂ p.1 p.2 ≤ c} :=
    isClosed_le (by unfold Hbar; fun_prop) continuous_const
  exact closedConvexHull_min hsub hconv hclosed hp

end SelCore

end HighUncertHT.Game

open HighUncertHT.Game HighUncertHT.Game.SelCore MeasureTheory in
theorem solution {L : ℕ} (S : Setting L) (u : ℝ → ℝ) (hu : IsClassicalSolution S u)
    (n : ℕ) (_hn : 1 ≤ n) (ℓ : Fin L) :
    ∃ ψ : ℝ → ProbabilityMeasure ℝ, Measurable ψ ∧ (∀ z : ℝ, 0 ≤ z → ψ z ∈ S.cls n ℓ) ∧
      ∀ z : ℝ, 0 ≤ z →
        Hbar (d1 u z) (d2 u z) (drift (ψ z) (S.μ ℓ) n) (halfVar (ψ z)) =
          Hpre S n ℓ (d1 u z) (d2 u z) := by
  have : BorelSpace (ProbabilityMeasure ℝ) := ProbabilityMeasureSpace.borelSpace
  set C := S.cls n ℓ with hC
  have : CompactSpace C := isCompact_iff_compactSpace.1 (isCompact_cls S n ℓ)
  have : Nonempty C := (S.cls_nonempty n ℓ).to_subtype
  -- continuity of the derivatives on `[0, ∞)`
  have hd1 : ContinuousOn (d1 u) (Set.Ici 0) :=
    hu.1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hd2 : ContinuousOn (d2 u) (Set.Ici 0) :=
    (hu.1.derivWithin (m := 1) (uniqueDiffOn_Ici 0) (by norm_num)).continuousOn_derivWithin
      (uniqueDiffOn_Ici 0) le_rfl
  have hmax0 : Continuous (fun z : ℝ => max z 0) := by fun_prop
  have hmaps : ∀ z : ℝ, max z 0 ∈ Set.Ici (0 : ℝ) := fun z => Set.mem_Ici.2 (le_max_right _ _)
  have hw1 : Continuous (fun z : ℝ => d1 u (max z 0)) := hd1.comp_continuous hmax0 hmaps
  have hw2 : Continuous (fun z : ℝ => d2 u (max z 0)) := hd2.comp_continuous hmax0 hmaps
  have hdr : Continuous (fun y : C => drift (y : ProbabilityMeasure ℝ) (S.μ ℓ) n) :=
    (continuousOn_drift S n ℓ).domRestrict
  have hhv : Continuous (fun y : C => halfVar (y : ProbabilityMeasure ℝ)) :=
    (continuousOn_halfVar S n ℓ).domRestrict
  set obj : ℝ × C → ℝ := fun p => Hbar (d1 u (max p.1 0)) (d2 u (max p.1 0))
    (drift (p.2 : ProbabilityMeasure ℝ) (S.μ ℓ) n) (halfVar (p.2 : ProbabilityMeasure ℝ)) with hobj
  have hobjc : Continuous obj := by
    simp only [hobj, Hbar]
    exact ((hdr.comp continuous_snd).mul (hw1.comp continuous_fst)).add
      ((hhv.comp continuous_snd).mul (hw2.comp continuous_fst))
  obtain ⟨f, hf, hfmax⟩ := MeasurableSelection.exists_measurable_argmax_usc
    (fun p : ℝ × C => (obj p : EReal)) (continuous_coe_real_ereal.comp hobjc).upperSemicontinuous
  refine ⟨fun z => (f z : ProbabilityMeasure ℝ), measurable_subtype_coe.comp hf,
    fun z _ => (f z).2, fun z hz => ?_⟩
  have hle : ∀ y : C, obj (z, y) ≤ obj (z, f z) := by
    intro y
    have h1 : (obj (z, y) : EReal) ≤ ⨆ y', (obj (z, y') : EReal) := le_iSup (fun y' => (obj (z, y') : EReal)) y
    rw [← hfmax z] at h1
    exact EReal.coe_le_coe_iff.1 h1
  have hz0 : max z 0 = z := max_eq_left hz
  symm
  apply Hpre_eq_of_max S n ℓ _ _ _ (f z).2
  intro π hπ
  have := hle ⟨π, hπ⟩
  simpa only [hobj, hz0] using this
