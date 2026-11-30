-- Prove2me | solution 1 for SampQueryLB.WarmSLC.lemma_7_4
-- status  : ACCEPTED   (prove)
-- author  : @shosonoda
-- created : 2026-11-27T16:57:15.028814+00:00
-- url     : https://prove2.me/submissions/e143782f-c9e9-4697-b575-c50d422be825

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_76.hex_ce.Def_SampQueryLB_WarmSLC_HardFamily
import Definitions.hex_ed.hex_7b.Def_SampQueryLB_WarmSLC_Experiments

/-!
This file is assembled from the modules
  P2M.SampQueryLB.Lemma74
of a development library; each module is kept in a section of its own.
-/

-- ==================== P2M.SampQueryLB.Lemma74 ====================

section

/-!
# Lemma 7.4: a hidden-direction slab bound

Zhou, Suzuki, arXiv:2611.05813, Lemma 7.4 (p. 58, proof in §7.5).

The surface measure of the unit sphere of `ℝ^n` is invariant under linear isometries, so the
second moment `∫ ⟨v, e⟩² dσ(v)` depends only on `‖e‖`; summing over the coordinate directions gives
`∫ ⟨v, e⟩² dσ(v) = ‖e‖² / n` for the normalized measure. The lemma then follows from Chebyshev's
inequality applied to `e = x/‖x‖ ∓ y/‖y‖`.
-/

open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Pointwise

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

noncomputable section

variable {n : ℕ}

/-- The surface measure of the unit sphere of `ℝ^n` (not normalized). -/
abbrev sphereSurf (n : ℕ) : Measure (Metric.sphere (0 : Point n) 1) :=
  (volume : Measure (Point n)).toSphere

/-- The map of the unit sphere induced by a linear isometry. -/
def sphereMap (A : Point n ≃ₗᵢ[ℝ] Point n) (v : Metric.sphere (0 : Point n) 1) :
    Metric.sphere (0 : Point n) 1 :=
  ⟨A v, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.1 v.2⟩

@[simp] lemma sphereMap_coe (A : Point n ≃ₗᵢ[ℝ] Point n) (v : Metric.sphere (0 : Point n) 1) :
    ((sphereMap A v : Metric.sphere (0 : Point n) 1) : Point n) = A v := rfl

lemma measurable_sphereMap (A : Point n ≃ₗᵢ[ℝ] Point n) : Measurable (sphereMap A) :=
  ((A.continuous.comp continuous_subtype_val).measurable).subtype_mk

/-- The cone over the preimage of `s` is the preimage of the cone over `s`. -/
lemma cone_preimage (A : Point n ≃ₗᵢ[ℝ] Point n) (s : Set (Metric.sphere (0 : Point n) 1)) :
    (Set.Ioo (0 : ℝ) 1 • ((↑) '' (sphereMap A ⁻¹' s) : Set (Point n))) =
      A ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s : Set (Point n))) := by
  ext x
  simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨sphereMap A v, hv, rfl⟩, by simp⟩
  · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, hx⟩
    refine ⟨r, hr, _, ⟨sphereMap A.symm w, ?_, rfl⟩, ?_⟩
    · have h : sphereMap A (sphereMap A.symm w) = w := Subtype.ext (by simp)
      rw [h]; exact hw
    · have h : A (r • (A.symm (w : Point n))) = A x := by simpa using hx
      exact A.injective h

/-- The surface measure is invariant under linear isometries. -/
lemma sphereSurf_map (A : Point n ≃ₗᵢ[ℝ] Point n) :
    (sphereSurf n).map (sphereMap A) = sphereSurf n := by
  ext s hs
  rw [Measure.map_apply (measurable_sphereMap A) hs,
    Measure.toSphere_apply' _ hs, Measure.toSphere_apply' _ (measurable_sphereMap A hs),
    cone_preimage]
  congr 1
  exact MeasurePreserving.measure_preimage_equiv (f := A.toHomeomorph.toMeasurableEquiv)
    A.measurePreserving _

lemma measurable_inner_sq (e : Point n) :
    Measurable fun v : Metric.sphere (0 : Point n) 1 =>
      ENNReal.ofReal (⟪(v : Point n), e⟫ ^ 2) :=
  ENNReal.measurable_ofReal.comp
    ((continuous_subtype_val.inner continuous_const).pow 2).measurable

lemma lintegral_inner_sq_map (A : Point n ≃ₗᵢ[ℝ] Point n) (e : Point n) :
    ∫⁻ v, ENNReal.ofReal (⟪(v : Point n), A e⟫ ^ 2) ∂sphereSurf n =
      ∫⁻ v, ENNReal.ofReal (⟪(v : Point n), e⟫ ^ 2) ∂sphereSurf n := by
  calc ∫⁻ v, ENNReal.ofReal (⟪(v : Point n), A e⟫ ^ 2) ∂sphereSurf n
      = ∫⁻ v, ENNReal.ofReal
          (⟪((sphereMap A.symm v : Metric.sphere (0 : Point n) 1) : Point n), e⟫ ^ 2)
          ∂sphereSurf n := by
        refine lintegral_congr fun v => ?_
        rw [sphereMap_coe, ← A.inner_map_map (A.symm (v : Point n)) e, A.apply_symm_apply]
    _ = ∫⁻ v, ENNReal.ofReal (⟪(v : Point n), e⟫ ^ 2)
          ∂(sphereSurf n).map (sphereMap A.symm) := by
        rw [lintegral_map (measurable_inner_sq e) (measurable_sphereMap A.symm)]
    _ = _ := by rw [sphereSurf_map]

/-- The second moment in the direction `e` depends only on `‖e‖`. -/
lemma lintegral_inner_sq_eq_of_norm_eq {u w : Point n} (h : ‖u‖ = ‖w‖) :
    ∫⁻ v, ENNReal.ofReal (⟪(v : Point n), w⟫ ^ 2) ∂sphereSurf n =
      ∫⁻ v, ENNReal.ofReal (⟪(v : Point n), u⟫ ^ 2) ∂sphereSurf n := by
  have h1 := lintegral_inner_sq_map ((ℝ ∙ (u - w))ᗮ.reflection) u
  rwa [Submodule.reflection_sub h] at h1

lemma sum_inner_single_sq (a : ℝ) (v : Metric.sphere (0 : Point n) 1) :
    ∑ i : Fin n, ENNReal.ofReal (⟪(v : Point n), EuclideanSpace.single i a⟫ ^ 2) =
      ENNReal.ofReal (a ^ 2) := by
  have h1 : ‖(v : Point n)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  congr 1
  have h2 : ∀ i : Fin n, ⟪(v : Point n), EuclideanSpace.single i a⟫ ^ 2 =
      a ^ 2 * ‖(v : Point n) i‖ ^ 2 := by
    intro i
    rw [EuclideanSpace.inner_single_right]
    simp [mul_pow, Real.norm_eq_abs, sq_abs]
  simp_rw [h2]
  rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, h1]
  ring

/-- `n ∫ ⟨v, e⟩² dσ(v) = ‖e‖² σ(S^{n-1})`. -/
lemma mul_lintegral_inner_sq (e : Point n) :
    (n : ℝ≥0∞) * ∫⁻ v, ENNReal.ofReal (⟪(v : Point n), e⟫ ^ 2) ∂sphereSurf n =
      ENNReal.ofReal (‖e‖ ^ 2) * sphereSurf n Set.univ := by
  have h1 : ∀ i : Fin n,
      ∫⁻ v, ENNReal.ofReal (⟪(v : Point n), EuclideanSpace.single i ‖e‖⟫ ^ 2) ∂sphereSurf n =
        ∫⁻ v, ENNReal.ofReal (⟪(v : Point n), e⟫ ^ 2) ∂sphereSurf n := fun i =>
    lintegral_inner_sq_eq_of_norm_eq (by simp)
  have h2 : ∑ i : Fin n,
      ∫⁻ v, ENNReal.ofReal (⟪(v : Point n), EuclideanSpace.single i ‖e‖⟫ ^ 2) ∂sphereSurf n =
        ENNReal.ofReal (‖e‖ ^ 2) * sphereSurf n Set.univ := by
    rw [← lintegral_finsetSum _ (fun i _ => measurable_inner_sq _)]
    simp_rw [sum_inner_single_sq]
    rw [lintegral_const]
  rw [← h2, Finset.sum_congr rfl (fun i _ => h1 i)]
  simp

lemma sphereUnif_eq (n : ℕ) : sphereUnif n = (sphereSurf n Set.univ)⁻¹ • sphereSurf n := by
  simp [sphereUnif, ProbabilityTheory.cond, sphereSurf]

/-- The second moment of a uniform direction: `E ⟨v, e⟩² = ‖e‖² / n`. -/
lemma lintegral_inner_sq_sphereUnif (hn : 0 < n) (e : Point n) :
    ∫⁻ v, ENNReal.ofReal (⟪(v : Point n), e⟫ ^ 2) ∂sphereUnif n =
      ENNReal.ofReal (‖e‖ ^ 2 / n) := by
  have hq := mul_lintegral_inner_sq e
  have : Nontrivial (Point n) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), 0, fun h => by
      have h' := congrArg (fun v : Point n => v ⟨0, hn⟩) h
      simp at h'⟩⟩
  have hc0 : sphereSurf n Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  have hct : sphereSurf n Set.univ ≠ ⊤ := measure_ne_top _ _
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hq' : ∫⁻ v, ENNReal.ofReal (⟪(v : Point n), e⟫ ^ 2) ∂sphereSurf n =
      ENNReal.ofReal (‖e‖ ^ 2) * sphereSurf n Set.univ / n := by
    rw [ENNReal.eq_div_iff hn0 hnt]; exact hq
  rw [sphereUnif_eq, lintegral_smul_measure, hq',
    ENNReal.ofReal_div_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast, smul_eq_mul,
    div_eq_mul_inv, div_eq_mul_inv]
  calc (sphereSurf n Set.univ)⁻¹ * (ENNReal.ofReal (‖e‖ ^ 2) * sphereSurf n Set.univ * (n : ℝ≥0∞)⁻¹)
      = ((sphereSurf n Set.univ)⁻¹ * sphereSurf n Set.univ) *
          (ENNReal.ofReal (‖e‖ ^ 2) * (n : ℝ≥0∞)⁻¹) := by ring
    _ = ENNReal.ofReal (‖e‖ ^ 2) * (n : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.inv_mul_cancel hc0 hct, one_mul]

/-- **Lemma 7.4.** -/
theorem lemma_7_4_main (n : ℕ) (x y : Point n)
    (hx : 0.75 * Real.sqrt n ≤ ‖x‖ ∧ ‖x‖ ≤ 0.9 * Real.sqrt n)
    (hy : 0.75 * Real.sqrt n ≤ ‖y‖ ∧ ‖y‖ ≤ 0.9 * Real.sqrt n)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4)
    (hclose : min ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ‖‖x‖⁻¹ • x + ‖y‖⁻¹ • y‖ ≤ ρ) :
    sphereUnif n {v | 9 / 20 < |⟪(v : Point n), x⟫| ∧ |⟪(v : Point n), y⟫| ≤ 7 / 25} ≤
      ENNReal.ofReal (256 * ρ ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- the sphere of the zero-dimensional space is empty
    have : IsEmpty (Metric.sphere (0 : Point 0) 1) := ⟨fun v => by
      have h1 := mem_sphere_zero_iff_norm.1 v.2
      have h0 : (v : Point 0) = 0 := by ext i; exact i.elim0
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1⟩
    rw [Measure.eq_zero_of_isEmpty (sphereUnif 0)]
    simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
    have hx1 : 3 / 4 * Real.sqrt n ≤ ‖x‖ := by have h := hx.1; norm_num at h; linarith
    have hx2 : ‖x‖ ≤ 9 / 10 * Real.sqrt n := by have h := hx.2; norm_num at h; linarith
    have hy1 : 3 / 4 * Real.sqrt n ≤ ‖y‖ := by have h := hy.1; norm_num at h; linarith
    have hx0 : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx1
    have hy0 : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) hy1
    have hax : ∀ v : Point n, |⟪v, x⟫| / ‖x‖ = |‖x‖⁻¹ * ⟪v, x⟫| := fun v => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hx0)]; ring
    have hay : ∀ v : Point n, |⟪v, y⟫| / ‖y‖ = |‖y‖⁻¹ * ⟪v, y⟫| := fun v => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hy0)]; ring
    -- the difference of the two directions, up to sign
    obtain ⟨e, he, hev⟩ : ∃ e : Point n, ‖e‖ ≤ ρ ∧ ∀ v : Point n,
        |⟪v, x⟫| / ‖x‖ - |⟪v, y⟫| / ‖y‖ ≤ |⟪v, e⟫| := by
      rcases min_le_iff.1 hclose with h | h
      · refine ⟨‖x‖⁻¹ • x - ‖y‖⁻¹ • y, h, fun v => ?_⟩
        rw [inner_sub_right, inner_smul_right, inner_smul_right, hax, hay]
        exact abs_sub_abs_le_abs_sub _ _
      · refine ⟨‖x‖⁻¹ • x + ‖y‖⁻¹ • y, h, fun v => ?_⟩
        rw [inner_add_right, inner_smul_right, inner_smul_right, hax, hay]
        have h3 := abs_sub_abs_le_abs_sub (‖x‖⁻¹ * ⟪v, x⟫) (-(‖y‖⁻¹ * ⟪v, y⟫))
        simpa [abs_neg, sub_neg_eq_add] using h3
    have key : ∀ v : Point n, 9 / 20 < |⟪v, x⟫| → |⟪v, y⟫| ≤ 7 / 25 →
        (19 / 150) ^ 2 / (n : ℝ) ≤ ⟪v, e⟫ ^ 2 := by
      intro v h1 h2
      have ha : (1 / 2) / Real.sqrt n ≤ |⟪v, x⟫| / ‖x‖ := by
        rw [div_le_div_iff₀ hsn hx0]
        nlinarith [mul_pos (sub_pos.2 h1) hsn]
      have hb : |⟪v, y⟫| / ‖y‖ ≤ (28 / 75) / Real.sqrt n := by
        rw [div_le_div_iff₀ hy0 hsn]
        nlinarith [mul_le_mul_of_nonneg_right h2 hsn.le]
      have hc : (19 / 150) / Real.sqrt n ≤ |⟪v, e⟫| := by
        have h3 := hev v
        have h4 : (19 / 150 : ℝ) / Real.sqrt n =
            (1 / 2) / Real.sqrt n - (28 / 75) / Real.sqrt n := by ring
        linarith
      have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn'.le
      calc (19 / 150) ^ 2 / (n : ℝ) = ((19 / 150) / Real.sqrt n) ^ 2 := by
            rw [div_pow ((19 : ℝ) / 150) (Real.sqrt n), hsq]
        _ ≤ |⟪v, e⟫| ^ 2 := pow_le_pow_left₀ (by positivity) hc 2
        _ = ⟪v, e⟫ ^ 2 := sq_abs _
    have hsub : {v : Metric.sphere (0 : Point n) 1 |
          9 / 20 < |⟪(v : Point n), x⟫| ∧ |⟪(v : Point n), y⟫| ≤ 7 / 25} ⊆
        {v | ENNReal.ofReal ((19 / 150) ^ 2 / (n : ℝ)) ≤
          ENNReal.ofReal (⟪(v : Point n), e⟫ ^ 2)} :=
      fun v hv => ENNReal.ofReal_le_ofReal (key v hv.1 hv.2)
    have hε0 : ENNReal.ofReal ((19 / 150) ^ 2 / (n : ℝ)) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hfin : ‖e‖ ^ 2 / n / ((19 / 150) ^ 2 / n) ≤ 256 * ρ ^ 2 := by
      have h1 : ‖e‖ ^ 2 / n / ((19 / 150) ^ 2 / n) = ‖e‖ ^ 2 / (19 / 150) ^ 2 := by
        field_simp
      have h2 : ‖e‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) he 2
      rw [h1, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ρ]
    calc sphereUnif n {v | 9 / 20 < |⟪(v : Point n), x⟫| ∧ |⟪(v : Point n), y⟫| ≤ 7 / 25}
        ≤ sphereUnif n {v | ENNReal.ofReal ((19 / 150) ^ 2 / (n : ℝ)) ≤
            ENNReal.ofReal (⟪(v : Point n), e⟫ ^ 2)} := measure_mono hsub
      _ ≤ (∫⁻ v, ENNReal.ofReal (⟪(v : Point n), e⟫ ^ 2) ∂sphereUnif n) /
            ENNReal.ofReal ((19 / 150) ^ 2 / (n : ℝ)) :=
          meas_ge_le_lintegral_div (measurable_inner_sq e).aemeasurable hε0 ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (‖e‖ ^ 2 / n / ((19 / 150) ^ 2 / n)) := by
          rw [lintegral_inner_sq_sphereUnif hn e]
          exact (ENNReal.ofReal_div_of_pos (by positivity)).symm
      _ ≤ ENNReal.ofReal (256 * ρ ^ 2) := ENNReal.ofReal_le_ofReal hfin

end

end SampQueryLB.Dev

end

-- ==================== the statement ====================

section

open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology
open SampQueryLB.WarmSLC

theorem solution (n : ℕ) (x y : Point n)
    (hx : 0.75 * Real.sqrt n ≤ ‖x‖ ∧ ‖x‖ ≤ 0.9 * Real.sqrt n)
    (hy : 0.75 * Real.sqrt n ≤ ‖y‖ ∧ ‖y‖ ≤ 0.9 * Real.sqrt n)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4)
    (hclose : min ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ‖‖x‖⁻¹ • x + ‖y‖⁻¹ • y‖ ≤ ρ) :
    sphereUnif n {v | 9 / 20 < |⟪(v : Point n), x⟫| ∧ |⟪(v : Point n), y⟫| ≤ 7 / 25} ≤
      ENNReal.ofReal (256 * ρ ^ 2) :=
  SampQueryLB.Dev.lemma_7_4_main n x y hx hy ρ hρ0 hρ1 hclose

end
