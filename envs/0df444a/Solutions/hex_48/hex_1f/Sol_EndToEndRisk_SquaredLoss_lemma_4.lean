-- Prove2me | solution 1 for EndToEndRisk.SquaredLoss.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @tianyipeng
-- created : 2026-10-20T14:40:11.71765+00:00
-- url     : https://prove2.me/submissions/b907ee40-19dc-4698-9c19-0bbbff5aa5f3

import Mathlib
import Definitions.hex_2b.hex_cb.Def_EndToEndRisk_SquaredLoss_Setting

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace
open EndToEndRisk.SquaredLoss

namespace E2ECor3Aux

variable {m : ℕ}


lemma optVal_eq (X : Set (EuclideanSpace ℝ (Fin m))) (f : (EuclideanSpace ℝ (Fin m)) → ℝ) (xstar : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) (hx : IsArgminSelection X f xstar)
    (c : (EuclideanSpace ℝ (Fin m))) : optVal X f c = f (xstar c) + ⟪c, xstar c⟫_ℝ := by
  unfold optVal
  apply IsLeast.csInf_eq
  refine ⟨⟨xstar c, (hx c).1, rfl⟩, ?_⟩
  rintro _ ⟨x, hxX, rfl⟩
  exact (hx c).2 x hxX

lemma trueLoss_eq (X : Set (EuclideanSpace ℝ (Fin m))) (f : (EuclideanSpace ℝ (Fin m)) → ℝ) (xstar : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) (hx : IsArgminSelection X f xstar)
    (d c : (EuclideanSpace ℝ (Fin m))) : trueLoss X f xstar d c =
      f (xstar d) + ⟪c, xstar d⟫_ℝ - (f (xstar c) + ⟪c, xstar c⟫_ℝ) := by
  unfold trueLoss; rw [optVal_eq X f xstar hx]

lemma trueLoss_nonneg (X : Set (EuclideanSpace ℝ (Fin m))) (f : (EuclideanSpace ℝ (Fin m)) → ℝ) (xstar : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) (hx : IsArgminSelection X f xstar)
    (d c : (EuclideanSpace ℝ (Fin m))) : 0 ≤ trueLoss X f xstar d c := by
  rw [trueLoss_eq X f xstar hx]
  have := (hx c).2 (xstar d) (hx d).1
  linarith

/-- The conditional excess true loss `Δ(d, e) = f(x*(d)) − f(x*(e)) + eᵀ(x*(d) − x*(e))`. -/
noncomputable def gap (f : (EuclideanSpace ℝ (Fin m)) → ℝ) (xstar : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) (d e : (EuclideanSpace ℝ (Fin m))) : ℝ :=
  f (xstar d) - f (xstar e) + ⟪e, xstar d - xstar e⟫_ℝ

lemma gap_nonneg (X : Set (EuclideanSpace ℝ (Fin m))) (f : (EuclideanSpace ℝ (Fin m)) → ℝ) (xstar : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) (hx : IsArgminSelection X f xstar)
    (d e : (EuclideanSpace ℝ (Fin m))) : 0 ≤ gap f xstar d e := by
  unfold gap
  have := (hx e).2 (xstar d) (hx d).1
  rw [inner_sub_right]
  linarith

/-- Lemma 5 / Theorem 4 of the paper: `Δ(d, e) ≤ ‖d − e‖ ‖x*(d) − x*(e)‖ ≤ B_X ‖d − e‖`. -/
lemma gap_le (X : Set (EuclideanSpace ℝ (Fin m))) (f : (EuclideanSpace ℝ (Fin m)) → ℝ) (xstar : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) (hx : IsArgminSelection X f xstar)
    (hXb : Bornology.IsBounded X) (d e : (EuclideanSpace ℝ (Fin m))) :
    gap f xstar d e ≤ Metric.diam X * ‖d - e‖ := by
  unfold gap
  have h1 := (hx d).2 (xstar e) (hx e).1
  have h2 : f (xstar d) - f (xstar e) + ⟪e, xstar d - xstar e⟫_ℝ ≤
      ⟪d - e, xstar e - xstar d⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right] at *
    linarith
  have h3 : ⟪d - e, xstar e - xstar d⟫_ℝ ≤ ‖d - e‖ * ‖xstar e - xstar d‖ :=
    real_inner_le_norm _ _
  have h4 : ‖xstar e - xstar d‖ ≤ Metric.diam X := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hXb (hx e).1 (hx d).1
  have h5 : ‖d - e‖ * ‖xstar e - xstar d‖ ≤ ‖d - e‖ * Metric.diam X :=
    mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
  linarith

lemma measurable_f_xstar (X : Set (EuclideanSpace ℝ (Fin m))) (f : (EuclideanSpace ℝ (Fin m)) → ℝ) (hS : Standing X f) (xstar : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)))
    (hx : IsArgminSelection X f xstar) (hxm : Measurable xstar) :
    Measurable (fun d => f (xstar d)) := by
  have hc : Continuous (X.domRestrict f) := hS.2.2.2.2.domRestrict
  have hm : Measurable (fun d => (⟨xstar d, (hx d).1⟩ : X)) := hxm.subtype_mk
  exact hc.measurable.comp hm


lemma optVal_continuous (X : Set (EuclideanSpace ℝ (Fin m))) (f : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hS : Standing X f) (xstar : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)))
    (hx : IsArgminSelection X f xstar) : Continuous (fun c => optVal X f c) := by
  obtain ⟨R, hR⟩ := hS.2.1.isBounded.exists_norm_le
  obtain ⟨x0, hx0⟩ := hS.2.2.1
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR x0 hx0)
  refine (LipschitzWith.of_le_add_mul (Real.toNNReal R) fun c c' => ?_).continuous
  rw [optVal_eq X f xstar hx, optVal_eq X f xstar hx, Real.coe_toNNReal R hR0, dist_eq_norm]
  have h1 := (hx c).2 (xstar c') (hx c').1
  have h2 : ⟪c - c', xstar c'⟫_ℝ ≤ ‖c - c'‖ * ‖xstar c'‖ := real_inner_le_norm _ _
  have h3 := hR _ (hx c').1
  have h4 : ‖c - c'‖ * ‖xstar c'‖ ≤ R * ‖c - c'‖ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  rw [inner_sub_left] at h2
  linarith

section Measure

variable (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure ν]

lemma integrable_sq (h2 : ∫⁻ c, ‖c‖ₑ ^ 2 ∂ν < ⊤) : Integrable (fun c : (EuclideanSpace ℝ (Fin m)) => ‖c‖ ^ 2) ν := by
  refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  simpa [enorm_pow] using h2

lemma integrable_id' (h2 : ∫⁻ c, ‖c‖ₑ ^ 2 ∂ν < ⊤) : Integrable (fun c : (EuclideanSpace ℝ (Fin m)) => c) ν := by
  refine Integrable.mono' ((integrable_const (1:ℝ)).add (integrable_sq ν h2))
    aestronglyMeasurable_id (Filter.Eventually.of_forall ?_)
  intro c
  have := norm_nonneg c
  simp only [Pi.add_apply]
  nlinarith

lemma key (u v : (EuclideanSpace ℝ (Fin m)) → ℝ) (K : ℝ) (w : (EuclideanSpace ℝ (Fin m))) (hu : Integrable u ν) (hv : Integrable v ν)
    (hid : Integrable (fun c : (EuclideanSpace ℝ (Fin m)) => c) ν) (hK : 0 ≤ K) (hu0 : ∀ c, 0 ≤ u c) (hv0 : ∀ c, 0 ≤ v c)
    (h : ∀ c, u c = K + v c + ⟪c - ∫ c, c ∂ν, w⟫_ℝ) :
    ∫⁻ c, ENNReal.ofReal (u c) ∂ν = ENNReal.ofReal K + ∫⁻ c, ENNReal.ofReal (v c) ∂ν := by
  rw [← ofReal_integral_eq_lintegral_ofReal hu (Filter.Eventually.of_forall hu0),
    ← ofReal_integral_eq_lintegral_ofReal hv (Filter.Eventually.of_forall hv0),
    ← ENNReal.ofReal_add hK (integral_nonneg hv0)]
  congr 1
  have hi : Integrable (fun c => ⟪c - ∫ c, c ∂ν, w⟫_ℝ) ν := by
    have : Integrable (fun c => c - ∫ c, c ∂ν) ν := hid.sub (integrable_const _)
    simpa [real_inner_comm] using this.inner_const (𝕜 := ℝ) w
  have h0 : ∫ c, ⟪c - ∫ c, c ∂ν, w⟫_ℝ ∂ν = 0 := by
    have e1 : ∀ c, ⟪c - ∫ c, c ∂ν, w⟫_ℝ = ⟪w, c - ∫ c, c ∂ν⟫_ℝ := fun c => real_inner_comm _ _
    rw [integral_congr_ae (Filter.Eventually.of_forall e1),
      integral_inner (f := fun c => c - ∫ c, c ∂ν) (hid.sub (integrable_const _)) w,
      integral_sub hid (integrable_const _)]
    simp
  rw [integral_congr_ae (Filter.Eventually.of_forall h),
    integral_add (f := fun c => K + v c) ((integrable_const K).add hv) hi,
    integral_add (integrable_const K) hv, h0]
  simp


lemma integrable_sq_sub (h2 : ∫⁻ c, ‖c‖ₑ ^ 2 ∂ν < ⊤) (a : (EuclideanSpace ℝ (Fin m))) :
    Integrable (fun c : (EuclideanSpace ℝ (Fin m)) => ‖a - c‖ ^ 2) ν := by
  refine Integrable.mono' ((integrable_const (2 * ‖a‖ ^ 2)).add
    ((integrable_sq ν h2).const_mul 2))
    ((continuous_const.sub continuous_id).norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall ?_)
  intro c
  have h1 := norm_sub_le a c
  have := norm_nonneg a
  have := norm_nonneg c
  have := norm_nonneg (a - c)
  simp only [Pi.add_apply, norm_pow, norm_norm]
  nlinarith [mul_self_le_mul_self this h1, sq_nonneg (‖a‖ - ‖c‖)]

/-- Conditional decomposition of the squared loss:
`E‖d − c‖² = ‖d − c̄‖² + E‖c̄ − c‖²` with `c̄ = E c`. -/
lemma cond_ls (h2 : ∫⁻ c, ‖c‖ₑ ^ 2 ∂ν < ⊤) (d : (EuclideanSpace ℝ (Fin m))) :
    ∫⁻ c, ENNReal.ofReal (lsLoss d c) ∂ν =
      ENNReal.ofReal (‖d - ∫ c, c ∂ν‖ ^ 2) +
        ∫⁻ c, ENNReal.ofReal (lsLoss (∫ c, c ∂ν) c) ∂ν := by
  unfold lsLoss
  refine key ν _ _ _ ((-2 : ℝ) • (d - ∫ c, c ∂ν)) (integrable_sq_sub ν h2 d)
    (integrable_sq_sub ν h2 _) (integrable_id' ν h2) (sq_nonneg _) (fun _ => sq_nonneg _)
    (fun _ => sq_nonneg _) ?_
  intro c
  have : d - c = (d - ∫ c, c ∂ν) + ((∫ c, c ∂ν) - c) := by abel
  rw [this, norm_add_sq_real, inner_smul_right, real_inner_comm]
  have : c - ∫ c, c ∂ν = -((∫ c, c ∂ν) - c) := by abel
  rw [this, inner_neg_left]
  ring

lemma integrable_trueLoss (X : Set (EuclideanSpace ℝ (Fin m))) (f : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hS : Standing X f) (xstar : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)))
    (hx : IsArgminSelection X f xstar)
    (hid : Integrable (fun c : (EuclideanSpace ℝ (Fin m)) => c) ν) (e : (EuclideanSpace ℝ (Fin m))) :
    Integrable (fun c => trueLoss X f xstar e c) ν := by
  obtain ⟨K, hK⟩ := hS.2.1.exists_bound_of_continuousOn hS.2.2.2.2
  obtain ⟨R, hR⟩ := hS.2.1.isBounded.exists_norm_le
  have i1 : Integrable (fun c : (EuclideanSpace ℝ (Fin m)) => ⟪c, xstar e⟫_ℝ) ν :=
    hid.inner_const (xstar e)
  have i2 : Integrable (fun c => optVal X f c) ν := by
    refine Integrable.mono' ((integrable_const K).add (hid.norm.const_mul R))
      (optVal_continuous X f hS xstar hx).aestronglyMeasurable
      (Filter.Eventually.of_forall ?_)
    intro c
    rw [optVal_eq X f xstar hx, Real.norm_eq_abs]
    have h1 : |⟪c, xstar c⟫_ℝ| ≤ ‖c‖ * ‖xstar c‖ := abs_real_inner_le_norm _ _
    have h3 := hR _ (hx c).1
    have h4 := hK _ (hx c).1
    rw [Real.norm_eq_abs] at h4
    have := norm_nonneg c
    simp only [Pi.add_apply]
    have h5 : ‖c‖ * ‖xstar c‖ ≤ R * ‖c‖ := by nlinarith
    calc |f (xstar c) + ⟪c, xstar c⟫_ℝ| ≤ |f (xstar c)| + |⟪c, xstar c⟫_ℝ| := abs_add_le _ _
      _ ≤ K + R * ‖c‖ := by linarith
  exact ((integrable_const _).add i1).sub i2

/-- Conditional decomposition of the optimality-gap loss:
`E L(d, c) = Δ(d, c̄) + E L(c̄, c)` with `c̄ = E c`. -/
lemma cond_true (X : Set (EuclideanSpace ℝ (Fin m))) (f : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hS : Standing X f) (xstar : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)))
    (hx : IsArgminSelection X f xstar)
    (hid : Integrable (fun c : (EuclideanSpace ℝ (Fin m)) => c) ν) (d : (EuclideanSpace ℝ (Fin m))) :
    ∫⁻ c, ENNReal.ofReal (trueLoss X f xstar d c) ∂ν =
      ENNReal.ofReal (gap f xstar d (∫ c, c ∂ν)) +
        ∫⁻ c, ENNReal.ofReal (trueLoss X f xstar (∫ c, c ∂ν) c) ∂ν := by
  have hint := integrable_trueLoss ν X f hS xstar hx hid
  refine key ν _ _ _ (xstar d - xstar (∫ c, c ∂ν)) (hint d) (hint _) hid
    (gap_nonneg X f xstar hx _ _) (trueLoss_nonneg X f xstar hx d)
    (trueLoss_nonneg X f xstar hx _) ?_
  intro c
  rw [trueLoss_eq X f xstar hx, trueLoss_eq X f xstar hx]
  unfold gap
  simp only [inner_sub_left, inner_sub_right]
  ring

lemma condExcess_true (X : Set (EuclideanSpace ℝ (Fin m))) (f : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hS : Standing X f) (xstar : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)))
    (hx : IsArgminSelection X f xstar)
    (hid : Integrable (fun c : (EuclideanSpace ℝ (Fin m)) => c) ν) (d : (EuclideanSpace ℝ (Fin m))) :
    (⨅ d', condRisk (trueLoss X f xstar) ν d') = condRisk (trueLoss X f xstar) ν (∫ c, c ∂ν) ∧
    condExcess (trueLoss X f xstar) ν d = ENNReal.ofReal (gap f xstar d (∫ c, c ∂ν)) := by
  have hc : ∀ d', condRisk (trueLoss X f xstar) ν d' =
      ENNReal.ofReal (gap f xstar d' (∫ c, c ∂ν)) + condRisk (trueLoss X f xstar) ν (∫ c, c ∂ν) :=
    fun d' => cond_true ν X f hS xstar hx hid d'
  have hinf : (⨅ d', condRisk (trueLoss X f xstar) ν d') =
      condRisk (trueLoss X f xstar) ν (∫ c, c ∂ν) := by
    refine le_antisymm (iInf_le _ _) (le_iInf fun d' => ?_)
    rw [hc d']; exact le_add_self
  refine ⟨hinf, ?_⟩
  have hfin : condRisk (trueLoss X f xstar) ν (∫ c, c ∂ν) ≠ ⊤ :=
    (integrable_trueLoss ν X f hS xstar hx hid _).lintegral_lt_top.ne
  unfold condExcess
  rw [hinf, hc d, ENNReal.add_sub_cancel_right hfin]

lemma condExcess_ls (h2 : ∫⁻ c, ‖c‖ₑ ^ 2 ∂ν < ⊤) (d : (EuclideanSpace ℝ (Fin m))) :
    (⨅ d', condRisk lsLoss ν d') = condRisk lsLoss ν (∫ c, c ∂ν) ∧
    condExcess lsLoss ν d = ENNReal.ofReal (‖d - ∫ c, c ∂ν‖ ^ 2) := by
  have hc : ∀ d', condRisk lsLoss ν d' =
      ENNReal.ofReal (‖d' - ∫ c, c ∂ν‖ ^ 2) + condRisk lsLoss ν (∫ c, c ∂ν) :=
    fun d' => cond_ls ν h2 d'
  have hinf : (⨅ d', condRisk lsLoss ν d') = condRisk lsLoss ν (∫ c, c ∂ν) := by
    refine le_antisymm (iInf_le _ _) (le_iInf fun d' => ?_)
    rw [hc d']; exact le_add_self
  refine ⟨hinf, ?_⟩
  have hfin : condRisk lsLoss ν (∫ c, c ∂ν) ≠ ⊤ :=
    (integrable_sq_sub ν h2 (∫ c, c ∂ν)).lintegral_lt_top.ne
  unfold condExcess
  rw [hinf, hc d, ENNReal.add_sub_cancel_right hfin]

end Measure

lemma sq_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (u : α → ℝ≥0∞) (hu : Measurable u) : (∫⁻ a, u a ∂μ) ^ 2 ≤ ∫⁻ a, u a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hu.aemeasurable
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  have hB : ∫⁻ a, u a ^ (2:ℝ) ∂μ = ∫⁻ a, u a ^ 2 ∂μ := by
    refine lintegral_congr fun a => ?_
    exact ENNReal.rpow_two _
  rw [hB] at h
  have e : ((∫⁻ a, u a ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ (2:ℕ) = ∫⁻ a, u a ^ 2 ∂μ := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc (∫⁻ a, u a ∂μ) ^ 2 ≤ ((∫⁻ a, u a ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ (2:ℕ) :=
        pow_le_pow_left₀ zero_le h 2
    _ = _ := e

end E2ECor3Aux

open E2ECor3Aux in
theorem solution {m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin m))) (f : EuclideanSpace ℝ (Fin m) → ℝ) (hS : Standing X f)
    (xstar : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hx : IsArgminSelection X f xstar)
    (ℓ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Q : Set (Measure (EuclideanSpace ℝ (Fin m))))
    (hQ : ∀ ν ∈ Q, IsProbabilityMeasure ν ∧ Integrable (fun c => c) ν) (ε : ℝ) :
    deltaL ℓ (trueLoss X f xstar) Q ε =
      ⨅ x ∈ X, ⨅ x' ∈ X, ⨅ (d : EuclideanSpace ℝ (Fin m)) (_ : xstar d = x),
        ⨅ (cbar : EuclideanSpace ℝ (Fin m)) (_ : xstar cbar = x'),
          ⨅ ν ∈ Q, ⨅ (_ : (∫ c, c ∂ν) = cbar),
            ⨅ (_ : ε ≤ f x - f x' + ⟪cbar, x - x'⟫_ℝ), condExcess ℓ ν d := by
  have hE : ∀ ν ∈ Q, ∀ d, condExcess (trueLoss X f xstar) ν d =
      ENNReal.ofReal (gap f xstar d (∫ c, c ∂ν)) := by
    intro ν hν d
    haveI := (hQ ν hν).1
    exact (condExcess_true ν X f hS xstar hx (hQ ν hν).2 d).2
  have hiff : ∀ ν ∈ Q, ∀ d, ENNReal.ofReal ε ≤ condExcess (trueLoss X f xstar) ν d ↔
      ε ≤ gap f xstar d (∫ c, c ∂ν) := by
    intro ν hν d
    rw [hE ν hν d]
    exact ENNReal.ofReal_le_ofReal_iff (gap_nonneg X f xstar hx _ _)
  unfold deltaL
  apply le_antisymm
  · refine le_iInf₂ fun x hxX => le_iInf₂ fun x' hx'X => le_iInf₂ fun d hd =>
      le_iInf₂ fun cbar hc => le_iInf₂ fun ν hν => le_iInf₂ fun hmean hε => ?_
    have h : ENNReal.ofReal ε ≤ condExcess (trueLoss X f xstar) ν d := by
      rw [hiff ν hν d, hmean]
      unfold gap
      rw [hd, hc]
      exact hε
    exact (iInf₂_le ν hν).trans ((iInf_le _ d).trans (iInf_le _ h))
  · refine le_iInf₂ fun ν hν => le_iInf fun d => le_iInf fun h => ?_
    rw [hiff ν hν d] at h
    refine iInf₂_le_of_le (xstar d) (hx d).1 ?_
    refine iInf₂_le_of_le (xstar (∫ c, c ∂ν)) (hx _).1 ?_
    refine iInf₂_le_of_le d rfl ?_
    refine iInf₂_le_of_le (∫ c, c ∂ν) rfl ?_
    refine iInf₂_le_of_le ν hν ?_
    refine iInf₂_le_of_le rfl ?_ le_rfl
    exact h
