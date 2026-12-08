-- Prove2me | solution 1 for Helfgott.Farc_integral_le_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T10:27:27.833693+00:00
-- url     : https://prove2.me/submissions/c5959ebb-7a11-4381-97f4-2b7831277444
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
import Theorems.hex_d5.hex_7f.Thm_Helfgott_sum_arcs_eq_integral_Farc_book_v2
import Theorems.hex_7f.hex_02.Thm_Helfgott_Farc_pointwise_le_book_v2
import Theorems.hex_ce.hex_bb.Thm_Helfgott_sum_arcs_le_integral_book
import Theorems.hex_c8.hex_97.Thm_Helfgott_setIntegral_norm_sq_expSum_book
import Theorems.hex_52.hex_a8.Thm_Helfgott_integrable_Farc_book
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

lemma Farc_nonneg {a : ℕ → ℂ} {δ₀ R x β : ℝ} : 0 ≤ Farc a δ₀ R x β := by
  unfold Farc
  refine Finset.sum_nonneg fun q _ => ?_
  split_ifs with h
  · exact Finset.sum_nonneg fun b _ => by positivity
  · exact le_rfl

lemma Gq_pos (q : ℕ) {Y : ℝ} (hY : 1 ≤ Y) : 0 < Gq q Y := by
  unfold Gq
  have h1 : 1 ≤ ⌊Y⌋₊ := by
    rw [Nat.le_floor_iff (by linarith)]
    exact_mod_cast hY
  have hmem : 1 ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun r => Nat.Coprime r q) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, h1⟩, Nat.coprime_one_left q⟩
  refine Finset.sum_pos' (fun r _ => by positivity) ⟨1, hmem, ?_⟩
  rw [ArithmeticFunction.moebius_apply_one, Nat.totient_one]
  norm_num

lemma continuous_expSum' {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) : Continuous (expSum a) := by
  have hf : ∀ n : ℕ, Continuous (fun α : AddCircle (1 : ℝ) => a n * (fourier (n : ℤ) α : ℂ)) :=
    fun n => by fun_prop
  have h := continuous_tsum hf ha (fun n α => by
    have hle : ‖a n * (fourier (n : ℤ) α : ℂ)‖ ≤ ‖a n‖ := by
      have hz : ‖(fourier (n : ℤ) α : ℂ)‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
      rw [norm_mul, hz, mul_one]
    exact hle)
  have key : (fun x : AddCircle (1 : ℝ) => ∑' n : ℕ,
      a n * (fourier (n : ℤ) : AddCircle (1 : ℝ) → ℂ) x) = expSum a := by
    funext x
    simp only [expSum]
  rw [← key]
  exact h

lemma integral_circle_eq_period' {t : ℝ} {h : AddCircle (1 : ℝ) → ℝ}
    (hh : AEStronglyMeasurable h) :
    ∫ α, h α = ∫ β in Ioc t (t + 1), h (((β : ℝ)) : AddCircle (1 : ℝ)) := by
  have hp : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Ioc t (t + 1))) := AddCircle.measurePreserving_mk (T := 1) t
  have hh' : AEStronglyMeasurable h
      (Measure.map ((↑) : ℝ → AddCircle (1 : ℝ)) (volume.restrict (Ioc t (t + 1)))) := by
    rw [hp.map_eq]
    exact hh
  rw [← hp.map_eq]
  exact integral_map hp.measurable.aemeasurable hh'

end Helfgott

open Helfgott

theorem solution {x δ₀ C : ℝ} {Q₀ : ℕ} {a : ℕ → ℂ}
    (hprime : ∀ n, a n ≠ 0 → n.Prime ∧ √x < n) (hsummable : Summable fun n => ‖a n‖)
    (hδ₀ : 1 ≤ δ₀) (hQ₀ : 1 ≤ (Q₀ : ℝ)) (hx : δ₀ * (Q₀ : ℝ) ^ 2 ≤ x / 2)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * (Q₀ : ℝ) → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * (Q₀ : ℝ) / q →
      Gq q (2 * (Q₀ : ℝ) / (s * q)) ≤ C * Gq q (2 * √(x / (2 * δ₀)) / (s * q))) :
    ∫ β in Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x), Farc a δ₀ ((Q₀ : ℝ)) x β ≤ C * ∑' n, ‖a n‖ ^ 2 := by
  classical
  have hδ0 : 0 < δ₀ := by linarith
  have hQ₀1 : (1 : ℝ) ≤ (Q₀ : ℝ) := hQ₀
  have hx0 : 0 < x := by nlinarith [hx, hQ₀1, hδ0]
  have hQ₀sq : (1 : ℝ) ≤ (Q₀ : ℝ) ^ 2 := by nlinarith [hQ₀1]
  have h2δx : 2 * δ₀ ≤ x := by nlinarith [hx, hQ₀sq, hδ0]
  have hQ₀0 : (0 : ℝ) < (Q₀ : ℝ) := by linarith
  -- 尺度的定义
  have hQ0 : 0 < √(x / (2 * δ₀)) := by
    apply Real.sqrt_pos.2; positivity
  set Q : ℝ := √(x / (2 * δ₀)) with hQdef
  have hQ₀Q : (Q₀ : ℝ) ≤ Q := by
    rw [hQdef]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hx]
  have hQsq : δ₀ * Q ^ 2 = x / 2 := by
    rw [hQdef, Real.sq_sqrt (by positivity)]
    field_simp
  have hQx2 : δ₀ * Q ^ 2 ≤ x / 2 := by linarith
  have hQx : δ₀ * Q ≤ x / 2 := by
    have hsq : (δ₀ * Q) ^ 2 ≤ (x / 2) ^ 2 := by
      have h1 : (δ₀ * Q) ^ 2 = δ₀ * x / 2 := by
        rw [mul_pow]
        nlinarith [hQsq]
      rw [h1]; nlinarith [h2δx, hx0]
    have h0 : 0 ≤ δ₀ * Q := by positivity
    have hs := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq h0, Real.sqrt_sq (by linarith : (0:ℝ) ≤ x / 2)] at hs
    exact hs
  have hQ₀x : δ₀ * (Q₀ : ℝ) ≤ x / 2 := by
    have hsq : δ₀ * (Q₀ : ℝ) ^ 2 ≤ x / 2 := hx
    nlinarith [hsq, hQ₀1, hδ0]
  -- C ≥ 0
  have hC0 : 0 ≤ C := by
    have h := hC 2 (by norm_num) ⟨1, by norm_num⟩ (by linarith : (2:ℝ) ≤ 2 * (Q₀ : ℝ)) (1 : ℝ) le_rfl
      (by linarith)
    have hY : (1 : ℝ) ≤ 2 * (Q₀ : ℝ) / ((1 : ℝ) * ((2 : ℕ) : ℝ)) := by
      have h1 : (1 : ℝ) * ((2 : ℕ) : ℝ) = 2 := by push_cast; ring
      rw [h1, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact hQ₀1
    have hp : 0 < Gq 2 (2 * (Q₀ : ℝ) / ((1 : ℝ) * ((2 : ℕ) : ℝ))) := Gq_pos 2 hY
    have hGQ : 0 ≤ Gq 2 (2 * Q / ((1 : ℝ) * ((2 : ℕ) : ℝ))) :=
      Finset.sum_nonneg fun r _ => by positivity
    exact le_of_lt (pos_of_mul_pos_left (lt_of_lt_of_le hp h) hGQ)
  -- 各步
  have hF₀ : Integrable (Farc a δ₀ ((Q₀ : ℝ)) x) := integrable_Farc_book hsummable δ₀ ((Q₀ : ℝ)) x
  have hFQ : Integrable (Farc a δ₀ Q x) := integrable_Farc_book hsummable δ₀ Q x
  have hFQn : ∀ β : ℝ, 0 ≤ Farc a δ₀ Q x β := fun β => Farc_nonneg
  have hF₀n : ∀ β : ℝ, 0 ≤ Farc a δ₀ ((Q₀ : ℝ)) x β := fun β => Farc_nonneg
  have step1 :
      ∫ β in Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x), Farc a δ₀ ((Q₀ : ℝ)) x β
        ≤ ∫ β in Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x), C * Farc a δ₀ Q x β := by
    refine integral_mono_ae
      (hF₀.mono_measure MeasureTheory.Measure.restrict_le_self)
      ((hFQ.const_mul C).mono_measure MeasureTheory.Measure.restrict_le_self) ?_
    exact MeasureTheory.ae_restrict_of_ae (Filter.Eventually.of_forall fun β =>
      Farc_pointwise_le_book_v2 hprime hx0 hδ0 hQ₀1 hQ₀Q hC0 hC hsummable)
  have hww : δ₀ * (Q₀ : ℝ) / x ≤ δ₀ * Q / x := by
    have hm : δ₀ * (Q₀ : ℝ) ≤ δ₀ * Q := by nlinarith [hQ₀Q, hδ0]
    exact div_le_div_of_nonneg_right hm (le_of_lt hx0)
  have stepC :
      ∫ β in Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x), Farc a δ₀ Q x β
        ≤ ∫ β in Ioo (-(δ₀ * Q / x)) (δ₀ * Q / x), Farc a δ₀ Q x β := by
    refine integral_mono_measure (MeasureTheory.Measure.restrict_mono ?_ (le_refl MeasureTheory.volume))
      (Filter.Eventually.of_forall hFQn)
      (hFQ.mono_measure MeasureTheory.Measure.restrict_le_self)
    intro β hβ
    exact ⟨by linarith [hβ.1, hww], by linarith [hβ.2, hww]⟩
  have step3 : ∫ β in Ioo (-(δ₀ * Q / x)) (δ₀ * Q / x), Farc a δ₀ Q x β
      = ∑ q ∈ Qset Q, ∑ b ∈ Bset q, ∫ α in arc δ₀ Q x q b, ‖expSum a α‖ ^ 2 :=
    (sum_arcs_eq_integral_Farc_book_v2 hx0 hδ0 hQ0 hQx hsummable).symm
  have hcont : Continuous fun α : AddCircle (1 : ℝ) => ‖expSum a α‖ ^ 2 :=
    (continuous_expSum' hsummable).norm.pow 2
  have hnn2 : ∀ α : AddCircle (1 : ℝ), 0 ≤ ‖expSum a α‖ ^ 2 := fun α => by positivity
  have step4 : ∑ q ∈ Qset Q, ∑ b ∈ Bset q, ∫ α in arc δ₀ Q x q b, ‖expSum a α‖ ^ 2
      ≤ ∫ α, ‖expSum a α‖ ^ 2 :=
    sum_arcs_le_integral_book (fun α => ‖expSum a α‖ ^ 2) hcont hnn2 hx0 hδ0 hQ0 hQx2
  have step5 : ∫ α, ‖expSum a α‖ ^ 2
      = ∫ β in Ioc (0 : ℝ) 1, ‖expSum a (((β : ℝ)) : AddCircle (1 : ℝ))‖ ^ 2 := by
    simpa using (integral_circle_eq_period' (t := 0) (h := fun α => ‖expSum a α‖ ^ 2) hcont.aestronglyMeasurable)
  calc ∫ β in Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x), Farc a δ₀ ((Q₀ : ℝ)) x β
      ≤ ∫ β in Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x), C * Farc a δ₀ Q x β := step1
    _ = C * ∫ β in Ioo (-(δ₀ * (Q₀ : ℝ) / x)) (δ₀ * (Q₀ : ℝ) / x), Farc a δ₀ Q x β := by
        rw [integral_const_mul]
    _ ≤ C * ∫ β in Ioo (-(δ₀ * Q / x)) (δ₀ * Q / x), Farc a δ₀ Q x β :=
        mul_le_mul_of_nonneg_left stepC hC0
    _ = C * ∑ q ∈ Qset Q, ∑ b ∈ Bset q, ∫ α in arc δ₀ Q x q b, ‖expSum a α‖ ^ 2 := by rw [step3]
    _ ≤ C * ∫ α, ‖expSum a α‖ ^ 2 := mul_le_mul_of_nonneg_left step4 hC0
    _ = C * ∫ β in Ioc (0 : ℝ) 1, ‖expSum a (((β : ℝ)) : AddCircle (1 : ℝ))‖ ^ 2 := by rw [step5]
    _ = C * ∑' n, ‖a n‖ ^ 2 := by rw [setIntegral_norm_sq_expSum_book hsummable]
