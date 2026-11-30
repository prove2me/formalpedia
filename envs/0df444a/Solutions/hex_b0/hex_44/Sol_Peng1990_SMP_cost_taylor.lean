-- Prove2me | solution 1 for Peng1990.SMP.cost_taylor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:26:43.839264+00:00
-- url     : https://prove2.me/submissions/6998cadb-fd99-4c94-a348-b9c281ec9814

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_07.hex_28.Thm_Peng1990_SMP_perturb_admissible
import Theorems.hex_4b.hex_f2.Thm_Peng1990_SMP_state_allMom

section
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix

namespace Peng1990.SMP
namespace Taylor

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma amgm {a b w : ℝ} (hw : 0 < w) : a * b ≤ (w * a ^ 2 + b ^ 2 / w) / 2 := by
  have h : 0 ≤ (w * a - b) ^ 2 / w := div_nonneg (sq_nonneg _) hw.le
  have h2 : (w * a - b) ^ 2 / w = w * a ^ 2 - 2 * (a * b) + b ^ 2 / w := by
    field_simp; ring
  linarith

lemma cube_le {a w : ℝ} (hw : 0 < w) : a ^ 3 ≤ (w * a ^ 2 + a ^ 4 / w) / 2 := by
  have := amgm (a := a) (b := a ^ 2) hw
  calc a ^ 3 = a * a ^ 2 := by ring
    _ ≤ _ := by simpa [← pow_mul] using this

lemma taylor2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (Y ξ : E) {M : ℝ}
    (hM : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (Y + θ • ξ) - fderiv ℝ (fderiv ℝ f) Y‖ ≤ M) :
    |f (Y + ξ) - f Y - fderiv ℝ f Y ξ - (1 / 2) * fderiv ℝ (fderiv ℝ f) Y ξ ξ| ≤ M * ‖ξ‖ ^ 2 := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hD1d : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  set D1 := fderiv ℝ f
  set D2 := fderiv ℝ D1
  have hγ : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => Y + θ • ξ) ξ θ := by
    intro θ
    simpa using ((hasDerivAt_id θ).smul_const ξ).const_add Y
  have hφ1 : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => f (Y + θ • ξ)) (D1 (Y + θ • ξ) ξ) θ :=
    fun θ => (hfd _).hasFDerivAt.comp_hasDerivAt θ (hγ θ)
  have hφ2 : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => D1 (Y + θ • ξ) ξ) (D2 (Y + θ • ξ) ξ ξ) θ := by
    intro θ
    have hc : HasDerivAt (fun θ : ℝ => D1 (Y + θ • ξ)) (D2 (Y + θ • ξ) ξ) θ :=
      (hD1d _).hasFDerivAt.comp_hasDerivAt θ (hγ θ)
    simpa using hc.clm_apply (hasDerivAt_const θ ξ)
  have hM0 : 0 ≤ M := by
    have := hM 0 (by simp)
    exact (norm_nonneg (D2 (Y + (0:ℝ) • ξ) - D2 Y)).trans this

  have hg : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => D1 (Y + θ • ξ) ξ - D1 Y ξ - θ * D2 Y ξ ξ)
      (D2 (Y + θ • ξ) ξ ξ - D2 Y ξ ξ) θ := by
    intro θ
    exact ((hφ2 θ).sub_const (D1 Y ξ)).fun_sub (hasDerivAt_mul_const (D2 Y ξ ξ))
  have hgb : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖D2 (Y + θ • ξ) ξ ξ - D2 Y ξ ξ‖ ≤ M * ‖ξ‖ ^ 2 := by
    intro θ hθ
    have e : D2 (Y + θ • ξ) ξ ξ - D2 Y ξ ξ = (D2 (Y + θ • ξ) - D2 Y) ξ ξ := by simp
    rw [e]
    calc ‖(D2 (Y + θ • ξ) - D2 Y) ξ ξ‖ ≤ ‖D2 (Y + θ • ξ) - D2 Y‖ * ‖ξ‖ * ‖ξ‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ M * ‖ξ‖ * ‖ξ‖ := by gcongr; exact hM θ hθ
      _ = M * ‖ξ‖ ^ 2 := by ring
  have hgmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun θ : ℝ => D1 (Y + θ • ξ) ξ - D1 Y ξ - θ * D2 Y ξ ξ)
    (fun θ _ => (hg θ).hasDerivWithinAt) (fun θ hθ => hgb θ (Set.Ico_subset_Icc_self hθ))
  have hgB : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖D1 (Y + θ • ξ) ξ - D1 Y ξ - θ * D2 Y ξ ξ‖ ≤ M * ‖ξ‖ ^ 2 := by
    intro θ hθ
    have h1 := hgmv θ hθ
    simp only [zero_smul, add_zero, sub_self, zero_mul, sub_zero] at h1
    calc _ ≤ M * ‖ξ‖ ^ 2 * (θ - 0) := by simpa using h1
      _ ≤ M * ‖ξ‖ ^ 2 * 1 := by
          apply mul_le_mul_of_nonneg_left (by linarith [hθ.2]) (by positivity)
      _ = _ := by ring
  have hψ : ∀ θ : ℝ, HasDerivAt
      (fun θ : ℝ => f (Y + θ • ξ) - f Y - θ * D1 Y ξ - θ ^ 2 / 2 * D2 Y ξ ξ)
      (D1 (Y + θ • ξ) ξ - D1 Y ξ - θ * D2 Y ξ ξ) θ := by
    intro θ
    refine ((((hφ1 θ).sub_const (f Y)).fun_sub (hasDerivAt_mul_const (D1 Y ξ))).fun_sub
      (((hasDerivAt_pow 2 θ).div_const 2).mul_const (D2 Y ξ ξ))).congr_deriv ?_
    norm_num
  have hψmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun θ : ℝ => f (Y + θ • ξ) - f Y - θ * D1 Y ξ - θ ^ 2 / 2 * D2 Y ξ ξ)
    (fun θ _ => (hψ θ).hasDerivWithinAt) (fun θ hθ => hgB θ (Set.Ico_subset_Icc_self hθ))
    1 (by simp)
  simp only [one_smul, zero_smul, add_zero, sub_self, zero_mul, one_mul, sub_zero, one_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hψmv
  rw [Real.norm_eq_abs, mul_one] at hψmv
  exact hψmv

lemma unif_cont {n k : ℕ} {G : Type*} [NormedAddCommGroup G]
    {F : (Fin n → ℝ) × (Fin k → ℝ) → G} (hF : Continuous F) (R η : ℝ) (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x x' : Fin n → ℝ, ∀ v : Fin k → ℝ, ‖x‖ ≤ R + 1 → ‖x'‖ ≤ R + 1 →
      ‖v‖ ≤ R → ‖x - x'‖ < δ → ‖F (x, v) - F (x', v)‖ < η := by
  have hK : IsCompact (Metric.closedBall (0 : Fin n → ℝ) (R + 1) ×ˢ
      Metric.closedBall (0 : Fin k → ℝ) R) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hF.continuousOn) η hη
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, ?_⟩
  intro x x' v hx hx' hv hxx
  have := h (x, v) ⟨by simpa using hx, by simpa using hv⟩ (x', v)
    ⟨by simpa using hx', by simpa using hv⟩
    (by rw [Prod.dist_eq]; simp [dist_eq_norm]; exact lt_of_lt_of_le hxx (min_le_left _ _))
  simpa [dist_eq_norm] using this

lemma core_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) {C η δ R β : ℝ}
    (hC : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) (hCg : ‖fderiv ℝ (fderiv ℝ g) 0‖ ≤ C)
    (hCg' : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C)
    (hη : 0 ≤ η) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 0 < R) (hβ : 0 ≤ β)
    (Y ξ Y1 Y2 : E)
    (hcase : 1 ≤ β ∨ ∀ x x' : E, ‖x‖ ≤ R + 1 → ‖x'‖ ≤ R + 1 → ‖x - x'‖ < δ →
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) x'‖ < η) :
    |f (Y + ξ) - f Y - fderiv ℝ g Y (Y1 + Y2) - (1 / 2) * fderiv ℝ (fderiv ℝ g) Y Y1 Y1| ≤
      η * ‖ξ‖ ^ 2 + 2 * C * ‖ξ‖ ^ 2 * (‖Y‖ / R + β + ‖ξ‖ / δ)
      + ‖fderiv ℝ f Y - fderiv ℝ g Y‖ * ‖ξ‖ + ‖fderiv ℝ g Y‖ * ‖ξ - Y1 - Y2‖
      + (1 / 2) * ‖fderiv ℝ (fderiv ℝ f) Y - fderiv ℝ (fderiv ℝ g) Y‖ * ‖ξ‖ ^ 2
      + (C / 2) * (‖Y2‖ + ‖ξ - Y1 - Y2‖) * (‖ξ‖ + ‖Y1‖) := by
  clear hCg
  set D1f := fderiv ℝ f
  set D2f := fderiv ℝ D1f
  set D1g := fderiv ℝ g
  set D2g := fderiv ℝ D1g
  have hC0 : 0 ≤ C := (norm_nonneg (D2f 0)).trans (hC 0)

  set T1 := f (Y + ξ) - f Y - D1f Y ξ - (1 / 2) * D2f Y ξ ξ with hT1
  have hT1b : |T1| ≤ η * ‖ξ‖ ^ 2 + 2 * C * ‖ξ‖ ^ 2 * (‖Y‖ / R + β + ‖ξ‖ / δ) := by
    have hbad : |T1| ≤ 2 * C * ‖ξ‖ ^ 2 := by
      refine taylor2 hf Y ξ (fun θ _ => ?_)
      calc ‖D2f (Y + θ • ξ) - D2f Y‖ ≤ ‖D2f (Y + θ • ξ)‖ + ‖D2f Y‖ :=
            norm_sub_le (D2f (Y + θ • ξ)) (D2f Y)
        _ ≤ C + C := add_le_add (hC _) (hC _)
        _ = 2 * C := by ring
    have hnn : 0 ≤ ‖Y‖ / R + β + ‖ξ‖ / δ := by positivity
    by_cases hgood : 1 ≤ β ∨ R < ‖Y‖ ∨ δ ≤ ‖ξ‖
    · have h1 : 1 ≤ ‖Y‖ / R + β + ‖ξ‖ / δ := by
        rcases hgood with h | h | h
        · have : 0 ≤ ‖Y‖ / R := by positivity
          have : 0 ≤ ‖ξ‖ / δ := by positivity
          linarith
        · have : 1 ≤ ‖Y‖ / R := by rw [le_div_iff₀ hR]; linarith
          have : 0 ≤ ‖ξ‖ / δ := by positivity
          linarith
        · have : 1 ≤ ‖ξ‖ / δ := by rw [le_div_iff₀ hδ]; linarith
          have : 0 ≤ ‖Y‖ / R := by positivity
          linarith
      have : 2 * C * ‖ξ‖ ^ 2 ≤ 2 * C * ‖ξ‖ ^ 2 * (‖Y‖ / R + β + ‖ξ‖ / δ) := by
        have : 0 ≤ 2 * C * ‖ξ‖ ^ 2 := by positivity
        nlinarith
      have : 0 ≤ η * ‖ξ‖ ^ 2 := by positivity
      linarith
    · push Not at hgood
      obtain ⟨hβ1, hY, hξ⟩ := hgood
      have hUC := hcase.resolve_left (by linarith)
      have : |T1| ≤ η * ‖ξ‖ ^ 2 := by
        refine taylor2 hf Y ξ (fun θ hθ => le_of_lt (hUC _ _ ?_ (by linarith) ?_))
        · calc ‖Y + θ • ξ‖ ≤ ‖Y‖ + ‖θ • ξ‖ := norm_add_le _ _
            _ = ‖Y‖ + |θ| * ‖ξ‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ R + 1 * 1 := by
                gcongr
                · rw [abs_of_nonneg hθ.1]; exact hθ.2
                · linarith
            _ = R + 1 := by ring
        · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
          calc θ * ‖ξ‖ ≤ 1 * ‖ξ‖ := by gcongr; exact hθ.2
            _ < δ := by linarith
      have : 0 ≤ 2 * C * ‖ξ‖ ^ 2 * (‖Y‖ / R + β + ‖ξ‖ / δ) := by positivity
      linarith

  have hdec : f (Y + ξ) - f Y - D1g Y (Y1 + Y2) - (1 / 2) * D2g Y Y1 Y1 =
      T1 + (D1f Y - D1g Y) ξ + D1g Y (ξ - Y1 - Y2)
        + (1 / 2) * (D2f Y - D2g Y) ξ ξ
        + (1 / 2) * (D2g Y (ξ - Y1) ξ + D2g Y Y1 (ξ - Y1)) := by
    simp only [hT1, ContinuousLinearMap.sub_apply, map_sub, map_add]
    ring
  rw [hdec]
  have b2 : |(D1f Y - D1g Y) ξ| ≤ ‖D1f Y - D1g Y‖ * ‖ξ‖ := by
    rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
  have b3 : |D1g Y (ξ - Y1 - Y2)| ≤ ‖D1g Y‖ * ‖ξ - Y1 - Y2‖ := by
    rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
  have b4 : |(1 / 2) * (D2f Y - D2g Y) ξ ξ| ≤ (1 / 2) * ‖D2f Y - D2g Y‖ * ‖ξ‖ ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2), ← Real.norm_eq_abs]
    have := ContinuousLinearMap.le_opNorm₂ (D2f Y - D2g Y) ξ ξ
    nlinarith
  have hξ1 : ‖ξ - Y1‖ ≤ ‖Y2‖ + ‖ξ - Y1 - Y2‖ := by
    calc ‖ξ - Y1‖ = ‖Y2 + (ξ - Y1 - Y2)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have b5 : |(1 / 2) * (D2g Y (ξ - Y1) ξ + D2g Y Y1 (ξ - Y1))| ≤
      (C / 2) * (‖Y2‖ + ‖ξ - Y1 - Y2‖) * (‖ξ‖ + ‖Y1‖) := by
    have e1 := ContinuousLinearMap.le_opNorm₂ (D2g Y) (ξ - Y1) ξ
    have e2 := ContinuousLinearMap.le_opNorm₂ (D2g Y) Y1 (ξ - Y1)
    have hD := hCg' Y
    rw [Real.norm_eq_abs] at e1 e2
    have h1 : |D2g Y (ξ - Y1) ξ| ≤ C * ‖ξ - Y1‖ * ‖ξ‖ := by
      refine e1.trans ?_; gcongr
    have h2 : |D2g Y Y1 (ξ - Y1)| ≤ C * ‖Y1‖ * ‖ξ - Y1‖ := by
      refine e2.trans ?_; gcongr
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have h3 := abs_add_le (D2g Y (ξ - Y1) ξ) (D2g Y Y1 (ξ - Y1))
    have h4 : C * ‖ξ - Y1‖ * ‖ξ‖ + C * ‖Y1‖ * ‖ξ - Y1‖ ≤
        C * (‖Y2‖ + ‖ξ - Y1 - Y2‖) * (‖ξ‖ + ‖Y1‖) := by
      have : C * ‖ξ - Y1‖ * ‖ξ‖ + C * ‖Y1‖ * ‖ξ - Y1‖ = C * ‖ξ - Y1‖ * (‖ξ‖ + ‖Y1‖) := by ring
      rw [this]; gcongr
    nlinarith
  have := abs_add_le (T1 + (D1f Y - D1g Y) ξ + D1g Y (ξ - Y1 - Y2)
        + (1 / 2) * (D2f Y - D2g Y) ξ ξ) ((1 / 2) * (D2g Y (ξ - Y1) ξ + D2g Y Y1 (ξ - Y1)))
  have := abs_add_le (T1 + (D1f Y - D1g Y) ξ + D1g Y (ξ - Y1 - Y2))
    ((1 / 2) * (D2f Y - D2g Y) ξ ξ)
  have := abs_add_le (T1 + (D1f Y - D1g Y) ξ) (D1g Y (ξ - Y1 - Y2))
  have := abs_add_le T1 ((D1f Y - D1g Y) ξ)
  linarith

lemma amgm' {a b w iw : ℝ} (hw : 0 < w) (h : w * iw = 1) :
    a * b ≤ (w * a ^ 2 + iw * b ^ 2) / 2 := by
  have hiw : iw = 1 / w := by rw [eq_div_iff hw.ne']; linarith [h, mul_comm w iw]
  have := amgm (a := a) (b := b) hw
  rw [hiw]
  calc a * b ≤ (w * a ^ 2 + b ^ 2 / w) / 2 := this
    _ = _ := by ring

lemma sq2_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

lemma sq3_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

lemma pos_inv {s is : ℝ} (hs : 0 < s) (h : s * is = 1) : 0 ≤ is := by
  have : is = 1 / s := by rw [eq_div_iff hs.ne']; linarith [mul_comm s is]
  rw [this]; positivity

lemma maj {a y uu a1 a2 ar χ C η v ε iε iR iδ s1 is1 s2 is2 s3 is3 s5 is5 : ℝ}
    (ha : 0 ≤ a) (hy : 0 ≤ y) (hu : 0 ≤ uu) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (har : 0 ≤ ar)
    (hχ : 0 ≤ χ) (hC : 0 ≤ C) (hε : 0 < ε) (hiε : ε * iε = 1) (hiR : 0 ≤ iR) (hiδ : 0 ≤ iδ)
    (hs1 : 0 < s1) (his1 : s1 * is1 = 1) (hs2 : 0 < s2) (his2 : s2 * is2 = 1)
    (hs3 : 0 < s3) (his3 : s3 * is3 = 1) (hs5 : 0 < s5) (his5 : s5 * is5 = 1) :
    η * a ^ 2 + 2 * C * a ^ 2 * (y * iR + uu * iR + a * iδ)
      + χ * (C * (2 + v + 2 * y + 2 * uu)) * a + C * (1 + y + uu) * ar + χ * C * a ^ 2
      + C / 2 * (a2 + ar) * (a + a1)
    ≤ (η + C * s1 * iδ + χ * (is2 / 2 + C) + C * s5 / 2) * a ^ 2
      + (2 * C * iR * iε + C * iδ * is1) * a ^ 4
      + (C * ε * iR + 6 * χ * s2 * C ^ 2 + 3 / 2 * s3 * ε * C ^ 2) * y ^ 2
      + (C * ε * iR + 6 * χ * s2 * C ^ 2 + 3 / 2 * s3 * ε * C ^ 2) * uu ^ 2
      + (C * s5 / 2) * a1 ^ 2 + (C * is5 / 2) * a2 ^ 2 + (is3 * iε / 2 + C * is5 / 2) * ar ^ 2
      + (3 / 2 * χ * s2 * C ^ 2 * (2 + v) ^ 2 + 3 / 2 * s3 * ε * C ^ 2) := by
  have h1 := amgm' (a := y) (b := a ^ 2) hε hiε
  have h1u := amgm' (a := uu) (b := a ^ 2) hε hiε
  have h2 := amgm' (a := a) (b := a ^ 2) hs1 his1
  have h3 := amgm' (a := C * (2 + v + 2 * y + 2 * uu)) (b := a) hs2 his2
  have h3' : (C * (2 + v + 2 * y + 2 * uu)) ^ 2 ≤
      3 * (C ^ 2 * (2 + v) ^ 2 + 4 * C ^ 2 * y ^ 2 + 4 * C ^ 2 * uu ^ 2) := by
    have := sq3_le (C * (2 + v)) (2 * C * y) (2 * C * uu)
    calc _ = (C * (2 + v) + 2 * C * y + 2 * C * uu) ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hw3 : 0 < s3 * ε := mul_pos hs3 hε
  have hiw3 : (s3 * ε) * (is3 * iε) = 1 := by
    calc (s3 * ε) * (is3 * iε) = (s3 * is3) * (ε * iε) := by ring
      _ = 1 := by rw [his3, hiε]; ring
  have h4 := amgm' (a := C * (1 + y + uu)) (b := ar) hw3 hiw3
  have h4' : (C * (1 + y + uu)) ^ 2 ≤ 3 * C ^ 2 * (1 + y ^ 2 + uu ^ 2) := by
    have := sq3_le C (C * y) (C * uu)
    calc _ = (C + C * y + C * uu) ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have h5 := amgm' (a := a + a1) (b := a2 + ar) hs5 his5
  have h5a := sq2_le a a1
  have h5b := sq2_le a2 ar
  have hp1 : 0 ≤ 2 * C * iR := by positivity
  have hp2 : 0 ≤ 2 * C * iδ := by positivity
  have hp3 : 0 ≤ χ * s2 / 2 := by positivity
  have hp4 : 0 ≤ s3 * ε / 2 := by positivity
  have hp5 : 0 ≤ C / 2 := by positivity
  have hp6 : 0 ≤ C / 2 * s5 / 2 := by positivity
  have his5' : 0 ≤ is5 := pos_inv hs5 his5
  have hp7 : 0 ≤ C / 2 * is5 / 2 := by positivity
  have m1 := mul_le_mul_of_nonneg_left h1 hp1
  have m1u := mul_le_mul_of_nonneg_left h1u hp1
  have m2 := mul_le_mul_of_nonneg_left h2 hp2
  have m3 := mul_le_mul_of_nonneg_left h3 hχ
  have m3' := mul_le_mul_of_nonneg_left h3' hp3
  have m4' := mul_le_mul_of_nonneg_left h4' hp4
  have m5 := mul_le_mul_of_nonneg_left h5 hp5
  have m5a := mul_le_mul_of_nonneg_left h5a hp6
  have m5b := mul_le_mul_of_nonneg_left h5b hp7
  linarith [m1, m1u, m2, m3, m3', h4, m4', m5, m5a, m5b]

lemma grad_dot {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) :
    grad f x ⬝ᵥ v = fderiv ℝ f x v := by
  conv_rhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  unfold dotProduct grad
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show (Pi.single i (v i) : Fin n → ℝ) = v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) by
    ext j; simp [Pi.single_apply]]
  rw [map_smul, smul_eq_mul, mul_comm]

noncomputable def cvec (χ C η v ε iε iR iδ s1 is1 s2 is2 s3 is3 s5 is5 : ℝ) : Fin 8 → ℝ :=
  ![η + C * s1 * iδ + χ * (is2 / 2 + C) + C * s5 / 2,
    2 * C * iR * iε + C * iδ * is1,
    C * ε * iR + 6 * χ * s2 * C ^ 2 + 3 / 2 * s3 * ε * C ^ 2,
    C * ε * iR + 6 * χ * s2 * C ^ 2 + 3 / 2 * s3 * ε * C ^ 2,
    C * s5 / 2, C * is5 / 2, is3 * iε / 2 + C * is5 / 2,
    3 / 2 * χ * s2 * C ^ 2 * (2 + v) ^ 2 + 3 / 2 * s3 * ε * C ^ 2]

noncomputable def qvec {n k : ℕ} (X Y Y1 Y2 : Fin n → ℝ) (U : Fin k → ℝ) : Fin 8 → ℝ :=
  ![‖X - Y‖ ^ 2, ‖X - Y‖ ^ 4, ‖Y‖ ^ 2, ‖U‖ ^ 2, ‖Y1‖ ^ 2, ‖Y2‖ ^ 2, ‖X - Y - Y1 - Y2‖ ^ 2, 1]

lemma sum8 (c q : Fin 8 → ℝ) : ∑ i, c i * q i = c 0 * q 0 + c 1 * q 1 + c 2 * q 2 + c 3 * q 3
    + c 4 * q 4 + c 5 * q 5 + c 6 * q 6 + c 7 * q 7 := by
  rw [Fin.sum_univ_eight]

lemma cvec_nonneg {χ C η v ε iε iR iδ s1 is1 s2 is2 s3 is3 s5 is5 : ℝ}
    (hχ : 0 ≤ χ) (hC : 0 ≤ C) (hη : 0 ≤ η) (hε : 0 < ε) (hiε : ε * iε = 1) (hiR : 0 ≤ iR)
    (hiδ : 0 ≤ iδ) (hs1 : 0 < s1) (his1 : s1 * is1 = 1) (hs2 : 0 < s2) (his2 : s2 * is2 = 1)
    (hs3 : 0 < s3) (his3 : s3 * is3 = 1) (hs5 : 0 < s5) (his5 : s5 * is5 = 1) (i : Fin 8) :
    0 ≤ cvec χ C η v ε iε iR iδ s1 is1 s2 is2 s3 is3 s5 is5 i := by
  have := pos_inv hε hiε; have := pos_inv hs1 his1; have := pos_inv hs2 his2
  have := pos_inv hs3 his3; have := pos_inv hs5 his5
  fin_cases i <;> simp [cvec] <;> positivity

lemma point_l {n k : ℕ} {l : (Fin n → ℝ) → (Fin k → ℝ) → ℝ}
    (hl : ∀ v, ContDiff ℝ 2 (fun x => l x v)) {C η δ R : ℝ} {v0 : Fin k → ℝ}
    (hD2 : ∀ x v, ‖fderiv ℝ (fderiv ℝ (fun x => l x v)) x‖ ≤ C)
    (hD1 : ∀ x v, ‖fderiv ℝ (fun x => l x v) x‖ ≤ C * (1 + ‖x‖ + ‖v‖))
    (hη : 0 ≤ η) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 0 < R) (hv0R : ‖v0‖ ≤ R)
    (hUC : ∀ x x' : Fin n → ℝ, ∀ v : Fin k → ℝ, ‖x‖ ≤ R + 1 → ‖x'‖ ≤ R + 1 → ‖v‖ ≤ R →
      ‖x - x'‖ < δ → ‖fderiv ℝ (fderiv ℝ (fun x => l x v)) x
        - fderiv ℝ (fderiv ℝ (fun x => l x v)) x'‖ < η)
    {χ : ℝ} (hχ : χ = 0 ∨ χ = 1) {X Y Y1 Y2 : Fin n → ℝ} {U W : Fin k → ℝ}
    (hWU : W = U ∨ W = v0) (hχW : χ = 0 → W = U)
    {ε iε s1 is1 s2 is2 s3 is3 s5 is5 : ℝ} (hε : 0 < ε) (hiε : ε * iε = 1)
    (hs1 : 0 < s1) (his1 : s1 * is1 = 1) (hs2 : 0 < s2) (his2 : s2 * is2 = 1)
    (hs3 : 0 < s3) (his3 : s3 * is3 = 1) (hs5 : 0 < s5) (his5 : s5 * is5 = 1) :
    |l X W - l Y U - ((l Y W - l Y U) + fderiv ℝ (fun x => l x U) Y (Y1 + Y2)
        + (1 / 2) * fderiv ℝ (fderiv ℝ (fun x => l x U)) Y Y1 Y1)| ≤
      ∑ i, cvec χ C η ‖v0‖ ε iε R⁻¹ δ⁻¹ s1 is1 s2 is2 s3 is3 s5 is5 i
        * qvec X Y Y1 Y2 U i := by
  have hC0 : 0 ≤ C := (norm_nonneg (fderiv ℝ (fderiv ℝ (fun x => l x 0)) 0)).trans (hD2 0 0)
  have hχ0 : 0 ≤ χ := by rcases hχ with h | h <;> rw [h] <;> norm_num
  have hcase : 1 ≤ ‖U‖ / R ∨ ∀ x x' : Fin n → ℝ, ‖x‖ ≤ R + 1 → ‖x'‖ ≤ R + 1 → ‖x - x'‖ < δ →
      ‖fderiv ℝ (fderiv ℝ (fun x => l x W)) x - fderiv ℝ (fderiv ℝ (fun x => l x W)) x'‖ < η := by
    by_cases hU : ‖U‖ ≤ R
    · right
      intro x x' hx hx' hxx
      exact hUC x x' W hx hx' (by rcases hWU with h | h <;> rw [h] <;> assumption) hxx
    · left
      rw [le_div_iff₀ hR]; push Not at hU; linarith
  have core := core_bound (f := fun x => l x W) (g := fun x => l x U) (hl W) (C := C) (η := η)
    (δ := δ) (R := R) (β := ‖U‖ / R) (fun x => hD2 x W) (hD2 0 U) (fun x => hD2 x U) hη hδ hδ1
    hR (by positivity) Y (X - Y) Y1 Y2 hcase
  have e : Y + (X - Y) = X := by abel
  beta_reduce at core
  rw [e] at core
  have eq : l X W - l Y U - ((l Y W - l Y U) + fderiv ℝ (fun x => l x U) Y (Y1 + Y2)
        + (1 / 2) * fderiv ℝ (fderiv ℝ (fun x => l x U)) Y Y1 Y1) =
      l X W - l Y W - fderiv ℝ (fun x => l x U) Y (Y1 + Y2)
        - (1 / 2) * fderiv ℝ (fderiv ℝ (fun x => l x U)) Y Y1 Y1 := by ring
  rw [eq]
  have hW : ‖W‖ ≤ ‖v0‖ + ‖U‖ := by
    rcases hWU with h | h <;> rw [h] <;> linarith [norm_nonneg v0, norm_nonneg U]
  have t2 : ‖fderiv ℝ (fun x => l x W) Y - fderiv ℝ (fun x => l x U) Y‖ ≤
      χ * (C * (2 + ‖v0‖ + 2 * ‖Y‖ + 2 * ‖U‖)) := by
    rcases hχ with h | h
    · rw [hχW h, sub_self, norm_zero, h, zero_mul]
    · rw [h, one_mul]
      calc _ ≤ ‖fderiv ℝ (fun x => l x W) Y‖ + ‖fderiv ℝ (fun x => l x U) Y‖ := norm_sub_le _ _
        _ ≤ C * (1 + ‖Y‖ + ‖W‖) + C * (1 + ‖Y‖ + ‖U‖) := add_le_add (hD1 Y W) (hD1 Y U)
        _ ≤ C * (1 + ‖Y‖ + (‖v0‖ + ‖U‖)) + C * (1 + ‖Y‖ + ‖U‖) := by gcongr
        _ = _ := by ring
  have t4 : ‖fderiv ℝ (fderiv ℝ (fun x => l x W)) Y - fderiv ℝ (fderiv ℝ (fun x => l x U)) Y‖ ≤
      χ * (2 * C) := by
    rcases hχ with h | h
    · rw [hχW h, h, zero_mul]
      have hz : fderiv ℝ (fderiv ℝ (fun x => l x U)) Y - fderiv ℝ (fderiv ℝ (fun x => l x U)) Y
          = 0 := sub_self (fderiv ℝ (fderiv ℝ (fun x => l x U)) Y)
      rw [hz, ContinuousLinearMap.opNorm_zero]
    · rw [h, one_mul]
      calc _ ≤ ‖fderiv ℝ (fderiv ℝ (fun x => l x W)) Y‖
            + ‖fderiv ℝ (fderiv ℝ (fun x => l x U)) Y‖ :=
            norm_sub_le (fderiv ℝ (fderiv ℝ (fun x => l x W)) Y)
              (fderiv ℝ (fderiv ℝ (fun x => l x U)) Y)
        _ ≤ C + C := add_le_add (hD2 Y W) (hD2 Y U)
        _ = 2 * C := by ring
  have t3 := hD1 Y U
  have p2 := mul_le_mul_of_nonneg_right t2 (norm_nonneg (X - Y))
  have p3 := mul_le_mul_of_nonneg_right t3 (norm_nonneg (X - Y - Y1 - Y2))
  have p4 := mul_le_mul_of_nonneg_right t4 (sq_nonneg ‖X - Y‖)
  have hm := maj (a := ‖X - Y‖) (y := ‖Y‖) (uu := ‖U‖) (a1 := ‖Y1‖) (a2 := ‖Y2‖)
    (ar := ‖X - Y - Y1 - Y2‖) (χ := χ) (C := C) (η := η) (v := ‖v0‖) (iR := R⁻¹) (iδ := δ⁻¹)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) hχ0 hC0 hε hiε (by positivity) (by positivity) hs1 his1 hs2 his2 hs3 his3
    hs5 his5
  rw [sum8]
  simp only [cvec, qvec, Matrix.cons_val]
  simp only [div_eq_mul_inv] at core
  linarith [core, hm, p2, p3, p4]

lemma point_h {n k : ℕ} {h : (Fin n → ℝ) → ℝ} (hh : ContDiff ℝ 2 h) {C η δ R : ℝ}
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ h x‖ ≤ C * (1 + ‖x‖))
    (hη : 0 ≤ η) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 0 < R)
    (hUC : ∀ x x' : Fin n → ℝ, ‖x‖ ≤ R + 1 → ‖x'‖ ≤ R + 1 →
      ‖x - x'‖ < δ → ‖fderiv ℝ (fderiv ℝ h) x - fderiv ℝ (fderiv ℝ h) x'‖ < η)
    {X Y Y1 Y2 : Fin n → ℝ} (U : Fin k → ℝ) (v : ℝ)
    {ε iε s1 is1 s2 is2 s3 is3 s5 is5 : ℝ} (hε : 0 < ε) (hiε : ε * iε = 1)
    (hs1 : 0 < s1) (his1 : s1 * is1 = 1) (hs2 : 0 < s2) (his2 : s2 * is2 = 1)
    (hs3 : 0 < s3) (his3 : s3 * is3 = 1) (hs5 : 0 < s5) (his5 : s5 * is5 = 1) :
    |h X - h Y - (fderiv ℝ h Y (Y1 + Y2) + (1 / 2) * fderiv ℝ (fderiv ℝ h) Y Y1 Y1)| ≤
      ∑ i, cvec 0 C η v ε iε R⁻¹ δ⁻¹ s1 is1 s2 is2 s3 is3 s5 is5 i
        * qvec X Y Y1 Y2 U i := by
  have hC0 : 0 ≤ C := (norm_nonneg (fderiv ℝ (fderiv ℝ h) 0)).trans (hD2 0)
  have core := core_bound (f := h) (g := h) hh (C := C) (η := η)
    (δ := δ) (R := R) (β := 0) hD2 (hD2 0) hD2 hη hδ hδ1 hR le_rfl Y (X - Y) Y1 Y2
    (Or.inr hUC)
  have e : Y + (X - Y) = X := by abel
  rw [e] at core
  have eq : h X - h Y - (fderiv ℝ h Y (Y1 + Y2) + (1 / 2) * fderiv ℝ (fderiv ℝ h) Y Y1 Y1) =
      h X - h Y - fderiv ℝ h Y (Y1 + Y2) - (1 / 2) * fderiv ℝ (fderiv ℝ h) Y Y1 Y1 := by ring
  rw [eq]
  have z1 : ‖fderiv ℝ h Y - fderiv ℝ h Y‖ = 0 := by
    have hz : fderiv ℝ h Y - fderiv ℝ h Y = 0 := sub_self _
    rw [hz, ContinuousLinearMap.opNorm_zero]
  have z2 : ‖fderiv ℝ (fderiv ℝ h) Y - fderiv ℝ (fderiv ℝ h) Y‖ = 0 := by
    have hz : fderiv ℝ (fderiv ℝ h) Y - fderiv ℝ (fderiv ℝ h) Y = 0 :=
      sub_self (fderiv ℝ (fderiv ℝ h) Y)
    rw [hz, ContinuousLinearMap.opNorm_zero]
  rw [z1, z2] at core
  have t3 : ‖fderiv ℝ h Y‖ ≤ C * (1 + ‖Y‖ + ‖U‖) :=
    (hD1 Y).trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg U]) hC0)
  have p3 := mul_le_mul_of_nonneg_right t3 (norm_nonneg (X - Y - Y1 - Y2))
  have hm := maj (a := ‖X - Y‖) (y := ‖Y‖) (uu := ‖U‖) (a1 := ‖Y1‖) (a2 := ‖Y2‖)
    (ar := ‖X - Y - Y1 - Y2‖) (χ := 0) (C := C) (η := η) (v := v) (iR := R⁻¹) (iδ := δ⁻¹)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) le_rfl hC0 hε hiε (by positivity) (by positivity) hs1 his1 hs2 his2 hs3 his3
    hs5 his5
  have hx : 0 ≤ 2 * C * ‖X - Y‖ ^ 2 * (‖U‖ * R⁻¹) := by positivity
  rw [sum8]
  simp only [cvec, qvec, Matrix.cons_val]
  simp only [div_eq_mul_inv] at core
  linarith [core, hm, p3]

lemma ae_mem_Icc_prod {P : Measure Ω} [SFinite P] (T : ℝ≥0) :
    ∀ᵐ q ∂((volume.restrict (Set.Icc (0 : ℝ) T)).prod P), q.1 ∈ Set.Icc (0 : ℝ) T := by
  rw [ae_iff]
  have : {q : ℝ × Ω | ¬ q.1 ∈ Set.Icc (0 : ℝ) T} = (Set.Icc (0 : ℝ) T)ᶜ ×ˢ Set.univ := by
    ext q; simp
  rw [this, Measure.prod_prod, Measure.restrict_apply measurableSet_Icc.compl]
  simp

lemma prog_aesm {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [SFinite P] {x : ℝ≥0 → Ω → E} (hx : IsStronglyProgressive 𝓕 x) (T : ℝ≥0) :
    AEStronglyMeasurable (fun q : ℝ × Ω => x q.1.toNNReal q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod P) := by
  have h1 : StronglyMeasurable (fun p : Set.Iic T × Ω => x p.1 p.2) :=
    (hx T).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (𝓕.le T)))
  let g : ℝ × Ω → Set.Iic T × Ω := fun q => (⟨min q.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩, q.2)
  have hg : Measurable g :=
    Measurable.prodMk ((measurable_fst.real_toNNReal.min measurable_const).subtype_mk)
      measurable_snd
  refine (h1.comp_measurable hg).aestronglyMeasurable.congr ?_
  filter_upwards [ae_mem_Icc_prod (P := P) T] with q hq
  have : min q.1.toNNReal T = q.1.toNNReal :=
    min_eq_left (Real.toNNReal_le_iff_le_coe.2 hq.2)
  simp [g, Function.comp, this]

lemma integrable_prod_pow {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [SFinite P] {x : ℝ≥0 → Ω → E} (hx : IsStronglyProgressive 𝓕 x) {T : ℝ≥0}
    (m : ℕ) (hm : MomBdd P T m x) :
    Integrable (fun q : ℝ × Ω => ‖x q.1.toNNReal q.2‖ ^ m)
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod P) := by
  refine ⟨(prog_aesm hx T).norm.pow m, ?_⟩
  unfold HasFiniteIntegral
  simp only [enorm_pow, enorm_norm]
  have hae : AEMeasurable (fun q : ℝ × Ω => ‖x q.1.toNNReal q.2‖ₑ ^ m)
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod P) :=
    ((prog_aesm hx T).enorm.pow_const m)
  rw [lintegral_prod _ hae]
  set M := ⨆ t ≤ T, ∫⁻ ω, ‖x t ω‖ₑ ^ m ∂P
  calc ∫⁻ t, ∫⁻ ω, ‖x t.toNNReal ω‖ₑ ^ m ∂P ∂(volume.restrict (Set.Icc (0 : ℝ) T))
      ≤ ∫⁻ _t, M ∂(volume.restrict (Set.Icc (0 : ℝ) T)) := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).2
          (Eventually.of_forall fun t ht => ?_))
        exact le_iSup₂ (f := fun s (_ : s ≤ T) => ∫⁻ ω, ‖x s ω‖ₑ ^ m ∂P) t.toNNReal
          (Real.toNNReal_le_iff_le_coe.2 ht.2)
    _ = M * volume (Set.Icc (0 : ℝ) T) := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    _ < ⊤ := ENNReal.mul_lt_top hm (by simp)

lemma memLp_of_momBdd {E : Type*} [NormedAddCommGroup E] {P : Measure Ω} {T : ℝ≥0}
    {x : ℝ≥0 → Ω → E} {m : ℕ} (hm : MomBdd P T m x) (hm0 : m ≠ 0) {t : ℝ≥0} (ht : t ≤ T)
    (hmeas : AEStronglyMeasurable (x t) P) : MemLp (x t) m P := by
  refine ⟨hmeas, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by exact_mod_cast hm0) (by simp)]
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast]
  exact lt_of_le_of_lt (le_iSup₂ (f := fun s (_ : s ≤ T) => ∫⁻ ω, ‖x s ω‖ₑ ^ m ∂P) t ht) hm

lemma int_bound {P : Measure Ω} {m : ℕ} {Q : Fin m → Ω → ℝ} {c M : Fin m → ℝ}
    (hQ : ∀ i, Integrable (Q i) P) (hc : ∀ i, 0 ≤ c i) (hM : ∀ i, ∫ ω, Q i ω ∂P ≤ M i)
    {R : Ω → ℝ} (hR : ∀ ω, |R ω| ≤ ∑ i, c i * Q i ω) :
    |∫ ω, R ω ∂P| ≤ ∑ i, c i * M i := by
  have hI : ∀ i ∈ (Finset.univ : Finset (Fin m)), Integrable (fun ω => c i * Q i ω) P :=
    fun i _ => (hQ i).const_mul _
  calc |∫ ω, R ω ∂P| ≤ ∫ ω, |R ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ∑ i, c i * Q i ω ∂P :=
        integral_mono_of_nonneg (ae_of_all _ (fun ω => abs_nonneg _))
          (integrable_finsetSum _ hI) (ae_of_all _ hR)
    _ = ∑ i, c i * ∫ ω, Q i ω ∂P := by
        rw [integral_finsetSum _ hI]
        simp [integral_const_mul]
    _ ≤ ∑ i, c i * M i := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hM i) (hc i))

lemma mv_bound {n k : ℕ} {l : (Fin n → ℝ) → (Fin k → ℝ) → ℝ}
    (hl : ∀ v, ContDiff ℝ 2 (fun x => l x v)) {C : ℝ} (hC0 : 0 ≤ C)
    (hD1 : ∀ x v, ‖fderiv ℝ (fun x => l x v) x‖ ≤ C * (1 + ‖x‖ + ‖v‖))
    (x : Fin n → ℝ) (v : Fin k → ℝ) :
    |l x v - l 0 v| ≤ C * (1 + ‖x‖ + ‖v‖) * ‖x‖ := by
  have hd : Differentiable ℝ (fun x => l x v) := (hl v).differentiable (by norm_num)
  have hb : ∀ z ∈ Metric.closedBall (0 : Fin n → ℝ) ‖x‖,
      ‖fderiv ℝ (fun x => l x v) z‖ ≤ C * (1 + ‖x‖ + ‖v‖) := by
    intro z hz
    have hz' : ‖z‖ ≤ ‖x‖ := by simpa using hz
    calc _ ≤ C * (1 + ‖z‖ + ‖v‖) := hD1 z v
      _ ≤ _ := by gcongr
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z) hb
    (convex_closedBall (0 : Fin n → ℝ) ‖x‖) (x := 0) (y := x)
    (Metric.mem_closedBall_self (norm_nonneg x)) (by simp)
  rw [Real.norm_eq_abs, sub_zero] at this
  exact this

lemma le_one_add_sq (a : ℝ) : a ≤ 1 + a ^ 2 := by nlinarith [sq_nonneg (a - 1)]

lemma lin_integrable {n k d : ℕ} {cp : ControlProblem n k d} (h3 : Assumption3 cp) {C : ℝ}
    (hC0 : 0 ≤ C) (hD2 : ∀ x v, ‖fderiv ℝ (fderiv ℝ (fun x => cp.l x v)) x‖ ≤ C)
    (hD1 : ∀ x v, ‖fderiv ℝ (fun x => cp.l x v) x‖ ≤ C * (1 + ‖x‖ + ‖v‖))
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {Y Y1 Y2 : α → Fin n → ℝ} {U W : α → Fin k → ℝ} {v0 : Fin k → ℝ}
    (hY : AEStronglyMeasurable Y μ) (hY1 : AEStronglyMeasurable Y1 μ)
    (hY2 : AEStronglyMeasurable Y2 μ) (hU : AEStronglyMeasurable U μ)
    (hW : AEStronglyMeasurable W μ)
    (iY : Integrable (fun q => ‖Y q‖ ^ 2) μ) (iU : Integrable (fun q => ‖U q‖ ^ 2) μ)
    (iY1 : Integrable (fun q => ‖Y1 q‖ ^ 2) μ) (iY2 : Integrable (fun q => ‖Y2 q‖ ^ 2) μ)
    (iL : Integrable (fun q => cp.l (Y q) (U q)) μ) (hWU : ∀ q, W q = U q ∨ W q = v0) :
    Integrable (fun q => (cp.l (Y q) (W q) - cp.l (Y q) (U q))
        + lX cp (Y q) (U q) ⬝ᵥ (Y1 q + Y2 q)
        + (1 / 2 : ℝ) * d2 (fun x => cp.l x (U q)) (Y q) (Y1 q)) μ := by
  have hlW : Integrable (fun q => cp.l (Y q) (W q)) μ := by
    refine Integrable.mono'
      (g := fun q => ‖cp.l (Y q) (U q)‖ + (|cp.l 0 v0| + C * (1 + ‖v0‖))
        + (C * (1 + ‖v0‖) + C) * ‖Y q‖ ^ 2)
      ((iL.norm.add (integrable_const _)).add (iY.const_mul _))
      (h3.l_cont.comp_aestronglyMeasurable (hY.prodMk hW)) (ae_of_all _ fun q => ?_)
    have hy := le_one_add_sq ‖Y q‖
    have hn1 : 0 ≤ ‖cp.l (Y q) (U q)‖ := norm_nonneg _
    have hC1 : 0 ≤ C * (1 + ‖v0‖) := by positivity
    have hYsq : 0 ≤ ‖Y q‖ ^ 2 := sq_nonneg _
    have habs : 0 ≤ |cp.l 0 v0| := abs_nonneg _
    rcases hWU q with h | h
    · simp only [Function.comp, h]
      nlinarith
    · simp only [Function.comp, h, Real.norm_eq_abs]
      have hmv := mv_bound h3.l_c2 hC0 hD1 (Y q) v0
      have h1 := abs_sub_abs_le_abs_sub (cp.l (Y q) v0) (cp.l 0 v0)
      have h2 := mul_le_mul_of_nonneg_left hy hC1
      rw [Real.norm_eq_abs] at hn1
      nlinarith
  have e : (fun q => (cp.l (Y q) (W q) - cp.l (Y q) (U q))
        + lX cp (Y q) (U q) ⬝ᵥ (Y1 q + Y2 q)
        + (1 / 2 : ℝ) * d2 (fun x => cp.l x (U q)) (Y q) (Y1 q)) =
      fun q => (cp.l (Y q) (W q) - cp.l (Y q) (U q))
        + fderiv ℝ (fun x => cp.l x (U q)) (Y q) (Y1 q + Y2 q)
        + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fun x => cp.l x (U q))) (Y q) (Y1 q) (Y1 q) := by
    funext q; rw [lX, grad_dot]; rfl
  rw [e]
  have hΦ : Continuous (fun p : ((Fin n → ℝ) × (Fin k → ℝ)) × (Fin n → ℝ) =>
      fderiv ℝ (fun x => cp.l x p.1.2) p.1.1 p.2) :=
    (h3.lx_cont.comp continuous_fst).clm_apply continuous_snd
  have hΨ : Continuous (fun p : ((Fin n → ℝ) × (Fin k → ℝ)) × (Fin n → ℝ) =>
      fderiv ℝ (fderiv ℝ (fun x => cp.l x p.1.2)) p.1.1 p.2 p.2) :=
    ((h3.lxx_cont.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  refine ((hlW.sub iL).add ?_).add ?_
  · refine Integrable.mono'
      (g := fun q => C * ((3 / 2 : ℝ) + (3 / 2) * (‖Y q‖ ^ 2 + ‖U q‖ ^ 2)
        + (‖Y1 q‖ ^ 2 + ‖Y2 q‖ ^ 2)))
      ((((integrable_const _).add ((iY.add iU).const_mul _)).add (iY1.add iY2)).const_mul _)
      (hΦ.comp_aestronglyMeasurable ((hY.prodMk hU).prodMk (hY1.add hY2)))
      (ae_of_all _ fun q => ?_)
    have h1 : ‖fderiv ℝ (fun x => cp.l x (U q)) (Y q) (Y1 q + Y2 q)‖ ≤
        C * (1 + ‖Y q‖ + ‖U q‖) * (‖Y1 q‖ + ‖Y2 q‖) := by
      calc _ ≤ ‖fderiv ℝ (fun x => cp.l x (U q)) (Y q)‖ * ‖Y1 q + Y2 q‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := mul_le_mul (hD1 _ _) (norm_add_le _ _) (norm_nonneg _) (by positivity)
    have h2 := amgm (a := 1 + ‖Y q‖ + ‖U q‖) (b := ‖Y1 q‖ + ‖Y2 q‖) one_pos
    have h3' := sq3_le 1 ‖Y q‖ ‖U q‖
    have h4 := sq2_le ‖Y1 q‖ ‖Y2 q‖
    have h5 : C * ((1 + ‖Y q‖ + ‖U q‖) * (‖Y1 q‖ + ‖Y2 q‖)) ≤
        C * ((1 * (1 + ‖Y q‖ + ‖U q‖) ^ 2 + (‖Y1 q‖ + ‖Y2 q‖) ^ 2 / 1) / 2) :=
      mul_le_mul_of_nonneg_left h2 hC0
    have h6 : C * ((1 * (1 + ‖Y q‖ + ‖U q‖) ^ 2 + (‖Y1 q‖ + ‖Y2 q‖) ^ 2 / 1) / 2) ≤
        C * ((3 / 2 : ℝ) + (3 / 2) * (‖Y q‖ ^ 2 + ‖U q‖ ^ 2) + (‖Y1 q‖ ^ 2 + ‖Y2 q‖ ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      simp only [one_mul, div_one]
      linarith
    calc _ ≤ _ := h1
      _ = C * ((1 + ‖Y q‖ + ‖U q‖) * (‖Y1 q‖ + ‖Y2 q‖)) := by ring
      _ ≤ _ := h5.trans h6
  · refine Integrable.mono' (g := fun q => (1 / 2 : ℝ) * (C * ‖Y1 q‖ ^ 2))
      ((iY1.const_mul C).const_mul _)
      ((hΨ.comp_aestronglyMeasurable ((hY.prodMk hU).prodMk hY1)).const_mul _)
      (ae_of_all _ fun q => ?_)
    have h1 : ‖fderiv ℝ (fderiv ℝ (fun x => cp.l x (U q))) (Y q) (Y1 q) (Y1 q)‖ ≤
        C * ‖Y1 q‖ ^ 2 := by
      calc _ ≤ ‖fderiv ℝ (fderiv ℝ (fun x => cp.l x (U q))) (Y q)‖ * ‖Y1 q‖ * ‖Y1 q‖ :=
            ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ C * ‖Y1 q‖ * ‖Y1 q‖ := by gcongr; exact hD2 _ _
        _ = _ := by ring
    simp only [Function.comp, norm_mul]
    rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)

lemma lin_h_integrable {n k d : ℕ} {cp : ControlProblem n k d} (h3 : Assumption3 cp) {C : ℝ}
    (hC0 : 0 ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ cp.h) x‖ ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ cp.h x‖ ≤ C * (1 + ‖x‖))
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {Y Y1 Y2 : α → Fin n → ℝ}
    (hY : AEStronglyMeasurable Y μ) (hY1 : AEStronglyMeasurable Y1 μ)
    (hY2 : AEStronglyMeasurable Y2 μ)
    (iY : Integrable (fun q => ‖Y q‖ ^ 2) μ)
    (iY1 : Integrable (fun q => ‖Y1 q‖ ^ 2) μ) (iY2 : Integrable (fun q => ‖Y2 q‖ ^ 2) μ) :
    Integrable (fun q => grad cp.h (Y q) ⬝ᵥ (Y1 q + Y2 q)
        + (1 / 2 : ℝ) * d2 cp.h (Y q) (Y1 q)) μ := by
  have e : (fun q => grad cp.h (Y q) ⬝ᵥ (Y1 q + Y2 q) + (1 / 2 : ℝ) * d2 cp.h (Y q) (Y1 q)) =
      fun q => fderiv ℝ cp.h (Y q) (Y1 q + Y2 q)
        + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ cp.h) (Y q) (Y1 q) (Y1 q) := by
    funext q; rw [grad_dot]; rfl
  rw [e]
  have hΦ : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fderiv ℝ cp.h p.1 p.2) :=
    (h3.hx_cont.comp continuous_fst).clm_apply continuous_snd
  have hΨ : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      fderiv ℝ (fderiv ℝ cp.h) p.1 p.2 p.2) :=
    ((h3.hxx_cont.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  refine Integrable.add ?_ ?_
  · refine Integrable.mono'
      (g := fun q => C * ((1 : ℝ) + ‖Y q‖ ^ 2 + (‖Y1 q‖ ^ 2 + ‖Y2 q‖ ^ 2)))
      ((((integrable_const _).add iY).add (iY1.add iY2)).const_mul _)
      (hΦ.comp_aestronglyMeasurable (hY.prodMk (hY1.add hY2)))
      (ae_of_all _ fun q => ?_)
    have h1 : ‖fderiv ℝ cp.h (Y q) (Y1 q + Y2 q)‖ ≤ C * (1 + ‖Y q‖) * (‖Y1 q‖ + ‖Y2 q‖) := by
      calc _ ≤ ‖fderiv ℝ cp.h (Y q)‖ * ‖Y1 q + Y2 q‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := mul_le_mul (hD1 _) (norm_add_le _ _) (norm_nonneg _) (by positivity)
    have h2 := amgm (a := 1 + ‖Y q‖) (b := ‖Y1 q‖ + ‖Y2 q‖) one_pos
    have h3' := sq2_le 1 ‖Y q‖
    have h4 := sq2_le ‖Y1 q‖ ‖Y2 q‖
    have h5 : C * ((1 + ‖Y q‖) * (‖Y1 q‖ + ‖Y2 q‖)) ≤
        C * ((1 * (1 + ‖Y q‖) ^ 2 + (‖Y1 q‖ + ‖Y2 q‖) ^ 2 / 1) / 2) :=
      mul_le_mul_of_nonneg_left h2 hC0
    have h6 : C * ((1 * (1 + ‖Y q‖) ^ 2 + (‖Y1 q‖ + ‖Y2 q‖) ^ 2 / 1) / 2) ≤
        C * ((1 : ℝ) + ‖Y q‖ ^ 2 + (‖Y1 q‖ ^ 2 + ‖Y2 q‖ ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      simp only [one_mul, div_one, one_pow] at h3' ⊢
      linarith
    calc _ ≤ _ := h1
      _ = C * ((1 + ‖Y q‖) * (‖Y1 q‖ + ‖Y2 q‖)) := by ring
      _ ≤ _ := h5.trans h6
  · refine Integrable.mono' (g := fun q => (1 / 2 : ℝ) * (C * ‖Y1 q‖ ^ 2))
      ((iY1.const_mul C).const_mul _)
      ((hΨ.comp_aestronglyMeasurable (hY.prodMk hY1)).const_mul _)
      (ae_of_all _ fun q => ?_)
    have h1 : ‖fderiv ℝ (fderiv ℝ cp.h) (Y q) (Y1 q) (Y1 q)‖ ≤ C * ‖Y1 q‖ ^ 2 := by
      calc _ ≤ ‖fderiv ℝ (fderiv ℝ cp.h) (Y q)‖ * ‖Y1 q‖ * ‖Y1 q‖ :=
            ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ C * ‖Y1 q‖ * ‖Y1 q‖ := by gcongr; exact hD2 _
        _ = _ := by ring
    simp only [Function.comp, norm_mul]
    rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)

lemma memLp_prog {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {x : ℝ≥0 → Ω → E} (hx : IsStronglyProgressive 𝓕 x) {m : ℕ} (hm : MomBdd P T m x)
    (hm0 : m ≠ 0) {t : ℝ≥0} (ht : t ≤ T) : MemLp (x t) m P :=
  memLp_of_momBdd hm hm0 ht ((hx.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable

lemma integral_le_momBdd {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {T : ℝ≥0} {x : ℝ≥0 → Ω → E} (hx : IsStronglyProgressive 𝓕 x) {m : ℕ}
    (hm : MomBdd P T m x) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖x t ω‖ ^ m ∂P ≤ (⨆ s ≤ T, ∫⁻ ω, ‖x s ω‖ₑ ^ m ∂P).toReal := by
  have hae : AEStronglyMeasurable (x t) P :=
    ((hx.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω => ‖x t ω‖ ^ m)
    (ae_of_all _ fun ω => by positivity) (hae.norm.pow m)]
  apply ENNReal.toReal_mono hm.ne
  calc ∫⁻ ω, ENNReal.ofReal (‖x t ω‖ ^ m) ∂P = ∫⁻ ω, ‖x t ω‖ₑ ^ m ∂P := by
        congr 1; funext ω
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ _ := le_iSup₂ (f := fun s (_ : s ≤ T) => ∫⁻ ω, ‖x s ω‖ₑ ^ m ∂P) t ht

noncomputable def S0f (C η C1 C2 K ρ iR iδ s1 is1 s3 is3 s5 is5 ε : ℝ) : ℝ :=
  ε * (C1 * η + C1 * C * s1 * iδ + C1 * C * s5 + 2 * C * C2 * iR + 2 * K * C * iR
      + 3 * K * s3 * C ^ 2 + ρ * is3 / 2 + 3 / 2 * s3 * C ^ 2)
    + ε ^ 2 * (C * C2 * iδ * is1 + C * C1 * is5 / 2 + C * ρ * is5 / 2)

noncomputable def S1f (C C1 K v s2 is2 ε : ℝ) : ℝ :=
  ε * C1 * (is2 / 2 + C) + 12 * K * s2 * C ^ 2 + 3 / 2 * s2 * C ^ 2 * (2 + v) ^ 2

lemma sum_cM (χ C η v ε iε iR iδ s1 is1 s2 is2 s3 is3 s5 is5 C1 C2 K ρ : ℝ)
    (hiε : ε * iε = 1) :
    ∑ i, cvec χ C η v ε iε iR iδ s1 is1 s2 is2 s3 is3 s5 is5 i
        * ![C1 * ε, C2 * ε ^ 2, K, K, C1 * ε, C1 * ε ^ 2, ρ * ε ^ 2, 1] i =
      S0f C η C1 C2 K ρ iR iδ s1 is1 s3 is3 s5 is5 ε + χ * S1f C C1 K v s2 is2 ε := by
  rw [Fin.sum_univ_eight]
  simp only [cvec, Matrix.cons_val]
  unfold S0f S1f
  linear_combination (2 * C * C2 * iR * ε + ρ * is3 * ε / 2) * hiε

lemma slice_l {n k d : ℕ} {cp : ControlProblem n k d} (h3 : Assumption3 cp) {C η δ R : ℝ}
    {v0 : Fin k → ℝ}
    (hD2 : ∀ x v, ‖fderiv ℝ (fderiv ℝ (fun x => cp.l x v)) x‖ ≤ C)
    (hD1 : ∀ x v, ‖fderiv ℝ (fun x => cp.l x v) x‖ ≤ C * (1 + ‖x‖ + ‖v‖))
    (hη : 0 ≤ η) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 0 < R) (hv0R : ‖v0‖ ≤ R)
    (hUC : ∀ x x' : Fin n → ℝ, ∀ v : Fin k → ℝ, ‖x‖ ≤ R + 1 → ‖x'‖ ≤ R + 1 → ‖v‖ ≤ R →
      ‖x - x'‖ < δ → ‖fderiv ℝ (fderiv ℝ (fun x => cp.l x v)) x
        - fderiv ℝ (fderiv ℝ (fun x => cp.l x v)) x'‖ < η)
    {χ : ℝ} (hχ : χ = 0 ∨ χ = 1) {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y Y1 Y2 : Ω → Fin n → ℝ} {U W : Ω → Fin k → ℝ}
    (hWU : ∀ ω, W ω = U ω ∨ W ω = v0) (hχW : χ = 0 → ∀ ω, W ω = U ω)
    (hX2 : MemLp X ((2 : ℕ) : ℝ≥0∞) P) (hX4 : MemLp X ((4 : ℕ) : ℝ≥0∞) P)
    (hY2 : MemLp Y ((2 : ℕ) : ℝ≥0∞) P) (hY4 : MemLp Y ((4 : ℕ) : ℝ≥0∞) P)
    (hY1m : MemLp Y1 ((2 : ℕ) : ℝ≥0∞) P) (hY2m : MemLp Y2 ((2 : ℕ) : ℝ≥0∞) P)
    (hUm : MemLp U ((2 : ℕ) : ℝ≥0∞) P)
    {M0 M1 M2 M3 M4 M5 M6 : ℝ}
    (b0 : ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P ≤ M0) (b1 : ∫ ω, ‖X ω - Y ω‖ ^ 4 ∂P ≤ M1)
    (b2 : ∫ ω, ‖Y ω‖ ^ 2 ∂P ≤ M2) (b3 : ∫ ω, ‖U ω‖ ^ 2 ∂P ≤ M3)
    (b4 : ∫ ω, ‖Y1 ω‖ ^ 2 ∂P ≤ M4) (b5 : ∫ ω, ‖Y2 ω‖ ^ 2 ∂P ≤ M5)
    (b6 : ∫ ω, ‖X ω - Y ω - Y1 ω - Y2 ω‖ ^ 2 ∂P ≤ M6)
    {ε iε s1 is1 s2 is2 s3 is3 s5 is5 : ℝ} (hε : 0 < ε) (hiε : ε * iε = 1)
    (hs1 : 0 < s1) (his1 : s1 * is1 = 1) (hs2 : 0 < s2) (his2 : s2 * is2 = 1)
    (hs3 : 0 < s3) (his3 : s3 * is3 = 1) (hs5 : 0 < s5) (his5 : s5 * is5 = 1) :
    |∫ ω, (cp.l (X ω) (W ω) - cp.l (Y ω) (U ω) - ((cp.l (Y ω) (W ω) - cp.l (Y ω) (U ω))
        + lX cp (Y ω) (U ω) ⬝ᵥ (Y1 ω + Y2 ω)
        + (1 / 2 : ℝ) * d2 (fun x => cp.l x (U ω)) (Y ω) (Y1 ω))) ∂P| ≤
      ∑ i, cvec χ C η ‖v0‖ ε iε R⁻¹ δ⁻¹ s1 is1 s2 is2 s3 is3 s5 is5 i
        * ![M0, M1, M2, M3, M4, M5, M6, 1] i := by
  have hC0 : 0 ≤ C :=
    (norm_nonneg (fderiv ℝ (fderiv ℝ (fun x => cp.l x 0)) 0)).trans (hD2 0 0)
  have hχ0 : 0 ≤ χ := by rcases hχ with h | h <;> rw [h] <;> norm_num
  refine int_bound (Q := fun i ω => qvec (X ω) (Y ω) (Y1 ω) (Y2 ω) (U ω) i) ?_
    (cvec_nonneg hχ0 hC0 hη hε hiε (by positivity) (by positivity) hs1 his1 hs2 his2 hs3 his3
      hs5 his5) ?_ ?_
  · intro i
    fin_cases i
    · exact (hX2.sub hY2).integrable_norm_pow (by norm_num)
    · exact (hX4.sub hY4).integrable_norm_pow (by norm_num)
    · exact hY2.integrable_norm_pow (by norm_num)
    · exact hUm.integrable_norm_pow (by norm_num)
    · exact hY1m.integrable_norm_pow (by norm_num)
    · exact hY2m.integrable_norm_pow (by norm_num)
    · exact (((hX2.sub hY2).sub hY1m).sub hY2m).integrable_norm_pow (by norm_num)
    · exact integrable_const _
  · intro i
    fin_cases i
    · exact b0
    · exact b1
    · exact b2
    · exact b3
    · exact b4
    · exact b5
    · exact b6
    · simp [qvec]
  · intro ω
    have := point_l h3.l_c2 hD2 hD1 hη hδ hδ1 hR hv0R hUC hχ (hWU ω) (fun h => hχW h ω)
      (X := X ω) (Y := Y ω) (Y1 := Y1 ω) (Y2 := Y2 ω) hε hiε hs1 his1 hs2 his2 hs3 his3 hs5 his5
    rw [lX, grad_dot]
    exact this

lemma slice_h {n k d : ℕ} {cp : ControlProblem n k d} (h3 : Assumption3 cp) {C η δ R : ℝ}
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ cp.h) x‖ ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ cp.h x‖ ≤ C * (1 + ‖x‖))
    (hη : 0 ≤ η) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 0 < R)
    (hUC : ∀ x x' : Fin n → ℝ, ‖x‖ ≤ R + 1 → ‖x'‖ ≤ R + 1 →
      ‖x - x'‖ < δ → ‖fderiv ℝ (fderiv ℝ cp.h) x - fderiv ℝ (fderiv ℝ cp.h) x'‖ < η)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y Y1 Y2 : Ω → Fin n → ℝ}
    (hX2 : MemLp X ((2 : ℕ) : ℝ≥0∞) P) (hX4 : MemLp X ((4 : ℕ) : ℝ≥0∞) P)
    (hY2 : MemLp Y ((2 : ℕ) : ℝ≥0∞) P) (hY4 : MemLp Y ((4 : ℕ) : ℝ≥0∞) P)
    (hY1m : MemLp Y1 ((2 : ℕ) : ℝ≥0∞) P) (hY2m : MemLp Y2 ((2 : ℕ) : ℝ≥0∞) P)
    {M0 M1 M2 M3 M4 M5 M6 : ℝ} (hM3 : 0 ≤ M3)
    (b0 : ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P ≤ M0) (b1 : ∫ ω, ‖X ω - Y ω‖ ^ 4 ∂P ≤ M1)
    (b2 : ∫ ω, ‖Y ω‖ ^ 2 ∂P ≤ M2)
    (b4 : ∫ ω, ‖Y1 ω‖ ^ 2 ∂P ≤ M4) (b5 : ∫ ω, ‖Y2 ω‖ ^ 2 ∂P ≤ M5)
    (b6 : ∫ ω, ‖X ω - Y ω - Y1 ω - Y2 ω‖ ^ 2 ∂P ≤ M6) (v : ℝ) (hv : 0 ≤ v)
    {ε iε s1 is1 s2 is2 s3 is3 s5 is5 : ℝ} (hε : 0 < ε) (hiε : ε * iε = 1)
    (hs1 : 0 < s1) (his1 : s1 * is1 = 1) (hs2 : 0 < s2) (his2 : s2 * is2 = 1)
    (hs3 : 0 < s3) (his3 : s3 * is3 = 1) (hs5 : 0 < s5) (his5 : s5 * is5 = 1) :
    |∫ ω, (cp.h (X ω) - cp.h (Y ω) - (grad cp.h (Y ω) ⬝ᵥ (Y1 ω + Y2 ω)
        + (1 / 2 : ℝ) * d2 cp.h (Y ω) (Y1 ω))) ∂P| ≤
      ∑ i, cvec 0 C η v ε iε R⁻¹ δ⁻¹ s1 is1 s2 is2 s3 is3 s5 is5 i
        * ![M0, M1, M2, M3, M4, M5, M6, 1] i := by
  have hC0 : 0 ≤ C := (norm_nonneg (fderiv ℝ (fderiv ℝ cp.h) 0)).trans (hD2 0)
  refine int_bound (Q := fun i ω => qvec (X ω) (Y ω) (Y1 ω) (Y2 ω) (0 : Fin k → ℝ) i) ?_
    (cvec_nonneg le_rfl hC0 hη hε hiε (by positivity) (by positivity) hs1 his1 hs2 his2 hs3 his3
      hs5 his5) ?_ ?_
  · intro i
    fin_cases i
    · exact (hX2.sub hY2).integrable_norm_pow (by norm_num)
    · exact (hX4.sub hY4).integrable_norm_pow (by norm_num)
    · exact hY2.integrable_norm_pow (by norm_num)
    · simp [qvec]
    · exact hY1m.integrable_norm_pow (by norm_num)
    · exact hY2m.integrable_norm_pow (by norm_num)
    · exact (((hX2.sub hY2).sub hY1m).sub hY2m).integrable_norm_pow (by norm_num)
    · exact integrable_const _
  · intro i
    fin_cases i
    · exact b0
    · exact b1
    · exact b2
    · simpa [qvec] using hM3
    · exact b4
    · exact b5
    · exact b6
    · simp [qvec]
  · intro ω
    have := point_h h3.h_c2 hD2 hD1 hη hδ hδ1 hR hUC
      (X := X ω) (Y := Y ω) (Y1 := Y1 ω) (Y2 := Y2 ω) (0 : Fin k → ℝ) v hε hiε hs1 his1 hs2 his2 hs3 his3
      hs5 his5
    rw [grad_dot]
    exact this

section Main

variable {n k d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : ControlProblem n k d}
  {y : ℝ≥0 → Ω → Fin n → ℝ} {u : ℝ≥0 → Ω → Fin k → ℝ}
  {D : Set (ℝ≥0 × Ω)} {v0 : Fin k → ℝ}

noncomputable def Aint (cp : ControlProblem n k d) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (W : ℝ≥0 → Ω → Fin k → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  cp.l (X t.toNNReal ω) (W t.toNNReal ω)

noncomputable def Lint (cp : ControlProblem n k d) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (U W : ℝ≥0 → Ω → Fin k → ℝ) (Y1 Y2 : ℝ≥0 → Ω → Fin n → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  (cp.l (Y t.toNNReal ω) (W t.toNNReal ω) - cp.l (Y t.toNNReal ω) (U t.toNNReal ω))
    + lX cp (Y t.toNNReal ω) (U t.toNNReal ω) ⬝ᵥ (Y1 t.toNNReal ω + Y2 t.toNNReal ω)
    + (1 / 2 : ℝ) * d2 (fun x => cp.l x (U t.toNNReal ω)) (Y t.toNNReal ω) (Y1 t.toNNReal ω)

noncomputable def Hint (cp : ControlProblem n k d) (Y Y1 Y2 : ℝ≥0 → Ω → Fin n → ℝ)
    (ω : Ω) : ℝ :=
  grad cp.h (Y cp.T ω) ⬝ᵥ (Y1 cp.T ω + Y2 cp.T ω) + (1 / 2 : ℝ) * d2 cp.h (Y cp.T ω) (Y1 cp.T ω)

lemma fubini_split {X Y Y1 Y2 : ℝ≥0 → Ω → Fin n → ℝ} {U W : ℝ≥0 → Ω → Fin k → ℝ}
    (hc : CostIntegrable cp P Y U) (hcε : CostIntegrable cp P X W)
    (iL : Integrable (fun q : ℝ × Ω => Lint cp Y U W Y1 Y2 q.1 q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) cp.T)).prod P))
    (iH : Integrable (Hint cp Y Y1 Y2) P) :
    cost cp P X W - cost cp P Y U - costLin cp P Y U W Y1 Y2 =
      (∫ t in Set.Icc (0 : ℝ) cp.T, ∫ ω, (Aint cp X W t ω - Aint cp Y U t ω
          - Lint cp Y U W Y1 Y2 t ω) ∂P)
      + ∫ ω, (cp.h (X cp.T ω) - cp.h (Y cp.T ω) - Hint cp Y Y1 Y2 ω) ∂P := by
  have hA : Integrable (fun q : ℝ × Ω => Aint cp X W q.1 q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) cp.T)).prod P) := hcε.1
  have hB : Integrable (fun q : ℝ × Ω => Aint cp Y U q.1 q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) cp.T)).prod P) := hc.1
  have e1 : cost cp P X W = (∫ q, Aint cp X W q.1 q.2
      ∂((volume.restrict (Set.Icc (0 : ℝ) cp.T)).prod P)) + ∫ ω, cp.h (X cp.T ω) ∂P := by
    rw [integral_prod_symm _ hA] <;> rfl
  have e2 : cost cp P Y U = (∫ q, Aint cp Y U q.1 q.2
      ∂((volume.restrict (Set.Icc (0 : ℝ) cp.T)).prod P)) + ∫ ω, cp.h (Y cp.T ω) ∂P := by
    rw [integral_prod_symm _ hB] <;> rfl
  have e3 : costLin cp P Y U W Y1 Y2 = (∫ q, Lint cp Y U W Y1 Y2 q.1 q.2
      ∂((volume.restrict (Set.Icc (0 : ℝ) cp.T)).prod P)) + ∫ ω, Hint cp Y Y1 Y2 ω ∂P := by
    rw [integral_prod_symm _ iL] <;> rfl
  have e4 : (∫ t in Set.Icc (0 : ℝ) cp.T, ∫ ω, (Aint cp X W t ω - Aint cp Y U t ω
          - Lint cp Y U W Y1 Y2 t ω) ∂P) =
      ∫ q, (Aint cp X W q.1 q.2 - Aint cp Y U q.1 q.2 - Lint cp Y U W Y1 Y2 q.1 q.2)
        ∂((volume.restrict (Set.Icc (0 : ℝ) cp.T)).prod P) :=
    (integral_prod (fun q : ℝ × Ω => Aint cp X W q.1 q.2 - Aint cp Y U q.1 q.2
      - Lint cp Y U W Y1 Y2 q.1 q.2) ((hA.sub hB).sub iL)).symm
  have e5 : ∫ q, (Aint cp X W q.1 q.2 - Aint cp Y U q.1 q.2 - Lint cp Y U W Y1 Y2 q.1 q.2)
        ∂((volume.restrict (Set.Icc (0 : ℝ) cp.T)).prod P) =
      (∫ q, Aint cp X W q.1 q.2 ∂((volume.restrict (Set.Icc (0 : ℝ) cp.T)).prod P))
      - (∫ q, Aint cp Y U q.1 q.2 ∂((volume.restrict (Set.Icc (0 : ℝ) cp.T)).prod P))
      - ∫ q, Lint cp Y U W Y1 Y2 q.1 q.2 ∂((volume.restrict (Set.Icc (0 : ℝ) cp.T)).prod P) := by
    rw [integral_sub (f := fun q : ℝ × Ω => Aint cp X W q.1 q.2 - Aint cp Y U q.1 q.2)
      (g := fun q : ℝ × Ω => Lint cp Y U W Y1 Y2 q.1 q.2) (hA.sub hB) iL,
      integral_sub hA hB]
  have e6 : ∫ ω, (cp.h (X cp.T ω) - cp.h (Y cp.T ω) - Hint cp Y Y1 Y2 ω) ∂P =
      (∫ ω, cp.h (X cp.T ω) ∂P) - (∫ ω, cp.h (Y cp.T ω) ∂P) - ∫ ω, Hint cp Y Y1 Y2 ω ∂P := by
    rw [integral_sub (f := fun ω => cp.h (X cp.T ω) - cp.h (Y cp.T ω))
      (g := Hint cp Y Y1 Y2) (hcε.2.sub hc.2) iH, integral_sub hcε.2 hc.2]
  rw [e1, e2, e3, e4, e5, e6]
  ring

lemma main_bound (hB : IsStdBrownian P B) (h3 : Assumption3 cp)
    (hu : IsAdmissible cp (brownianFiltration hB) P u)
    (hy : SolvesState cp (brownianFiltration hB) P B u y) (hc : CostIntegrable cp P y u)
    (hv0 : v0 ∈ cp.U) (hD : ProgSet (brownianFiltration hB) D) (τ : ℝ≥0)
    {xε y1 y2 : ℝ → ℝ≥0 → Ω → Fin n → ℝ}
    (hV : VarData cp (brownianFiltration hB) P B y u D τ v0 xε y1 y2)
    (hcε : ∀ ε > 0, CostIntegrable cp P (xε ε) (perturb u D τ ε v0))
    {C : ℝ} (hC0 : 0 ≤ C)
    (hD2l : ∀ x v, ‖fderiv ℝ (fderiv ℝ (fun x => cp.l x v)) x‖ ≤ C)
    (hD1l : ∀ x v, ‖fderiv ℝ (fun x => cp.l x v) x‖ ≤ C * (1 + ‖x‖ + ‖v‖))
    (hD2h : ∀ x, ‖fderiv ℝ (fderiv ℝ cp.h) x‖ ≤ C)
    (hD1h : ∀ x, ‖fderiv ℝ cp.h x‖ ≤ C * (1 + ‖x‖))
    {η δ R : ℝ} (hη : 0 ≤ η) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 0 < R) (hv0R : ‖v0‖ ≤ R)
    (hUCl : ∀ x x' : Fin n → ℝ, ∀ v : Fin k → ℝ, ‖x‖ ≤ R + 1 → ‖x'‖ ≤ R + 1 → ‖v‖ ≤ R →
      ‖x - x'‖ < δ → ‖fderiv ℝ (fderiv ℝ (fun x => cp.l x v)) x
        - fderiv ℝ (fderiv ℝ (fun x => cp.l x v)) x'‖ < η)
    (hUCh : ∀ x x' : Fin n → ℝ, ‖x‖ ≤ R + 1 → ‖x'‖ ≤ R + 1 →
      ‖x - x'‖ < δ → ‖fderiv ℝ (fderiv ℝ cp.h) x - fderiv ℝ (fderiv ℝ cp.h) x'‖ < η)
    {C1 C2 K ρ : ℝ} (hC1 : 0 ≤ C1) (hK : 0 ≤ K)
    {ε : ℝ} (hε : 0 < ε)
    (hb1 : ∀ t ≤ cp.T, ∫ ω, ‖y1 ε t ω‖ ^ 2 ∂P ≤ C1 * ε)
    (hb2 : ∀ t ≤ cp.T, ∫ ω, ‖y2 ε t ω‖ ^ 2 ∂P ≤ C1 * ε ^ 2)
    (hb3 : ∀ t ≤ cp.T, ∫ ω, ‖xε ε t ω - y t ω‖ ^ 2 ∂P ≤ C1 * ε)
    (hb4 : ∀ t ≤ cp.T, ∫ ω, ‖xε ε t ω - y t ω‖ ^ 4 ∂P ≤ C2 * ε ^ 2)
    (hKy : ∀ t ≤ cp.T, ∫ ω, ‖y t ω‖ ^ 2 ∂P ≤ K) (hKu : ∀ t ≤ cp.T, ∫ ω, ‖u t ω‖ ^ 2 ∂P ≤ K)
    (hrem : ∀ t ≤ cp.T, ∫ ω, ‖xε ε t ω - y t ω - y1 ε t ω - y2 ε t ω‖ ^ 2 ∂P ≤ ρ * ε ^ 2)
    {s1 s2 s3 s5 : ℝ} (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) (hs5 : 0 < s5) :
    |cost cp P (xε ε) (perturb u D τ ε v0) - cost cp P y u
        - costLin cp P y u (perturb u D τ ε v0) (y1 ε) (y2 ε)| ≤
      ((cp.T : ℝ) + 1) * S0f C η C1 C2 K ρ R⁻¹ δ⁻¹ s1 s1⁻¹ s3 s3⁻¹ s5 s5⁻¹ ε
        + ε * S1f C C1 K ‖v0‖ s2 s2⁻¹ ε := by
  have hiε : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have his1 : s1 * s1⁻¹ = 1 := mul_inv_cancel₀ hs1.ne'
  have his2 : s2 * s2⁻¹ = 1 := mul_inv_cancel₀ hs2.ne'
  have his3 : s3 * s3⁻¹ = 1 := mul_inv_cancel₀ hs3.ne'
  have his5 : s5 * s5⁻¹ = 1 := mul_inv_cancel₀ hs5.ne'
  have hyP : IsStronglyProgressive (brownianFiltration hB) y := hy.1
  have hyM : AllMom P cp.T y := state_allMom hB h3 hu hy
  have hxP : IsStronglyProgressive (brownianFiltration hB) (xε ε) := (hV.state ε hε).1
  have hxM : AllMom P cp.T (xε ε) := hV.momx ε hε
  have hy1P : IsStronglyProgressive (brownianFiltration hB) (y1 ε) := (hV.first ε hε).1
  have hy1M : AllMom P cp.T (y1 ε) := hV.mom1 ε hε
  have hy2P : IsStronglyProgressive (brownianFiltration hB) (y2 ε) := (hV.second ε hε).1
  have hy2M : AllMom P cp.T (y2 ε) := hV.mom2 ε hε
  have huP : IsStronglyProgressive (brownianFiltration hB) u := hu.1
  have huM : MomBdd P cp.T 2 u := hu.2.2 2 (by norm_num)
  have hwP : IsStronglyProgressive (brownianFiltration hB) (perturb u D τ ε v0) :=
    (perturb_admissible hu hv0 hD τ ε).1
  have hWU : ∀ s ω, perturb u D τ ε v0 s ω = u s ω ∨ perturb u D τ ε v0 s ω = v0 := by
    intro s ω; simp only [perturb]; split_ifs <;> simp
  have iL0 := lin_integrable h3 hC0 hD2l hD1l (prog_aesm hyP cp.T) (prog_aesm hy1P cp.T)
    (prog_aesm hy2P cp.T) (prog_aesm huP cp.T) (prog_aesm hwP cp.T)
    (integrable_prod_pow hyP 2 (hyM 2)) (integrable_prod_pow huP 2 huM)
    (integrable_prod_pow hy1P 2 (hy1M 2)) (integrable_prod_pow hy2P 2 (hy2M 2)) hc.1
    (fun q => hWU _ _)
  have iL : Integrable (fun q : ℝ × Ω => Lint cp y u (perturb u D τ ε v0) (y1 ε) (y2 ε) q.1 q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) cp.T)).prod P) := iL0
  have mY2 := memLp_prog hyP (hyM 2) two_ne_zero (le_refl cp.T)
  have mY12 := memLp_prog hy1P (hy1M 2) two_ne_zero (le_refl cp.T)
  have mY22 := memLp_prog hy2P (hy2M 2) two_ne_zero (le_refl cp.T)
  have iH0 := lin_h_integrable h3 hC0 hD2h hD1h (μ := P) mY2.1 mY12.1 mY22.1
    (mY2.integrable_norm_pow two_ne_zero) (mY12.integrable_norm_pow two_ne_zero)
    (mY22.integrable_norm_pow two_ne_zero)
  have iH : Integrable (Hint cp y (y1 ε) (y2 ε)) P := iH0
  rw [fubini_split hc (hcε ε hε) iL iH]
  set S0 := S0f C η C1 C2 K ρ R⁻¹ δ⁻¹ s1 s1⁻¹ s3 s3⁻¹ s5 s5⁻¹ ε with hS0
  set S1 := S1f C C1 K ‖v0‖ s2 s2⁻¹ ε with hS1
  have hS1n : 0 ≤ S1 := by rw [hS1, S1f]; positivity
  have hgb : ∀ t ∈ Set.Icc (0 : ℝ) cp.T,
      ‖∫ ω, (Aint cp (xε ε) (perturb u D τ ε v0) t ω - Aint cp y u t ω
          - Lint cp y u (perturb u D τ ε v0) (y1 ε) (y2 ε) t ω) ∂P‖ ≤
        S0 + (Set.Icc (τ : ℝ) (τ + ε)).indicator (fun _ => (1 : ℝ)) t * S1 := by
    intro t ht
    have hs : t.toNNReal ≤ cp.T := Real.toNNReal_le_iff_le_coe.2 ht.2
    have hst : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.1
    have hχ : (Set.Icc (τ : ℝ) (τ + ε)).indicator (fun _ => (1 : ℝ)) t = 0 ∨
        (Set.Icc (τ : ℝ) (τ + ε)).indicator (fun _ => (1 : ℝ)) t = 1 := by
      simp only [Set.indicator]; split_ifs <;> simp
    have hχW : (Set.Icc (τ : ℝ) (τ + ε)).indicator (fun _ => (1 : ℝ)) t = 0 →
        ∀ ω, perturb u D τ ε v0 t.toNNReal ω = u t.toNNReal ω := by
      intro h0 ω
      simp only [perturb]
      rw [if_neg]
      rintro ⟨h1, h2, -⟩
      have hmem : t ∈ Set.Icc (τ : ℝ) (τ + ε) :=
        ⟨by rw [← hst]; exact_mod_cast h1, by rw [← hst]; exact h2⟩
      rw [Set.indicator_of_mem hmem] at h0
      exact one_ne_zero h0
    have hsl := slice_l h3 hD2l hD1l hη hδ hδ1 hR hv0R hUCl hχ (P := P)
      (X := xε ε t.toNNReal) (Y := y t.toNNReal) (Y1 := y1 ε t.toNNReal)
      (Y2 := y2 ε t.toNNReal) (U := u t.toNNReal) (W := perturb u D τ ε v0 t.toNNReal)
      (hWU t.toNNReal) hχW
      (memLp_prog hxP (hxM 2) two_ne_zero hs) (memLp_prog hxP (hxM 4) four_ne_zero hs)
      (memLp_prog hyP (hyM 2) two_ne_zero hs) (memLp_prog hyP (hyM 4) four_ne_zero hs)
      (memLp_prog hy1P (hy1M 2) two_ne_zero hs) (memLp_prog hy2P (hy2M 2) two_ne_zero hs)
      (memLp_prog huP huM two_ne_zero hs)
      (hb3 _ hs) (hb4 _ hs) (hKy _ hs) (hKu _ hs) (hb1 _ hs) (hb2 _ hs) (hrem _ hs)
      hε hiε hs1 his1 hs2 his2 hs3 his3 hs5 his5
    rw [sum_cM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hiε] at hsl
    rw [Real.norm_eq_abs]
    exact hsl
  have hχi : Integrable ((Set.Icc (τ : ℝ) (τ + ε)).indicator (fun _ => (1 : ℝ)))
      (volume.restrict (Set.Icc (0 : ℝ) cp.T)) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  have hI1 := norm_integral_le_of_norm_le
    (g := fun t => S0 + (Set.Icc (τ : ℝ) (τ + ε)).indicator (fun _ => (1 : ℝ)) t * S1)
    ((integrable_const S0).add (hχi.mul_const S1))
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hgb))
  have hI2 : ∫ t in Set.Icc (0 : ℝ) cp.T,
      (S0 + (Set.Icc (τ : ℝ) (τ + ε)).indicator (fun _ => (1 : ℝ)) t * S1) ≤
      cp.T * S0 + ε * S1 := by
    rw [integral_add (integrable_const S0) (hχi.mul_const S1), integral_mul_const,
      setIntegral_const, integral_indicator_const _ measurableSet_Icc,
      measureReal_restrict_apply measurableSet_Icc, Real.volume_real_Icc_of_le (by positivity)]
    simp only [sub_zero, smul_eq_mul, mul_one]
    have : volume.real (Set.Icc (τ : ℝ) (τ + ε) ∩ Set.Icc 0 cp.T) ≤ ε := by
      calc _ ≤ volume.real (Set.Icc (τ : ℝ) (τ + ε)) := measureReal_mono Set.inter_subset_left
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        _ = ε := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    nlinarith
  have hH := slice_h h3 hD2h hD1h hη hδ hδ1 hR hUCh (P := P)
    (X := xε ε cp.T) (Y := y cp.T) (Y1 := y1 ε cp.T) (Y2 := y2 ε cp.T)
    (memLp_prog hxP (hxM 2) two_ne_zero le_rfl) (memLp_prog hxP (hxM 4) four_ne_zero le_rfl)
    mY2 (memLp_prog hyP (hyM 4) four_ne_zero le_rfl) mY12 mY22 hK
    (hb3 _ le_rfl) (hb4 _ le_rfl) (hKy _ le_rfl) (hb1 _ le_rfl) (hb2 _ le_rfl) (hrem _ le_rfl)
    ‖v0‖ (norm_nonneg _) hε hiε hs1 his1 hs2 his2 hs3 his3 hs5 his5
  rw [sum_cM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hiε, zero_mul, add_zero] at hH
  have hH' : |∫ ω, (cp.h (xε ε cp.T ω) - cp.h (y cp.T ω) - Hint cp y (y1 ε) (y2 ε) ω) ∂P|
      ≤ S0 := hH
  rw [Real.norm_eq_abs] at hI1
  have := abs_add_le (∫ t in Set.Icc (0 : ℝ) cp.T, ∫ ω, (Aint cp (xε ε) (perturb u D τ ε v0) t ω
      - Aint cp y u t ω - Lint cp y u (perturb u D τ ε v0) (y1 ε) (y2 ε) t ω) ∂P)
    (∫ ω, (cp.h (xε ε cp.T ω) - cp.h (y cp.T ω) - Hint cp y (y1 ε) (y2 ε) ω) ∂P)
  linarith

end Main

end Taylor
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : ControlProblem n k d}
  {y : ℝ≥0 → Ω → Fin n → ℝ} {u : ℝ≥0 → Ω → Fin k → ℝ}
  {D : Set (ℝ≥0 × Ω)} {v0 : Fin k → ℝ}

theorem cost_taylor (hB : IsStdBrownian P B) (h3 : Assumption3 cp)
    (hu : IsAdmissible cp (brownianFiltration hB) P u)
    (hy : SolvesState cp (brownianFiltration hB) P B u y) (hc : CostIntegrable cp P y u)
    (hv0 : v0 ∈ cp.U) (hD : ProgSet (brownianFiltration hB) D) (τ : ℝ≥0) (hτ : τ < cp.T)
    {xε y1 y2 : ℝ → ℝ≥0 → Ω → Fin n → ℝ}
    (hV : VarData cp (brownianFiltration hB) P B y u D τ v0 xε y1 y2)
    (hcε : ∀ ε > 0, CostIntegrable cp P (xε ε) (perturb u D τ ε v0)) :
    (fun ε => cost cp P (xε ε) (perturb u D τ ε v0) - cost cp P y u
        - costLin cp P y u (perturb u D τ ε v0) (y1 ε) (y2 ε)) =o[𝓝[>] 0] (fun ε => ε) := by
  obtain ⟨C, hC⟩ := h3.bounds
  have hD2l : ∀ x v, ‖fderiv ℝ (fderiv ℝ (fun x => cp.l x v)) x‖ ≤ C :=
    fun x v => (hC x v).2.2.2.2.1
  have hD1l : ∀ x v, ‖fderiv ℝ (fun x => cp.l x v) x‖ ≤ C * (1 + ‖x‖ + ‖v‖) :=
    fun x v => (hC x v).2.2.2.2.2.2.2.2.1
  have hD2h : ∀ x, ‖fderiv ℝ (fderiv ℝ cp.h) x‖ ≤ C := fun x => (hC x 0).2.2.2.2.2.1
  have hD1h : ∀ x, ‖fderiv ℝ cp.h x‖ ≤ C * (1 + ‖x‖) := fun x => by
    simpa using (hC x 0).2.2.2.2.2.2.2.2.2
  have hC0 : 0 ≤ C := (norm_nonneg (fderiv ℝ (fderiv ℝ cp.h) 0)).trans (hD2h 0)

  obtain ⟨C1, hC1, hb1, hb2, hb3⟩ : ∃ C1 : ℝ, 0 ≤ C1 ∧
      (∀ ε > 0, ε ≤ 1 → ∀ t ≤ cp.T, ∫ ω, ‖y1 ε t ω‖ ^ 2 ∂P ≤ C1 * ε) ∧
      (∀ ε > 0, ε ≤ 1 → ∀ t ≤ cp.T, ∫ ω, ‖y2 ε t ω‖ ^ 2 ∂P ≤ C1 * ε ^ 2) ∧
      (∀ ε > 0, ε ≤ 1 → ∀ t ≤ cp.T, ∫ ω, ‖xε ε t ω - y t ω‖ ^ 2 ∂P ≤ C1 * ε) := by
    obtain ⟨C1₀, h⟩ := hV.bd 1
    refine ⟨max C1₀ 0, le_max_right _ _, fun ε hε hε1 t ht => ?_, fun ε hε hε1 t ht => ?_,
      fun ε hε hε1 t ht => ?_⟩
    · have := (h ε hε hε1 t ht).1
      simp only [mul_one, pow_one] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le)
    · have := (h ε hε hε1 t ht).2.1
      simp only [mul_one] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have := (h ε hε hε1 t ht).2.2
      simp only [mul_one, pow_one] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le)
  obtain ⟨C2, hC2, hb4⟩ : ∃ C2 : ℝ, 0 ≤ C2 ∧
      (∀ ε > 0, ε ≤ 1 → ∀ t ≤ cp.T, ∫ ω, ‖xε ε t ω - y t ω‖ ^ 4 ∂P ≤ C2 * ε ^ 2) := by
    obtain ⟨C2₀, h⟩ := hV.bd 2
    refine ⟨max C2₀ 0, le_max_right _ _, fun ε hε hε1 t ht => ?_⟩
    have := (h ε hε hε1 t ht).2.2
    norm_num at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨K, hK, hKy, hKu⟩ : ∃ K : ℝ, 0 ≤ K ∧ (∀ t ≤ cp.T, ∫ ω, ‖y t ω‖ ^ 2 ∂P ≤ K) ∧
      (∀ t ≤ cp.T, ∫ ω, ‖u t ω‖ ^ 2 ∂P ≤ K) := by
    have hyM := state_allMom hB h3 hu hy
    refine ⟨max (⨆ s ≤ cp.T, ∫⁻ ω, ‖y s ω‖ₑ ^ 2 ∂P).toReal
      (⨆ s ≤ cp.T, ∫⁻ ω, ‖u s ω‖ₑ ^ 2 ∂P).toReal, le_max_of_le_left ENNReal.toReal_nonneg,
      fun t ht => ?_, fun t ht => ?_⟩
    · exact (Taylor.integral_le_momBdd hy.1 (hyM 2) ht).trans (le_max_left _ _)
    · exact (Taylor.integral_le_momBdd hu.1 (hu.2.2 2 (by norm_num)) ht).trans
        (le_max_right _ _)
  have hT1 : (0 : ℝ) < (cp.T : ℝ) + 1 := by positivity
  rw [isLittleO_iff]
  intro c hcpos
  have hA : 0 < c / 8 := by positivity
  obtain ⟨η, hη, hηA⟩ := exists_pos_mul_lt hA (((cp.T : ℝ) + 1) * C1)
  obtain ⟨ι, hι, hιA⟩ := exists_pos_mul_lt hA (((cp.T : ℝ) + 1) * (2 * C * C2 + 2 * K * C))
  obtain ⟨R, hR, hv0R, hRι⟩ : ∃ R : ℝ, 0 < R ∧ ‖v0‖ ≤ R ∧ R⁻¹ ≤ ι := by
    refine ⟨max (‖v0‖ + 1) ι⁻¹, lt_of_lt_of_le (by positivity) (le_max_left _ _),
      le_trans (by linarith) (le_max_left _ _), ?_⟩
    calc (max (‖v0‖ + 1) ι⁻¹)⁻¹ ≤ (ι⁻¹)⁻¹ := inv_anti₀ (by positivity) (le_max_right _ _)
      _ = ι := inv_inv ι
  obtain ⟨δl, hδl, hδl1, hUCl⟩ := Taylor.unif_cont (n := n) (k := k)
    (G := (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
    (F := fun q : (Fin n → ℝ) × (Fin k → ℝ) => fderiv ℝ (fderiv ℝ (fun x => cp.l x q.2)) q.1)
    (by exact h3.lxx_cont) R η hη
  obtain ⟨δh, hδh, hδh1, hUCh⟩ := Taylor.unif_cont (n := n) (k := k)
    (G := (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
    (F := fun q : (Fin n → ℝ) × (Fin k → ℝ) => fderiv ℝ (fderiv ℝ cp.h) q.1)
    (by exact h3.hxx_cont.comp continuous_fst) R η hη
  obtain ⟨δ, hδ, hδ1, hδl', hδh'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ δl ∧ δ ≤ δh :=
    ⟨min δl δh, lt_min hδl hδh, (min_le_left _ _).trans hδl1, min_le_left _ _,
      min_le_right _ _⟩
  have hUCl' : ∀ x x' : Fin n → ℝ, ∀ v : Fin k → ℝ, ‖x‖ ≤ R + 1 → ‖x'‖ ≤ R + 1 → ‖v‖ ≤ R →
      ‖x - x'‖ < δ → ‖fderiv ℝ (fderiv ℝ (fun x => cp.l x v)) x
        - fderiv ℝ (fderiv ℝ (fun x => cp.l x v)) x'‖ < η :=
    fun x x' v hx hx' hv hxx => hUCl x x' v hx hx' hv (lt_of_lt_of_le hxx hδl')
  have hUCh' : ∀ x x' : Fin n → ℝ, ‖x‖ ≤ R + 1 → ‖x'‖ ≤ R + 1 →
      ‖x - x'‖ < δ → ‖fderiv ℝ (fderiv ℝ cp.h) x - fderiv ℝ (fderiv ℝ cp.h) x'‖ < η :=
    fun x x' hx hx' hxx => hUCh x x' 0 hx hx' (by simp [hR.le]) (lt_of_lt_of_le hxx hδh')
  obtain ⟨s1, hs1, hs1A⟩ := exists_pos_mul_lt hA (((cp.T : ℝ) + 1) * (C1 * C * δ⁻¹))
  obtain ⟨s5, hs5, hs5A⟩ := exists_pos_mul_lt hA (((cp.T : ℝ) + 1) * (C1 * C))
  obtain ⟨s3, hs3, hs3A⟩ := exists_pos_mul_lt hA
    (((cp.T : ℝ) + 1) * (3 * K * C ^ 2 + 3 / 2 * C ^ 2))
  obtain ⟨s2, hs2, hs2A⟩ := exists_pos_mul_lt hA
    (12 * K * C ^ 2 + 3 / 2 * C ^ 2 * (2 + ‖v0‖) ^ 2)
  obtain ⟨ρ, hρ, hρA⟩ := exists_pos_mul_lt hA (((cp.T : ℝ) + 1) * (s3⁻¹ / 2))
  have hZ : 0 ≤ ((cp.T : ℝ) + 1) * (C * C2 * δ⁻¹ * s1⁻¹ + C * C1 * s5⁻¹ / 2
      + C * ρ * s5⁻¹ / 2) + C1 * (s2⁻¹ / 2 + C) := by positivity
  obtain ⟨ε0, hε0, hε0A⟩ := exists_pos_mul_lt hA (((cp.T : ℝ) + 1) * (C * C2 * δ⁻¹ * s1⁻¹
      + C * C1 * s5⁻¹ / 2 + C * ρ * s5⁻¹ / 2) + C1 * (s2⁻¹ / 2 + C))
  filter_upwards [hV.rem ρ hρ, Ioo_mem_nhdsGT (show (0 : ℝ) < min ε0 1 from lt_min hε0 one_pos)]
    with ε hremε hεI
  have hε : 0 < ε := hεI.1
  have hε1 : ε ≤ 1 := hεI.2.le.trans (min_le_right _ _)
  have hεε0 : ε ≤ ε0 := hεI.2.le.trans (min_le_left _ _)
  have hmain := Taylor.main_bound hB h3 hu hy hc hv0 hD τ hV hcε hC0 hD2l hD1l hD2h hD1h
    hη.le hδ hδ1 hR hv0R hUCl' hUCh' (C2 := C2) (ρ := ρ) hC1 hK hε
    (hb1 ε hε hε1) (hb2 ε hε hε1) (hb3 ε hε hε1) (hb4 ε hε hε1) hKy hKu hremε hs1 hs2 hs3 hs5
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hε.le]
  have key : ((cp.T : ℝ) + 1) * Taylor.S0f C η C1 C2 K ρ R⁻¹ δ⁻¹ s1 s1⁻¹ s3 s3⁻¹ s5 s5⁻¹ ε
      + ε * Taylor.S1f C C1 K ‖v0‖ s2 s2⁻¹ ε =
      ε * (((cp.T : ℝ) + 1) * (C1 * η + C1 * C * s1 * δ⁻¹ + C1 * C * s5 + 2 * C * C2 * R⁻¹
        + 2 * K * C * R⁻¹ + 3 * K * s3 * C ^ 2 + ρ * s3⁻¹ / 2 + 3 / 2 * s3 * C ^ 2)
        + (12 * K * C ^ 2 + 3 / 2 * C ^ 2 * (2 + ‖v0‖) ^ 2) * s2)
      + ε * (ε * (((cp.T : ℝ) + 1) * (C * C2 * δ⁻¹ * s1⁻¹ + C * C1 * s5⁻¹ / 2
        + C * ρ * s5⁻¹ / 2) + C1 * (s2⁻¹ / 2 + C))) := by
    unfold Taylor.S0f Taylor.S1f; ring
  have pR : ((cp.T : ℝ) + 1) * (2 * C * C2 + 2 * K * C) * R⁻¹ ≤
      ((cp.T : ℝ) + 1) * (2 * C * C2 + 2 * K * C) * ι :=
    mul_le_mul_of_nonneg_left hRι (by positivity)
  have hb1' : ((cp.T : ℝ) + 1) * (C1 * η + C1 * C * s1 * δ⁻¹ + C1 * C * s5 + 2 * C * C2 * R⁻¹
        + 2 * K * C * R⁻¹ + 3 * K * s3 * C ^ 2 + ρ * s3⁻¹ / 2 + 3 / 2 * s3 * C ^ 2)
        + (12 * K * C ^ 2 + 3 / 2 * C ^ 2 * (2 + ‖v0‖) ^ 2) * s2 ≤ 7 * (c / 8) := by
    linarith [hηA, hιA, hs1A, hs5A, hs3A, hs2A, hρA, pR]
  have hb2' : ε * (((cp.T : ℝ) + 1) * (C * C2 * δ⁻¹ * s1⁻¹ + C * C1 * s5⁻¹ / 2
        + C * ρ * s5⁻¹ / 2) + C1 * (s2⁻¹ / 2 + C)) ≤ c / 8 := by
    calc _ = (((cp.T : ℝ) + 1) * (C * C2 * δ⁻¹ * s1⁻¹ + C * C1 * s5⁻¹ / 2
        + C * ρ * s5⁻¹ / 2) + C1 * (s2⁻¹ / 2 + C)) * ε := by ring
      _ ≤ (((cp.T : ℝ) + 1) * (C * C2 * δ⁻¹ * s1⁻¹ + C * C1 * s5⁻¹ / 2
        + C * ρ * s5⁻¹ / 2) + C1 * (s2⁻¹ / 2 + C)) * ε0 := mul_le_mul_of_nonneg_left hεε0 hZ
      _ ≤ c / 8 := hε0A.le
  have m1 := mul_le_mul_of_nonneg_left hb1' hε.le
  have m2 := mul_le_mul_of_nonneg_left hb2' hε.le
  rw [key] at hmain
  linarith

end Peng1990.SMP
end

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : Peng1990.SMP.ControlProblem n k d} {y : ℝ≥0 → Ω → Fin n → ℝ}
  {u : ℝ≥0 → Ω → Fin k → ℝ} {D : Set (ℝ≥0 × Ω)} {v0 : Fin k → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (h3 : Peng1990.SMP.Assumption3 cp) (hu : Peng1990.SMP.IsAdmissible cp (Peng1990.SMP.brownianFiltration hB) P u)
  (hy : Peng1990.SMP.SolvesState cp (Peng1990.SMP.brownianFiltration hB) P B u y)
  (hc : Peng1990.SMP.CostIntegrable cp P y u) (hv0 : v0 ∈ cp.U)
  (hD : Peng1990.SMP.ProgSet (Peng1990.SMP.brownianFiltration hB) D) (τ : ℝ≥0) (hτ : τ < cp.T)
  {xε y1 y2 : ℝ → ℝ≥0 → Ω → Fin n → ℝ}
  (hV : Peng1990.SMP.VarData cp (Peng1990.SMP.brownianFiltration hB) P B y u D τ v0 xε y1 y2)
  (hcε : ∀ ε > 0, Peng1990.SMP.CostIntegrable cp P (xε ε) (Peng1990.SMP.perturb u D τ ε v0)) :
    (fun ε => cost cp P (xε ε) (perturb u D τ ε v0) - cost cp P y u
        - costLin cp P y u (perturb u D τ ε v0) (y1 ε) (y2 ε)) =o[𝓝[>] 0] (fun ε => ε) := by
  apply Peng1990.SMP.cost_taylor <;> assumption

