-- Prove2me | solution 1 for Arxiv2608_05214.one_way_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T09:50:54.425213+00:00
-- url     : https://prove2.me/submissions/59e8e0c4-d225-4380-b0ba-42ed35b9f1c3

import Mathlib
import Definitions.hex_30.hex_b7.Def_Arxiv2608_05214_Basic

open MeasureTheory Filter Topology
open scoped ContDiff

open Arxiv2608_05214

lemma owd_sq_half (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  have := Complex.cpow_nat_inv_pow z (n := 2) (by norm_num)
  rw [one_div]; simpa using this

lemma owd_key (omega ρ κ k₁ k₂ : ℝ) (homega : omega ≠ 0) (hρ : 0 < ρ) (hκ : 0 < κ) :
    verticalWavenumber omega (soundSpeed ρ κ) k₁ k₂ ^ 2 =
      -(Complex.I * omega * ρ * decompMatrix omega ρ κ k₁ k₂ 1 0) := by
  unfold verticalWavenumber
  rw [owd_sq_half]
  have hc : soundSpeed ρ κ ^ 2 = κ / ρ := by
    unfold soundSpeed; rw [Real.sq_sqrt (by positivity)]
  rw [hc]
  simp only [decompMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  have hω : (omega : ℂ) ≠ 0 := by exact_mod_cast homega
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

theorem solution (omega : ℝ) (homega : omega ≠ 0) :
    (∀ (ρ : ℝ → ℝ) (κ : ℝ → ℝ → ℝ → ℝ) (P V₁ V₂ V₃ : ℝ → ℝ → ℝ → ℂ),
      (∀ x₃, 0 < ρ x₃) → (∀ x₁ x₂ x₃, 0 < κ x₁ x₂ x₃) →
      IsFreqAcousticField omega ρ κ P V₁ V₂ V₃ →
      ∀ x₁ x₂ x₃ : ℝ,
        deriv (fun s => P x₁ x₂ s) x₃ = Complex.I * omega * ρ x₃ * V₃ x₁ x₂ x₃ ∧
        deriv (fun s => V₃ x₁ x₂ s) x₃ =
          Complex.I * omega / κ x₁ x₂ x₃ * P x₁ x₂ x₃
            - (deriv (fun s => deriv (fun s => P s x₂ x₃) s) x₁
                + deriv (fun s => deriv (fun s => P x₁ s x₃) s) x₂) / (Complex.I * omega * ρ x₃)) ∧
    (∀ ρ κ k₁ k₂ : ℝ, 0 < ρ → 0 < κ →
      let k := verticalWavenumber omega (soundSpeed ρ κ) k₁ k₂
      (∀ l : ℂ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (decompMatrix omega ρ κ k₁ k₂).mulVec v = l • v) ↔
          (l = Complex.I * k ∨ l = -(Complex.I * k))) ∧
      (k₁ ^ 2 + k₂ ^ 2 < omega ^ 2 / soundSpeed ρ κ ^ 2 → k.im = 0 ∧ 0 < k.re) ∧
      (omega ^ 2 / soundSpeed ρ κ ^ 2 < k₁ ^ 2 + k₂ ^ 2 → k.re = 0) ∧
      (k ≠ 0 → ∀ P V : ℝ → ℂ,
        (∀ x₃, HasDerivAt P (decompMatrix omega ρ κ k₁ k₂ 0 1 * V x₃) x₃) →
        (∀ x₃, HasDerivAt V (decompMatrix omega ρ κ k₁ k₂ 1 0 * P x₃) x₃) →
        ∀ x₃ : ℝ,
          HasDerivAt (fun z => downgoingP omega ρ k (P z) (V z))
            (Complex.I * k * downgoingP omega ρ k (P x₃) (V x₃)) x₃ ∧
          HasDerivAt (fun z => upgoingP omega ρ k (P z) (V z))
            (-(Complex.I * k) * upgoingP omega ρ k (P x₃) (V x₃)) x₃)) := by
  have hω : (omega : ℂ) ≠ 0 := by exact_mod_cast homega
  refine ⟨?_, ?_⟩
  · intro ρ κ P V₁ V₂ V₃ hρ hκ hF x₁ x₂ x₃
    obtain ⟨h1, h2, h3, h4⟩ := hF
    refine ⟨h3 x₁ x₂ x₃, ?_⟩
    have hρx : (ρ x₃ : ℂ) ≠ 0 := by exact_mod_cast (hρ x₃).ne'
    have hc : Complex.I * omega * ρ x₃ ≠ 0 := by
      simp [Complex.I_ne_zero, hω, hρx]
    have e1 : (fun s => V₁ s x₂ x₃) = fun s => deriv (fun s => P s x₂ x₃) s / (Complex.I * omega * ρ x₃) := by
      funext s; rw [h1]; field_simp
    have e2 : (fun s => V₂ x₁ s x₃) = fun s => deriv (fun s => P x₁ s x₃) s / (Complex.I * omega * ρ x₃) := by
      funext s; rw [h2]; field_simp
    have := h4 x₁ x₂ x₃
    rw [e1, e2, deriv_div_const, deriv_div_const] at this
    rw [add_div]
    linear_combination this
  · intro ρ κ k₁ k₂ hρ hκ k
    have hkey := owd_key omega ρ κ k₁ k₂ homega hρ hκ
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    set a := decompMatrix omega ρ κ k₁ k₂ 0 1 with ha_def
    set b := decompMatrix omega ρ κ k₁ k₂ 1 0 with hb_def
    have ha : a = Complex.I * omega * ρ := by simp [a, decompMatrix]
    have ha0 : a ≠ 0 := by rw [ha]; simp [Complex.I_ne_zero, hω, hρ']
    have hab : a * b = -k ^ 2 := by rw [hkey, ha]; ring
    have h00 : decompMatrix omega ρ κ k₁ k₂ 0 0 = 0 := by simp [decompMatrix]
    have h11 : decompMatrix omega ρ κ k₁ k₂ 1 1 = 0 := by simp [decompMatrix]
    have hx : soundSpeed ρ κ ^ 2 = κ / ρ := by
      unfold soundSpeed; rw [Real.sq_sqrt (by positivity)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l
      constructor
      · rintro ⟨v, hv, hmv⟩
        have e0 := congrFun hmv 0
        have e1 := congrFun hmv 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
          h00, h11, zero_mul, zero_add, add_zero] at e0 e1
        rw [← ha_def] at e0
        rw [← hb_def] at e1
        have hl : (l ^ 2 + k ^ 2) * v 0 = 0 ∧ (l ^ 2 + k ^ 2) * v 1 = 0 := by
          constructor
          · linear_combination (-l) * e0 - a * e1 + v 0 * hab
          · linear_combination (-b) * e0 - l * e1 + v 1 * hab
        have hlk : l ^ 2 + k ^ 2 = 0 := by
          by_contra hne
          apply hv
          funext i
          fin_cases i
          · simpa [hne] using hl.1
          · simpa [hne] using hl.2
        have : (l - Complex.I * k) * (l + Complex.I * k) = 0 := by
          linear_combination hlk - k ^ 2 * Complex.I_sq
        rcases mul_eq_zero.mp this with h | h
        · left; linear_combination h
        · right; linear_combination h
      · intro hl
        have hl2 : l ^ 2 = a * b := by
          rw [hab]; rcases hl with h | h <;> rw [h] <;> ring_nf <;> simp [Complex.I_sq]
        refine ⟨![a, l], ?_, ?_⟩
        · intro h; exact ha0 (by simpa using congrFun h 0)
        · funext i
          fin_cases i
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, ← ha_def]; ring
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h11, ← hb_def]
            rw [← sq, hl2]; ring
    · intro hp
      have hpos : 0 < omega ^ 2 / soundSpeed ρ κ ^ 2 - (k₁ ^ 2 + k₂ ^ 2) := by linarith
      have hk : k = (((omega ^ 2 / soundSpeed ρ κ ^ 2 - (k₁ ^ 2 + k₂ ^ 2)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
        show verticalWavenumber _ _ _ _ = _
        unfold verticalWavenumber
        rw [Complex.ofReal_cpow hpos.le]; push_cast; ring_nf
      rw [hk, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, Real.rpow_pos_of_pos hpos _⟩
    · intro he
      have hneg : omega ^ 2 / soundSpeed ρ κ ^ 2 - (k₁ ^ 2 + k₂ ^ 2) ≤ 0 := by linarith
      show (verticalWavenumber _ _ _ _).re = 0
      unfold verticalWavenumber
      rw [Complex.ofReal_cpow_of_nonpos hneg]
      have hI : Complex.exp (↑Real.pi * Complex.I * (1 / 2)) = Complex.I := by
        rw [show (Real.pi : ℂ) * Complex.I * (1 / 2) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I]
        simp
      rw [hI, ← Complex.ofReal_neg, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by linarith)]
      simp
    · intro hk0 P V hP hV x₃
      have hc : (omega * ρ : ℂ) * b = Complex.I * k ^ 2 := by
        rw [← neg_neg (k ^ 2), ← hab, ha]; ring_nf; simp [Complex.I_sq]
      constructor
      · have := ((hP x₃).div_const 2).add ((hV x₃).const_mul ((omega * ρ : ℂ) / (2 * k)))
        unfold downgoingP
        refine this.congr_deriv ?_
        field_simp
        rw [ha]
        linear_combination (P x₃) * hc
      · have := ((hP x₃).div_const 2).sub ((hV x₃).const_mul ((omega * ρ : ℂ) / (2 * k)))
        unfold upgoingP
        refine this.congr_deriv ?_
        field_simp
        rw [ha]
        linear_combination (-(P x₃)) * hc
