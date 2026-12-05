-- Prove2me | solution 1 for BankLiability.fair_rate_eq_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T10:38:49.118992+00:00
-- url     : https://prove2.me/submissions/7228ab61-217b-49a1-ae0f-f15b165c1949

import Mathlib
import Definitions.hex_d7.hex_20.Def_BankLiability_Params
import Definitions.hex_d4.hex_e9.Def_BankLiability_lam
import Definitions.hex_4f.hex_1d.Def_BankLiability_Model

open BankLiability

lemma bl_lam_pos (P : Params) : 0 < lam P := by
  have hs := P.sigma_pos
  have hr := P.r_pos
  unfold lam
  simp only
  have ha : 0 < P.sigma ^ 2 / 2 := by positivity
  apply div_pos _ (by positivity)
  set b := P.sigma ^ 2 / 2 - (P.r - P.delta)
  have h1 : b ^ 2 < b ^ 2 + 4 * (P.sigma ^ 2 / 2) * P.r := by nlinarith
  have h2 : |b| < Real.sqrt (b ^ 2 + 4 * (P.sigma ^ 2 / 2) * P.r) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  linarith [le_abs_self b]

theorem solution (P : Params) (V : ℝ) (hV : 0 < V) :
    (∀ D : ℝ, 0 ≤ D → D < (1 - P.beta) * V → insuranceValue P V D (fairRate P V D) = 0) ∧
    (∀ D g : ℝ, 0 < D → D < (1 - P.beta) * V → insuranceValue P V D g = 0 →
      g = fairRate P V D) ∧
    StrictMonoOn (fun D => fairRate P V D) (Set.Ico 0 ((1 - P.beta) * V)) := by
  have hl := bl_lam_pos P
  have hr := P.r_pos
  have hab : P.beta < P.alpha := P.beta_lt_alpha
  have hb1 : 0 < 1 - P.beta := by linarith [P.alpha_lt_one]
  have hmax : max (P.alpha - P.beta) 0 = P.alpha - P.beta := max_eq_left (by linarith)
  -- q D := (D/V/(1-β))^λ ∈ [0,1)
  have hx0 : ∀ D, 0 ≤ D → 0 ≤ D / V / (1 - P.beta) := fun D hD => by positivity
  have hx1 : ∀ D, D < (1 - P.beta) * V → D / V / (1 - P.beta) < 1 := fun D hD => by
    rw [div_div, div_lt_one (by positivity)]; linarith
  have hq1 : ∀ D, 0 ≤ D → D < (1 - P.beta) * V → (D / V / (1 - P.beta)) ^ lam P < 1 :=
    fun D h0 h1 => Real.rpow_lt_one (hx0 D h0) (hx1 D h1) hl
  have hins : ∀ D g, 0 ≤ D → insuranceValue P V D g =
      D * (g / P.r * (1 - (D / V / (1 - P.beta)) ^ lam P) -
        (P.alpha - P.beta) / (1 - P.beta) * (D / V / (1 - P.beta)) ^ lam P) := by
    intro D g hD
    have hreg : regBoundary P D / V = D / V / (1 - P.beta) := by
      unfold regBoundary; field_simp
    have hm : max (D - (1 - P.alpha) * regBoundary P D) 0 = D * ((P.alpha - P.beta) / (1 - P.beta)) := by
      have : D - (1 - P.alpha) * regBoundary P D = D * ((P.alpha - P.beta) / (1 - P.beta)) := by
        unfold regBoundary; field_simp; ring
      rw [this]; exact max_eq_left (mul_nonneg hD (div_nonneg (by linarith) hb1.le))
    unfold insuranceValue statePriceAt
    rw [hreg, hm]; ring
  refine ⟨fun D h0 h1 => ?_, fun D g h0 h1 hz => ?_, ?_⟩
  · have hq := hq1 D h0 h1
    rw [hins D _ h0]
    unfold fairRate
    rw [hmax]
    generalize (D / V / (1 - P.beta)) ^ lam P = q at *
    have : 1 - q ≠ 0 := by linarith
    field_simp
    ring
  · have hq := hq1 D h0.le h1
    rw [hins D g h0.le] at hz
    have hz' := (mul_eq_zero.mp hz).resolve_left h0.ne'
    unfold fairRate
    rw [hmax]
    generalize (D / V / (1 - P.beta)) ^ lam P = q at *
    have hne : 1 - q ≠ 0 := by linarith
    have hrne := hr.ne'
    have hbne := hb1.ne'
    field_simp at hz' ⊢
    linear_combination hz'
  · intro D₁ h₁ D₂ h₂ hlt
    simp only [Set.mem_Ico] at h₁ h₂
    have hq₁ := hq1 D₁ h₁.1 h₁.2
    have hq₂ := hq1 D₂ h₂.1 h₂.2
    have hxlt : D₁ / V / (1 - P.beta) < D₂ / V / (1 - P.beta) := by
      apply div_lt_div_of_pos_right _ hb1
      exact div_lt_div_of_pos_right hlt hV
    have hpow : (D₁ / V / (1 - P.beta)) ^ lam P < (D₂ / V / (1 - P.beta)) ^ lam P :=
      Real.rpow_lt_rpow (hx0 D₁ h₁.1) hxlt hl
    have hp0 : 0 ≤ (D₁ / V / (1 - P.beta)) ^ lam P := Real.rpow_nonneg (hx0 D₁ h₁.1) _
    show fairRate P V D₁ < fairRate P V D₂
    unfold fairRate
    rw [hmax]
    set a := (D₁ / V / (1 - P.beta)) ^ lam P
    set b := (D₂ / V / (1 - P.beta)) ^ lam P
    have hc : 0 < P.r * (P.alpha - P.beta) / (1 - P.beta) := by
      apply div_pos (mul_pos hr (by linarith)) hb1
    have key : a * (1 - a)⁻¹ < b * (1 - b)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    calc P.r * (P.alpha - P.beta) / (1 - P.beta) * a * (1 - a)⁻¹
        = P.r * (P.alpha - P.beta) / (1 - P.beta) * (a * (1 - a)⁻¹) := by ring
      _ < P.r * (P.alpha - P.beta) / (1 - P.beta) * (b * (1 - b)⁻¹) := mul_lt_mul_of_pos_left key hc
      _ = _ := by ring
