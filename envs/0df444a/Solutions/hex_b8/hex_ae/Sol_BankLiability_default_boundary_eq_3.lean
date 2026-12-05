-- Prove2me | solution 1 for BankLiability.default_boundary_eq_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T10:38:51.49762+00:00
-- url     : https://prove2.me/submissions/86f3f933-c5b8-41f8-8b1d-ca0322fa496b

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
  apply div_pos _ (by positivity)
  set b := P.sigma ^ 2 / 2 - (P.r - P.delta)
  have h1 : Real.sqrt (b ^ 2) < Real.sqrt (b ^ 2 + 4 * (P.sigma ^ 2 / 2) * P.r) :=
    Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_pos_of_pos hs])
  rw [Real.sqrt_sq_eq_abs] at h1
  linarith [le_abs_self b]

/-- `(1 + λ(1 − u)) u^λ < 1` for `u > 0`, `u ≠ 1`. -/
lemma bl_key (l u : ℝ) (hl : 0 < l) (hu : 0 < u) (hu1 : u ≠ 1) :
    (1 + l * (1 - u)) * u ^ l < 1 := by
  have hlog : Real.log u ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.mp h with h | h | h <;> [linarith; exact hu1 h; linarith]
  have h1 : 1 - u ≤ -Real.log u := by linarith [Real.log_le_sub_one_of_pos hu]
  have h2 : 1 + l * (1 - u) < Real.exp (l * -Real.log u) := by
    have := Real.add_one_lt_exp (x := l * -Real.log u) (by
      intro h; rcases mul_eq_zero.mp h with h | h
      · linarith
      · exact hlog (by linarith))
    nlinarith
  have hpos : 0 < u ^ l := Real.rpow_pos_of_pos hu l
  have h3 : Real.exp (l * -Real.log u) * u ^ l = 1 := by
    rw [Real.rpow_def_of_pos hu, ← Real.exp_add]
    have : l * -Real.log u + Real.log u * l = 0 := by ring
    rw [this, Real.exp_zero]
  calc (1 + l * (1 - u)) * u ^ l < Real.exp (l * -Real.log u) * u ^ l :=
        mul_lt_mul_of_pos_right h2 hpos
    _ = 1 := h3

theorem solution (P : Params) (V I CD CB : ℝ) (hV : 0 < V)
    (hC : 0 < I + CD + CB) (hVd : defaultBoundaryOf P I CD CB ≤ V) :
    (defaultBoundaryOf P I CD CB ∈ Set.Ioc 0 V ∧
      ∀ L ∈ Set.Ioc 0 V, L ≠ defaultBoundaryOf P I CD CB →
        equityGivenBoundary P V (I + CD + CB) L <
          equityGivenBoundary P V (I + CD + CB) (defaultBoundaryOf P I CD CB)) ∧
    equityGivenBoundary P (defaultBoundaryOf P I CD CB) (I + CD + CB)
        (defaultBoundaryOf P I CD CB) = 0 ∧
    StrictMono (fun I' => defaultBoundaryOf P I' CD CB) ∧
    StrictMono (fun CD' => defaultBoundaryOf P I CD' CB) ∧
    StrictMono (fun CB' => defaultBoundaryOf P I CD CB') := by
  have hl := bl_lam_pos P
  have hr := P.r_pos
  have ht : 0 < 1 - P.tau := by linarith [P.tau_lt_one]
  have hcoef : 0 < (1 - P.tau) * (lam P / (1 + lam P)) / P.r := by positivity
  have hVdpos : 0 < defaultBoundaryOf P I CD CB := by
    unfold defaultBoundaryOf; positivity
  set K := (1 - P.tau) * (I + CD + CB) / P.r with hK
  have hVdK : defaultBoundaryOf P I CD CB = K * lam P / (1 + lam P) := by
    unfold defaultBoundaryOf; rw [hK]; field_simp
  refine ⟨⟨⟨hVdpos, hVd⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro L ⟨hL0, hLV⟩ hne
    set Ld := defaultBoundaryOf P I CD CB
    unfold equityGivenBoundary statePriceAt
    rw [← hK]
    set u := L / Ld
    have hu : 0 < u := div_pos hL0 hVdpos
    have hu1 : u ≠ 1 := by
      intro h; exact hne ((div_eq_one_iff_eq hVdpos.ne').mp h)
    have hLu : L = Ld * u := by simp [u]; field_simp
    have hsplit : (L / V) ^ lam P = (Ld / V) ^ lam P * u ^ lam P := by
      rw [← Real.mul_rpow (div_pos hVdpos hV).le hu.le]
      congr 1; rw [hLu]; ring
    have hpd : 0 < (Ld / V) ^ lam P := Real.rpow_pos_of_pos (div_pos hVdpos hV) _
    have key := bl_key (lam P) u hl hu hu1
    have hKLd : K = Ld * (1 + lam P) / lam P := by rw [hVdK]; field_simp
    rw [hsplit]
    -- reduce to (K - L) * u^λ < K - Ld after factoring (Ld/V)^λ
    have hmain : (K - L) * u ^ lam P < K - Ld := by
      have e1 : K - L = (Ld / lam P) * (1 + lam P * (1 - u)) := by
        rw [hKLd, hLu]; field_simp; ring
      have e2 : K - Ld = Ld / lam P := by rw [hKLd]; field_simp; ring
      rw [e1, e2, mul_assoc]
      have : 0 < Ld / lam P := div_pos hVdpos hl
      calc Ld / lam P * ((1 + lam P * (1 - u)) * u ^ lam P) < Ld / lam P * 1 :=
            mul_lt_mul_of_pos_left key this
        _ = Ld / lam P := mul_one _
    nlinarith [mul_lt_mul_of_pos_left hmain hpd]
  · unfold equityGivenBoundary statePriceAt
    rw [div_self hVdpos.ne', Real.one_rpow]; ring
  · intro a b hab; simp only [defaultBoundaryOf]
    have := mul_lt_mul_of_pos_left (show a + CD + CB < b + CD + CB by linarith) hcoef
    have e : ∀ x, (1 - P.tau) * (lam P / (1 + lam P)) * (x / P.r) =
        (1 - P.tau) * (lam P / (1 + lam P)) / P.r * x := fun x => by ring
    rw [e, e]; exact this
  · intro a b hab; simp only [defaultBoundaryOf]
    have := mul_lt_mul_of_pos_left (show I + a + CB < I + b + CB by linarith) hcoef
    have e : ∀ x, (1 - P.tau) * (lam P / (1 + lam P)) * (x / P.r) =
        (1 - P.tau) * (lam P / (1 + lam P)) / P.r * x := fun x => by ring
    rw [e, e]; exact this
  · intro a b hab; simp only [defaultBoundaryOf]
    have := mul_lt_mul_of_pos_left (show I + CD + a < I + CD + b by linarith) hcoef
    have e : ∀ x, (1 - P.tau) * (lam P / (1 + lam P)) * (x / P.r) =
        (1 - P.tau) * (lam P / (1 + lam P)) / P.r * x := fun x => by ring
    rw [e, e]; exact this
