-- Prove2me | solution 2 for ChiralCurvatureRectification.mittag_leffler_zero_derivative_all_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:35:31.720155+00:00
-- url     : https://prove2.me/submissions/c14d9c9d-9b69-42b0-9a69-fe63f4850773

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ
import Theorems.hex_f9.hex_c7.Thm_ChiralCurvatureRectification_hPoly_zero_eq_zero

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution :
    ∀ k : Nat, hPoly 0 (2 * k + 1) = 0 ∧
               hDeriv0 (2 * k) = 0 ∧
               hDeriv0 (2 * k + 1) = (fact (2 * k) : Int) ∧
               fact (2 * k) > 0 := by
  intro k
  induction k with
  | zero =>
    simp [hPoly, hDeriv0, fact]
  | succ m ih =>
    obtain ⟨_, hd_ev, hd_od, hf_pos⟩ := ih
    have hz : hPoly 0 (2 * (m + 1) + 1) = 0 := hPoly_zero_eq_zero (2 * (m + 1))
    have hde : hDeriv0 (2 * (m + 1)) = 0 := by
      change hPoly 0 (2 * m + 1) + ((2 * m + 1 : Int) * (2 * m : Int)) * hDeriv0 (2 * m) = 0
      rw [hPoly_zero_eq_zero (2 * m), hd_ev]
      grind
    have hdo : hDeriv0 (2 * (m + 1) + 1) = (fact (2 * (m + 1)) : Int) := by
      have hstep : hDeriv0 (2 * m + 3) =
          hPoly 0 (2 * m + 2) + ((2 * m + 2 : Int) * (2 * m + 1 : Int)) * hDeriv0 (2 * m + 1) := rfl
      have hfz : hPoly 0 (2 * m + 2) = 0 := hPoly_zero_eq_zero (2 * m + 1)
      have hfact : (fact (2 * m + 2) : Int) =
          ((2 * m + 2 : Int) * (2 * m + 1 : Int)) * (fact (2 * m) : Int) := by
        simp only [fact, Int.natCast_mul]
        grind
      have heq1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      have heq2 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [heq1, heq2, hstep, hfz, hd_od, hfact]
      grind
    have hf : fact (2 * (m + 1)) > 0 := by
      have heq2 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [heq2]
      simp only [fact]
      exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hf_pos)
    exact ⟨hz, hde, hdo, hf⟩
