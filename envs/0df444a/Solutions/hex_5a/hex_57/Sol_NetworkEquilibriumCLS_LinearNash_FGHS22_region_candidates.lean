-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.region_candidates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:00:23.949065+00:00
-- url     : https://prove2.me/submissions/f52da379-6786-4428-9a6d-56085dc75493

import Mathlib
import Definitions.hex_5f.hex_43.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Construction

open NetworkEquilibriumCLS.LinearNash.FGHS22

theorem div_eq_aux (X q K : ℤ) (hK : 0 < K) (h1 : q * K ≤ X) (h2 : X < q * K + K) : X / K = q := by
  have e : X = (X - q * K) + q * K := by ring
  rw [e, Int.add_mul_ediv_right _ _ (ne_of_gt hK), Int.ediv_eq_zero_of_lt (by linarith) (by linarith)]
  simp

theorem solution (I : AbsInst) (X Y : ℤ) (h : I.CellInRegion X Y) :
    I.SolV (X / I.K + 1).toNat ∨
    I.SolIter ((Y - X / I.K * I.K - I.c - 2) / 4 + 1).toNat ∨
    I.SolIter ((X / I.K * I.K + I.K - I.c - 3 - Y) / 4 + 1).toNat := by
  have hU : 1 ≤ I.U := Nat.one_le_two_pow
  have hK : (I.K : ℤ) = 16 * I.U := by simp [AbsInst.K]
  have hc : (I.c : ℤ) = 8 * I.U := by simp [AbsInst.c]
  have hKp : (0 : ℤ) < I.K := by rw [hK]; have : (1:ℤ) ≤ I.U := by exact_mod_cast hU
                                 linarith
  unfold AbsInst.CellInRegion at h
  rcases h with ⟨v, hv1, -, hs, hx1, hx2, -, -⟩ | ⟨v, u, hv1, -, hu1, huU, hs, -, hx1, hx2, hy1, hy2⟩ |
      ⟨v, u, hv1, -, hu1, huU, hs, -, hx1, hx2, hy1, hy2⟩
  · left
    have : X / I.K = (v : ℤ) - 1 := div_eq_aux X _ _ hKp hx1 (by linarith)
    rw [this, sub_add_cancel, Int.toNat_natCast]; exact hs
  · right; left
    have huU' : (u : ℤ) ≤ I.U := by exact_mod_cast huU
    have hu1' : (1 : ℤ) ≤ u := by exact_mod_cast hu1
    have hxv : X / I.K = (v : ℤ) - 1 := div_eq_aux X _ _ hKp (by simp only [hc, hK] at hx1; rw [hK]; linarith)
      (by simp only [hc, hK] at hx2; rw [hK]; linarith)
    have : (Y - X / I.K * I.K - I.c - 2) / 4 = (u : ℤ) - 1 := by
      rw [hxv]; exact div_eq_aux _ _ _ (by norm_num) (by linarith) (by linarith)
    rw [this, sub_add_cancel, Int.toNat_natCast]; exact hs
  · right; right
    have huU' : (u : ℤ) ≤ I.U := by exact_mod_cast huU
    have hu1' : (1 : ℤ) ≤ u := by exact_mod_cast hu1
    have hxv : X / I.K = (v : ℤ) - 1 := div_eq_aux X _ _ hKp (by simp only [hc, hK] at hx1; rw [hK]; linarith)
      (by simp only [hc, hK] at hx2; rw [hK]; linarith)
    have : (X / I.K * I.K + I.K - I.c - 3 - Y) / 4 = (u : ℤ) - 1 := by
      rw [hxv]; exact div_eq_aux _ _ _ (by norm_num) (by linarith) (by linarith)
    rw [this, sub_add_cancel, Int.toNat_natCast]; exact hs
