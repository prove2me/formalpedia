-- Prove2me | solution 1 for Gadjev2026Hardy.dConst_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:25:17.387519+00:00
-- url     : https://prove2.me/submissions/36e191a1-912c-4b09-8c59-52373edd8638

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib
open Gadjev2026Hardy

open Finset Real Filter

theorem solution {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : IsHardyConst p n d) :
    dConst p n ≤ d := by
  unfold dConst
  apply csInf_le _ hd
  refine ⟨1, fun e he => ?_⟩
  classical
  have hp0 : 0 < p := by linarith
  have h := he (fun k => if k = 1 then 1 else 0) (fun k => by split_ifs <;> norm_num)
  have hpow : powSum p n (fun k => if k = 1 then 1 else 0) = 1 := by
    unfold powSum
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb; simp [hb, Real.zero_rpow hp0.ne']
    · intro h1; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) h1
  have hlhs : 1 ≤ hardyLHS p n (fun k => if k = 1 then 1 else 0) := by
    unfold hardyLHS
    have hnn : ∀ k ∈ Finset.Icc 1 n, 0 ≤ ((1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, (fun k => if k = 1 then (1:ℝ) else 0) j) ^ p := by
      intro k _
      apply Real.rpow_nonneg
      apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)
    have := Finset.single_le_sum hnn (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
    simp at this ⊢
    linarith
  rw [hpow] at h; linarith


