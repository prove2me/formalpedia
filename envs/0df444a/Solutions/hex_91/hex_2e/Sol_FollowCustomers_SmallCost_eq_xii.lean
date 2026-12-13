-- Prove2me | solution 1 for FollowCustomers.SmallCost.eq_xii
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T03:02:30.676984+00:00
-- url     : https://prove2.me/submissions/68749ba4-e5b7-47b0-9235-76331d13f578

import Mathlib
import Definitions.hex_3e.hex_cc.Def_FollowCustomers_SmallCost_Model
open Filter Topology
open FollowCustomers.SmallCost

theorem solution (P : Params) (K xl xs : ℝ) (hP : P.Standing)
    (hx : EqX P K xl xs) (hxi : EqXI P K xl xs) (hy : pstar P xs + plow P xl ≠ 0) :
    (plow P xl - pstar P xs) - 4 * P.δ / (3 * lam P) * ((Gf P xl xs - 1) / (Gf P xl xs + 1))
        = 4 * P.r * K / (pstar P xs + plow P xl) ∧
      Real.log (Gf P xl xs) - 2 * (Gf P xl xs - 1) / (Gf P xl xs + 1)
        = 3 * lam P / (2 * P.δ) * (4 * P.r * K / (pstar P xs + plow P xl)) := by
  obtain ⟨hr, hs, hd⟩ := hP
  have hL : 0 < lam P := Real.sqrt_pos.mpr (by positivity)
  have hG : 0 < Gf P xl xs := Real.exp_pos _
  have hG1 : Gf P xl xs + 1 ≠ 0 := by positivity
  have hlog : Real.log (Gf P xl xs) = lam P * (xs + xl - 1) := by
    simp [Gf, Real.log_exp]
  have hqp : plow P xl - pstar P xs = 2 * P.δ * (xs + xl - 1) / 3 := by
    simp only [plow, pstar]; ring
  unfold EqX at hx
  unfold EqXI at hxi
  have key : (plow P xl - pstar P xs) - 4 * P.δ / (3 * lam P) * ((Gf P xl xs - 1) / (Gf P xl xs + 1))
        = 4 * P.r * K / (pstar P xs + plow P xl) := by
    have e : ((plow P xl - pstar P xs) - 4 * P.δ / (3 * lam P) * ((Gf P xl xs - 1) / (Gf P xl xs + 1)))
        * ((Gf P xl xs + 1) * (pstar P xs + plow P xl)) = 4 * P.r * K * (Gf P xl xs + 1) := by
      field_simp
      field_simp at hx hxi
      nlinarith [hx, hxi]
    field_simp
    field_simp at e
    linarith [e]
  refine ⟨key, ?_⟩
  rw [← key, hlog]
  have : lam P * (xs + xl - 1) = 3 * lam P / (2 * P.δ) * (plow P xl - pstar P xs) := by
    rw [hqp]; field_simp
  rw [this]
  field_simp
  ring
