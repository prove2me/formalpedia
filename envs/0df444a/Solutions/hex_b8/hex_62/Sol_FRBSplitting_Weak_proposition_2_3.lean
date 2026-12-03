-- Prove2me | solution 1 for FRBSplitting.Weak.proposition_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:47:19.568864+00:00
-- url     : https://prove2.me/submissions/c5bbcb8e-b93f-4f23-bbde-d62c0f694c58

import Mathlib.Tactic.Linarith
import Definitions.hex_a9.hex_a1.Def_ThreeOpSplitting_Accel_MonotoneOperators
import Definitions.hex_bc.hex_ef.Def_FRBSplitting_Weak_Setting

set_option autoImplicit false

open InnerProductSpace ThreeOpSplitting.Accel

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : H → Set H) (hF : IsMonotoneOp F) (JF : H → H) (hJF : IsResolvent 1 F JF)
    (d1 v2 u1 v1 u0 d2 : H) (hd2 : d2 = JF (d1 - u1 - (v1 - u0)))
    (x u : H) (hu : -u ∈ F x) :
    ‖d2 - x‖ ^ 2 + 2 * ⟪v2 - u1, x - d2⟫_ℝ
      ≤ ‖d1 - x‖ ^ 2 + 2 * ⟪v1 - u0, x - d1⟫_ℝ
        + 2 * ⟪v1 - u0, d1 - d2⟫_ℝ - ‖d1 - d2‖ ^ 2 - 2 * ⟪v2 - u, d2 - x⟫_ℝ := by
  have hw : d1 - u1 - (v1 - u0) - d2 ∈ F d2 := by
    simpa only [inv_one, one_smul, ← hd2] using hJF (d1 - u1 - (v1 - u0))
  have hm := hF d2 x (d1 - u1 - (v1 - u0) - d2) (-u) hw hu
  simp only [norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_neg_right,
    real_inner_self_eq_norm_sq, real_inner_comm] at hm ⊢
  linarith

#print axioms solution
