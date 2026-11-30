-- Prove2me | solution 1 for clm_apply_eq_re_im
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T17:58:05.911994+00:00
-- url     : https://prove2.me/submissions/eae01f67-657e-410e-bf23-1122ed488a26

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace

theorem solution (T : ℂ →L[ℝ] ℝ) (v : ℂ) : T v = v.re * T 1 + v.im * T Complex.I := by
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
