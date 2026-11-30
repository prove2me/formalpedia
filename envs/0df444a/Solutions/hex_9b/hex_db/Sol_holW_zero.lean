-- Prove2me | solution 1 for holW_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:49:38.644125+00:00
-- url     : https://prove2.me/submissions/44417b76-acc4-43ed-aa6b-244a41359b8e

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_cf.hex_4e.Thm_eqOn_of_linear_ode_Icc
public import Theorems.hex_ab.hex_ea.Thm_opODESol_spec

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (F : ℂ → ℂ) (k : ℝ)
variable {F}
theorem _root_.solution {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) : holW F k 0 θ = 1 := by
  have hC : coefAng F k 0 = fun _ => 0 := by
    funext θ
    unfold coefAng dAng
    norm_num
  have hspec := opODESol_spec (C := coefAng F k 0) (T := Icc 0 (2 * π))
    ⟨fun _ => 1, rfl, fun t _ => by
      rw [hC]
      change HasDerivWithinAt (fun _ : ℝ => (1 : L2N →L[ℂ] L2N))
        (0 : L2N →L[ℂ] L2N) (Icc 0 (2 * π)) t
      exact hasDerivWithinAt_const _ _ _⟩
  have := eqOn_of_linear_ode_Icc (C := coefAng F k 0) (by rw [hC]; exact continuousOn_const)
    hspec.2 (V := fun _ => 1) (fun t _ => by
      rw [hC]
      change HasDerivWithinAt (fun _ : ℝ => (1 : L2N →L[ℂ] L2N))
        (0 : L2N →L[ℂ] L2N) (Icc 0 (2 * π)) t
      exact hasDerivWithinAt_const _ _ _)
    hspec.1 hθ
  exact this
