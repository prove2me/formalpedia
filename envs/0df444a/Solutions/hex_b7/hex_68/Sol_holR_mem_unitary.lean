-- Prove2me | solution 1 for holR_mem_unitary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:58:43.885285+00:00
-- url     : https://prove2.me/submissions/c73c7e84-0d78-42bf-a7a0-66e8a3bcfc59

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_96.hex_16.Thm_unitary_of_linear_ode_Icc
public import Theorems.hex_da.hex_ba.Thm_star_coefRad
public import Theorems.hex_6b.hex_c7.Thm_continuousOn_coefRad
public import Theorems.hex_c7.hex_76.Thm_holR_spec

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (F : ℂ → ℂ) (k : ℝ)
variable {F}
theorem _root_.solution {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hseg : ∀ r ∈ Ico (0 : ℝ) 1, (r : ℂ) ∈ U) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    holR F k r ∈ unitary (L2N →L[ℂ] L2N) := by
  obtain ⟨h0, hd⟩ := holR_spec k hU hF hseg
  have hsub : Icc 0 r ⊆ Ico (0 : ℝ) 1 := Icc_subset_Ico_right hr.2
  exact unitary_of_linear_ode_Icc ((continuousOn_coefRad k hU hF hseg).mono hsub)
    (fun t _ => star_coefRad F k t) h0
    (fun t ht => (hd t (hsub ht)).mono hsub) r ⟨hr.1, le_rfl⟩
