-- Prove2me | solution 1 for diagSum_le_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:40:13.510422+00:00
-- url     : https://prove2.me/submissions/35412a47-13b4-420d-b6fd-fb2750988466

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution (A B : E →L[ℂ] E) {n : ℕ} (v : Fin n → E) :
    diagSum A v ≤ diagSum B v + ∑ i, ‖⟪v i, (A - B) (v i)⟫_ℂ‖ₑ := by
  unfold diagSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : RCLike.re ⟪v i, A (v i)⟫_ℂ =
      RCLike.re ⟪v i, B (v i)⟫_ℂ + RCLike.re ⟪v i, (A - B) (v i)⟫_ℂ := by
    simp
  have h2 : RCLike.re ⟪v i, (A - B) (v i)⟫_ℂ ≤ ‖⟪v i, (A - B) (v i)⟫_ℂ‖ :=
    RCLike.re_le_norm _
  calc ENNReal.ofReal (RCLike.re ⟪v i, A (v i)⟫_ℂ)
      ≤ ENNReal.ofReal (RCLike.re ⟪v i, B (v i)⟫_ℂ + ‖⟪v i, (A - B) (v i)⟫_ℂ‖) := by
        apply ENNReal.ofReal_le_ofReal; linarith
    _ ≤ ENNReal.ofReal (RCLike.re ⟪v i, B (v i)⟫_ℂ) + ENNReal.ofReal ‖⟪v i, (A - B) (v i)⟫_ℂ‖ :=
        ENNReal.ofReal_add_le
    _ = _ := by rw [ofReal_norm_eq_enorm]
