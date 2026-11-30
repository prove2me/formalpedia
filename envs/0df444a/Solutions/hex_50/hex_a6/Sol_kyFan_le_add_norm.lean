-- Prove2me | solution 1 for kyFan_le_add_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:20.152132+00:00
-- url     : https://prove2.me/submissions/d1d77b19-0209-498e-814c-edfd51727bb9

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_b1.hex_4a.Thm_diagSum_le_add

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution (m : ℕ) (A B : E →L[ℂ] E) :
    kyFan m A ≤ kyFan m B + ENNReal.ofReal (m * ‖A - B‖) := by
  refine iSup_le fun n => iSup_le fun hn => iSup_le fun v => iSup_le fun hv => ?_
  refine (diagSum_le_add A B v).trans (add_le_add ?_ ?_)
  · exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le v (le_iSup_of_le hv le_rfl)))
  · calc ∑ i, ‖⟪v i, (A - B) (v i)⟫_ℂ‖ₑ ≤ ∑ _i : Fin n, ENNReal.ofReal ‖A - B‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← ofReal_norm_eq_enorm]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖⟪v i, (A - B) (v i)⟫_ℂ‖ ≤ ‖v i‖ * ‖(A - B) (v i)‖ := norm_inner_le_norm _ _
            _ ≤ ‖v i‖ * (‖A - B‖ * ‖v i‖) := by gcongr; exact (A - B).le_opNorm _
            _ = ‖A - B‖ := by rw [hv.1 i]; ring
      _ = ENNReal.ofReal (n * ‖A - B‖) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (m * ‖A - B‖) := ENNReal.ofReal_le_ofReal (by gcongr)
