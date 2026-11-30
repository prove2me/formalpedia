-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Lift2.AvA.sum_char_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:15:17.040355+00:00
-- url     : https://prove2.me/submissions/5c414c5e-b2e7-4631-baf2-aaad1f4eb9a6

import Definitions.hex_d4.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_SmoothCol
import Definitions.hex_ce.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_KerOpen
import Definitions.hex_b8.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_SumCharEqZero
import Theorems.hex_2b.hex_dc.Thm_PositivityTheory_RgUd_Form_U_Lift2_AvA_sum_transl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped Topology
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2 PositivityTheory.RgUd.Form.U.Lift2.AvA
variable {G : Type*} [AddCommGroup G]
namespace PositivityTheory.RgUd.Form.U.Lift2.AvA
theorem _root_.solution (A H : AddSubgroup G) (hHA : H ≤ A) (T : Finset G)
    (hT : ∀ t ∈ T, t ∈ A) (hu : ∀ a ∈ A, ∃! t, t ∈ T ∧ a - t ∈ H)
    (χ : G → ℂ) (hχ : ∀ x y, χ (x + y) = χ x * χ y) (hH : ∀ h ∈ H, χ h = 1)
    (a : G) (ha : a ∈ A) (hne : χ a ≠ 1) : ∑ t ∈ T, χ t = 0 := by
  have h := sum_transl A H hHA T hT hu χ (fun x h hh => by rw [hχ, hH h hh, mul_one]) a ha
  simp_rw [hχ] at h
  rw [← Finset.sum_mul] at h
  have : (∑ t ∈ T, χ t) * (χ a - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  rcases mul_eq_zero.1 this with h1 | h1
  · exact h1
  · exact absurd (sub_eq_zero.1 h1) hne
end PositivityTheory.RgUd.Form.U.Lift2.AvA
