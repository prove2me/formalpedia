-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Lift2.AvA.avg_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:14:47.601135+00:00
-- url     : https://prove2.me/submissions/acb61434-7599-4bfe-a8aa-9df999efe3da

import Definitions.hex_d4.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_SmoothCol
import Definitions.hex_ce.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_KerOpen
import Definitions.hex_b8.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_SumCharEqZero
import Theorems.hex_2b.hex_dc.Thm_PositivityTheory_RgUd_Form_U_Lift2_AvA_sum_transl
import Theorems.hex_e3.hex_aa.Thm_PositivityTheory_RgUd_Form_U_Lift2_AvA_card_ne_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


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
theorem _root_.solution {M : Type*} [AddCommGroup M] [Module ℂ M] (A H K : AddSubgroup G) (hHA : H ≤ A)
    (hKA : K ≤ A) (S R : Finset G)
    (hS : ∀ t ∈ S, t ∈ A) (huS : ∀ a ∈ A, ∃! t, t ∈ S ∧ a - t ∈ H)
    (hR : ∀ t ∈ R, t ∈ A) (huR : ∀ a ∈ A, ∃! t, t ∈ R ∧ a - t ∈ K)
    (f : G → M) (hfH : ∀ x, ∀ h ∈ H, f (x + h) = f x) (hfK : ∀ x, ∀ h ∈ K, f (x + h) = f x) :
    ((S.card : ℂ)⁻¹) • ∑ t ∈ S, f t = ((R.card : ℂ)⁻¹) • ∑ t ∈ R, f t := by
  have e1 : ∑ r ∈ R, ∑ t ∈ S, f (t + r) = (R.card : ℂ) • ∑ t ∈ S, f t := by
    rw [Finset.sum_congr rfl (fun r hr => sum_transl A H hHA S hS huS f hfH r (hR r hr))]
    rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have e2 : ∑ t ∈ S, ∑ r ∈ R, f (r + t) = (S.card : ℂ) • ∑ t ∈ R, f t := by
    rw [Finset.sum_congr rfl (fun t ht => sum_transl A K hKA R hR huR f hfK t (hS t ht))]
    rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have key : (R.card : ℂ) • ∑ t ∈ S, f t = (S.card : ℂ) • ∑ t ∈ R, f t := by
    rw [← e1, ← e2, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [add_comm]
  have hSp := card_ne_zero A H S huS
  have hRp := card_ne_zero A K R huR
  have hX : (∑ t ∈ S, f t) = (R.card : ℂ)⁻¹ • ((S.card : ℂ) • ∑ t ∈ R, f t) := by
    rw [← key, smul_smul, inv_mul_cancel₀ hRp, one_smul]
  rw [hX, smul_smul, smul_smul, mul_comm ((S.card : ℂ)⁻¹) ((R.card : ℂ)⁻¹), mul_assoc,
    inv_mul_cancel₀ hSp, mul_one]
end PositivityTheory.RgUd.Form.U.Lift2.AvA
