-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FrameContr.frame_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:32:37.999671+00:00
-- url     : https://prove2.me/submissions/d073ab9e-5e2a-49fd-a2ed-d230cb59e8eb

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FrameContr
namespace GlobalTheory.TorsionForm.FrameContr
theorem _root_.solution {g : ℕ} (n : ℕ) (D : Matrix (Fin g) (Fin g) ℂ) (hD : IsUnit D) (d : Fin g)
    (i : Fin (n + n + g)) :
    ∑ a, star (D d a) * fibMat n (D⁻¹)ᴴ i (dzb n a) = if dzb n d = i then 1 else 0 := by
  have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  refine Fin.addCases (fun j => ?_) (fun c => ?_) i
  · have hne : dzb n d ≠ Fin.castAdd g j := by
      intro h; have := congrArg Fin.val h; simp [dzb] at this; omega
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [fibMat, dzb, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd]
  · have hmul : (D * D⁻¹) d c = (1 : Matrix (Fin g) (Fin g) ℂ) d c := by rw [Matrix.mul_nonsing_inv D hdet]
    rw [Matrix.mul_apply] at hmul
    have e : ∑ a, star (D d a) * fibMat n (D⁻¹)ᴴ (Fin.natAdd (n + n) c) (dzb n a) =
        star (∑ a, D d a * D⁻¹ a c) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [fibMat, dzb, Matrix.reindex_apply, finSumFinEquiv_symm_apply_natAdd, mul_comm]
    rw [e, hmul]
    by_cases hdc : d = c
    · subst hdc; simp [dzb]
    · have : dzb n d ≠ Fin.natAdd (n + n) c := by
        intro h; apply hdc; have := congrArg Fin.val h; simp [dzb] at this; exact Fin.ext this
      simp [Matrix.one_apply_ne hdc, this]
end GlobalTheory.TorsionForm.FrameContr
