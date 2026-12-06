-- Prove2me | solution 1 for MaxCompForest.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:56:29.570489+00:00
-- url     : https://prove2.me/submissions/c47d897b-cfc1-4a53-8c69-588c124bd439

import Mathlib
import Definitions.hex_06.hex_66.Def_MaxCompForest_condLoss
import Definitions.hex_28.hex_a9.Def_MaxCompForest_onLabels
namespace MaxCompForest
open Matrix
open scoped MatrixOrder

private lemma positiveTrace {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  obtain ⟨C,h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [h, trace_mul_cycle, trace_mul_cycle]
  simpa only [star_eq_conjTranspose] using (hB.mul_mul_conjTranspose_same C).trace_nonneg

theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (hK0 : K.PosSemidef) (hK1 : (1 - K).PosSemidef) (S : Finset ι)
    (hS : (onLabels K S).PosDef) :
    (∀ j, 0 ≤ condLoss K S j) ∧
      ∑ j, condLoss K S j = ((onLabels K S)⁻¹ * onLabels (K * K) S).trace ∧
      ((onLabels K S)⁻¹ * onLabels (K * K) S).trace ≤ S.card ∧
      (K * K = K → ((onLabels K S)⁻¹ * onLabels (K * K) S).trace = S.card) := by
  classical
  let R : Matrix ι S ℝ := fun j i => K j i
  let L : Matrix S ι ℝ := fun i j => K i j
  let A := onLabels K S
  have fac : L * R = onLabels (K*K) S := rfl
  have tr : (A⁻¹ * A).trace = ↑S.card := by
    rw [Matrix.nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp hS.isUnit), Matrix.trace_one, Fintype.card_coe]
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    have symm (i : S) : K j i = K i j := by simpa using hK0.isHermitian.apply i.val j
    simpa [condLoss,symm] using hS.inv.posSemidef.dotProduct_mulVec_nonneg (fun i : S => K i j)
  · change (R * (A⁻¹ * L)).trace = _
    rw [Matrix.trace_mul_comm,Matrix.mul_assoc,fac]
  · have h : Commute K (1-K) := (Commute.one_right K).sub_right (Commute.refl K)
    have ps := Matrix.nonneg_iff_posSemidef.mp (h.mul_nonneg hK0.nonneg hK1.nonneg)
    rw [mul_sub,mul_one] at ps
    have sub : (A-onLabels (K*K) S).PosSemidef := ps.submatrix (Subtype.val : S → ι)
    have diff := positiveTrace hS.inv.posSemidef sub
    rw [mul_sub,Matrix.trace_sub,tr] at diff
    exact sub_nonneg.mp diff
  · intro eq; rw [eq]; exact tr

end MaxCompForest
