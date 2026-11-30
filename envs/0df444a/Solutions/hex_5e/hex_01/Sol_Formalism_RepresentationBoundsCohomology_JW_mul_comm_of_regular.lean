-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JW.mul_comm_of_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:35:11.489121+00:00
-- url     : https://prove2.me/submissions/28dee11c-7130-4791-bd00-22694f00513d

import Definitions.hex_8c.hex_0d.Def_Formalism_WachLatticeTwists_DenseTopActions_Statement
import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JW
open Matrix Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.JW
theorem _root_.solution {R : Type} [CommRing R] {r : ℕ} (Cm P : Matrix (Fin r) (Fin r) R) (c : R)
    (hc : ∀ a, c * a = 0 → a = 0) (h : Cm * P = c • (1 : Matrix (Fin r) (Fin r) R)) :
    P * Cm = c • (1 : Matrix (Fin r) (Fin r) R) := by
  have hdet : Cm.det * P.det = c ^ r := by
    rw [← Matrix.det_mul, h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hE : (P * Cm - c • (1 : Matrix (Fin r) (Fin r) R)) * P = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, sub_self]
  have hE2 : P.det • (P * Cm - c • (1 : Matrix (Fin r) (Fin r) R)) = 0 := by
    have := congrArg (fun M => M * P.adjugate) hE
    simp only [Matrix.zero_mul, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one] at this
    exact this
  have hE3 : (c ^ r) • (P * Cm - c • (1 : Matrix (Fin r) (Fin r) R)) = 0 := by
    rw [← hdet, mul_smul, hE2, smul_zero]
  have hpow : ∀ (n : ℕ) (a : R), c ^ n * a = 0 → a = 0 := by
    intro n
    induction n with
    | zero => intro a ha; simpa using ha
    | succ n ih => intro a ha; exact hc a (ih _ (by rw [← mul_assoc, ← pow_succ]; exact ha))
  have : P * Cm - c • (1 : Matrix (Fin r) (Fin r) R) = 0 := by
    ext i j
    have := congrFun (congrFun hE3 i) j
    exact hpow r _ (by simpa using this)
  exact sub_eq_zero.mp this
end Formalism.RepresentationBoundsCohomology.JW
