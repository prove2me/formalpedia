-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC.mul_upper_sub
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:23:39.110261+00:00
-- url     : https://prove2.me/submissions/88e52c64-d0d6-4679-a97f-2a6eaa4b0512

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
theorem _root_.solution {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A ∈ C2.UTset m) (x : G.UT m → ℂ) (q : G.UT m) :
    (A * G.upper x) q.1.1 q.1.2 - x q =
      ∑ l, if q.1.1 < l then A q.1.1 l * G.upper x l q.1.2 else 0  := by
  have hU : ∀ l, Formalism.FourierDecayAlt.G.upper x l q.1.2 =
      (1 : Matrix (Fin m) (Fin m) ℂ) l q.1.2 + Formalism.FourierDecayAlt.G.strictUpper x l q.1.2 := fun _ => rfl
  have hq : Formalism.FourierDecayAlt.G.upper x q.1.1 q.1.2 = x q := by
    rw [hU, Matrix.one_apply_ne q.2.ne, zero_add]
    unfold Formalism.FourierDecayAlt.G.strictUpper
    rw [Matrix.of_apply, dif_pos q.2]
  rw [Matrix.mul_apply]
  have split : ∀ l, A q.1.1 l * Formalism.FourierDecayAlt.G.upper x l q.1.2
      = (if q.1.1 < l then A q.1.1 l * Formalism.FourierDecayAlt.G.upper x l q.1.2 else 0)
        + (if l = q.1.1 then x q else 0) := by
    intro l
    rcases lt_trichotomy l q.1.1 with h | h | h
    · rw [if_neg (not_lt.2 h.le), if_neg h.ne, hA.1 _ _ h, zero_mul, add_zero]
    · subst h; rw [if_neg (lt_irrefl _), if_pos rfl, hA.2, one_mul, hq, zero_add]
    · rw [if_pos h, if_neg h.ne', add_zero]
  rw [Finset.sum_congr rfl (fun l _ => split l), Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ q.1.1,
    if_pos (Finset.mem_univ _), add_sub_cancel_right]

