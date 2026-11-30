-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.quadruple_sum_delta_collapse
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:23:38.574072+00:00
-- url     : https://prove2.me/submissions/9092fbf3-c67b-400f-ba55-baa48c37f08f

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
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
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
theorem _root_.solution {X : Type*} [AddCommMonoid X] {n : ℕ} (F : Fin n → Fin n → Fin n → Fin n → X) (a b c d : Fin n) :
    (∑ i, ∑ i', ∑ j, ∑ j', if i = a ∧ i' = b ∧ j = c ∧ j' = d then F i i' j j' else 0) = F a b c d  := by
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b, Finset.sum_eq_single c, Finset.sum_eq_single d]
  · rw [if_pos ⟨rfl, rfl, rfl, rfl⟩]
  · intro x _ hx; exact if_neg (fun h => hx h.2.2.2)
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro x _ hx; exact Finset.sum_eq_zero (fun y _ => if_neg (fun h => hx h.2.2.1))
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro x _ hx; exact Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero (fun w _ => if_neg (fun h => hx h.2.1)))
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro x _ hx
    exact Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero (fun w _ => Finset.sum_eq_zero (fun v _ => if_neg (fun h => hx h.1))))
  · exact fun h => absurd (Finset.mem_univ _) h

