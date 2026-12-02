-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.commute_Tm_qminor
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:14:57.165685+00:00
-- url     : https://prove2.me/submissions/794dc245-c14c-4f92-8687-527a4b65af20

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
variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (E : Fin n → Fin n → A)
variable {E}
theorem _root_.solution (hE : GlRel E) (u w : ℂ) {p : Fin n} {t : ℕ} {a b : Fin t → Fin n}
    (ha : ∀ i, a i ≠ p) (hb : ∀ j, b j ≠ p) : Commute (Tm E u p p) (qminor E a b w)  := by
  have hs : ∀ (c : ℂ) (x : A), Commute (algebraMap ℂ A c) x := fun c x => Algebra.commutes c x
  have hEc : ∀ i j : Fin n, i ≠ p → j ≠ p → Commute (E p p) (E i j) := by
    intro i j hi hj
    have h := hE p p i j
    have h1 : ¬ p = i := fun h' => hi h'.symm
    have h2 : ¬ j = p := hj
    simp only [h1, h2, if_false, sub_self] at h
    exact sub_eq_zero.mp h
  have hT : ∀ (w : ℂ) (i j : Fin n), i ≠ p → j ≠ p → Commute (Tm E u p p) (Tm E w i j) := by
    intro w i j hi hj
    have hX1 : Commute (algebraMap ℂ A u) (Tm E w i j) := hs u _
    have hX2 : Commute (E p p) (Tm E w i j) := by
      unfold Tm
      refine Commute.add_right ?_ (hEc i j hi hj)
      split_ifs
      · exact (hs w _).symm
      · exact Commute.zero_right _
    have hTm : Tm E u p p = algebraMap ℂ A u + E p p := by simp [Tm]
    rw [hTm]
    exact hX1.add_left hX2
  unfold qminor
  refine Commute.sum_right _ _ _ (fun σ _ => ?_)
  refine Commute.mul_right ((Int.cast_commute _ _).symm) ?_
  refine Commute.list_prod_right _ _ (fun x hx => ?_)
  simp only [List.mem_ofFn] at hx
  obtain ⟨k, rfl⟩ := hx
  exact hT _ _ _ (ha _) (hb _)

