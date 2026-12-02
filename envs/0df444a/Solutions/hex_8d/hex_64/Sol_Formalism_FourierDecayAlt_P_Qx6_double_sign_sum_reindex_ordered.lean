-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.double_sign_sum_reindex_ordered
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:46:00.734757+00:00
-- url     : https://prove2.me/submissions/f367216d-769a-4b6a-a5ec-9b7ecdfb5070

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section

theorem pair_split_aux {m : ℕ} {N : Type*} [AddCommGroup N] (G : Fin m → Fin m → N) :
    (∑ w, ∑ w', if w ≠ w' then G w w' else 0) = ∑ i, ∑ i', if i < i' then G i i' + G i' i else 0 := by
  have h1 : (∑ w, ∑ w', if w ≠ w' then G w w' else 0) =
      (∑ w, ∑ w', if w < w' then G w w' else 0) + (∑ w, ∑ w', if w' < w then G w w' else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rcases lt_trichotomy w w' with h | h | h
    · simp [h, h.ne, not_lt_of_gt h]
    · subst h; simp
    · simp [h, h.ne', not_lt_of_gt h]
  rw [h1, Finset.sum_comm (f := fun w w' => if w' < w then G w w' else 0)]
  simp only [← Finset.sum_add_distrib, ← apply_ite]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
  split_ifs <;> simp
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.FourierDecayAlt.Q
theorem _root_.solution {R M : Type*} [CommRing R] [AddCommGroup M] {m : ℕ} (β β' a a' : Fin m → R)
    (Λ : Fin m → Fin m → Fin m → Fin m → R →+ M) :
    (∑ w, ∑ w', ∑ x, ∑ x', if w ≠ w' ∧ x ≠ x' then Λ (min w w') (max w w') (min x x') (max x x')
        (((sg2 w w' * sg2 x x' : ℤ) : R) * (β w * β' w' * (a x * a' x'))) else 0) =
      ∑ i, ∑ i', ∑ j, ∑ j', if i < i' ∧ j < j' then Λ i i' j j'
        ((-1) ^ (i.val + i'.val + j.val + j'.val) * (β i * β' i' - β i' * β' i) * (a j * a' j' - a j' * a' j))
        else 0  := by
  have hA : ∀ (T : Fin m → Fin m → Fin m → Fin m → M),
      (∑ w, ∑ w', ∑ x, ∑ x', if w ≠ w' ∧ x ≠ x' then T w w' x x' else 0) =
      ∑ i, ∑ i', ∑ j, ∑ j', if i < i' ∧ j < j' then
        (T i i' j j' + T i i' j' j + T i' i j j' + T i' i j' j) else 0 := by
    intro T
    have e1 : (∑ w, ∑ w', ∑ x, ∑ x', if w ≠ w' ∧ x ≠ x' then T w w' x x' else 0) =
        ∑ w, ∑ w', if w ≠ w' then (∑ x, ∑ x', if x ≠ x' then T w w' x x' else 0) else 0 := by
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
      by_cases h : w ≠ w' <;> simp [h]
    rw [e1, pair_split_aux]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    by_cases h : i < i'
    · simp only [h, if_true]
      rw [pair_split_aux, pair_split_aux, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j' _ => ?_
      by_cases hj : j < j' <;> simp [hj, add_assoc, add_left_comm, add_comm]
    · simp [h]
  rw [hA]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  by_cases h : i < i' ∧ j < j'
  · obtain ⟨h1, h2⟩ := h
    simp only [h1, h2, and_self, if_true]
    have e1 : min i i' = i := min_eq_left h1.le
    have e2 : max i i' = i' := max_eq_right h1.le
    have e3 : min j j' = j := min_eq_left h2.le
    have e4 : max j j' = j' := max_eq_right h2.le
    have e1' : min i' i = i := min_eq_right h1.le
    have e2' : max i' i = i' := max_eq_left h1.le
    have e3' : min j' j = j := min_eq_right h2.le
    have e4' : max j' j = j' := max_eq_left h2.le
    have h1v : i.val < i'.val := h1
    have h2v : j.val < j'.val := h2
    have n1v : ¬ i'.val < i.val := by omega
    have n2v : ¬ j'.val < j.val := by omega
    have n1 : ¬ i' < i := not_lt_of_gt h1
    have n2 : ¬ j' < j := not_lt_of_gt h2
    simp only [e1, e2, e3, e4, e1', e2', e3', e4', sg2, n1, n2, if_false, if_true, h1, h2, h1v, h2v, n1v, n2v] at *
    rw [← map_add, ← map_add, ← map_add]
    congr 1
    push_cast
    ring
  · simp [h]

