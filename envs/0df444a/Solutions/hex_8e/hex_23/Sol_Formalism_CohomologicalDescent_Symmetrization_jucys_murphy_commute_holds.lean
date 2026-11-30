-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.jucys_murphy_commute_holds
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:48:36.327879+00:00
-- url     : https://prove2.me/submissions/8a99c77f-8c50-45f5-8a01-9b14eab39aa4

import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization

namespace Aux
section ring
variable {A R : Type*} [Ring A] [Fintype R] [DecidableEq R]
variable (ε : ℕ → R → R → A) (H1 : ∀ j, GlRel (ε j))
  (H2 : ∀ i j, i ≠ j → ∀ a b c d, Commute (ε i a b) (ε j c d))
include H1 H2

theorem pair (i j : ℕ) (hij : i ≠ j) (c d : R) : Commute (positionTransposition ε i j) (ε i c d + ε j c d) := by
  have br : ∀ n a b c d, ε n a b * ε n c d = ε n c d * ε n a b
      + ((if b = c then ε n a d else 0) - (if d = a then ε n c b else 0)) := by
    intro n a b c d
    rw [← H1 n a b c d]; abel
  have term : ∀ b b', ε i b b' * ε j b' b * (ε i c d + ε j c d)
      = (ε i c d + ε j c d) * (ε i b b' * ε j b' b)
        + (((if b' = c then ε i b d * ε j b' b else 0) - (if d = b then ε i c b' * ε j b' b else 0))
          + ((if b = c then ε i b b' * ε j b' d else 0) - (if d = b' then ε i b b' * ε j c b else 0))) := by
    intro b b'
    have e1 : ε i b b' * ε j b' b * ε i c d = ε i c d * (ε i b b' * ε j b' b)
        + (((if b' = c then ε i b d * ε j b' b else 0) - (if d = b then ε i c b' * ε j b' b else 0))) := by
      rw [mul_assoc, ← (H2 i j hij c d b' b).eq, ← mul_assoc, br i, add_mul, sub_mul, ite_mul, ite_mul, zero_mul,
        mul_assoc]
    have e2 : ε i b b' * ε j b' b * ε j c d = ε j c d * (ε i b b' * ε j b' b)
        + ((if b = c then ε i b b' * ε j b' d else 0) - (if d = b' then ε i b b' * ε j c b else 0)) := by
      rw [mul_assoc, br j, mul_add, mul_sub, mul_ite, mul_ite, mul_zero, ← mul_assoc,
        (H2 i j hij b b' c d).eq, mul_assoc]
    rw [mul_add, e1, e2, add_mul]; abel
  unfold Commute SemiconjBy positionTransposition
  rw [Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, term, Finset.sum_add_distrib]
  rw [add_eq_left]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  abel

omit H1 H2 [DecidableEq R] in
theorem comm_ext (H2' : ∀ i j, i ≠ j → ∀ a b c d : R, Commute (ε i a b) (ε j c d)) (i j l : ℕ) (hli : l ≠ i)
    (hlj : l ≠ j) (c d : R) : Commute (positionTransposition ε i j) (ε l c d) := by
  unfold positionTransposition
  refine Commute.sum_left _ _ _ (fun b _ => Commute.sum_left _ _ _ (fun b' _ => ?_))
  exact (H2' i l hli.symm _ _ _ _).mul_left (H2' j l hlj.symm _ _ _ _)

theorem shared (i j l : ℕ) (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    Commute (positionTransposition ε i j) (positionTransposition ε i l + positionTransposition ε j l) := by
  have e : positionTransposition ε i l + positionTransposition ε j l
      = ∑ a, ∑ a', (ε i a a' + ε j a a') * ε l a' a := by
    unfold positionTransposition
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a' _ => (add_mul _ _ _).symm)
  rw [e]
  refine Commute.sum_right _ _ _ (fun a _ => Commute.sum_right _ _ _ (fun a' _ => ?_))
  exact (pair ε H1 H2 i j hij a a').mul_right (comm_ext ε H2 i j l hli hlj a' a)

theorem disj (a b l m : ℕ) (h1 : l ≠ a) (h2 : l ≠ b) (h3 : m ≠ a) (h4 : m ≠ b) :
    Commute (positionTransposition ε a b) (positionTransposition ε l m) := by
  conv => arg 2; unfold positionTransposition
  refine Commute.sum_right _ _ _ (fun c _ => Commute.sum_right _ _ _ (fun c' _ => ?_))
  exact (comm_ext ε H2 a b l h1 h2 _ _).mul_right (comm_ext ε H2 a b m h3 h4 _ _)

theorem jm (i j : ℕ) (hij : i < j) : Commute (∑ a ∈ Finset.range i, positionTransposition ε a i)
    (∑ a ∈ Finset.range j, positionTransposition ε a j) := by
  refine Commute.sum_left _ _ _ (fun a ha => ?_)
  have hai : a < i := Finset.mem_range.1 ha
  have hia : i ∈ (Finset.range j).erase a := Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 hij⟩
  have haj : a ∈ Finset.range j := Finset.mem_range.2 (by omega)
  rw [← Finset.add_sum_erase _ _ haj, ← Finset.add_sum_erase _ _ hia, ← add_assoc]
  refine Commute.add_right (shared ε H1 H2 a i j (by omega) (by omega) (by omega)) ?_
  refine Commute.sum_right _ _ _ (fun l hl => ?_)
  obtain ⟨hli, hl'⟩ := Finset.mem_erase.1 hl
  obtain ⟨hla, hlj⟩ := Finset.mem_erase.1 hl'
  have := Finset.mem_range.1 hlj
  exact disj ε H1 H2 a i l j hla hli (by omega) (by omega)
end ring
end Aux
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution : JMCommAbstract  := by
  intro A R _ _ _ ε H1 H2
  have pt : ∀ a j : ℕ, (∑ b, ∑ b', ε a b b' * ε j b' b) = positionTransposition ε a j := fun _ _ => rfl
  simp only [pt]
  refine ⟨fun i j => ?_, fun j m c d hjm => ?_⟩
  · rcases lt_trichotomy i j with h | h | h
    · exact Aux.jm ε H1 H2 i j h
    · subst h; exact Commute.refl _
    · exact (Aux.jm ε H1 H2 j i h).symm
  · refine Commute.sum_left _ _ _ (fun a ha => ?_)
    have haj : a < j := Finset.mem_range.1 ha
    have ha' : a ∈ Finset.range m := Finset.mem_range.2 (by omega)
    have hj' : j ∈ (Finset.range m).erase a := Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 hjm⟩
    rw [← Finset.add_sum_erase _ _ ha', ← Finset.add_sum_erase _ _ hj', ← add_assoc]
    refine Commute.add_right (Aux.pair ε H1 H2 a j (by omega) c d) ?_
    refine Commute.sum_right _ _ _ (fun l hl => ?_)
    obtain ⟨hlj, hl'⟩ := Finset.mem_erase.1 hl
    obtain ⟨hla, _⟩ := Finset.mem_erase.1 hl'
    exact Aux.comm_ext ε H2 a j l hla hlj c d

