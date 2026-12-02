-- Prove2me | solution 1 for APSCounting893.Main.field_symbolic_auxiliary_resultant_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T07:49:23.21672+00:00
-- url     : https://prove2.me/submissions/1c6f9b68-bd24-46c0-a6c1-cbcf88aa69b5

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
import Theorems.hex_e3.hex_be.Thm_APSCounting893_Main_auxiliary_resultant_nonzero_any_field
import Theorems.hex_bd.hex_a1.Thm_APSCounting893_Main_field_symbolic_auxiliary_resultant_specialization
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.FieldGeometry
open MvPolynomial
lemma coefficient_map_totalDegree_le {R S sigma : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial sigma R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro e he
  exact MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset f p he)

lemma affineLineEquations_degree_bound
    {K : Type} [Field K] (F : ReducedMap K) (c alpha : Affine K F.n)
    (i : Fin ((F.n+1)+F.n)) :
    (affineLineEquations F.toRawMap c alpha i).totalDegree ≤ F.d := by
  classical
  have hd : 1 ≤ F.d := by have := F.degree_ge_two; omega
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [affineLineEquations, Fin.addCases_left]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · simpa only [totalDegree_X] using hd
    · apply (totalDegree_rename_le _ _).trans
      apply (coefficient_map_totalDegree_le
        (Polynomial.C : K →+* Polynomial K) (F.F j)).trans
      exact F.degree_bound j
  · simp only [affineLineEquations, Fin.addCases_right]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_sub _ _).trans
      apply max_le
      · simpa only [totalDegree_X] using hd
      · apply (totalDegree_mul _ _).trans
        simpa only [totalDegree_C, totalDegree_X, zero_add] using hd
    · simpa only [totalDegree_C] using Nat.zero_le F.d
end APSCounting893.Main.FieldGeometry
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma auxiliaryEquation_uniform_degree_bound
    {K : Type} [Field K] {n : ℕ} (F : Fin (n+1) → MvPolynomial (Fin n) K)
    (c alpha : Fin n → K) (D : ℕ) (hD : 1 ≤ D)
    (hF : ∀ j,(F j).totalDegree ≤ D) (i : Fin (n+(n+1))) :
    (auxiliaryEquation F c alpha i).totalDegree ≤ D := by
  classical
  unfold auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.addCases_left]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · simpa only [totalDegree_X] using hD
    · exact (totalDegree_rename_le _ _).trans
        ((FieldGeometry.coefficient_map_totalDegree_le _ _).trans (hF j))
  · simp only [Fin.addCases_right]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_sub _ _).trans
      apply max_le
      · simpa only [totalDegree_X] using hD
      · apply (totalDegree_mul _ _).trans
        simpa only [totalDegree_C,totalDegree_X,zero_add] using hD
    · simpa only [totalDegree_C] using Nat.zero_le D
lemma field_symbolic_auxiliary_resultant_nonzero_proof
    (K : Type) [Field K] {n : ℕ} (F : Fin (n+1) → MvPolynomial (Fin n) K)
    (D : ℕ) (hD : 1 ≤ D) (hF : ∀ j,(F j).totalDegree ≤ D) :
    fieldSymbolicAuxiliaryResultant F (fun _ => D) ≠ 0 := by
  intro hz
  have hNonzero := auxiliary_resultant_nonzero_any_field K F (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => D)
    (fun i => ⟨by omega,auxiliaryEquation_uniform_degree_bound F _ _ D hD hF i⟩)
  apply hNonzero
  have hSpecialize := field_symbolic_auxiliary_resultant_specialization (RingHom.id K)
    F (fun _ => D) (fun _ => 0)
  rw [hz,map_zero] at hSpecialize
  simpa only [MvPolynomial.map_id] using hSpecialize.symm
end APSCounting893.Main
end Component_1

open APSCounting893.Main
theorem solution
    (K : Type) [Field K] {n : ℕ} (F : Fin (n+1) → MvPolynomial (Fin n) K)
    (D : ℕ) (hD : 1 ≤ D) (hF : ∀ j,(F j).totalDegree ≤ D) :
    fieldSymbolicAuxiliaryResultant F (fun _ => D) ≠ 0 := by
  exact field_symbolic_auxiliary_resultant_nonzero_proof K F D hD hF

