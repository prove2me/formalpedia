-- Prove2me | solution 1 for APSCounting893.Main.field_reduced_aps_sampling_success
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T08:07:40.561203+00:00
-- url     : https://prove2.me/submissions/dbcade8b-7dfa-489b-a57e-0d625c321b87

import Theorems.hex_86.hex_aa.Thm_APSCounting893_Main_any_field_nested_trailing_grid_success_probability
import Theorems.hex_81.hex_45.Thm_APSCounting893_Main_field_symbolic_auxiliary_resultant_degree
import Theorems.hex_55.hex_07.Thm_APSCounting893_Main_field_symbolic_auxiliary_resultant_nonzero
import Theorems.hex_bd.hex_a1.Thm_APSCounting893_Main_field_symbolic_auxiliary_resultant_specialization
import Theorems.hex_b6.hex_fd.Thm_APSCounting893_Main_field_symbolic_resultant_criterion
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma field_reduced_aps_sampling_success_proof
    (K : Type) [Field K] [Countable K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (D : ℕ)
    (hn : 0 < n) (hD : 2 ≤ D) (hF : ∀ i,(F i).totalDegree ≤ D)
    (hDim : RSCapacity.algDim (imageClosure (fun j =>
      MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (F j))) =
        ((n : ℕ∞) : WithBot ℕ∞))
    (B : Finset K) (hB : B.Nonempty)
    (hSize : 48 * ((n+(n+1))+1) * (2*(n+(n+1))+1) * D^(n+(n+1)) ≤ B.card) :
    (Set.ncard {theta : Fin (n+n+(n+1)) → {q // q ∈ B} |
      ((MvPolynomial.eval (fun _ : Fin 4 => (0 : K))
        (nestedTrailing [0,1,2]
          (auxiliaryResultant F
            (fun i => (theta ((i.castAdd n).castAdd (n+1))).val)
            (fun i => (theta ((i.natAdd n).castAdd (n+1))).val)
            (fun i => (theta (i.natAdd (n+n))).val) (fun _ => D)))) = 0 ↔
        (0 : Affine (AlgebraicClosure K) (n+1)) ∈ imageClosure
          (fun j => MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (F j)))} : ℝ) /
      (Fintype.card (Fin (n+n+(n+1)) → {q // q ∈ B}) : ℝ) ≥ (11:ℝ)/12 := by
  classical
  let N := n+(n+1)
  let s := n+n+(n+1)
  let dStar := (N+1)*(2*N+1)*D^N
  let R := fieldSymbolicAuxiliaryResultant F (fun _ => D)
  have hR : R ≠ 0 := field_symbolic_auxiliary_resultant_nonzero K F D (by omega) hF
  have hDegree : R.totalDegree ≤ dStar :=
    field_symbolic_auxiliary_resultant_degree K F (fun _ => D) D hD (fun _ => by omega)
      (fun _ => le_rfl)
  have hCriterion := field_symbolic_resultant_criterion K F D hn hD hF hDim
  have hProb := any_field_nested_trailing_grid_success_probability K s 3 dStar R hR hDegree B hB
  have hOrder : List.ofFn (fun i : Fin 3 => i.castSucc) = ([0,1,2] : List (Fin 4)) := by
    simp only [List.ofFn_succ,List.ofFn_zero]
    rfl
  have hSample (theta : Fin s → {q // q ∈ B}) :
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id K))
        (Fin.addCases (fun i => MvPolynomial.C ((theta i).val)) MvPolynomial.X) R =
      auxiliaryResultant F
        (fun i => (theta ((i.castAdd n).castAdd (n+1))).val)
        (fun i => (theta ((i.natAdd n).castAdd (n+1))).val)
        (fun i => (theta (i.natAdd (n+n))).val) (fun _ => D) := by
    have h := field_symbolic_auxiliary_resultant_specialization (RingHom.id K) F
      (fun _ => D) (fun i => (theta i).val)
    simpa only [R,MvPolynomial.map_id] using h
  change _ ↔ MvPolynomial.eval₂Hom MvPolynomial.C
    (Fin.addCases MvPolynomial.X (fun _ : Fin 4 => 0))
    (nestedTrailing (List.ofFn (fun i : Fin 3 => i.castSucc.natAdd s)) R) = 0 at hCriterion
  dsimp only at hProb
  simp only [hOrder,hSample,←hCriterion] at hProb
  apply le_trans ?_ hProb
  have hCard : (0:ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  have hBound : (48:ℝ)*dStar ≤ B.card := by
    exact_mod_cast (show 48*dStar ≤ B.card by simpa only [dStar,N,Nat.mul_assoc] using hSize)
  have hRatio : ((3+1)*dStar : ℕ) / (B.card : ℝ) ≤ (1:ℝ)/12 := by
    apply (div_le_iff₀ hCard).mpr
    push_cast
    nlinarith
  linarith
end APSCounting893.Main
end Component_0

open APSCounting893.Main
theorem solution
    (K : Type) [Field K] [Countable K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (D : ℕ)
    (hn : 0 < n) (hD : 2 ≤ D) (hF : ∀ i,(F i).totalDegree ≤ D)
    (hDim : RSCapacity.algDim (imageClosure (fun j =>
      MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (F j))) =
        ((n : ℕ∞) : WithBot ℕ∞))
    (B : Finset K) (hB : B.Nonempty)
    (hSize : 48 * ((n+(n+1))+1) * (2*(n+(n+1))+1) * D^(n+(n+1)) ≤ B.card) :
    (Set.ncard {theta : Fin (n+n+(n+1)) → {q // q ∈ B} |
      ((MvPolynomial.eval (fun _ : Fin 4 => (0 : K))
        (nestedTrailing [0,1,2]
          (auxiliaryResultant F
            (fun i => (theta ((i.castAdd n).castAdd (n+1))).val)
            (fun i => (theta ((i.natAdd n).castAdd (n+1))).val)
            (fun i => (theta (i.natAdd (n+n))).val) (fun _ => D)))) = 0 ↔
        (0 : Affine (AlgebraicClosure K) (n+1)) ∈ imageClosure
          (fun j => MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (F j)))} : ℝ) /
      (Fintype.card (Fin (n+n+(n+1)) → {q // q ∈ B}) : ℝ) ≥ (11:ℝ)/12 := by
  exact field_reduced_aps_sampling_success_proof K F D hn hD hF hDim B hB hSize

