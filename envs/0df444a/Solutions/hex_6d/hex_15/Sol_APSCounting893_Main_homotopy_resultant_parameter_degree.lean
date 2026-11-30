-- Prove2me | solution 1 for APSCounting893.Main.homotopy_resultant_parameter_degree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T23:34:05.986785+00:00
-- url     : https://prove2.me/submissions/759ade4a-2803-41a6-ae82-8f6816aa58a2

import Mathlib.RingTheory.Polynomial.Basic
import Theorems.hex_39.hex_8d.Thm_APSCounting893_Main_normalized_resultant_foundation
import Theorems.hex_df.hex_df.Thm_ResultantVNP_lemma_2_2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def universalResultantSystem : ResultantVNP.ResultantSystem where
  res:=universalResultant
  spec:=by
    intro n d hn hd
    cases n with
    | zero => omega
    | succ n => exact Classical.epsilon_spec (normalized_resultant_foundation d hd).1

lemma universalResultant_homogeneous {n : ℕ} (d : Fin (n+1) → ℕ) (hd : ∀ i,0 < d i) :
    (universalResultant d).IsHomogeneous (∑ i,∏ j ∈ Finset.univ.erase i,d j) :=
  (ResultantVNP.lemma_2_2 universalResultantSystem (by omega) d hd).2.2.1

lemma universalResultant_totalDegree_le {n : ℕ} (d : Fin (n+1) → ℕ) (hd : ∀ i,0 < d i) :
    (universalResultant d).totalDegree ≤ ∑ i,∏ j ∈ Finset.univ.erase i,d j := by
  have hh:=universalResultant_homogeneous d hd
  exact hh.totalDegree_le

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma homotopy_coefficient_parameter_degree {R σ : Type} [CommRing R]
    (G F : MvPolynomial σ R) (e : σ →₀ ℕ) :
    (((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C G+
      MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C F).coeff e).natDegree ≤ 1 := by
  have hOne : (1-MvPolynomial.C (Polynomial.X : Polynomial R) : MvPolynomial σ (Polynomial R))=
      MvPolynomial.C (1-Polynomial.X) := by simp
  rw [hOne,MvPolynomial.coeff_add,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map,
    MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map]
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · apply Polynomial.natDegree_mul_le.trans
    simp only [Polynomial.natDegree_C,add_zero]
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp only [Polynomial.natDegree_one,zero_le, max_eq_right];exact Polynomial.natDegree_X_le)
  · apply Polynomial.natDegree_mul_le.trans
    simp only [Polynomial.natDegree_C,add_zero]
    exact Polynomial.natDegree_X_le

lemma homotopy_resultant_parameter_degree_proof {R : Type} [CommRing R] {n : ℕ}
    (d : Fin (n+1) → ℕ) (hd : ∀ i,0 < d i)
    (G F : Fin (n+1) → MvPolynomial (Fin (n+1)) R) :
    (homogeneousResultant d (fun i=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))).natDegree ≤
      ∑ i,∏ j∈Finset.univ.erase i,d j := by
  let P:=MvPolynomial.map (Int.castRingHom R) (universalResultant d)
  let v : ResultantVNP.CoeffVar d → Polynomial R:=fun a=>
    ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G a.1)+
      MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F a.1)).coeff a.2.val
  have hP : P.totalDegree ≤ ∑ i,∏ j∈Finset.univ.erase i,d j :=
    ((universalResultant_homogeneous d hd).map (Int.castRingHom R)).totalDegree_le
  have hv : ∀ a,(v a).natDegree ≤ 1:=fun a=>homotopy_coefficient_parameter_degree _ _ _
  have h:=MvPolynomial.aeval_natDegree_le P hP v hv
  simp only [mul_one] at h
  have hEq : MvPolynomial.aeval v P=
      homogeneousResultant d (fun i=>
        (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
          MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i)) := by
    rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_map]
    rfl
  rw [hEq] at h
  exact h
end APSCounting893.Main
end Component_1

open APSCounting893.Main
theorem solution {R : Type} [CommRing R] {n : ℕ}
    (d : Fin (n+1) → ℕ) (hd : ∀ i,0 < d i)
    (G F : Fin (n+1) → MvPolynomial (Fin (n+1)) R) :
    (homogeneousResultant d (fun i=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i))).natDegree ≤
      ∑ i,∏ j∈Finset.univ.erase i,d j := by
  exact homotopy_resultant_parameter_degree_proof d hd G F
