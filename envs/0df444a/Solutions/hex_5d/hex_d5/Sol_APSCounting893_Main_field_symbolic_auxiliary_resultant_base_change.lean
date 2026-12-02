-- Prove2me | solution 1 for APSCounting893.Main.field_symbolic_auxiliary_resultant_base_change
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T08:06:55.377522+00:00
-- url     : https://prove2.me/submissions/66584016-0c2b-4043-a0bc-fe6a69dd72f0

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_5b.hex_1f.Def_APSCounting893_Main_FieldSymbolicAuxiliaryResultantData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 500000
open MvPolynomial
namespace APSCounting893.Main

lemma homogenizeAll_coefficient_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (d : ℕ) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.map f (homogenizeAll d p)=homogenizeAll d (MvPolynomial.map f p) := by
  classical
  unfold homogenizeAll
  rw [map_sum]
  simp only [MvPolynomial.map_monomial,MvPolynomial.coeff_map]
  apply (Finset.sum_subset (MvPolynomial.support_map_subset f p) ?_).symm
  intro e he hne
  have hz : f (p.coeff e)=0 := by
    by_contra hn
    exact hne (by simpa only [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] using hn)
  rw [hz]
  exact MvPolynomial.monomial_zero

end APSCounting893.Main
end Component_0

section Component_1
namespace APSCounting893.Main
open MvPolynomial
lemma auxiliaryEquation_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (i : Fin (n+(n+1))) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryEquation F c alpha i)=
      auxiliaryEquation (fun j => MvPolynomial.map f (F j)) (fun j => f (c j)) (fun j => f (alpha j)) i := by
  unfold auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases ?_ ?_ j
  · intro j
    simp only [Fin.addCases_left,map_sub,MvPolynomial.map_X,MvPolynomial.map_rename,MvPolynomial.map_map]
    congr 2
    apply congrArg (fun g => MvPolynomial.map g (F j))
    ext z
    simp
  · intro j
    simp [Fin.addCases_right]


lemma auxiliaryHForm_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (lambda : Fin (n+1) → K) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryHForm lambda)=auxiliaryHForm (fun j => f (lambda j)) := by
  simp [auxiliaryHForm,map_sum]

end APSCounting893.Main
end Component_1

section Component_2
namespace APSCounting893.Main
open MvPolynomial
lemma auxiliaryPerturbedEquation_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (degrees : Fin (n+(n+1)) → ℕ) (i : Fin (n+(n+1))) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryPerturbedEquation F c alpha degrees i)=
      auxiliaryPerturbedEquation (fun j => MvPolynomial.map f (F j))
        (fun j => f (c j)) (fun j => f (alpha j)) degrees i := by
  simp only [auxiliaryPerturbedEquation,map_add,homogenizeAll_coefficient_map,auxiliaryEquation_map,
    map_mul,map_pow,MvPolynomial.map_C,MvPolynomial.map_X]

lemma homogeneousResultant_coefficient_map {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) {n : ℕ} (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin n) K) :
    f (homogeneousResultant d G)=homogeneousResultant d (fun i => MvPolynomial.map f (G i)) := by
  unfold homogeneousResultant
  rw [MvPolynomial.eval₂_comp_left]
  have hcast : f.comp (Int.castRingHom K)=Int.castRingHom L := by ext z;simp
  rw [hcast]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  rw [MvPolynomial.coeff_map]
  rfl

lemma auxiliaryResultant_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (lambda : Fin (n+1) → K) (degrees : Fin (n+(n+1)) → ℕ) :
    MvPolynomial.map f (auxiliaryResultant F c alpha lambda degrees)=
      auxiliaryResultant (fun j => MvPolynomial.map f (F j))
        (fun j => f (c j)) (fun j => f (alpha j)) (fun j => f (lambda j)) degrees := by
  unfold auxiliaryResultant
  rw [homogeneousResultant_coefficient_map]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last,auxiliaryHForm_map]
  · simp only [Fin.lastCases_castSucc,auxiliaryPerturbedEquation_map]

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma field_parameter_auxiliary_flatten_map {R K : Type} [CommRing R] [CommRing K]
    (phi : R →+* K) (s : ℕ)
    (p : MvPolynomial (Fin 4) (MvPolynomial (Fin s) R)) :
    MvPolynomial.map phi (fieldParameterAuxiliaryFlatten s p) =
      fieldParameterAuxiliaryFlatten s (MvPolynomial.map (MvPolynomial.map phi) p) := by
  have h : (MvPolynomial.map phi).comp (fieldParameterAuxiliaryFlatten s) =
      (fieldParameterAuxiliaryFlatten (K:=K) s).comp (MvPolynomial.map (MvPolynomial.map phi)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [fieldParameterAuxiliaryFlatten,MvPolynomial.map_rename]
    · intro i
      simp [fieldParameterAuxiliaryFlatten]
  exact congrArg (fun f : MvPolynomial (Fin 4) (MvPolynomial (Fin s) R) →+*
    MvPolynomial (Fin (s+4)) K => f p) h
lemma field_symbolic_auxiliary_resultant_base_change_proof
    {R K : Type} [CommRing R] [CommRing K] (phi : R →+* K) {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) R) (d : Fin (n+(n+1)) → ℕ) :
    MvPolynomial.map phi (fieldSymbolicAuxiliaryResultant F d) =
      fieldSymbolicAuxiliaryResultant (fun j => MvPolynomial.map phi (F j)) d := by
  have hC : (MvPolynomial.map phi).comp (MvPolynomial.C : R →+*
      MvPolynomial (Fin (n+n+(n+1))) R) = MvPolynomial.C.comp phi := by
    ext a
    simp
  unfold fieldSymbolicAuxiliaryResultant
  rw [field_parameter_auxiliary_flatten_map,auxiliaryResultant_map]
  simp only [MvPolynomial.map_map,hC,fieldSymbolicSampleCoordinates,MvPolynomial.map_X]
end APSCounting893.Main
end Component_3

open APSCounting893.Main
theorem solution
    {R K : Type} [CommRing R] [CommRing K] (phi : R →+* K) {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) R) (d : Fin (n+(n+1)) → ℕ) :
    MvPolynomial.map phi (fieldSymbolicAuxiliaryResultant F d) =
      fieldSymbolicAuxiliaryResultant (fun j => MvPolynomial.map phi (F j)) d := by
  exact field_symbolic_auxiliary_resultant_base_change_proof phi F d

