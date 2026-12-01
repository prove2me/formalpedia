-- Prove2me | solution 1 for APSCounting893.Main.field_symbolic_auxiliary_resultant_specialization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:20:48.477313+00:00
-- url     : https://prove2.me/submissions/2eaec006-48c1-424e-a24b-a4703365ec74

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Definitions.hex_5b.hex_1f.Def_APSCounting893_Main_FieldSymbolicAuxiliaryResultantData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def parameterSpecializationOver {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) {s k : ℕ} (theta : Fin s → S)
    (p : MvPolynomial (Fin (s+(k+1))) R) : MvPolynomial (Fin (k+1)) S :=
  eval₂Hom (C.comp phi) (Fin.addCases (fun i => C (theta i)) X) p
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma field_parameter_auxiliary_flatten_specialize {R K : Type} [CommRing R] [CommRing K] (phi : R →+* K)
    (s : ℕ) (theta : Fin s → K)
    (p : MvPolynomial (Fin 4) (MvPolynomial (Fin s) R)) :
    parameterSpecializationOver (k:=3) phi theta (fieldParameterAuxiliaryFlatten s p) =
      MvPolynomial.map (MvPolynomial.eval₂Hom (phi) theta) p := by
  let f : MvPolynomial (Fin s) R →+* K :=
    MvPolynomial.eval₂Hom (phi) theta
  let spec : MvPolynomial (Fin (s+4)) R →+* MvPolynomial (Fin 4) K :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (phi))
      (Fin.addCases (fun i => MvPolynomial.C (theta i)) MvPolynomial.X)
  have hCoeff :
      spec.comp (MvPolynomial.rename (fun i : Fin s => i.castAdd 4)).toRingHom =
        MvPolynomial.C.comp f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [spec,f]
    · intro i
      simp [spec,f]
  have hHom : spec.comp (fieldParameterAuxiliaryFlatten s) = MvPolynomial.map f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,fieldParameterAuxiliaryFlatten,
        MvPolynomial.eval₂Hom_C,MvPolynomial.map_C]
      exact congrArg (fun h : MvPolynomial (Fin s) R →+* MvPolynomial (Fin 4) K => h a) hCoeff
    · intro i
      simp [spec,fieldParameterAuxiliaryFlatten]
  exact congrArg
    (fun h : MvPolynomial (Fin 4) (MvPolynomial (Fin s) R) →+* MvPolynomial (Fin 4) K => h p) hHom

end APSCounting893.Main
end Component_1

section Component_2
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
end Component_2

section Component_3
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
end Component_3

section Component_4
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
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma field_symbolic_auxiliary_resultant_specialization_proof
    {R K : Type} [CommRing R] [CommRing K] (phi : R →+* K) {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) R)
    (d : Fin (n+(n+1)) → ℕ) (theta : Fin (n+n+(n+1)) → K) :
    parameterSpecializationOver (k := 3) phi theta (fieldSymbolicAuxiliaryResultant F d) =
      auxiliaryResultant (fun j => MvPolynomial.map phi (F j))
        (fun i => theta ((i.castAdd n).castAdd (n+1)))
        (fun i => theta ((i.natAdd n).castAdd (n+1)))
        (fun i => theta (i.natAdd (n+n))) d := by
  let f : MvPolynomial (Fin (n+n+(n+1))) R →+* K := MvPolynomial.eval₂Hom phi theta
  have hC : f.comp MvPolynomial.C = phi := by
    ext q
    simp [f]
  have hF (j : Fin (n+1)) :
      MvPolynomial.map f (MvPolynomial.map MvPolynomial.C (F j)) =
        MvPolynomial.map phi (F j) := by
    rw [MvPolynomial.map_map,hC]
  unfold fieldSymbolicAuxiliaryResultant
  rw [field_parameter_auxiliary_flatten_specialize,auxiliaryResultant_map]
  simp only [fieldSymbolicSampleCoordinates,MvPolynomial.eval₂Hom_X']
  congr 1
  funext j
  exact hF j
end APSCounting893.Main
end Component_5

open APSCounting893.Main
theorem solution
    {R K : Type} [CommRing R] [CommRing K] (phi : R →+* K) {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) R)
    (d : Fin (n+(n+1)) → ℕ) (theta : Fin (n+n+(n+1)) → K) :
    (MvPolynomial.eval₂Hom (MvPolynomial.C.comp phi)
      (Fin.addCases (fun i => MvPolynomial.C (theta i)) MvPolynomial.X)) (fieldSymbolicAuxiliaryResultant F d) =
      auxiliaryResultant (fun j => MvPolynomial.map phi (F j))
        (fun i => theta ((i.castAdd n).castAdd (n+1)))
        (fun i => theta ((i.natAdd n).castAdd (n+1)))
        (fun i => theta (i.natAdd (n+n))) d := by
  exact field_symbolic_auxiliary_resultant_specialization_proof phi F d theta

