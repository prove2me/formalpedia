-- Prove2me | solution 1 for APSCounting893.Main.symbolic_sampled_resultant_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T09:03:06.789656+00:00
-- url     : https://prove2.me/submissions/3145d199-d130-4042-87a0-7a3b2c56f5ea

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_af.hex_2d.Def_APSCounting893_Main_SymbolicSampledResultant
import Theorems.hex_32.hex_3b.Thm_APSCounting893_Main_sampled_resultant_nonzero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma parameter_auxiliary_flatten_specialize {K : Type} [Field K] [Algebra ℚ K]
    (s : ℕ) (theta : Fin s → K)
    (p : MvPolynomial (Fin 4) (MvPolynomial (Fin s) ℚ)) :
    specializeParameters (k:=3) theta (parameterAuxiliaryFlatten s p) =
      MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℚ K) theta) p := by
  let f : MvPolynomial (Fin s) ℚ →+* K :=
    MvPolynomial.eval₂Hom (algebraMap ℚ K) theta
  let spec : MvPolynomial (Fin (s+4)) ℚ →+* MvPolynomial (Fin 4) K :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap ℚ K))
      (Fin.addCases (fun i => MvPolynomial.C (theta i)) MvPolynomial.X)
  have hCoeff :
      spec.comp (MvPolynomial.rename (fun i : Fin s => i.castAdd 4)).toRingHom =
        MvPolynomial.C.comp f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [spec,f]
    · intro i
      simp [spec,f]
  have hHom : spec.comp (parameterAuxiliaryFlatten s) = MvPolynomial.map f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,parameterAuxiliaryFlatten,
        MvPolynomial.eval₂Hom_C,MvPolynomial.map_C]
      exact congrArg (fun h : MvPolynomial (Fin s) ℚ →+* MvPolynomial (Fin 4) K => h a) hCoeff
    · intro i
      simp [spec,parameterAuxiliaryFlatten]
  exact congrArg
    (fun h : MvPolynomial (Fin 4) (MvPolynomial (Fin s) ℚ) →+* MvPolynomial (Fin 4) K => h p) hHom

end APSCounting893.Main
end Component_0

section Component_1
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
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 800000
open MvPolynomial
namespace APSCounting893.Main


lemma equationWithAux_eq_auxiliaryEquation (F : RawMap) (c alpha : Fin F.n → ℂ)
    (i : Fin (F.n+(F.n+1))) : equationWithAux F c alpha i=auxiliaryEquation F.F c alpha i := by
  unfold equationWithAux affineLineEquations auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases ?_ ?_ j
  · intro j
    simp only [Fin.addCases_left,map_sub,MvPolynomial.map_X,MvPolynomial.map_rename,MvPolynomial.map_map]
    congr 2
    apply congrArg (fun f => MvPolynomial.map f (F.F j))
    ext z
    simp
  · intro j
    simp [Fin.addCases_right]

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
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 800000
open MvPolynomial
namespace APSCounting893.Main



lemma perturbedEquation_eq_auxiliary (F : RawMap) (c alpha : Fin F.n → ℂ)
    (degrees : Fin (F.n+(F.n+1)) → ℕ) (i : Fin (F.n+(F.n+1))) :
    perturbedEquation F c alpha degrees i=auxiliaryPerturbedEquation F.F c alpha degrees i := by
  simp only [perturbedEquation,homogenizedEquation,auxiliaryPerturbedEquation,
    equationWithAux_eq_auxiliaryEquation]

lemma resultantFor_eq_auxiliary (F : RawMap) (c alpha : Fin F.n → ℂ)
    (lambda : Fin (F.n+1) → ℂ) (degrees : Fin (F.n+(F.n+1)) → ℕ) :
    resultantFor F c alpha lambda degrees=auxiliaryResultant F.F c alpha lambda degrees := by
  unfold resultantFor auxiliaryResultant
  apply congrArg (homogeneousResultant _)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last]
    rfl
  · simp only [Fin.lastCases_castSucc,perturbedEquation_eq_auxiliary]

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
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma symbolic_sampled_resultant_specialization {K : Type} [Field K] [Algebra ℚ K]
    (I : ReducedCircuit) (theta : Fin (I.n+I.n+(I.n+1)) → K) :
    specializeParameters (k:=3) theta (symbolicSampledResultant I) =
      auxiliaryResultant
        (fun j => MvPolynomial.map (algebraMap ℚ K)
          (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j)))
        (fun i => theta ((i.castAdd I.n).castAdd (I.n+1)))
        (fun i => theta ((i.natAdd I.n).castAdd (I.n+1)))
        (fun i => theta (i.natAdd (I.n+I.n))) I.homogenizingDegrees := by
  let f : MvPolynomial (Fin (I.n+I.n+(I.n+1))) ℚ →+* K :=
    MvPolynomial.eval₂Hom (algebraMap ℚ K) theta
  have hC : f.comp MvPolynomial.C = algebraMap ℚ K := by
    ext q
    simp [f]
  have hF (j : Fin (I.n+1)) :
      MvPolynomial.map f (MvPolynomial.map MvPolynomial.C
        (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))) =
      MvPolynomial.map (algebraMap ℚ K)
        (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j)) := by
    rw [MvPolynomial.map_map,hC]
  unfold symbolicSampledResultant
  rw [parameter_auxiliary_flatten_specialize,auxiliaryResultant_map]
  simp only [symbolicSampleCoordinates,MvPolynomial.eval₂Hom_X']
  congr 1
  funext j
  exact hF j

lemma symbolic_sampled_resultant_integer_specialization (I : ReducedCircuit)
    (theta : SampleTuple I) :
    specializeParameters (k:=3) (fun i => (theta i : ℚ)) (symbolicSampledResultant I) =
      rationalSampledResultant I theta := by
  rw [symbolic_sampled_resultant_specialization]
  simp only [Algebra.algebraMap_self,MvPolynomial.map_id,
    rationalSampledResultant,rationalSampleCoordinates]

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main

lemma symbolic_sampled_resultant_nonzero (I : ReducedCircuit) :
    symbolicSampledResultant I ≠ 0 := by
  intro hz
  have h := symbolic_sampled_resultant_integer_specialization I (fun _ => 0)
  rw [hz] at h
  simp only [specializeParameters,map_zero] at h
  exact sampled_resultant_nonzero I (fun _ => 0) h.symm

lemma symbolic_sampled_resultant_properties_proof (I : ReducedCircuit) :
    symbolicSampledResultant I ≠ 0 ∧
    ∀ (K : Type) [Field K] [Algebra ℚ K]
      (theta : Fin (I.n+I.n+(I.n+1)) → K),
      specializeParameters (k:=3) theta (symbolicSampledResultant I) =
        auxiliaryResultant
          (fun j => MvPolynomial.map (algebraMap ℚ K)
            (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j)))
          (fun i => theta ((i.castAdd I.n).castAdd (I.n+1)))
          (fun i => theta ((i.natAdd I.n).castAdd (I.n+1)))
          (fun i => theta (i.natAdd (I.n+I.n))) I.homogenizingDegrees := by
  exact ⟨symbolic_sampled_resultant_nonzero I,fun K _ _ theta =>
    symbolic_sampled_resultant_specialization I theta⟩

end APSCounting893.Main
end Component_5

open APSCounting893.Main
theorem solution (I : ReducedCircuit) :
    symbolicSampledResultant I ≠ 0 ∧
    ∀ (K : Type) [Field K] [Algebra ℚ K]
      (theta : Fin (I.n+I.n+(I.n+1)) → K),
      specializeParameters (k:=3) theta (symbolicSampledResultant I) =
        auxiliaryResultant
          (fun j => MvPolynomial.map (algebraMap ℚ K)
            (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j)))
          (fun i => theta ((i.castAdd I.n).castAdd (I.n+1)))
          (fun i => theta ((i.natAdd I.n).castAdd (I.n+1)))
          (fun i => theta (i.natAdd (I.n+I.n))) I.homogenizingDegrees := by
  exact symbolic_sampled_resultant_properties_proof I
