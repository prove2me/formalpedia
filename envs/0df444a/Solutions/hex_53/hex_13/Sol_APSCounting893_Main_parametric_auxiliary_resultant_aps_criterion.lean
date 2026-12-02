-- Prove2me | solution 1 for APSCounting893.Main.parametric_auxiliary_resultant_aps_criterion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T12:12:39.095888+00:00
-- url     : https://prove2.me/submissions/fd772def-b401-4908-946e-7105969bf3c0

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Definitions.hex_5b.hex_1f.Def_APSCounting893_Main_FieldSymbolicAuxiliaryResultantData
import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finsupp.Fin
import Mathlib.Tactic
import Theorems.hex_5d.hex_d5.Thm_APSCounting893_Main_field_symbolic_auxiliary_resultant_base_change
import Theorems.hex_55.hex_07.Thm_APSCounting893_Main_field_symbolic_auxiliary_resultant_nonzero
import Theorems.hex_bd.hex_a1.Thm_APSCounting893_Main_field_symbolic_auxiliary_resultant_specialization
import Theorems.hex_b6.hex_fd.Thm_APSCounting893_Main_field_symbolic_resultant_criterion
import Theorems.hex_18.hex_18.Thm_APSCounting893_Main_kronecker_nested_trailing_zero_test_any_field
import Theorems.hex_39.hex_8d.Thm_APSCounting893_Main_normalized_resultant_foundation
import Theorems.hex_df.hex_df.Thm_ResultantVNP_lemma_2_2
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
end Component_1

section Component_2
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
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial

def AuxiliaryCoefficientDegree {K σ τ : Type} [CommRing K]
    (p : MvPolynomial σ (MvPolynomial τ K)) (D : ℕ) : Prop :=
  ∀ e,(p.coeff e).totalDegree ≤ D

lemma AuxiliaryCoefficientDegree.mono {K σ τ : Type} [CommRing K]
    {p : MvPolynomial σ (MvPolynomial τ K)} {D E : ℕ}
    (hp : AuxiliaryCoefficientDegree p D) (hDE : D ≤ E) : AuxiliaryCoefficientDegree p E :=
  fun e => (hp e).trans hDE

lemma AuxiliaryCoefficientDegree.zero {K σ τ : Type} [CommRing K] (D : ℕ) :
    AuxiliaryCoefficientDegree (0 : MvPolynomial σ (MvPolynomial τ K)) D := by intro e;simp

lemma AuxiliaryCoefficientDegree.one {K σ τ : Type} [CommRing K] :
    AuxiliaryCoefficientDegree (1 : MvPolynomial σ (MvPolynomial τ K)) 0 := by
  intro e
  classical
  simp only [MvPolynomial.coeff_one]
  split_ifs <;> simp

lemma AuxiliaryCoefficientDegree.add {K σ τ : Type} [CommRing K]
    {p q : MvPolynomial σ (MvPolynomial τ K)} {D : ℕ}
    (hp : AuxiliaryCoefficientDegree p D) (hq : AuxiliaryCoefficientDegree q D) :
    AuxiliaryCoefficientDegree (p+q) D := by
  intro e
  rw [coeff_add]
  exact (totalDegree_add _ _).trans (max_le (hp e) (hq e))

lemma AuxiliaryCoefficientDegree.sub {K σ τ : Type} [CommRing K]
    {p q : MvPolynomial σ (MvPolynomial τ K)} {D : ℕ}
    (hp : AuxiliaryCoefficientDegree p D) (hq : AuxiliaryCoefficientDegree q D) :
    AuxiliaryCoefficientDegree (p-q) D := by
  intro e
  rw [coeff_sub]
  exact (totalDegree_sub _ _).trans (max_le (hp e) (hq e))

lemma AuxiliaryCoefficientDegree.mul {K σ τ : Type} [CommRing K]
    {p q : MvPolynomial σ (MvPolynomial τ K)} {D E : ℕ}
    (hp : AuxiliaryCoefficientDegree p D) (hq : AuxiliaryCoefficientDegree q E) :
    AuxiliaryCoefficientDegree (p*q) (D+E) := by
  classical
  intro e
  rw [coeff_mul]
  apply totalDegree_finsetSum_le
  intro ab hab
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hp ab.1) (hq ab.2))

lemma AuxiliaryCoefficientDegree.pow {K σ τ : Type} [CommRing K]
    {p : MvPolynomial σ (MvPolynomial τ K)} {D : ℕ}
    (hp : AuxiliaryCoefficientDegree p D) (r : ℕ) : AuxiliaryCoefficientDegree (p^r) (D*r) := by
  induction r with
  | zero => simpa using (AuxiliaryCoefficientDegree.one (K:=K) (σ:=σ) (τ:=τ))
  | succ r ih => simpa only [pow_succ,Nat.mul_succ] using ih.mul hp

lemma AuxiliaryCoefficientDegree.sum {K σ τ ι : Type} [CommRing K]
    (s : Finset ι) (f : ι → MvPolynomial σ (MvPolynomial τ K)) (D : ℕ)
    (hf : ∀ i ∈ s,AuxiliaryCoefficientDegree (f i) D) :
    AuxiliaryCoefficientDegree (∑ i ∈ s,f i) D := by
  classical
  intro e
  rw [coeff_sum]
  exact totalDegree_finsetSum_le (fun i hi => hf i hi e)

lemma AuxiliaryCoefficientDegree.monomial {K σ τ : Type} [CommRing K]
    (e : σ →₀ ℕ) (a : MvPolynomial τ K) :
    AuxiliaryCoefficientDegree (monomial e a) a.totalDegree := by
  classical
  intro f
  simp only [coeff_monomial]
  split_ifs <;> simp

lemma AuxiliaryCoefficientDegree.C {K σ τ : Type} [CommRing K] (a : MvPolynomial τ K) :
    AuxiliaryCoefficientDegree (C a : MvPolynomial σ (MvPolynomial τ K)) a.totalDegree := by
  exact AuxiliaryCoefficientDegree.monomial 0 a

lemma AuxiliaryCoefficientDegree.X {K σ τ : Type} [CommRing K] (i : σ) :
    AuxiliaryCoefficientDegree (X i : MvPolynomial σ (MvPolynomial τ K)) 0 := by
  simpa only [MvPolynomial.X,totalDegree_one] using
    AuxiliaryCoefficientDegree.monomial (Finsupp.single i 1) (1 : MvPolynomial τ K)

lemma AuxiliaryCoefficientDegree.map_C {K σ τ : Type} [CommRing K] (p : MvPolynomial σ K) :
    AuxiliaryCoefficientDegree (MvPolynomial.map MvPolynomial.C p : MvPolynomial σ (MvPolynomial τ K)) 0 := by
  intro e
  simp [coeff_map]

lemma AuxiliaryCoefficientDegree.homogenize {K τ : Type} [CommRing K] {n : ℕ}
    {p : MvPolynomial (Fin n) (MvPolynomial τ K)} {D : ℕ}
    (hp : AuxiliaryCoefficientDegree p D) (r : ℕ) :
    AuxiliaryCoefficientDegree (homogenizeAll r p) D := by
  apply AuxiliaryCoefficientDegree.sum
  intro e he
  exact (AuxiliaryCoefficientDegree.monomial _ _).mono (hp e)

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial

lemma AuxiliaryCoefficientDegree.rename_any {K σ σ' τ : Type} [CommRing K]
    {p : MvPolynomial σ (MvPolynomial τ K)} {D : ℕ}
    (hp : AuxiliaryCoefficientDegree p D) (f : σ → σ') :
    AuxiliaryCoefficientDegree (MvPolynomial.rename f p) D := by
  classical
  rw [p.as_sum,map_sum]
  apply AuxiliaryCoefficientDegree.sum
  intro e he
  rw [MvPolynomial.rename_monomial]
  exact (AuxiliaryCoefficientDegree.monomial _ _).mono (hp e)

lemma field_mapped_auxiliary_equation_degree {K L τ : Type} [CommRing K] [CommRing L] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (f : MvPolynomial (Fin 4) K →+* MvPolynomial τ L)
    (hF : ∀ j,AuxiliaryCoefficientDegree (MvPolynomial.map (f.comp MvPolynomial.C) (F j)) 0)
    (hc : ∀ j,(f (MvPolynomial.C (c j))).totalDegree ≤ 1)
    (ha : ∀ j,(f (MvPolynomial.C (alpha j))).totalDegree ≤ 1)
    (ht : (f (MvPolynomial.X 2)).totalDegree ≤ 1)
    (i : Fin (n+(n+1))) :
    AuxiliaryCoefficientDegree (MvPolynomial.map f (auxiliaryEquation F c alpha i)) 2 := by
  classical
  unfold auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i=j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.addCases_left,map_sub,MvPolynomial.map_X,
      MvPolynomial.map_rename,MvPolynomial.map_map]
    exact ((AuxiliaryCoefficientDegree.X _).sub
      ((hF j).rename_any (fun i : Fin n => i.castAdd (n+1)))).mono (by omega)
  · simp only [Fin.addCases_right,map_sub,map_mul,MvPolynomial.map_X,MvPolynomial.map_C]
    have hC : AuxiliaryCoefficientDegree
        (MvPolynomial.C (f (MvPolynomial.C (c j))) :
          MvPolynomial (Fin (n+(n+1))) (MvPolynomial τ L)) 1 :=
      (AuxiliaryCoefficientDegree.C _).mono (hc j)
    have hFirst : AuxiliaryCoefficientDegree
        (MvPolynomial.X (j.castSucc.natAdd n) -
          MvPolynomial.C (f (MvPolynomial.C (c j))) *
            MvPolynomial.X ((Fin.last n).natAdd n) :
          MvPolynomial (Fin (n+(n+1))) (MvPolynomial τ L)) 1 :=
      ((AuxiliaryCoefficientDegree.X _).mono (by omega)).sub
        (by simpa using hC.mul (AuxiliaryCoefficientDegree.X _))
    have hLast : AuxiliaryCoefficientDegree
        (MvPolynomial.C (f (MvPolynomial.C (alpha j)) * f (MvPolynomial.X 2)) :
          MvPolynomial (Fin (n+(n+1))) (MvPolynomial τ L)) 2 :=
      (AuxiliaryCoefficientDegree.C _).mono
        ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (ha j) ht))
    exact (hFirst.mono (by omega)).sub (by simpa only [map_mul] using hLast)

lemma field_mapped_auxiliary_perturbation_degree {K L τ : Type} [CommRing K] [CommRing L] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (f : MvPolynomial (Fin 4) K →+* MvPolynomial τ L)
    (hF : ∀ j,AuxiliaryCoefficientDegree (MvPolynomial.map (f.comp MvPolynomial.C) (F j)) 0)
    (hc : ∀ j,(f (MvPolynomial.C (c j))).totalDegree ≤ 1)
    (ha : ∀ j,(f (MvPolynomial.C (alpha j))).totalDegree ≤ 1)
    (hAux : ∀ v : Fin 4,(f (MvPolynomial.X v)).totalDegree ≤ 1)
    (degrees : Fin (n+(n+1)) → ℕ) (i : Fin (n+(n+1))) :
    AuxiliaryCoefficientDegree
      (MvPolynomial.map f (auxiliaryPerturbedEquation F c alpha degrees i)) 2 := by
  simp only [auxiliaryPerturbedEquation,map_add,homogenizeAll_coefficient_map,
    map_mul,MvPolynomial.map_C,map_pow,MvPolynomial.map_X]
  apply AuxiliaryCoefficientDegree.add
  · exact (field_mapped_auxiliary_equation_degree F c alpha f hF hc ha (hAux 2) i).homogenize (degrees i)
  · have heps : AuxiliaryCoefficientDegree
        (MvPolynomial.C (f (MvPolynomial.X 0)) :
          MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial τ L)) 1 :=
      (AuxiliaryCoefficientDegree.C _).mono (hAux 0)
    have hx : AuxiliaryCoefficientDegree
        (MvPolynomial.X i.succ^degrees i :
          MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial τ L)) 0 := by
      simpa using (AuxiliaryCoefficientDegree.X (K:=L) (τ:=τ) i.succ).pow (degrees i)
    have hProduct : AuxiliaryCoefficientDegree
        (MvPolynomial.C (f (MvPolynomial.X 0)) * MvPolynomial.X i.succ^degrees i :
          MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial τ L)) 1 := by
      simpa using heps.mul hx
    exact hProduct.mono (by omega)

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial

lemma field_coefficient_degree_constant_times_power {L σ τ : Type} [CommRing L] (a : MvPolynomial τ L)
    (i : σ) (r D : ℕ) (ha : a.totalDegree ≤ D) :
    AuxiliaryCoefficientDegree
      (MvPolynomial.C a*MvPolynomial.X i^r : MvPolynomial σ (MvPolynomial τ L)) D := by
  have hC : AuxiliaryCoefficientDegree (MvPolynomial.C a : MvPolynomial σ (MvPolynomial τ L)) D :=
    (AuxiliaryCoefficientDegree.C a).mono ha
  have hX : AuxiliaryCoefficientDegree
      (MvPolynomial.X i^r : MvPolynomial σ (MvPolynomial τ L)) 0 := by
    simpa using (AuxiliaryCoefficientDegree.X (K:=L) (τ:=τ) i).pow r
  simpa using hC.mul hX

lemma field_coefficient_degree_linear_form {L σ τ ι : Type} [CommRing L] [Fintype ι]
    (a : ι → MvPolynomial τ L) (position : ι → σ) (D : ℕ)
    (ha : ∀ i,(a i).totalDegree ≤ D) :
    AuxiliaryCoefficientDegree
      (∑ i,MvPolynomial.C (a i)*MvPolynomial.X (position i) :
        MvPolynomial σ (MvPolynomial τ L)) D := by
  classical
  apply AuxiliaryCoefficientDegree.sum
  intro i hi
  simpa only [pow_one] using field_coefficient_degree_constant_times_power
    (a i) (position i) 1 D (ha i)

lemma field_coefficient_degree_weighted_squares {L τ : Type} [CommRing L] (N : ℕ)
    (a : MvPolynomial τ L) (ha : a.totalDegree ≤ 1) :
    AuxiliaryCoefficientDegree
      (∑ j : Fin N,MvPolynomial.C (a^(j.val+1))*MvPolynomial.X j.succ^2 :
        MvPolynomial (Fin (N+1)) (MvPolynomial τ L)) N := by
  classical
  apply AuxiliaryCoefficientDegree.sum
  intro j hj
  have hPow : (a^(j.val+1)).totalDegree ≤ j.val+1 :=
    (MvPolynomial.totalDegree_pow _ _).trans
      (by simpa using Nat.mul_le_mul_left (j.val+1) ha)
  exact (field_coefficient_degree_constant_times_power
    (a^(j.val+1)) j.succ 2 (j.val+1) hPow).mono (by have h := j.isLt;omega)

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace APSCounting893.Main
open MvPolynomial

lemma mapped_auxiliary_HForm {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (lambda : Fin (n+1) → K) (f : MvPolynomial (Fin 4) K →+* L) :
    MvPolynomial.map f (auxiliaryHForm lambda) =
      MvPolynomial.C (f (MvPolynomial.X 3))*MvPolynomial.X 0^2 -
        MvPolynomial.X 0 *
          (∑ j : Fin (n+1),MvPolynomial.C (f (MvPolynomial.C (lambda j))) *
            MvPolynomial.X (j.natAdd n).succ) +
        ∑ j : Fin (n+(n+1)),MvPolynomial.C ((f (MvPolynomial.X 1))^(j.val+1)) *
          MvPolynomial.X j.succ^2 := by
  classical
  simp only [auxiliaryHForm,map_add,map_sub,map_mul,map_pow,map_sum,
    MvPolynomial.map_C,MvPolynomial.map_X]

end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma parametric_mapped_auxiliary_equation_degree {K L τ : Type} [CommRing K] [CommRing L] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (f : MvPolynomial (Fin 4) K →+* MvPolynomial τ L) (A B : ℕ)
    (hF : ∀ j,AuxiliaryCoefficientDegree (MvPolynomial.map (f.comp MvPolynomial.C) (F j)) A)
    (hc : ∀ j,(f (MvPolynomial.C (c j))).totalDegree ≤ B)
    (ha : ∀ j,(f (MvPolynomial.C (alpha j))).totalDegree ≤ B)
    (ht : (f (MvPolynomial.X 2)).totalDegree ≤ 1)
    (i : Fin (n+(n+1))) :
    AuxiliaryCoefficientDegree (MvPolynomial.map f (auxiliaryEquation F c alpha i)) (A+B+1) := by
  classical
  unfold auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i=j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.addCases_left,map_sub,MvPolynomial.map_X,
      MvPolynomial.map_rename,MvPolynomial.map_map]
    exact (((AuxiliaryCoefficientDegree.X _).mono (Nat.zero_le A)).sub
      ((hF j).rename_any (fun i : Fin n => i.castAdd (n+1)))).mono (by omega)
  · simp only [Fin.addCases_right,map_sub,map_mul,MvPolynomial.map_X,MvPolynomial.map_C]
    have hC : AuxiliaryCoefficientDegree
        (MvPolynomial.C (f (MvPolynomial.C (c j))) :
          MvPolynomial (Fin (n+(n+1))) (MvPolynomial τ L)) B :=
      (AuxiliaryCoefficientDegree.C _).mono (hc j)
    have hFirst : AuxiliaryCoefficientDegree
        (MvPolynomial.X (j.castSucc.natAdd n) -
          MvPolynomial.C (f (MvPolynomial.C (c j))) *
            MvPolynomial.X ((Fin.last n).natAdd n) :
          MvPolynomial (Fin (n+(n+1))) (MvPolynomial τ L)) B :=
      ((AuxiliaryCoefficientDegree.X _).mono (by omega)).sub
        (by simpa using hC.mul (AuxiliaryCoefficientDegree.X _))
    have hLast : AuxiliaryCoefficientDegree
        (MvPolynomial.C (f (MvPolynomial.C (alpha j)) * f (MvPolynomial.X 2)) :
          MvPolynomial (Fin (n+(n+1))) (MvPolynomial τ L)) (A+B+1) :=
      (AuxiliaryCoefficientDegree.C _).mono
        ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ((ha j).trans (by omega : B≤A+B)) ht))
    exact (hFirst.mono (by omega)).sub (by simpa only [map_mul] using hLast)

lemma parametric_mapped_auxiliary_perturbation_degree {K L τ : Type} [CommRing K] [CommRing L] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (f : MvPolynomial (Fin 4) K →+* MvPolynomial τ L) (A B : ℕ)
    (hF : ∀ j,AuxiliaryCoefficientDegree (MvPolynomial.map (f.comp MvPolynomial.C) (F j)) A)
    (hc : ∀ j,(f (MvPolynomial.C (c j))).totalDegree ≤ B)
    (ha : ∀ j,(f (MvPolynomial.C (alpha j))).totalDegree ≤ B)
    (hAux : ∀ v : Fin 4,(f (MvPolynomial.X v)).totalDegree ≤ 1)
    (degrees : Fin (n+(n+1)) → ℕ) (i : Fin (n+(n+1))) :
    AuxiliaryCoefficientDegree
      (MvPolynomial.map f (auxiliaryPerturbedEquation F c alpha degrees i)) (A+B+1) := by
  simp only [auxiliaryPerturbedEquation,map_add,homogenizeAll_coefficient_map,
    map_mul,MvPolynomial.map_C,map_pow,MvPolynomial.map_X]
  apply AuxiliaryCoefficientDegree.add
  · exact (parametric_mapped_auxiliary_equation_degree F c alpha f A B hF hc ha (hAux 2) i).homogenize (degrees i)
  · have heps : AuxiliaryCoefficientDegree
        (MvPolynomial.C (f (MvPolynomial.X 0)) :
          MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial τ L)) 1 :=
      (AuxiliaryCoefficientDegree.C _).mono (hAux 0)
    have hx : AuxiliaryCoefficientDegree
        (MvPolynomial.X i.succ^degrees i :
          MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial τ L)) 0 := by
      simpa using (AuxiliaryCoefficientDegree.X (K:=L) (τ:=τ) i.succ).pow (degrees i)
    have hProduct : AuxiliaryCoefficientDegree
        (MvPolynomial.C (f (MvPolynomial.X 0)) * MvPolynomial.X i.succ^degrees i :
          MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial τ L)) 1 := by
      simpa using heps.mul hx
    exact hProduct.mono (by omega)

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma generator_mapped_auxiliary_equation_degree {K L τ : Type} [CommRing K] [CommRing L] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (f : MvPolynomial (Fin 4) K →+* MvPolynomial τ L) (B : ℕ)
    (hF : ∀ j,AuxiliaryCoefficientDegree (MvPolynomial.map (f.comp MvPolynomial.C) (F j)) 0)
    (hc : ∀ j,(f (MvPolynomial.C (c j))).totalDegree ≤ B)
    (ha : ∀ j,(f (MvPolynomial.C (alpha j))).totalDegree ≤ B)
    (ht : (f (MvPolynomial.X 2)).totalDegree ≤ 1)
    (i : Fin (n+(n+1))) :
    AuxiliaryCoefficientDegree (MvPolynomial.map f (auxiliaryEquation F c alpha i)) (B+1) := by
  classical
  unfold auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i=j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.addCases_left,map_sub,MvPolynomial.map_X,
      MvPolynomial.map_rename,MvPolynomial.map_map]
    exact ((AuxiliaryCoefficientDegree.X _).sub
      ((hF j).rename_any (fun i : Fin n => i.castAdd (n+1)))).mono (by omega)
  · simp only [Fin.addCases_right,map_sub,map_mul,MvPolynomial.map_X,MvPolynomial.map_C]
    have hC : AuxiliaryCoefficientDegree
        (MvPolynomial.C (f (MvPolynomial.C (c j))) :
          MvPolynomial (Fin (n+(n+1))) (MvPolynomial τ L)) B :=
      (AuxiliaryCoefficientDegree.C _).mono (hc j)
    have hFirst : AuxiliaryCoefficientDegree
        (MvPolynomial.X (j.castSucc.natAdd n) -
          MvPolynomial.C (f (MvPolynomial.C (c j))) *
            MvPolynomial.X ((Fin.last n).natAdd n) :
          MvPolynomial (Fin (n+(n+1))) (MvPolynomial τ L)) B :=
      ((AuxiliaryCoefficientDegree.X _).mono (by omega)).sub
        (by simpa using hC.mul (AuxiliaryCoefficientDegree.X _))
    have hLast : AuxiliaryCoefficientDegree
        (MvPolynomial.C (f (MvPolynomial.C (alpha j)) * f (MvPolynomial.X 2)) :
          MvPolynomial (Fin (n+(n+1))) (MvPolynomial τ L)) (B+1) :=
      (AuxiliaryCoefficientDegree.C _).mono
        ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (ha j) ht))
    exact (hFirst.mono (by omega)).sub (by simpa only [map_mul] using hLast)

lemma generator_mapped_auxiliary_perturbation_degree {K L τ : Type} [CommRing K] [CommRing L] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (f : MvPolynomial (Fin 4) K →+* MvPolynomial τ L) (B : ℕ)
    (hF : ∀ j,AuxiliaryCoefficientDegree (MvPolynomial.map (f.comp MvPolynomial.C) (F j)) 0)
    (hc : ∀ j,(f (MvPolynomial.C (c j))).totalDegree ≤ B)
    (ha : ∀ j,(f (MvPolynomial.C (alpha j))).totalDegree ≤ B)
    (hAux : ∀ v : Fin 4,(f (MvPolynomial.X v)).totalDegree ≤ 1)
    (degrees : Fin (n+(n+1)) → ℕ) (i : Fin (n+(n+1))) :
    AuxiliaryCoefficientDegree
      (MvPolynomial.map f (auxiliaryPerturbedEquation F c alpha degrees i)) (B+1) := by
  simp only [auxiliaryPerturbedEquation,map_add,homogenizeAll_coefficient_map,
    map_mul,MvPolynomial.map_C,map_pow,MvPolynomial.map_X]
  apply AuxiliaryCoefficientDegree.add
  · exact (generator_mapped_auxiliary_equation_degree F c alpha f B hF hc ha (hAux 2) i).homogenize (degrees i)
  · have heps : AuxiliaryCoefficientDegree
        (MvPolynomial.C (f (MvPolynomial.X 0)) :
          MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial τ L)) 1 :=
      (AuxiliaryCoefficientDegree.C _).mono (hAux 0)
    have hx : AuxiliaryCoefficientDegree
        (MvPolynomial.X i.succ^degrees i :
          MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial τ L)) 0 := by
      simpa using (AuxiliaryCoefficientDegree.X (K:=L) (τ:=τ) i.succ).pow (degrees i)
    have hProduct : AuxiliaryCoefficientDegree
        (MvPolynomial.C (f (MvPolynomial.X 0)) * MvPolynomial.X i.succ^degrees i :
          MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial τ L)) 1 := by
      simpa using heps.mul hx
    exact hProduct.mono (by omega)


lemma generator_mapped_auxiliary_separating_degree {K L τ : Type} [CommRing K] [CommRing L] {n : ℕ}
    (lambda : Fin (n+1) → K)
    (f : MvPolynomial (Fin 4) K →+* MvPolynomial τ L) (B : ℕ)
    (hl : ∀ j,(f (MvPolynomial.C (lambda j))).totalDegree ≤ B)
    (hAux : ∀ v : Fin 4,(f (MvPolynomial.X v)).totalDegree ≤ 1) :
    AuxiliaryCoefficientDegree
      (MvPolynomial.map f (auxiliaryHForm lambda)) (B+(n+(n+1))+1) := by
  classical
  let N := n+(n+1)
  have hN : 1 ≤ N := by dsimp [N];omega
  have hT : AuxiliaryCoefficientDegree
      (MvPolynomial.C (f (MvPolynomial.X 3))*MvPolynomial.X 0^2 :
        MvPolynomial (Fin (N+1)) (MvPolynomial τ L)) 1 :=
    field_coefficient_degree_constant_times_power _ 0 2 1 (hAux 3)
  have hLine : AuxiliaryCoefficientDegree
      (∑ j : Fin (n+1),MvPolynomial.C (f (MvPolynomial.C (lambda j))) *
        MvPolynomial.X (j.natAdd n).succ) B :=
    field_coefficient_degree_linear_form (fun j => f (MvPolynomial.C (lambda j)))
      (fun j => (j.natAdd n).succ) B hl
  have hZLine : AuxiliaryCoefficientDegree
      (MvPolynomial.X 0 *
        (∑ j : Fin (n+1),MvPolynomial.C (f (MvPolynomial.C (lambda j))) *
          MvPolynomial.X (j.natAdd n).succ) :
        MvPolynomial (Fin (N+1)) (MvPolynomial τ L)) B := by
    simpa using (AuxiliaryCoefficientDegree.X (K:=L) (τ:=τ) (0 : Fin (N+1))).mul hLine
  have hW : AuxiliaryCoefficientDegree
      (∑ j : Fin N,MvPolynomial.C ((f (MvPolynomial.X 1))^(j.val+1)) *
        MvPolynomial.X j.succ^2) N :=
    field_coefficient_degree_weighted_squares N _ (hAux 1)
  rw [mapped_auxiliary_HForm]
  exact ((hT.mono (by omega)).sub (hZLine.mono (by omega))).add (hW.mono (by omega))

end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
namespace APSCounting893.Main
lemma shiftPolynomial_pderiv {K σ : Type} [CommRing K] (r : σ → K) (p : MvPolynomial σ K) (i : σ) :
    MvPolynomial.pderiv i (shiftPolynomial r p)=shiftPolynomial r (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a=>simp [shiftPolynomial]
  | add p q hp hq=>simpa only [shiftPolynomial,map_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>
    simp only [shiftPolynomial] at *
    change MvPolynomial.pderiv i ((MvPolynomial.bind₁ (fun j=>MvPolynomial.X j+MvPolynomial.C (r j))) p)=
      (MvPolynomial.bind₁ (fun j=>MvPolynomial.X j+MvPolynomial.C (r j))) (MvPolynomial.pderiv i p) at hp
    obtain rfl|h:=eq_or_ne j i
    · simp [hp,Derivation.leibniz,smul_eq_mul]
    · simp [hp,Derivation.leibniz,smul_eq_mul,MvPolynomial.pderiv_X_of_ne h]
lemma eval_zero_shiftPolynomial {K σ : Type} [CommRing K] (r : σ → K) (p : MvPolynomial σ K) :
    MvPolynomial.eval (fun _=>0) (shiftPolynomial r p)=MvPolynomial.eval r p := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [shiftPolynomial]
  | add p q hp hq=>simpa only [shiftPolynomial,map_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>simpa [shiftPolynomial,map_mul] using congrArg (fun a=>a*r j) hp
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
namespace APSCounting893.Main
lemma coefficient_zero_eq_eval_zero {K σ : Type} [CommRing K] (p : MvPolynomial σ K) :
    p.coeff 0=MvPolynomial.eval (fun _=>0) p := by
  simpa only [MvPolynomial.eval_zero'] using (show p.coeff 0=MvPolynomial.constantCoeff p from rfl)
lemma coefficient_single_eq_eval_zero_pderiv {K σ : Type} [CommRing K]
    (p : MvPolynomial σ K) (i : σ) :
    p.coeff (Finsupp.single i 1)=MvPolynomial.eval (fun _=>0) (MvPolynomial.pderiv i p) := by
  classical
  rw [←coefficient_zero_eq_eval_zero,MvPolynomial.coeff_pderiv]
  simp
lemma shiftPolynomial_constant_coefficient {K σ : Type} [CommRing K] (r : σ → K) (p : MvPolynomial σ K) :
    (shiftPolynomial r p).coeff 0=MvPolynomial.eval r p := by
  rw [coefficient_zero_eq_eval_zero,eval_zero_shiftPolynomial]
lemma shiftPolynomial_linear_coefficient {K σ : Type} [CommRing K]
    (r : σ → K) (p : MvPolynomial σ K) (i : σ) :
    (shiftPolynomial r p).coeff (Finsupp.single i 1)=MvPolynomial.eval r (MvPolynomial.pderiv i p) := by
  rw [coefficient_single_eq_eval_zero_pderiv,shiftPolynomial_pderiv,eval_zero_shiftPolynomial]
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def polynomialAtParameter {K : Type} [CommRing K] (n : ℕ) :
    Polynomial K →+* MvPolynomial (Fin (n+1)) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
noncomputable def flattenPolynomialParameter {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) : MvPolynomial (Fin (n+1)) K :=
  MvPolynomial.eval₂Hom (polynomialAtParameter n) (fun j=>MvPolynomial.X j.succ) p
lemma polynomialAtParameter_pderiv_succ {K : Type} [CommRing K] {n : ℕ} (p : Polynomial K) (i : Fin n) :
    MvPolynomial.pderiv i.succ (polynomialAtParameter n p)=0 := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only [map_add,hp,hq,add_zero]
  | monomial k a=>
    simp only [polynomialAtParameter,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial]
    simp [Derivation.leibniz,smul_eq_mul,MvPolynomial.pderiv_X_of_ne (Ne.symm (Fin.succ_ne_zero i))]
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma flatten_polynomial_parameter_monomial {K : Type} [CommRing K] {n : ℕ}
    (u : Fin n →₀ ℕ) (r : ℕ) (a : K) :
    flattenPolynomialParameter (MvPolynomial.monomial u (Polynomial.monomial r a)) =
      MvPolynomial.monomial (u.cons r) a := by
  classical
  rw [flattenPolynomialParameter,MvPolynomial.eval₂Hom_monomial]
  simp only [polynomialAtParameter,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,
    MvPolynomial.monomial_eq,Finsupp.prod_pow]
  rw [Fin.prod_univ_succ]
  simp only [Finsupp.cons_zero,Finsupp.cons_succ]
  ring
lemma flatten_polynomial_parameter_coeff {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) (u : Fin n →₀ ℕ) (r : ℕ) :
    (flattenPolynomialParameter p).coeff (u.cons r) = (p.coeff u).coeff r := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [flattenPolynomialParameter,map_add,MvPolynomial.coeff_add,Polynomial.coeff_add] at hp hq ⊢
    rw [hp,hq]
  | monomial v a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      simp only [flattenPolynomialParameter,map_add,MvPolynomial.coeff_add,
        Polynomial.coeff_add] at ha hb ⊢
      rw [ha,hb]
    | monomial j a =>
      rw [flatten_polynomial_parameter_monomial,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
      by_cases huv : v = u
      · subst v
        by_cases hj : j = r
        · subst j
          simp
        · have hne : u.cons j ≠ u.cons r := by
            intro h
            exact hj (congrArg (fun e : Fin (n+1) →₀ ℕ => e 0) h)
          simp [hne,hj,Ne.symm hj,Polynomial.coeff_monomial]
      · have hne : v.cons j ≠ u.cons r := by
          intro h
          apply huv
          ext i
          exact congrArg (fun e : Fin (n+1) →₀ ℕ => e i.succ) h
        simp [hne,huv,Ne.symm huv]
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma polynomial_at_parameter_degree_le {R : Type} [CommRing R] [Nontrivial R]
    (n : ℕ) (p : Polynomial R) :
    (polynomialAtParameter n p).totalDegree≤p.natDegree := by
  classical
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro j hj
  rw [map_mul,map_pow]
  change ((polynomialAtParameter n (Polynomial.C (p.coeff j))) *
    polynomialAtParameter n Polynomial.X^j).totalDegree≤p.natDegree
  have hC : polynomialAtParameter n (Polynomial.C (p.coeff j))=MvPolynomial.C (p.coeff j) := by
    simp [polynomialAtParameter]
  have hX : polynomialAtParameter n (Polynomial.X : Polynomial R)=MvPolynomial.X 0 := by
    simp [polynomialAtParameter]
  rw [hC,hX]
  calc
    _ ≤ (MvPolynomial.C (p.coeff j) : MvPolynomial (Fin (n+1)) R).totalDegree+
        (MvPolynomial.X (0 : Fin (n+1))^j : MvPolynomial (Fin (n+1)) R).totalDegree := totalDegree_mul _ _
    _ ≤ 0+j := Nat.add_le_add (by simp) (by
      simpa only [MvPolynomial.totalDegree_X,Nat.mul_one] using
        (totalDegree_pow (MvPolynomial.X (0 : Fin (n+1)) : MvPolynomial (Fin (n+1)) R) j))
    _ ≤ p.natDegree := by simpa using Polynomial.le_natDegree_of_mem_supp j hj

lemma parametric_auxiliary_form_degree_proof
    (R : Type) [CommRing R] [Nontrivial R] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) (Polynomial R))
    (c alpha : Fin n → Polynomial R) (lambda : Fin (n+1) → Polynomial R)
    (A B : ℕ) (hF : ∀ j e,((F j).coeff e).natDegree≤A)
    (hc : ∀ j,(c j).natDegree≤B) (ha : ∀ j,(alpha j).natDegree≤B)
    (hl : ∀ j,(lambda j).natDegree≤B) (d : Fin (n+(n+1)) → ℕ) :
    let forms : Fin (n+(n+1)+1) →
        MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial R)) :=
      Fin.lastCases (auxiliaryHForm lambda) (auxiliaryPerturbedEquation F c alpha d)
    ∀ i e,(flattenPolynomialParameter ((forms i).coeff e)).totalDegree≤A+B+(n+(n+1))+1 := by
  classical
  dsimp only
  let f : MvPolynomial (Fin 4) (Polynomial R) →+* MvPolynomial (Fin 5) R :=
    MvPolynomial.eval₂Hom (polynomialAtParameter 4) (fun i : Fin 4 => MvPolynomial.X i.succ)
  have hF' (j : Fin (n+1)) : AuxiliaryCoefficientDegree (MvPolynomial.map (f.comp MvPolynomial.C) (F j)) A := by
    intro e
    rw [MvPolynomial.coeff_map]
    simp only [RingHom.comp_apply,f,MvPolynomial.eval₂Hom_C]
    change (polynomialAtParameter 4 ((F j).coeff e)).totalDegree≤A
    exact (polynomial_at_parameter_degree_le 4 _).trans (hF j e)
  have hParam (p : Polynomial R) : (f (MvPolynomial.C p)).totalDegree≤p.natDegree := by
    simp only [f,MvPolynomial.eval₂Hom_C]
    change (polynomialAtParameter 4 p).totalDegree≤p.natDegree
    exact polynomial_at_parameter_degree_le 4 p
  have hAux (v : Fin 4) : (f (MvPolynomial.X v)).totalDegree≤1 := by simp [f]
  let H := A+B+(n+(n+1))+1
  have hPert (i : Fin (n+(n+1))) : AuxiliaryCoefficientDegree
      (MvPolynomial.map f (auxiliaryPerturbedEquation F c alpha d i)) H :=
    (parametric_mapped_auxiliary_perturbation_degree F c alpha f A B hF'
      (fun j => (hParam (c j)).trans (hc j))
      (fun j => (hParam (alpha j)).trans (ha j)) hAux d i).mono (by dsimp [H];omega)
  have hH : AuxiliaryCoefficientDegree (MvPolynomial.map f (auxiliaryHForm lambda)) H :=
    (generator_mapped_auxiliary_separating_degree lambda f B
      (fun j => (hParam (lambda j)).trans (hl j)) hAux).mono (by dsimp [H];omega)
  intro i e
  have hMapped : AuxiliaryCoefficientDegree (MvPolynomial.map f
      (Fin.lastCases (auxiliaryHForm lambda) (auxiliaryPerturbedEquation F c alpha d) i)) H := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last] using hH
    · simpa only [Fin.lastCases_castSucc] using hPert j
  have he := hMapped e
  rw [MvPolynomial.coeff_map] at he
  exact he
end APSCounting893.Main
end Component_13

section Component_14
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
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial

lemma totalDegree_eval₂_bounded_types {K L σ τ : Type} [CommRing K] [CommRing L] [Fintype σ]
    (f : K →+* L) (g : σ → MvPolynomial τ L) (D : ℕ)
    (hg : ∀ i,(g i).totalDegree ≤ D) (p : MvPolynomial σ K) :
    (eval₂Hom (MvPolynomial.C.comp f) g p).totalDegree ≤ D*p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [RingHom.coe_comp,Function.comp_apply,totalDegree_C,zero_add]
  rw [Finsupp.prod_pow]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))))
  rw [←Finset.sum_mul]
  simpa [Finsupp.sum_fintype,Nat.mul_comm] using Nat.mul_le_mul_right D (le_totalDegree he)

lemma homogeneousResultant_auxiliary_degree {K τ : Type} [CommRing K] {n : ℕ}
    (d : Fin (n+1) → ℕ) (hd : ∀ i,0 < d i)
    (G : Fin (n+1) → MvPolynomial (Fin (n+1)) (MvPolynomial τ K)) (D : ℕ)
    (hG : ∀ i,AuxiliaryCoefficientDegree (G i) D) :
    (homogeneousResultant d G).totalDegree ≤ D*(∑ i,∏ j ∈ Finset.univ.erase i,d j) := by
  have hf : (Int.castRingHom (MvPolynomial τ K))=
      MvPolynomial.C.comp (Int.castRingHom K) := by ext z;simp
  unfold homogeneousResultant
  rw [hf]
  apply (totalDegree_eval₂_bounded_types (Int.castRingHom K)
    (fun v : ResultantVNP.CoeffVar d => (G v.1).coeff v.2.val) D
    (fun v => hG v.1 v.2.val) (universalResultant d)).trans
  exact Nat.mul_le_mul_left D (universalResultant_totalDegree_le d hd)

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma joint_symbolic_parametric_resultant_degree_proof
    (R : Type) [CommRing R] [Nontrivial R] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) (Polynomial R))
    (A : ℕ) (hF : ∀ j e,((F j).coeff e).natDegree≤A)
    (d : Fin (n+(n+1)) → ℕ) (hd : ∀ i,0<d i) :
    (flattenPolynomialParameter (fieldSymbolicAuxiliaryResultant F d)).totalDegree≤
      (A+(n+(n+1))+2)*
        (∑ i : Fin (n+(n+1)+1),∏ j∈Finset.univ.erase i,Fin.lastCases 2 d j) := by
  let s := n+n+(n+1)
  let N := n+(n+1)
  let f : MvPolynomial (Fin 4) (MvPolynomial (Fin s) (Polynomial R)) →+*
      MvPolynomial (Fin (s+4+1)) R :=
    (MvPolynomial.eval₂Hom (polynomialAtParameter (s+4)) (fun i => MvPolynomial.X i.succ)).comp
      (fieldParameterAuxiliaryFlatten s)
  let F' : Fin (n+1) → MvPolynomial (Fin n) (MvPolynomial (Fin s) (Polynomial R)) :=
    fun j => MvPolynomial.map MvPolynomial.C (F j)
  let p := fieldSymbolicSampleCoordinates (Polynomial R) n
  have hC (q : Polynomial R) : f (MvPolynomial.C (MvPolynomial.C q))=polynomialAtParameter (s+4) q := by
    simp [f,fieldParameterAuxiliaryFlatten]
  have hF' (j : Fin (n+1)) : AuxiliaryCoefficientDegree (MvPolynomial.map (f.comp MvPolynomial.C) (F' j)) A := by
    intro e
    simp only [F',MvPolynomial.coeff_map,RingHom.comp_apply,hC]
    exact (polynomial_at_parameter_degree_le (s+4) _).trans (hF j e)
  have hParam (i : Fin s) : (f (MvPolynomial.C (MvPolynomial.X i))).totalDegree≤1 := by
    simp [f,fieldParameterAuxiliaryFlatten]
  have hAux (i : Fin 4) : (f (MvPolynomial.X i)).totalDegree≤1 := by
    simp [f,fieldParameterAuxiliaryFlatten]
  have hForms (i : Fin (N+1)) : AuxiliaryCoefficientDegree
      (MvPolynomial.map f (Fin.lastCases (auxiliaryHForm p.2.2)
        (auxiliaryPerturbedEquation F' p.1 p.2.1 d) i)) (A+N+2) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last]
      exact (generator_mapped_auxiliary_separating_degree p.2.2 f 1
        (fun j => hParam (j.natAdd (n+n))) hAux).mono (by omega)
    · simp only [Fin.lastCases_castSucc]
      exact (parametric_mapped_auxiliary_perturbation_degree F' p.1 p.2.1 f A 1 hF'
        (fun j => hParam ((j.castAdd n).castAdd (n+1)))
        (fun j => hParam ((j.natAdd n).castAdd (n+1))) hAux d j).mono (by dsimp [N];omega)
  change (f (auxiliaryResultant F' p.1 p.2.1 p.2.2 d)).totalDegree≤_
  unfold auxiliaryResultant
  rw [homogeneousResultant_coefficient_map f (Fin.lastCases 2 d)
    (Fin.lastCases (auxiliaryHForm p.2.2) (auxiliaryPerturbedEquation F' p.1 p.2.1 d))]
  apply homogeneousResultant_auxiliary_degree
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simpa using hd j
  · exact hForms
end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def kroneckerParameterSpecialization {K : Type} [CommRing K]
    (s k B : ℕ) : MvPolynomial (Fin (s+(k+1))) K →+* MvPolynomial (Fin (k+1)) (Polynomial K) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
    (Fin.addCases (fun i : Fin s => MvPolynomial.C (Polynomial.X^(B^i.val))) MvPolynomial.X)
lemma kronecker_nested_trailing_zero_test_any_field_proof
    (K : Type) [Field K] (s k D B : ℕ)
    (R : MvPolynomial (Fin (s+(k+1))) K) (hR : R≠0) (hD : R.totalDegree≤D)
    (hB : D<B) :
    MvPolynomial.eval (fun _ : Fin (k+1) => (0:Polynomial K))
        (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc))
          (kroneckerParameterSpecialization s k B R))=0 ↔
      MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.addCases MvPolynomial.X (fun _ : Fin (k+1) => 0))
        (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc.natAdd s)) R)=0 := by
  exact kronecker_nested_trailing_zero_test_any_field K s k D B R hR hD hB
end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
lemma option_right_monomial {R σ:Type} [CommSemiring R] (m:Option σ →₀ ℕ) (r:R) :
    optionEquivRight R σ (monomial m r)=monomial m.some (Polynomial.monomial (m none) r) := by
  rw [optionEquivRight_apply,aeval_monomial,Finsupp.prod_option_index]
  · rw [MvPolynomial.monomial_eq,←Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.algebraMap_apply,MvPolynomial.algebraMap_eq,Option.elim_none,
      Option.elim_some,map_mul,mul_assoc]
    simp only [mul_comm,map_finsuppProd,map_pow]
    rfl
  · simp
  · intros;rw [pow_add]
lemma option_right_coefficient {R σ:Type} [CommSemiring R]
    (n:Option σ →₀ ℕ) (P:MvPolynomial (Option σ) R) :
    ((optionEquivRight R σ P).coeff n.some).coeff (n none)=P.coeff n := by
  induction P using MvPolynomial.induction_on' generalizing n with
  | monomial m r=>
    classical
    rw [option_right_monomial]
    simp only [MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,apply_ite,Polynomial.coeff_zero]
    by_cases hm:m=n
    · simp [hm]
    · rw [if_neg hm]
      by_cases hSome:m.some=n.some
      · rw [if_pos hSome,Polynomial.coeff_monomial]
        have hNone:m none≠n none := by
          intro hNone
          apply hm
          apply Finsupp.ext
          intro i
          cases i with
          | none=>exact hNone
          | some i=>exact congrArg (fun e:σ →₀ ℕ=>e i) hSome
        simp only [hNone,ite_false]
      · rw [if_neg hSome,Polynomial.coeff_zero]
  | add P Q hP hQ=>
    simp only [map_add,MvPolynomial.coeff_add,Polynomial.coeff_add,hP,hQ]
lemma option_right_coefficient_aux {R σ:Type} [CommSemiring R]
    (e:σ →₀ ℕ) (P:MvPolynomial (Option σ) R) (k:ℕ) :
    ((optionEquivRight R σ P).coeff e).coeff k=P.coeff (e.optionElim k) := by
  simpa using option_right_coefficient (e.optionElim k) P
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
noncomputable def finitePolynomialCoefficientEquiv (R:Type) [CommSemiring R] (n:ℕ) :
    MvPolynomial (Fin (n+1)) R ≃ₐ[R] MvPolynomial (Fin n) (Polynomial R) :=
  (MvPolynomial.renameEquiv R (_root_.finSuccEquiv n)).trans (MvPolynomial.optionEquivRight R (Fin n))
lemma finite_polynomial_coefficient_equiv_coeff {R:Type} [CommSemiring R] (n:ℕ)
    (P:MvPolynomial (Fin (n+1)) R) (e:Fin n →₀ ℕ) (k:ℕ) :
    ((finitePolynomialCoefficientEquiv R n P).coeff e).coeff k=P.coeff (e.cons k) := by
  change ((optionEquivRight R (Fin n) (rename (_root_.finSuccEquiv n) P)).coeff e).coeff k=_
  rw [option_right_coefficient_aux]
  have hMap:(e.cons k).mapDomain (_root_.finSuccEquiv n)=e.optionElim k := by
    apply Finsupp.ext
    intro i
    cases i <;> simp
  rw [←hMap,MvPolynomial.coeff_rename_mapDomain _ (_root_.finSuccEquiv n).injective]
lemma finite_polynomial_coefficient_degree_lt (n B:ℕ) (hB:0 < B)
    (P:MvPolynomial (Fin (n+1)) ℤ)
    (hSupport:∀m∈P.support,∀i,m i < B) (e:Fin n →₀ ℕ) :
    ((finitePolynomialCoefficientEquiv ℤ n P).coeff e).natDegree < B := by
  by_cases hZero:(finitePolynomialCoefficientEquiv ℤ n P).coeff e=0
  · simpa only [hZero,Polynomial.natDegree_zero] using hB
  · have hCoeff:((finitePolynomialCoefficientEquiv ℤ n P).coeff e).coeff
        ((finitePolynomialCoefficientEquiv ℤ n P).coeff e).natDegree≠0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hZero
    rw [finite_polynomial_coefficient_equiv_coeff] at hCoeff
    have hh:=hSupport _ (MvPolynomial.mem_support_iff.mpr hCoeff) 0
    simpa using hh
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma finite_polynomial_coefficient_equiv_flatten {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial R)) :
    finitePolynomialCoefficientEquiv R n (flattenPolynomialParameter p) = p := by
  ext u r
  rw [finite_polynomial_coefficient_equiv_coeff,flatten_polynomial_parameter_coeff]
lemma generator_auxiliary_flatten_eq_equiv_symm {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial R)) :
    flattenPolynomialParameter p = (finitePolynomialCoefficientEquiv R n).symm p := by
  apply (finitePolynomialCoefficientEquiv R n).injective
  rw [finite_polynomial_coefficient_equiv_flatten,AlgEquiv.apply_symm_apply]
end APSCounting893.Main
end Component_20

section Component_21

set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main

lemma coefficientIn_zero {K : Type} [CommRing K] {n : ℕ} (v : Fin n) (k : ℕ) :
    coefficientIn v k (0 : MvPolynomial (Fin n) K) = 0 := by
  simp [coefficientIn]

lemma coefficientIn_monomial {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (e : Fin n →₀ ℕ) (a : K) :
    coefficientIn v k (monomial e a) =
      if e v = k then monomial (e - Finsupp.single v k) a else 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha, coefficientIn_zero]
  · simp [coefficientIn, support_monomial, ha]

lemma coefficientIn_add {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p q : MvPolynomial (Fin n) K) :
    coefficientIn v k (p + q) = coefficientIn v k p + coefficientIn v k q := by
  classical
  change Finsupp.sum (AddMonoidAlgebra.coeff (p + q))
    (fun e a => if e v = k then monomial (e - Finsupp.single v k) a else 0) =
    Finsupp.sum (AddMonoidAlgebra.coeff p)
      (fun e a => if e v = k then monomial (e - Finsupp.single v k) a else 0) +
    Finsupp.sum (AddMonoidAlgebra.coeff q)
      (fun e a => if e v = k then monomial (e - Finsupp.single v k) a else 0)
  rw [AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index
  · intro e; split_ifs <;> simp
  · intro e a b; split_ifs <;> simp

lemma coefficientIn_sum {K : Type} [CommRing K] {n : ℕ} {ι : Type}
    (v : Fin n) (k : ℕ) (s : Finset ι) (p : ι → MvPolynomial (Fin n) K) :
    coefficientIn v k (∑ i ∈ s, p i) = ∑ i ∈ s, coefficientIn v k (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coefficientIn_zero]
  | @insert i s hi ih => simp [hi, coefficientIn_add, ih]

lemma coefficientIn_coeff {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) (e : Fin n →₀ ℕ) :
    (coefficientIn v k p).coeff e =
      if e v = 0 then p.coeff (e + Finsupp.single v k) else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [coefficientIn_add, coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial d a =>
    rw [coefficientIn_monomial]
    by_cases hd : d v = k
    · rw [if_pos hd]
      by_cases he : e v = 0
      · rw [if_pos he, coeff_monomial, coeff_monomial]
        have hle : Finsupp.single v k ≤ d := Finsupp.single_le_iff.mpr hd.ge
        have hi : d - Finsupp.single v k = e ↔ d = e + Finsupp.single v k := by
          constructor
          · intro h; rw [← h, tsub_add_cancel_of_le hle]
          · intro h; simp [h]
        simp only [hi]
      · rw [if_neg he, coeff_monomial]
        have hi : d - Finsupp.single v k ≠ e := by
          intro h
          have := congrArg (fun f : Fin n →₀ ℕ => f v) h
          simp [Finsupp.tsub_apply, hd] at this
          exact he this.symm
        simp [hi]
    · rw [if_neg hd, coeff_zero]
      split_ifs with he
      · rw [coeff_monomial]
        have hi : d ≠ e + Finsupp.single v k := by
          intro h; apply hd
          simpa [he] using congrArg (fun f : Fin n →₀ ℕ => f v) h
        simp [hi]
      · rfl

lemma coefficientIn_ne_zero_iff {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    coefficientIn v k p ≠ 0 ↔ ∃ e ∈ p.support, e v = k := by
  classical
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_coeff_ne_zero h
    rw [coefficientIn_coeff] at he
    split_ifs at he with hv
    · refine ⟨e + Finsupp.single v k, mem_support_iff.mpr he, ?_⟩
      simp [hv]
    · exact (he rfl).elim
  · rintro ⟨e, he, hv⟩ h
    have ha : (e - Finsupp.single v k) v = 0 := by simp [Finsupp.tsub_apply, hv]
    have hb : e - Finsupp.single v k + Finsupp.single v k = e :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hv.ge)
    have := congrArg (coeff (e - Finsupp.single v k)) h
    simpa [coefficientIn_coeff, ha, hb, mem_support_iff.mp he] using this

lemma trailingCoefficient_ne_zero {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (hp : p ≠ 0) :
    trailingCoefficient v p ≠ 0 := by
  classical
  have hs : p.support.Nonempty := support_nonempty.mpr hp
  rw [trailingCoefficient, dif_pos hs, coefficientIn_ne_zero_iff]
  exact Finset.mem_image.mp (Finset.min'_mem _ (hs.image _))

lemma coefficientIn_totalDegree_le {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    (coefficientIn v k p).totalDegree ≤ p.totalDegree := by
  classical
  unfold totalDegree
  apply Finset.sup_le
  intro e he
  have hc := mem_support_iff.mp he
  rw [coefficientIn_coeff] at hc
  split_ifs at hc with hv
  · have hd := le_totalDegree (mem_support_iff.mpr hc)
    have hadd : (e + Finsupp.single v k).sum (fun _ a => a) =
        e.sum (fun _ a => a) + k := by
      simp [Finsupp.sum_add_index']
    rw [hadd] at hd
    exact (Nat.le_add_right _ _).trans hd
  · exact (hc rfl).elim

lemma trailingCoefficient_totalDegree_le {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) :
    (trailingCoefficient v p).totalDegree ≤ p.totalDegree := by
  classical
  unfold trailingCoefficient
  split_ifs
  · exact coefficientIn_totalDegree_le ..
  · simp

lemma trailingCoefficient_eq_of_min {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (k : ℕ)
    (hk : coefficientIn v k p ≠ 0)
    (hmin : ∀ j < k, coefficientIn v j p = 0) :
    trailingCoefficient v p = coefficientIn v k p := by
  classical
  obtain ⟨e, he, hv⟩ := (coefficientIn_ne_zero_iff v k p).mp hk
  have hs : p.support.Nonempty := ⟨e, he⟩
  rw [trailingCoefficient, dif_pos hs]
  congr 1
  apply le_antisymm
  · apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨e, he, hv⟩
  · by_contra h
    have hlt := Nat.lt_of_not_ge h
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hs.image (fun e => e v)))
    have hz := hmin _ hlt
    exact ((coefficientIn_ne_zero_iff v _ p).mpr ⟨d, hd, heq⟩) hz

lemma coefficientIn_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    coefficientIn v k (MvPolynomial.map f p) =
      MvPolynomial.map f (coefficientIn v k p) := by
  classical
  ext e
  simp only [coefficientIn_coeff, coeff_map]
  split_ifs <;> simp


end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma flatten_polynomial_parameter_zero {R : Type} [CommRing R] (n : ℕ) :
    flattenPolynomialParameter (0 : MvPolynomial (Fin n) (Polynomial R))=0 := by
  simp [flattenPolynomialParameter]
lemma flatten_polynomial_parameter_injective {R : Type} [CommRing R] (n : ℕ) :
    Function.Injective (flattenPolynomialParameter (K:=R) (n:=n)) := by
  intro p q h
  rw [generator_auxiliary_flatten_eq_equiv_symm,generator_auxiliary_flatten_eq_equiv_symm] at h
  exact (finitePolynomialCoefficientEquiv R n).symm.injective h
lemma flatten_polynomial_parameter_coefficientIn {R : Type} [CommRing R] {n : ℕ}
    (v : Fin n) (d : ℕ) (p : MvPolynomial (Fin n) (Polynomial R)) :
    flattenPolynomialParameter (coefficientIn v d p)=
      coefficientIn v.succ d (flattenPolynomialParameter p) := by
  classical
  ext a
  let e : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => a i.succ)
  have ha : e.cons (a 0)=a := by
    ext i
    exact Fin.cases (by simp) (fun i => by simp [e]) i
  rw [←ha,flatten_polynomial_parameter_coeff,coefficientIn_coeff,coefficientIn_coeff]
  simp only [Finsupp.cons_succ]
  have hAdd : e.cons (a 0)+Finsupp.single v.succ d=(e+Finsupp.single v d).cons (a 0) := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp only [Finsupp.add_apply,Finsupp.cons_succ]
      congr 1
      by_cases hi : v=i
      · subst i
        simp
      · have hs : v.succ≠i.succ := fun h => hi (Fin.succ_injective n h)
        simp [Finsupp.single_apply,hi,hs]
  split_ifs
  · rw [hAdd,flatten_polynomial_parameter_coeff]
  · simp
lemma flatten_polynomial_parameter_trailingCoefficient {R : Type} [CommRing R] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) (Polynomial R)) :
    flattenPolynomialParameter (trailingCoefficient v p)=
      trailingCoefficient v.succ (flattenPolynomialParameter p) := by
  classical
  by_cases hp : p=0
  · subst p
    simp [trailingCoefficient,flattenPolynomialParameter]
  · have hs : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
    let k := (p.support.image (fun e => e v)).min' (hs.image _)
    have hTC : trailingCoefficient v p=coefficientIn v k p := by
      simp only [trailingCoefficient,dif_pos hs]
      rfl
    have hk : coefficientIn v.succ k (flattenPolynomialParameter p)≠0 := by
      rw [←flatten_polynomial_parameter_coefficientIn,←hTC]
      simpa only [flatten_polynomial_parameter_zero] using (flatten_polynomial_parameter_injective (R:=R) n).ne
        (trailingCoefficient_ne_zero v p hp)
    have hMin : ∀ j<k,coefficientIn v.succ j (flattenPolynomialParameter p)=0 := by
      intro j hj
      rw [←flatten_polynomial_parameter_coefficientIn]
      have hz : coefficientIn v j p=0 := by
        by_contra hn
        obtain ⟨e,he,hev⟩ := (coefficientIn_ne_zero_iff v j p).mp hn
        have hle : k≤j := by
          rw [←hev]
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ he)
        omega
      rw [hz,flatten_polynomial_parameter_zero]
    rw [trailingCoefficient_eq_of_min v.succ _ k hk hMin,←flatten_polynomial_parameter_coefficientIn,←hTC]
lemma flatten_polynomial_parameter_nestedTrailing {R : Type} [CommRing R] {n : ℕ}
    (order : List (Fin n)) (p : MvPolynomial (Fin n) (Polynomial R)) :
    flattenPolynomialParameter (nestedTrailing order p)=
      nestedTrailing (order.map Fin.succ) (flattenPolynomialParameter p) := by
  induction order generalizing p with
  | nil => rfl
  | cons v order ih =>
    change flattenPolynomialParameter (nestedTrailing order (trailingCoefficient v p))=
      nestedTrailing (order.map Fin.succ) (trailingCoefficient v.succ (flattenPolynomialParameter p))
    rw [←flatten_polynomial_parameter_trailingCoefficient]
    exact ih _
end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma flatten_polynomial_parameter_constant_slice {K : Type} [CommRing K] (s : ℕ)
    (p : MvPolynomial (Fin (s+4)) (Polynomial K)) :
    flattenPolynomialParameter
      (MvPolynomial.eval₂Hom MvPolynomial.C (Fin.addCases MvPolynomial.X (fun _ : Fin 4 => 0)) p)=
    MvPolynomial.eval₂Hom MvPolynomial.C (Fin.addCases (m:=s+1) (n:=4) MvPolynomial.X (fun _ : Fin 4 => 0))
      (flattenPolynomialParameter p) := by
  let freeze : MvPolynomial (Fin (s+4)) (Polynomial K) →+* MvPolynomial (Fin s) (Polynomial K) :=
    MvPolynomial.eval₂Hom MvPolynomial.C (Fin.addCases MvPolynomial.X (fun _ : Fin 4 => 0))
  let freezeJoint : MvPolynomial (Fin (s+4+1)) K →+* MvPolynomial (Fin (s+1)) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C (Fin.addCases (m:=s+1) (n:=4) MvPolynomial.X (fun _ : Fin 4 => 0))
  let flat : MvPolynomial (Fin s) (Polynomial K) →+* MvPolynomial (Fin (s+1)) K :=
    MvPolynomial.eval₂Hom (polynomialAtParameter s) (fun j => MvPolynomial.X j.succ)
  let flatJoint : MvPolynomial (Fin (s+4)) (Polynomial K) →+* MvPolynomial (Fin (s+4+1)) K :=
    MvPolynomial.eval₂Hom (polynomialAtParameter (s+4)) (fun j => MvPolynomial.X j.succ)
  have hPoly : freezeJoint.comp (polynomialAtParameter (s+4))=polynomialAtParameter s := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [freezeJoint,polynomialAtParameter]
    · have hZero : (0 : Fin (s+4+1))=(0 : Fin (s+1)).castAdd 4 := rfl
      simp [freezeJoint,polynomialAtParameter,hZero]
  have hComp : flat.comp freeze=freezeJoint.comp flatJoint := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,flat,freeze,flatJoint,MvPolynomial.eval₂Hom_C]
      change polynomialAtParameter s a=freezeJoint (polynomialAtParameter (s+4) a)
      exact (congrArg (fun f : Polynomial K →+* MvPolynomial (Fin (s+1)) K => f a) hPoly).symm
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have hIndex : (j.castAdd 4).succ=j.succ.castAdd 4 := by ext;rfl
        simp [flat,freeze,freezeJoint,flatJoint,hIndex]
      · have hIndex : (j.natAdd s).succ=j.natAdd (s+1) := by ext;simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        simp [flat,freeze,freezeJoint,flatJoint,hIndex]
  exact congrArg (fun f : MvPolynomial (Fin (s+4)) (Polynomial K) →+* MvPolynomial (Fin (s+1)) K => f p) hComp
end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma polynomial_parameter_kronecker_zero_test (K : Type) [Field K] (s M B : ℕ)
    (p : MvPolynomial (Fin (s+4)) (Polynomial K)) (hp : p≠0)
    (hDegree : (flattenPolynomialParameter p).totalDegree≤M) (hB : M<B) :
    MvPolynomial.eval (fun _ : Fin 4 => (0:Polynomial K))
      (nestedTrailing (List.ofFn (fun j : Fin 3 => j.castSucc))
        (kroneckerParameterSpecialization (s+1) 3 B (flattenPolynomialParameter p)))=0 ↔
    MvPolynomial.eval₂Hom MvPolynomial.C
      (Fin.addCases MvPolynomial.X (fun _ : Fin 4 => 0))
      (nestedTrailing (List.ofFn (fun j : Fin 3 => j.castSucc.natAdd s)) p)=0 := by
  have hFlat : flattenPolynomialParameter p≠0 := by
    intro h
    apply hp
    apply flatten_polynomial_parameter_injective (R:=K) (s+4)
    rw [h,flatten_polynomial_parameter_zero]
  have h := kronecker_nested_trailing_zero_test_any_field_proof K (s+1) 3 M B
    (flattenPolynomialParameter p) hFlat hDegree hB
  have hOrder : (List.ofFn (fun j : Fin 3 => j.castSucc.natAdd s)).map Fin.succ=
      List.ofFn (fun j : Fin 3 => j.castSucc.natAdd (s+1)) := by
    simp only [List.map_ofFn]
    congr 1
    funext j
    apply Fin.ext
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  rw [←hOrder,←flatten_polynomial_parameter_nestedTrailing,←flatten_polynomial_parameter_constant_slice] at h
  apply h.trans
  constructor
  · intro hz
    apply flatten_polynomial_parameter_injective (R:=K) s
    rw [hz,flatten_polynomial_parameter_zero]
  · intro hz
    rw [hz,flatten_polynomial_parameter_zero]
end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma extension_trailingCoefficient_map {R S : Type} [CommRing R] [CommRing S]
    {n : ℕ} (phi : R →+* S) (hphi : Function.Injective phi)
    (v : Fin n) (p : MvPolynomial (Fin n) R) :
    trailingCoefficient v (MvPolynomial.map phi p) =
      MvPolynomial.map phi (trailingCoefficient v p) := by
  classical
  unfold trailingCoefficient
  simp only [MvPolynomial.support_map_of_injective p hphi]
  split_ifs
  · exact coefficientIn_map phi v _ p
  · simp
lemma extension_nestedTrailing_map {R S : Type} [CommRing R] [CommRing S]
    {n : ℕ} (phi : R →+* S) (hphi : Function.Injective phi)
    (order : List (Fin n)) (p : MvPolynomial (Fin n) R) :
    nestedTrailing order (MvPolynomial.map phi p) =
      MvPolynomial.map phi (nestedTrailing order p) := by
  induction order generalizing p with
  | nil => rfl
  | cons v order ih =>
    change nestedTrailing order (trailingCoefficient v (MvPolynomial.map phi p)) = _
    rw [extension_trailingCoefficient_map phi hphi]
    exact ih _
lemma extension_constant_slice_map {R S : Type} [CommRing R] [CommRing S]
    {s q : ℕ} (phi : R →+* S) (p : MvPolynomial (Fin (s+q)) R) :
    MvPolynomial.eval₂Hom C (Fin.addCases X (fun _ : Fin q => 0)) (MvPolynomial.map phi p) =
      MvPolynomial.map phi (MvPolynomial.eval₂Hom C (Fin.addCases X (fun _ : Fin q => 0)) p) := by
  have h : (MvPolynomial.eval₂Hom C (Fin.addCases X (fun _ : Fin q => 0)) :
      MvPolynomial (Fin (s+q)) S →+* MvPolynomial (Fin s) S).comp (MvPolynomial.map phi) =
      (MvPolynomial.map phi).comp
        (MvPolynomial.eval₂Hom C (Fin.addCases X (fun _ : Fin q => 0))) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  exact congrArg (fun f : MvPolynomial (Fin (s+q)) R →+* MvPolynomial (Fin s) S => f p) h

end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma joint_parametric_resultant_kronecker_criterion_proof
    (K E : Type) [Field K] [Field E] [Countable E]
    (iota : Polynomial K →+* E) (hIota : Function.Injective iota) {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) (Polynomial K)) (A D B : ℕ)
    (hA : ∀ j e,((F j).coeff e).natDegree≤A) (hn : 0<n) (hD : 2≤D)
    (hF : ∀ j,(MvPolynomial.map iota (F j)).totalDegree≤D)
    (hDim : RSCapacity.algDim (imageClosure (fun j =>
      MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (MvPolynomial.map iota (F j))))=
        ((n : ℕ∞) : WithBot ℕ∞))
    (hB : (A+(n+(n+1))+2)*
      (∑ i : Fin (n+(n+1)+1),∏ j∈Finset.univ.erase i,Fin.lastCases 2 (fun _ => D) j)<B) :
    (0 : Affine (AlgebraicClosure E) (n+1)) ∈ imageClosure (fun j =>
      MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (MvPolynomial.map iota (F j))) ↔
    MvPolynomial.eval (fun _ : Fin 4 => (0:Polynomial K))
      (nestedTrailing (List.ofFn (fun j : Fin 3 => j.castSucc))
        (kroneckerParameterSpecialization (n+n+(n+1)+1) 3 B
          (flattenPolynomialParameter (fieldSymbolicAuxiliaryResultant F (fun _ => D)))))=0 := by
  let s := n+n+(n+1)
  let R := fieldSymbolicAuxiliaryResultant F (fun _ => D)
  let order := List.ofFn (fun j : Fin 3 => j.castSucc.natAdd s)
  let Q := nestedTrailing order R
  have hNonzero : R≠0 := by
    intro h
    have hNZ := field_symbolic_auxiliary_resultant_nonzero E (fun j => MvPolynomial.map iota (F j)) D (by omega) hF
    rw [←field_symbolic_auxiliary_resultant_base_change iota F (fun _ => D)] at hNZ
    change MvPolynomial.map iota R≠0 at hNZ
    rw [h,map_zero] at hNZ
    exact hNZ rfl
  let M := (A+(n+(n+1))+2)*(∑ i : Fin (n+(n+1)+1),
    ∏ j∈Finset.univ.erase i,Fin.lastCases 2 (fun _ => D) j)
  have hDegree : (flattenPolynomialParameter R).totalDegree≤M :=
    joint_symbolic_parametric_resultant_degree_proof K F A hA (fun _ => D) (fun _ => by omega)
  have hTest := polynomial_parameter_kronecker_zero_test K s M B R hNonzero hDegree hB
  have hFreeze : MvPolynomial.eval₂Hom MvPolynomial.C
      (Fin.addCases MvPolynomial.X (fun _ : Fin 4 => 0)) Q=0 ↔
      MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.addCases MvPolynomial.X (fun _ : Fin 4 => 0))
        (nestedTrailing order (fieldSymbolicAuxiliaryResultant (fun j => MvPolynomial.map iota (F j)) (fun _ => D)))=0 := by
    rw [←field_symbolic_auxiliary_resultant_base_change iota F (fun _ => D),
      extension_nestedTrailing_map iota hIota,extension_constant_slice_map]
    constructor
    · intro h
      rw [h,map_zero]
    · exact (injective_iff_map_eq_zero (MvPolynomial.map iota)).mp
        (MvPolynomial.map_injective iota hIota) _
  have hCriterion := field_symbolic_resultant_criterion E (fun j => MvPolynomial.map iota (F j)) D hn hD hF hDim
  exact hCriterion.trans (hFreeze.symm.trans hTest.symm)
end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma joint_symbolic_kronecker_specialization_proof
    (K : Type) [CommRing K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) (Polynomial K)) (d : Fin (n+(n+1)) → ℕ) (B : ℕ) :
    kroneckerParameterSpecialization (n+n+(n+1)+1) 3 B
      (flattenPolynomialParameter (fieldSymbolicAuxiliaryResultant F d))=
    auxiliaryResultant F
      (fun j : Fin n => Polynomial.X^(B^(j.val+1)))
      (fun j : Fin n => Polynomial.X^(B^(n+j.val+1)))
      (fun j : Fin (n+1) => Polynomial.X^(B^(n+n+j.val+1))) d := by
  let s := n+n+(n+1)
  let chi := kroneckerParameterSpecialization (K:=K) (s+1) 3 B
  let flat : MvPolynomial (Fin (s+4)) (Polynomial K) →+* MvPolynomial (Fin (s+4+1)) K :=
    MvPolynomial.eval₂Hom (polynomialAtParameter (s+4)) (fun i => MvPolynomial.X i.succ)
  let theta : Fin s → Polynomial K := fun j => Polynomial.X^(B^(j.val+1))
  have hPoly : chi.comp (polynomialAtParameter (s+4))=MvPolynomial.C := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [chi,polynomialAtParameter,kroneckerParameterSpecialization]
    · have hZero : (0 : Fin (s+4+1))=(0 : Fin (s+1)).castAdd 4 := rfl
      simp [chi,polynomialAtParameter,kroneckerParameterSpecialization,hZero]
  have hComp : chi.comp flat=MvPolynomial.eval₂Hom MvPolynomial.C
      (Fin.addCases (fun j => MvPolynomial.C (theta j)) MvPolynomial.X) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,flat,MvPolynomial.eval₂Hom_C]
      exact congrArg (fun f : Polynomial K →+* MvPolynomial (Fin 4) (Polynomial K) => f a) hPoly
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have hIndex : (j.castAdd 4).succ=j.succ.castAdd 4 := by ext;rfl
        simp [chi,flat,theta,kroneckerParameterSpecialization,hIndex]
      · have hIndex : (j.natAdd s).succ=j.natAdd (s+1) := by ext; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        simp [chi,flat,theta,kroneckerParameterSpecialization,hIndex]
  have h := congrArg (fun f : MvPolynomial (Fin (s+4)) (Polynomial K) →+* MvPolynomial (Fin 4) (Polynomial K) =>
    f (fieldSymbolicAuxiliaryResultant F d)) hComp
  have hActual := field_symbolic_auxiliary_resultant_specialization (RingHom.id (Polynomial K)) F d theta
  simp only [RingHom.comp_id,MvPolynomial.map_id] at hActual
  apply h.trans
  simpa only [theta,Fin.val_castAdd,Fin.coe_natAdd,Nat.add_assoc] using hActual
end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma parametric_auxiliary_resultant_aps_criterion_proof
    (K E : Type) [Field K] [Field E] [Countable E]
    (iota : Polynomial K →+* E) (hIota : Function.Injective iota) {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) (Polynomial K)) (A D B : ℕ)
    (hA : ∀ j e,((F j).coeff e).natDegree≤A) (hn : 0<n) (hD : 2≤D)
    (hF : ∀ j,(MvPolynomial.map iota (F j)).totalDegree≤D)
    (hDim : RSCapacity.algDim (imageClosure (fun j =>
      MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (MvPolynomial.map iota (F j))))=
        ((n : ℕ∞) : WithBot ℕ∞))
    (hB : (A+(n+(n+1))+2)*
      (∑ i : Fin (n+(n+1)+1),∏ j∈Finset.univ.erase i,Fin.lastCases 2 (fun _ => D) j)<B) :
    (0 : Affine (AlgebraicClosure E) (n+1)) ∈ imageClosure (fun j =>
      MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (MvPolynomial.map iota (F j))) ↔
    MvPolynomial.eval (fun _ : Fin 4 => (0:Polynomial K))
      (nestedTrailing [0,1,2] (auxiliaryResultant F
        (fun j : Fin n => Polynomial.X^(B^(j.val+1)))
        (fun j : Fin n => Polynomial.X^(B^(n+j.val+1)))
        (fun j : Fin (n+1) => Polynomial.X^(B^(n+n+j.val+1))) (fun _ => D)))=0 := by
  have h := joint_parametric_resultant_kronecker_criterion_proof K E iota hIota F A D B hA hn hD hF hDim hB
  rw [joint_symbolic_kronecker_specialization_proof K F (fun _ => D) B] at h
  exact h
end APSCounting893.Main
end Component_28

open APSCounting893.Main
theorem solution
    (K E : Type) [Field K] [Field E] [Countable E]
    (iota : Polynomial K →+* E) (hIota : Function.Injective iota) {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) (Polynomial K)) (A D B : ℕ)
    (hA : ∀ j e,((F j).coeff e).natDegree≤A) (hn : 0<n) (hD : 2≤D)
    (hF : ∀ j,(MvPolynomial.map iota (F j)).totalDegree≤D)
    (hDim : RSCapacity.algDim (imageClosure (fun j =>
      MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (MvPolynomial.map iota (F j))))=
        ((n : ℕ∞) : WithBot ℕ∞))
    (hB : (A+(n+(n+1))+2)*
      (∑ i : Fin (n+(n+1)+1),∏ j∈Finset.univ.erase i,Fin.lastCases 2 (fun _ => D) j)<B) :
    (0 : Affine (AlgebraicClosure E) (n+1)) ∈ imageClosure (fun j =>
      MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (MvPolynomial.map iota (F j))) ↔
    MvPolynomial.eval (fun _ : Fin 4 => (0:Polynomial K))
      (nestedTrailing [0,1,2] (auxiliaryResultant F
        (fun j : Fin n => Polynomial.X^(B^(j.val+1)))
        (fun j : Fin n => Polynomial.X^(B^(n+j.val+1)))
        (fun j : Fin (n+1) => Polynomial.X^(B^(n+n+j.val+1))) (fun _ => D)))=0 := by
  exact parametric_auxiliary_resultant_aps_criterion_proof K E iota hIota F A D B hA hn hD hF hDim hB

