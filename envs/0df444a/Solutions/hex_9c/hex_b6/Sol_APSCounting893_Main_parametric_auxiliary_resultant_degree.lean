-- Prove2me | solution 1 for APSCounting893.Main.parametric_auxiliary_resultant_degree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T11:55:55.676556+00:00
-- url     : https://prove2.me/submissions/a123fe45-94de-4879-b598-59cd1e82668d

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finsupp.Fin
import Mathlib.Tactic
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
lemma parametric_auxiliary_resultant_degree_proof
    (R : Type) [CommRing R] [Nontrivial R] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) (Polynomial R))
    (c alpha : Fin n → Polynomial R) (lambda : Fin (n+1) → Polynomial R)
    (A B : ℕ) (hF : ∀ j e,((F j).coeff e).natDegree≤A)
    (hc : ∀ j,(c j).natDegree≤B) (ha : ∀ j,(alpha j).natDegree≤B)
    (hl : ∀ j,(lambda j).natDegree≤B) (d : Fin (n+(n+1)) → ℕ)
    (hd : ∀ i,0<d i) :
    (flattenPolynomialParameter (auxiliaryResultant F c alpha lambda d)).totalDegree≤
      (A+B+(n+(n+1))+1)*
        (∑ i : Fin (n+(n+1)+1),∏ j∈Finset.univ.erase i,Fin.lastCases 2 d j) := by
  let f : MvPolynomial (Fin 4) (Polynomial R) →+* MvPolynomial (Fin 5) R :=
    MvPolynomial.eval₂Hom (polynomialAtParameter 4) (fun i : Fin 4 => MvPolynomial.X i.succ)
  change (f (auxiliaryResultant F c alpha lambda d)).totalDegree≤_
  unfold auxiliaryResultant
  rw [homogeneousResultant_coefficient_map]
  apply homogeneousResultant_auxiliary_degree
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simpa using hd j
  · intro i e
    rw [MvPolynomial.coeff_map]
    exact parametric_auxiliary_form_degree_proof R F c alpha lambda A B hF hc ha hl d i e
end APSCounting893.Main
end Component_16

open APSCounting893.Main
theorem solution
    (R : Type) [CommRing R] [Nontrivial R] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) (Polynomial R))
    (c alpha : Fin n → Polynomial R) (lambda : Fin (n+1) → Polynomial R)
    (A B : ℕ) (hF : ∀ j e,((F j).coeff e).natDegree≤A)
    (hc : ∀ j,(c j).natDegree≤B) (ha : ∀ j,(alpha j).natDegree≤B)
    (hl : ∀ j,(lambda j).natDegree≤B) (d : Fin (n+(n+1)) → ℕ)
    (hd : ∀ i,0<d i) :
    ((MvPolynomial.eval₂Hom
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (0 : Fin 5)))
      (fun i : Fin 4 => MvPolynomial.X i.succ)) (auxiliaryResultant F c alpha lambda d)).totalDegree≤
      (A+B+(n+(n+1))+1)*
        (∑ i : Fin (n+(n+1)+1),∏ j∈Finset.univ.erase i,Fin.lastCases 2 d j) := by
  exact parametric_auxiliary_resultant_degree_proof R F c alpha lambda A B hF hc ha hl d hd

