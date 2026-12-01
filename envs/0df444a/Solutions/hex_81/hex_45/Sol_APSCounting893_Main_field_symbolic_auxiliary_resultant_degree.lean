-- Prove2me | solution 1 for APSCounting893.Main.field_symbolic_auxiliary_resultant_degree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:24:31.632166+00:00
-- url     : https://prove2.me/submissions/cf07b7e2-3ac1-4cee-9e82-2375f552fc78

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_5b.hex_1f.Def_APSCounting893_Main_FieldSymbolicAuxiliaryResultantData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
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

lemma field_mapped_auxiliary_separating_degree {K L τ : Type} [CommRing K] [CommRing L] {n : ℕ}
    (lambda : Fin (n+1) → K)
    (f : MvPolynomial (Fin 4) K →+* MvPolynomial τ L)
    (hl : ∀ j,(f (MvPolynomial.C (lambda j))).totalDegree ≤ 1)
    (hAux : ∀ v : Fin 4,(f (MvPolynomial.X v)).totalDegree ≤ 1) :
    AuxiliaryCoefficientDegree
      (MvPolynomial.map f (auxiliaryHForm lambda)) (n+(n+1)) := by
  classical
  let N := n+(n+1)
  have hN : 1 ≤ N := by dsimp [N];omega
  have hT : AuxiliaryCoefficientDegree
      (MvPolynomial.C (f (MvPolynomial.X 3))*MvPolynomial.X 0^2 :
        MvPolynomial (Fin (N+1)) (MvPolynomial τ L)) 1 :=
    field_coefficient_degree_constant_times_power _ 0 2 1 (hAux 3)
  have hLine : AuxiliaryCoefficientDegree
      (∑ j : Fin (n+1),MvPolynomial.C (f (MvPolynomial.C (lambda j))) *
        MvPolynomial.X (j.natAdd n).succ) 1 :=
    field_coefficient_degree_linear_form (fun j => f (MvPolynomial.C (lambda j)))
      (fun j => (j.natAdd n).succ) 1 hl
  have hZLine : AuxiliaryCoefficientDegree
      (MvPolynomial.X 0 *
        (∑ j : Fin (n+1),MvPolynomial.C (f (MvPolynomial.C (lambda j))) *
          MvPolynomial.X (j.natAdd n).succ) :
        MvPolynomial (Fin (N+1)) (MvPolynomial τ L)) 1 := by
    simpa using (AuxiliaryCoefficientDegree.X (K:=L) (τ:=τ) (0 : Fin (N+1))).mul hLine
  have hW : AuxiliaryCoefficientDegree
      (∑ j : Fin N,MvPolynomial.C ((f (MvPolynomial.X 1))^(j.val+1)) *
        MvPolynomial.X j.succ^2) N :=
    field_coefficient_degree_weighted_squares N _ (hAux 1)
  rw [mapped_auxiliary_HForm]
  exact ((hT.mono hN).sub (hZLine.mono hN)).add hW

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma field_parameter_flatten_constant_constant (K : Type) [CommRing K] [Nontrivial K] (s : ℕ) :
    ((fieldParameterAuxiliaryFlatten (K := K) s).comp MvPolynomial.C).comp MvPolynomial.C =
      (MvPolynomial.C : K →+* MvPolynomial (Fin (s+4)) K) := by
  ext q
  simp [fieldParameterAuxiliaryFlatten]
lemma field_parameter_flatten_parameter_degree (K : Type) [CommRing K] [Nontrivial K] (s : ℕ) (i : Fin s) :
    ((fieldParameterAuxiliaryFlatten (K := K) s)
      (MvPolynomial.C (MvPolynomial.X i))).totalDegree ≤ 1 := by
  simp [fieldParameterAuxiliaryFlatten]
lemma field_parameter_flatten_auxiliary_degree (K : Type) [CommRing K] [Nontrivial K] (s : ℕ) (i : Fin 4) :
    ((fieldParameterAuxiliaryFlatten (K := K) s) (MvPolynomial.X i)).totalDegree ≤ 1 := by
  simp [fieldParameterAuxiliaryFlatten]
lemma field_symbolic_auxiliary_form_coefficient_degree
    {K : Type} [CommRing K] [Nontrivial K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (d : Fin (n+(n+1)) → ℕ) :
    let s := n+n+(n+1)
    let F' := fun j => MvPolynomial.map MvPolynomial.C (F j)
    let p := fieldSymbolicSampleCoordinates K n
    ∀ i : Fin (n+(n+1)+1),
      AuxiliaryCoefficientDegree
        (MvPolynomial.map (fieldParameterAuxiliaryFlatten s)
          (Fin.lastCases (auxiliaryHForm p.2.2)
            (auxiliaryPerturbedEquation F' p.1 p.2.1 d) i))
        (n+(n+1)+1) := by
  dsimp only
  let s := n+n+(n+1)
  let F' : Fin (n+1) → MvPolynomial (Fin n) (MvPolynomial (Fin s) K) :=
    fun j => MvPolynomial.map MvPolynomial.C (F j)
  let p := fieldSymbolicSampleCoordinates K n
  let f := fieldParameterAuxiliaryFlatten (K := K) s
  have hF (j : Fin (n+1)) :
      AuxiliaryCoefficientDegree (MvPolynomial.map (f.comp MvPolynomial.C) (F' j)) 0 := by
    simp only [F',MvPolynomial.map_map]
    rw [field_parameter_flatten_constant_constant]
    exact AuxiliaryCoefficientDegree.map_C _
  have hc (j : Fin n) : (f (MvPolynomial.C (p.1 j))).totalDegree ≤ 1 :=
    field_parameter_flatten_parameter_degree K s _
  have ha (j : Fin n) : (f (MvPolynomial.C (p.2.1 j))).totalDegree ≤ 1 :=
    field_parameter_flatten_parameter_degree K s _
  have hl (j : Fin (n+1)) : (f (MvPolynomial.C (p.2.2 j))).totalDegree ≤ 1 :=
    field_parameter_flatten_parameter_degree K s _
  have hAux (v : Fin 4) : (f (MvPolynomial.X v)).totalDegree ≤ 1 :=
    field_parameter_flatten_auxiliary_degree K s v
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last]
    exact (field_mapped_auxiliary_separating_degree p.2.2 f hl hAux).mono (by omega)
  · simp only [Fin.lastCases_castSucc]
    exact (field_mapped_auxiliary_perturbation_degree F' p.1 p.2.1 f hF hc ha hAux d j).mono (by omega)
end APSCounting893.Main
end Component_8

section Component_9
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
end Component_9

section Component_10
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
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma field_symbolic_auxiliary_resultant_degree_proof
    (K : Type) [CommRing K] [Nontrivial K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K)
    (d : Fin (n+(n+1)) → ℕ) (D : ℕ) (hD : 2 ≤ D)
    (hPos : ∀ i, 0 < d i) (hBound : ∀ i, d i ≤ D) :
    (fieldSymbolicAuxiliaryResultant F d).totalDegree ≤
      ((n+(n+1))+1) * (2*(n+(n+1))+1) * D^(n+(n+1)) := by
  let N := n+(n+1)
  let s := n+n+(n+1)
  let deg : Fin (N+1) → ℕ := Fin.lastCases 2 d
  let F' : Fin (n+1) → MvPolynomial (Fin n) (MvPolynomial (Fin s) K) :=
    fun j => MvPolynomial.map MvPolynomial.C (F j)
  let p := fieldSymbolicSampleCoordinates K n
  let forms : Fin (N+1) →
      MvPolynomial (Fin (N+1)) (MvPolynomial (Fin (s+4)) K) :=
    fun i => MvPolynomial.map (fieldParameterAuxiliaryFlatten s)
      (Fin.lastCases (auxiliaryHForm p.2.2) (auxiliaryPerturbedEquation F' p.1 p.2.1 d) i)
  have hPositive (i : Fin (N+1)) : 0 < deg i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [deg]
    · simpa only [deg,Fin.lastCases_castSucc] using hPos j
  have hDegrees (i : Fin (N+1)) : deg i ≤ D := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [deg,Fin.lastCases_last] using hD
    · simpa only [deg,Fin.lastCases_castSucc] using hBound j
  have hForms (i : Fin (N+1)) : AuxiliaryCoefficientDegree (forms i) (N+1) :=
    field_symbolic_auxiliary_form_coefficient_degree F d i
  have hDegree := homogeneousResultant_auxiliary_degree deg hPositive forms (N+1) hForms
  have hProduct (i : Fin (N+1)) : (∏ j ∈ Finset.univ.erase i,deg j) ≤ D^N := by
    have h := Finset.prod_le_prod' (s := Finset.univ.erase i) (g := fun _ => D)
      (fun j _ => hDegrees j)
    simpa using h
  have hSum : (∑ i : Fin (N+1),∏ j ∈ Finset.univ.erase i,deg j) ≤ (N+1)*D^N := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hProduct i)
    simpa using h
  have hResultant : fieldSymbolicAuxiliaryResultant F d = homogeneousResultant deg forms := by
    unfold fieldSymbolicAuxiliaryResultant auxiliaryResultant
    exact homogeneousResultant_coefficient_map (fieldParameterAuxiliaryFlatten s) deg _
  rw [hResultant]
  apply hDegree.trans
  change (N+1)*(∑ i : Fin (N+1),∏ j ∈ Finset.univ.erase i,deg j) ≤
    (N+1)*(2*N+1)*D^N
  calc
    _ ≤ (N+1)*((N+1)*D^N) := Nat.mul_le_mul_left (N+1) hSum
    _ = (N+1)*(N+1)*D^N := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (N+1) (by omega))
end APSCounting893.Main
end Component_11

open APSCounting893.Main
theorem solution
    (K : Type) [CommRing K] [Nontrivial K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K)
    (d : Fin (n+(n+1)) → ℕ) (D : ℕ) (hD : 2 ≤ D)
    (hPos : ∀ i, 0 < d i) (hBound : ∀ i, d i ≤ D) :
    (fieldSymbolicAuxiliaryResultant F d).totalDegree ≤
      ((n+(n+1))+1) * (2*(n+(n+1))+1) * D^(n+(n+1)) := by
  exact field_symbolic_auxiliary_resultant_degree_proof K F d D hD hPos hBound

