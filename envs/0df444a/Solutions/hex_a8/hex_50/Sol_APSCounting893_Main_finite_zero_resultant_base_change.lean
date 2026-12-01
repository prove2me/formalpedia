-- Prove2me | solution 1 for APSCounting893.Main.finite_zero_resultant_base_change
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T00:03:51.193436+00:00
-- url     : https://prove2.me/submissions/b5cce3c9-5f2a-4ec0-aa36-c3528b89ed86

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Theorems.hex_36.hex_2a.Thm_APSCounting893_Main_finite_zero_resultant_factorization
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma resultant_map_any_ring {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) {n : ℕ} (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin n) R) :
    φ (homogeneousResultant d G)=homogeneousResultant d (fun i => MvPolynomial.map φ (G i)) := by
  unfold homogeneousResultant
  rw [MvPolynomial.eval₂_comp_left]
  have hcast : φ.comp (Int.castRingHom R)=Int.castRingHom S := by ext z; simp
  rw [hcast]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  rw [MvPolynomial.coeff_map]
  rfl
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def polynomialResultant {K σ : Type} [CommRing K] {n : ℕ}
    (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin (n+1)) (Polynomial K))
    (H : MvPolynomial (Fin (n+1)) (MvPolynomial σ K)) : Polynomial (MvPolynomial σ K) :=
  homogeneousResultant (Fin.lastCases 2 d)
    (Fin.lastCases (MvPolynomial.map Polynomial.C H)
      (fun i => MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C : K →+* MvPolynomial σ K)) (G i)))

lemma polynomial_resultant_evaluation {K E σ : Type} [CommRing K] [CommRing E] {n : ℕ}
    (f : K →+* E) (t : E) (d : Fin n → ℕ)
    (G : Fin n → MvPolynomial (Fin (n+1)) (Polynomial K))
    (H : MvPolynomial (Fin (n+1)) (MvPolynomial σ K)) :
    Polynomial.eval₂ (MvPolynomial.map f) (MvPolynomial.C t) (polynomialResultant d G H) =
      homogeneousResultant (Fin.lastCases 2 d)
        (Fin.lastCases (MvPolynomial.map (MvPolynomial.map f) H)
          (fun i => MvPolynomial.map (MvPolynomial.C : E →+* MvPolynomial σ E)
            (MvPolynomial.map (Polynomial.eval₂RingHom f t) (G i)))) := by
  let φ : Polynomial (MvPolynomial σ K) →+* MvPolynomial σ E :=
    Polynomial.eval₂RingHom (MvPolynomial.map f) (MvPolynomial.C t)
  have hC : φ.comp Polynomial.C = MvPolynomial.map f := by
    apply RingHom.ext
    intro p
    exact Polynomial.eval₂_C _ _
  have hP : φ.comp (Polynomial.mapRingHom (MvPolynomial.C : K →+* MvPolynomial σ K)) =
      (MvPolynomial.C : E →+* MvPolynomial σ E).comp (Polynomial.eval₂RingHom f t) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change Polynomial.eval₂ (MvPolynomial.map f) (MvPolynomial.C t)
        (Polynomial.map (MvPolynomial.C : K →+* MvPolynomial σ K) (Polynomial.C c)) =
        MvPolynomial.C (f c)
      rw [Polynomial.map_C, Polynomial.eval₂_C, MvPolynomial.map_C]
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      change Polynomial.eval₂ (MvPolynomial.map f) (MvPolynomial.C t)
        (Polynomial.map (MvPolynomial.C : K →+* MvPolynomial σ K) Polynomial.X) = MvPolynomial.C t
      rw [Polynomial.map_X, Polynomial.eval₂_X]
  change φ (homogeneousResultant (Fin.lastCases 2 d) _) = _
  rw [resultant_map_any_ring]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last, MvPolynomial.map_map, hC]
  · simp only [Fin.lastCases_castSucc, MvPolynomial.map_map, hP]
end APSCounting893.Main
end Component_1

section Component_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace APSCounting893.Main

lemma polynomial_trailingCoeff_map_injective {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (p : Polynomial R) :
    (p.map f).trailingCoeff = f p.trailingCoeff := by
  by_cases hp : p = 0
  · simp [hp, Polynomial.trailingCoeff, Polynomial.natTrailingDegree_zero]
  have hm : (p.map f).coeff p.natTrailingDegree ≠ 0 := by
    rw [Polynomial.coeff_map]
    exact fun h => (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp) (hf (h.trans f.map_zero.symm))
  have hp' : p.map f ≠ 0 := fun h => hm (by simp [h])
  have hd : (p.map f).natTrailingDegree = p.natTrailingDegree :=
    le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hm)
      (Polynomial.le_natTrailingDegree hp' (fun j hj => by
        rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj, map_zero]))
  rw [Polynomial.trailingCoeff, hd, Polynomial.coeff_map]
  rfl

end APSCounting893.Main
end Component_2

section Component_3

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
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma trailingCoefficient_map_injective {R S : Type} [CommRing R] [CommRing S]
    {n : ℕ} (f : R →+* S) (hf : Function.Injective f)
    (v : Fin n) (p : MvPolynomial (Fin n) R) :
    trailingCoefficient v (MvPolynomial.map f p) =
      MvPolynomial.map f (trailingCoefficient v p) := by
  classical
  unfold trailingCoefficient
  simp only [MvPolynomial.support_map_of_injective p hf]
  split_ifs
  · exact coefficientIn_map f v _ p
  · simp

lemma polynomial_resultant_map {R S σ : Type} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (d : Fin n → ℕ)
    (G : Fin n → MvPolynomial (Fin (n+1)) (Polynomial R))
    (H : MvPolynomial (Fin (n+1)) (MvPolynomial σ R)) :
    Polynomial.map (MvPolynomial.map f) (polynomialResultant d G H) =
      polynomialResultant d
        (fun i => MvPolynomial.map (Polynomial.mapRingHom f) (G i))
        (MvPolynomial.map (MvPolynomial.map f) H) := by
  let phi : Polynomial (MvPolynomial σ R) →+* Polynomial (MvPolynomial σ S) :=
    Polynomial.mapRingHom (MvPolynomial.map f)
  have hC : phi.comp Polynomial.C =
      (Polynomial.C : MvPolynomial σ S →+* Polynomial (MvPolynomial σ S)).comp
        (MvPolynomial.map f) := by
    apply RingHom.ext
    intro p
    change Polynomial.map (MvPolynomial.map f) (Polynomial.C p) =
      Polynomial.C (MvPolynomial.map f p)
    exact Polynomial.map_C _
  have hP : phi.comp (Polynomial.mapRingHom (MvPolynomial.C : R →+* MvPolynomial σ R)) =
      (Polynomial.mapRingHom (MvPolynomial.C : S →+* MvPolynomial σ S)).comp
        (Polynomial.mapRingHom f) := by
    apply Polynomial.ringHom_ext
    · intro c
      change Polynomial.map (MvPolynomial.map f)
          (Polynomial.map (MvPolynomial.C : R →+* MvPolynomial σ R) (Polynomial.C c)) =
        Polynomial.map (MvPolynomial.C : S →+* MvPolynomial σ S)
          (Polynomial.map f (Polynomial.C c))
      simp only [Polynomial.map_C, MvPolynomial.map_C]
    · change Polynomial.map (MvPolynomial.map f)
          (Polynomial.map (MvPolynomial.C : R →+* MvPolynomial σ R) Polynomial.X) =
        Polynomial.map (MvPolynomial.C : S →+* MvPolynomial σ S)
          (Polynomial.map f Polynomial.X)
      simp only [Polynomial.map_X]
  change phi (homogeneousResultant (Fin.lastCases 2 d) _) = _
  rw [resultant_map_any_ring]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last, MvPolynomial.map_map, hC]
  · simp only [Fin.lastCases_castSucc, MvPolynomial.map_map, hP]

lemma filtered_polynomial_resultant_map_injective
    {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (hf : Function.Injective f) (d : Fin n → ℕ)
    (G : Fin n → MvPolynomial (Fin (n+1)) (Polynomial R))
    (H : MvPolynomial (Fin (n+1)) (MvPolynomial (Fin 2) R)) :
    trailingCoefficient (0 : Fin 2)
      (polynomialResultant d
        (fun i => MvPolynomial.map (Polynomial.mapRingHom f) (G i))
        (MvPolynomial.map (MvPolynomial.map f) H)).trailingCoeff =
      MvPolynomial.map f
        (trailingCoefficient (0 : Fin 2) (polynomialResultant d G H).trailingCoeff) := by
  rw [← polynomial_resultant_map]
  rw [polynomial_trailingCoeff_map_injective (MvPolynomial.map f)
    (MvPolynomial.map_injective f hf)]
  exact trailingCoefficient_map_injective f hf _ _
end APSCounting893.Main
end Component_4

section Component_5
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
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def homogenizedMonomialPerturbation {K : Type} [CommRing K] {N : ℕ}
    (f : Fin N → MvPolynomial (Fin N) K) (d : Fin N → ℕ) (i : Fin N) :
    MvPolynomial (Fin (N+1)) (Polynomial K) :=
  homogenizeAll (d i) (MvPolynomial.map Polynomial.C (f i)) +
    C Polynomial.X * X i.succ ^ d i

lemma mapped_polynomial_degree_bound {R S σ : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro e he
  exact MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset f p he)

end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def parametricSeparatingQuadratic {K : Type} [CommRing K] {N : ℕ}
    (lam : Fin N → K) : MvPolynomial (Fin (N+1)) (MvPolynomial (Fin 2) K) :=
  C (X 1) * X 0 ^ 2 - X 0 * (∑ j : Fin N, C (C (lam j)) * X j.succ) +
    ∑ j : Fin N, C (X 0 ^ (j.val+1)) * X j.succ ^ 2

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma homogenizedMonomialPerturbation_coefficient_map
    {R S : Type} [CommRing R] [CommRing S] {N : ℕ}
    (phi : R →+* S) (f : Fin N → MvPolynomial (Fin N) R) (d : Fin N → ℕ) (i : Fin N) :
    MvPolynomial.map (Polynomial.mapRingHom phi) (homogenizedMonomialPerturbation f d i) =
      homogenizedMonomialPerturbation (fun j => MvPolynomial.map phi (f j)) d i := by
  have hC : (Polynomial.mapRingHom phi).comp Polynomial.C =
      (Polynomial.C : S →+* Polynomial S).comp phi := by
    apply RingHom.ext
    intro c
    change Polynomial.map phi (Polynomial.C c) = Polynomial.C (phi c)
    exact Polynomial.map_C _
  have hX : (Polynomial.mapRingHom phi) Polynomial.X = Polynomial.X := by
    change Polynomial.map phi Polynomial.X = Polynomial.X
    exact Polynomial.map_X _
  simp only [homogenizedMonomialPerturbation, map_add, homogenizeAll_coefficient_map,
    MvPolynomial.map_map, hC, map_mul, MvPolynomial.map_C, hX, map_pow, MvPolynomial.map_X]

lemma parametricSeparatingQuadratic_coefficient_map
    {R S : Type} [CommRing R] [CommRing S] {N : ℕ}
    (phi : R →+* S) (lam : Fin N → R) :
    MvPolynomial.map (MvPolynomial.map phi) (parametricSeparatingQuadratic lam) =
      parametricSeparatingQuadratic (fun j => phi (lam j)) := by
  simp only [parametricSeparatingQuadratic, map_add, map_sub, map_mul, map_pow, map_sum,
    MvPolynomial.map_C, MvPolynomial.map_X]

lemma finite_zero_resultant_base_change_proof
    (R E : Type) [CommRing R] [Field E] [IsAlgClosed E]
    (phi : R →+* E) (hPhi : Function.Injective phi) :
    ∀ (N : ℕ) (hN : 0 < N)
      (f : Fin N → MvPolynomial (Fin N) R)
      (d : Fin N → ℕ) (hd : ∀ i, 0 < d i)
      (hDegree : ∀ i, (f i).totalDegree ≤ d i)
      (Z : Finset (Fin N → E))
      (hZ : (Z : Set _) = {z | ∀ i, eval z (MvPolynomial.map phi (f i)) = 0})
      (lam : Fin N → R),
    ∃ (M : (Fin N → E) → ℕ) (a : E), a ≠ 0 ∧
      (∀ z ∈ Z, 0 < M z) ∧
      MvPolynomial.map phi
        (trailingCoefficient (0 : Fin 2)
          (polynomialResultant d (homogenizedMonomialPerturbation f d)
            (parametricSeparatingQuadratic lam)).trailingCoeff) =
        (C a : MvPolynomial (Fin 2) E) *
          ∏ z ∈ Z, (X 1 - C (∑ j : Fin N, phi (lam j) * z j)) ^ M z := by
  intro N
  cases N with
  | zero =>
      intro hN
      omega
  | succ n =>
      intro hN f d hd hDegree Z hZ lam
      let fE : Fin (n+1) → MvPolynomial (Fin (n+1)) E :=
        fun j => MvPolynomial.map phi (f j)
      have hDegreeE : ∀ i, (fE i).totalDegree ≤ d i :=
        fun i => (mapped_polynomial_degree_bound phi (f i)).trans (hDegree i)
      obtain ⟨M, a, ha, hM, hFactor⟩ :=
        finite_zero_resultant_factorization E n fE d hd hDegreeE Z hZ (fun j => phi (lam j))
      change trailingCoefficient (0 : Fin 2)
        (polynomialResultant d (homogenizedMonomialPerturbation fE d)
          (parametricSeparatingQuadratic (fun j => phi (lam j)))).trailingCoeff = _ at hFactor
      have hG : (fun i => MvPolynomial.map (Polynomial.mapRingHom phi)
          (homogenizedMonomialPerturbation f d i)) =
          homogenizedMonomialPerturbation fE d := by
        funext i
        exact homogenizedMonomialPerturbation_coefficient_map phi f d i
      have hMap := filtered_polynomial_resultant_map_injective phi hPhi d
        (homogenizedMonomialPerturbation f d) (parametricSeparatingQuadratic lam)
      rw [hG, parametricSeparatingQuadratic_coefficient_map] at hMap
      refine ⟨M, a, ha, hM, ?_⟩
      rw [← hMap]
      exact hFactor
end APSCounting893.Main
end Component_8

open APSCounting893.Main
open MvPolynomial
theorem solution
    (R E : Type) [CommRing R] [Field E] [IsAlgClosed E]
    (phi : R →+* E) (hPhi : Function.Injective phi) :
    ∀ (N : ℕ) (hN : 0 < N)
      (f : Fin N → MvPolynomial (Fin N) R)
      (d : Fin N → ℕ) (hd : ∀ i, 0 < d i)
      (hDegree : ∀ i, (f i).totalDegree ≤ d i)
      (Z : Finset (Fin N → E))
      (hZ : (Z : Set _) = {z | ∀ i, eval z (MvPolynomial.map phi (f i)) = 0})
      (lam : Fin N → R),
    ∃ (M : (Fin N → E) → ℕ) (a : E), a ≠ 0 ∧
      (∀ z ∈ Z, 0 < M z) ∧
      MvPolynomial.map phi
        (trailingCoefficient (0 : Fin 2)
          (homogeneousResultant (Fin.lastCases 2 d)
            (Fin.lastCases
              (MvPolynomial.map
                (Polynomial.C : MvPolynomial (Fin 2) R →+* Polynomial (MvPolynomial (Fin 2) R))
                (MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) * MvPolynomial.X (0 : Fin (N+1)) ^ 2 -
                  MvPolynomial.X 0 * (∑ j : Fin N, MvPolynomial.C (MvPolynomial.C (lam j)) *
                    MvPolynomial.X j.succ) +
                  ∑ j : Fin N, MvPolynomial.C (MvPolynomial.X (0 : Fin 2) ^ (j.val+1)) *
                    MvPolynomial.X j.succ ^ 2))
              (fun i => MvPolynomial.map (Polynomial.mapRingHom
                (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R))
                (homogenizeAll (d i) (MvPolynomial.map Polynomial.C (f i)) +
                  MvPolynomial.C Polynomial.X * MvPolynomial.X i.succ ^ d i)))).trailingCoeff) =
        (C a : MvPolynomial (Fin 2) E) *
          ∏ z ∈ Z, (X 1 - C (∑ j : Fin N, phi (lam j) * z j)) ^ M z := by
  exact finite_zero_resultant_base_change_proof R E phi hPhi
