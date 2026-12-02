-- Prove2me | solution 1 for APSCounting893.Main.field_symbolic_resultant_criterion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T08:00:57.277308+00:00
-- url     : https://prove2.me/submissions/5c58f3d7-c63b-45fd-bf1e-24c6e376a3c9

import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
import Mathlib
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Theorems.hex_c1.hex_ff.Thm_APSCounting893_Main_field_resultant_aps_root_criterion
import Theorems.hex_55.hex_07.Thm_APSCounting893_Main_field_symbolic_auxiliary_resultant_nonzero
import Theorems.hex_bd.hex_a1.Thm_APSCounting893_Main_field_symbolic_auxiliary_resultant_specialization
import Theorems.hex_73.hex_1e.Thm_APSCounting893_Main_generic_field_resultant_parameters
import Theorems.hex_5c.hex_02.Thm_APSCounting893_Main_image_dimension_field_extension
import Theorems.hex_6f.hex_95.Thm_APSCounting893_Main_independent_nested_trailing_specialization
import Theorems.hex_02.hex_26.Thm_APSCounting893_Main_origin_relations_descent
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma generic_algebraically_closed_extension_exists (k : Type) [Field k] :
    ∃ (K : Type) (hK : Field K), letI := hK
      ∃ a : Algebra k K, IsAlgClosed K ∧ Uncountable K := by
  let P := MvPolynomial ℝ k
  let F := FractionRing P
  let K := AlgebraicClosure F
  let phi : P →+* K := (algebraMap F K).comp (algebraMap P F)
  let phiBase : k →+* K := phi.comp MvPolynomial.C
  have hPhi : Function.Injective phi :=
    (algebraMap F K).injective.comp (IsFractionRing.injective P F)
  have hX : Function.Injective (fun r : ℝ => phi (MvPolynomial.X r)) :=
    hPhi.comp MvPolynomial.X_injective
  exact ⟨K,inferInstance,phiBase.toAlgebra,inferInstance,hX.uncountable⟩
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main

lemma field_sample_parameter_independence {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (c alpha : Fin n → K) (lambda : Fin (n+1) → K)
    (h : AlgebraicIndependent k (Sum.elim lambda (Sum.elim alpha c))) :
    AlgebraicIndependent k (Fin.addCases (Fin.addCases c alpha) lambda) := by
  let e : Fin (n+n+(n+1)) ≃ (Fin (n+1) ⊕ (Fin n ⊕ Fin n)) :=
    { toFun := Fin.addCases
        (Fin.addCases (fun i => Sum.inr (Sum.inr i)) (fun i => Sum.inr (Sum.inl i)))
        Sum.inl
      invFun := Sum.elim (fun i => i.natAdd (n+n))
        (Sum.elim (fun i => (i.natAdd n).castAdd (n+1))
          (fun i => (i.castAdd n).castAdd (n+1)))
      left_inv := by
        intro i
        refine Fin.addCases ?_ ?_ i
        · intro j
          refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp only [Fin.addCases_left,Fin.addCases_right,Sum.elim_inl,Sum.elim_inr]
        · intro j
          simp only [Fin.addCases_left,Fin.addCases_right,Sum.elim_inl,Sum.elim_inr]
      right_inv := by
        intro i
        rcases i with i | i
        · simp only [Fin.addCases_left,Fin.addCases_right,Sum.elim_inl,Sum.elim_inr]
        · rcases i with i | i <;> simp only [Fin.addCases_left,Fin.addCases_right,Sum.elim_inl,Sum.elim_inr] }
  have hFunction :
      (Sum.elim lambda (Sum.elim alpha c) ∘ e) =
        Fin.addCases (Fin.addCases c alpha) lambda := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp only [e,Equiv.coe_fn_mk,Function.comp_apply,Fin.addCases_left,Fin.addCases_right,
        Sum.elim_inl,Sum.elim_inr]
    · intro j
      simp only [e,Equiv.coe_fn_mk,Function.comp_apply,Fin.addCases_left,Fin.addCases_right,
        Sum.elim_inl,Sum.elim_inr]
  rw [←hFunction]
  exact h.comp e e.injective

end APSCounting893.Main
end Component_1

section Component_2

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

lemma trailingCoefficient_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (v : Fin n) (p : MvPolynomial (Fin n) K)
    (hp : MvPolynomial.map f (trailingCoefficient v p) ≠ 0) :
    trailingCoefficient v (MvPolynomial.map f p) =
      MvPolynomial.map f (trailingCoefficient v p) := by
  classical
  have hs : p.support.Nonempty := by
    by_contra h
    simp [trailingCoefficient, h] at hp
  let k := (p.support.image (fun e => e v)).min' (hs.image _)
  have htc : trailingCoefficient v p = coefficientIn v k p := by
    simp [trailingCoefficient, hs, k]
  rw [htc] at hp ⊢
  rw [← coefficientIn_map] at hp ⊢
  apply trailingCoefficient_eq_of_min v _ k hp
  intro j hj
  rw [coefficientIn_map]
  have hz : coefficientIn v j p = 0 := by
    by_contra h
    obtain ⟨e, he, hv⟩ := (coefficientIn_ne_zero_iff v j p).mp h
    have hkj : k ≤ j := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨e, he, hv⟩)
    omega
  simp [hz]

lemma specializeParameters_monomial {K : Type} [Field K] [Algebra ℚ K]
    {s k : ℕ} (theta : Fin s → K) (e : Fin (s + (k + 1)) →₀ ℕ) (a : ℚ) :
    specializeParameters theta (monomial e a) =
      monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin (k + 1) => e (i.natAdd s)))
        (algebraMap ℚ K a * ∏ i : Fin s, theta i ^ e (i.castAdd (k + 1))) := by
  classical
  simp only [specializeParameters, eval₂Hom_monomial, RingHom.coe_comp, Function.comp_apply,
    Finsupp.prod_pow]
  rw [Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  rw [monomial_eq]
  simp only [Finsupp.prod_pow, Finsupp.equivFunOnFinite_symm_apply_apply]
  simp [map_mul, map_prod, map_pow, mul_assoc]

lemma specializeParameters_coefficientIn {K : Type} [Field K] [Algebra ℚ K]
    {s k : ℕ} (theta : Fin s → K) (v : Fin (k + 1)) (j : ℕ)
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ) :
    specializeParameters theta (coefficientIn (v.natAdd s) j p) =
      coefficientIn v j (specializeParameters theta p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [coefficientIn_add, specializeParameters, map_add] at hp hq ⊢
    rw [hp, hq]
  | monomial e a =>
    rw [coefficientIn_monomial, specializeParameters_monomial, coefficientIn_monomial]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    split_ifs with he
    · rw [specializeParameters_monomial]
      have haux : Finsupp.equivFunOnFinite.symm
          (fun i : Fin (k + 1) => (e - Finsupp.single (v.natAdd s) j) (i.natAdd s)) =
          Finsupp.equivFunOnFinite.symm (fun i : Fin (k + 1) => e (i.natAdd s)) -
            Finsupp.single v j := by
        ext i
        simp [Finsupp.tsub_apply, Finsupp.single_apply, eq_comm]
      rw [haux]
      congr 2
      apply Finset.prod_congr rfl
      intro i _
      have hn : i.castAdd (k + 1) ≠ v.natAdd s := by
        intro h
        have hval := congrArg Fin.val h
        simp at hval
        omega
      simp [Finsupp.tsub_apply, Finsupp.single_apply, hn, Ne.symm hn]
    · simp [specializeParameters]

lemma totalDegree_eval₂_linear {K L : Type} [CommRing K] [CommRing L] {n m : ℕ}
    (f : K →+* L) (g : Fin n → MvPolynomial (Fin m) L)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial (Fin n) K) :
    (eval₂Hom (MvPolynomial.C.comp f) g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [RingHom.coe_comp, Function.comp_apply, totalDegree_C, zero_add]
  rw [Finsupp.prod_pow]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))))
  simpa [Finsupp.sum_fintype] using (le_totalDegree he)

lemma specializeParameters_trailingCoefficient {K : Type} [Field K] [Algebra ℚ K]
    {s k : ℕ} (theta : Fin s → K) (v : Fin (k + 1))
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ)
    (hp : specializeParameters theta (trailingCoefficient (v.natAdd s) p) ≠ 0) :
    specializeParameters theta (trailingCoefficient (v.natAdd s) p) =
      trailingCoefficient v (specializeParameters theta p) := by
  classical
  have hs : p.support.Nonempty := by
    by_contra h
    simp [trailingCoefficient, h, specializeParameters] at hp
  let j := (p.support.image (fun e => e (v.natAdd s))).min' (hs.image _)
  have htc : trailingCoefficient (v.natAdd s) p = coefficientIn (v.natAdd s) j p := by
    simp [trailingCoefficient, hs, j]
  rw [htc, specializeParameters_coefficientIn] at hp ⊢
  symm
  apply trailingCoefficient_eq_of_min v _ j hp
  intro i hi
  rw [← specializeParameters_coefficientIn]
  have hz : coefficientIn (v.natAdd s) i p = 0 := by
    by_contra h
    obtain ⟨e, he, hv⟩ := (coefficientIn_ne_zero_iff (v.natAdd s) i p).mp h
    have hji : j ≤ i := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨e, he, hv⟩)
    omega
  simp [hz, specializeParameters]

lemma specialization_nonzero_witness {s k : ℕ}
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ) (hp : p ≠ 0) :
    ∃ A : MvPolynomial (Fin s) ℚ,
      A ≠ 0 ∧ A.totalDegree ≤ p.totalDegree ∧
      ∀ (K : Type) [Field K] [Algebra ℚ K] (theta : Fin s → K),
        eval₂ (algebraMap ℚ K) theta A ≠ 0 → specializeParameters theta p ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : Fin (s + (k + 1)) → ℚ, eval x p ≠ 0 := by
    by_contra h
    push_neg at h
    apply hp
    apply MvPolynomial.funext
    intro x
    simpa using h x
  let z : Fin (k + 1) → ℚ := fun i => x (i.natAdd s)
  let freeze : MvPolynomial (Fin (s + (k + 1))) ℚ →+* MvPolynomial (Fin s) ℚ :=
    eval₂Hom C (Fin.addCases X (fun i => C (z i)))
  have commute (K : Type) [Field K] [Algebra ℚ K] (theta : Fin s → K) :
      (eval₂Hom (algebraMap ℚ K) theta).comp freeze =
        (eval₂Hom (RingHom.id K) (fun i => algebraMap ℚ K (z i))).comp
          (eval₂Hom (C.comp (algebraMap ℚ K)) (Fin.addCases (fun i => C (theta i)) X)) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [freeze]
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j; simp [freeze]
      · intro j; simp [freeze]
  refine ⟨freeze p, ?_, ?_, ?_⟩
  · intro h
    have hcomp : (eval₂Hom (RingHom.id ℚ) (fun i => x (i.castAdd (k + 1)))).comp freeze =
        eval₂Hom (RingHom.id ℚ) x := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [freeze]
      · intro i
        refine Fin.addCases ?_ ?_ i
        · intro j; simp [freeze]
        · intro j; simp [freeze, z]
    apply hx
    change (eval₂Hom (RingHom.id ℚ) x) p = 0
    rw [← hcomp, RingHom.comp_apply, h, map_zero]
  · apply totalDegree_eval₂_linear (RingHom.id ℚ)
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp
    · intro j; simp
  · intro K _ _ theta hA hz
    apply hA
    change (eval₂Hom (algebraMap ℚ K) theta) (freeze p) = 0
    rw [← RingHom.comp_apply, commute K theta, RingHom.comp_apply]
    change (eval₂Hom (RingHom.id K) (fun i => algebraMap ℚ K (z i)))
      (specializeParameters theta p) = 0
    rw [hz, map_zero]

lemma nestedTrailing_specialization_aux {s k : ℕ}
    (order : List (Fin (k + 1)))
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ) (hp : p ≠ 0) :
    ∃ A : Fin order.length → MvPolynomial (Fin s) ℚ,
      (∀ i, A i ≠ 0 ∧ (A i).totalDegree ≤ p.totalDegree) ∧
      ∀ (K : Type) [Field K] [Algebra ℚ K] (theta : Fin s → K),
        (∀ i, eval₂ (algebraMap ℚ K) theta (A i) ≠ 0) →
        specializeParameters theta (nestedTrailing (order.map (Fin.natAdd s)) p) =
          nestedTrailing order (specializeParameters theta p) := by
  classical
  induction order generalizing p with
  | nil =>
    refine ⟨Fin.elim0, ?_, ?_⟩
    · exact fun i => Fin.elim0 i
    · intro K _ _ theta h
      rfl
  | cons v order ih =>
    let q := trailingCoefficient (v.natAdd s) p
    have hq : q ≠ 0 := trailingCoefficient_ne_zero _ _ hp
    obtain ⟨a, ha, had, haw⟩ := specialization_nonzero_witness q hq
    obtain ⟨B, hB, hBw⟩ := ih q hq
    refine ⟨Fin.cons a B, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using And.intro ha (had.trans (trailingCoefficient_totalDegree_le _ _))
      · simpa using And.intro (hB j).1
          ((hB j).2.trans (trailingCoefficient_totalDegree_le _ _))
    · intro K _ _ theta hA
      have hqa : specializeParameters theta q ≠ 0 := haw K theta (by simpa using hA 0)
      have htc := specializeParameters_trailingCoefficient theta v p hqa
      have htail : ∀ i, eval₂ (algebraMap ℚ K) theta (B i) ≠ 0 := by
        intro i; simpa using hA i.succ
      have hrec := hBw K theta htail
      change specializeParameters theta (nestedTrailing (order.map (Fin.natAdd s)) q) =
        nestedTrailing order (trailingCoefficient v (specializeParameters theta p))
      rw [← htc]
      exact hrec

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def parameterSpecializationOver {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) {s k : ℕ} (theta : Fin s → S)
    (p : MvPolynomial (Fin (s+(k+1))) R) : MvPolynomial (Fin (k+1)) S :=
  eval₂Hom (C.comp phi) (Fin.addCases (fun i => C (theta i)) X) p
lemma parameterSpecializationOver_monomial {R S : Type} [CommRing R] [CommRing S] {phi : R →+* S}
    {s k : ℕ} (theta : Fin s → S) (e : Fin (s + (k + 1)) →₀ ℕ) (a : R) :
    parameterSpecializationOver phi theta (monomial e a) =
      monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin (k + 1) => e (i.natAdd s)))
        (phi a * ∏ i : Fin s, theta i ^ e (i.castAdd (k + 1))) := by
  classical
  simp only [parameterSpecializationOver, eval₂Hom_monomial, RingHom.coe_comp, Function.comp_apply,
    Finsupp.prod_pow]
  rw [Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  rw [monomial_eq]
  simp only [Finsupp.prod_pow, Finsupp.equivFunOnFinite_symm_apply_apply]
  simp [map_mul, map_prod, map_pow, mul_assoc]

lemma parameterSpecializationOver_coefficientIn {R S : Type} [CommRing R] [CommRing S] {phi : R →+* S}
    {s k : ℕ} (theta : Fin s → S) (v : Fin (k + 1)) (j : ℕ)
    (p : MvPolynomial (Fin (s + (k + 1))) R) :
    parameterSpecializationOver phi theta (coefficientIn (v.natAdd s) j p) =
      coefficientIn v j (parameterSpecializationOver phi theta p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [coefficientIn_add, parameterSpecializationOver, map_add] at hp hq ⊢
    rw [hp, hq]
  | monomial e a =>
    rw [coefficientIn_monomial, parameterSpecializationOver_monomial, coefficientIn_monomial]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    split_ifs with he
    · rw [parameterSpecializationOver_monomial]
      have haux : Finsupp.equivFunOnFinite.symm
          (fun i : Fin (k + 1) => (e - Finsupp.single (v.natAdd s) j) (i.natAdd s)) =
          Finsupp.equivFunOnFinite.symm (fun i : Fin (k + 1) => e (i.natAdd s)) -
            Finsupp.single v j := by
        ext i
        simp [Finsupp.tsub_apply, Finsupp.single_apply, eq_comm]
      rw [haux]
      congr 2
      apply Finset.prod_congr rfl
      intro i _
      have hn : i.castAdd (k + 1) ≠ v.natAdd s := by
        intro h
        have hval := congrArg Fin.val h
        simp at hval
        omega
      simp [Finsupp.tsub_apply, Finsupp.single_apply, hn, Ne.symm hn]
    · simp [parameterSpecializationOver]

lemma parameterSpecializationOver_trailingCoefficient {R S : Type} [CommRing R] [CommRing S] {phi : R →+* S}
    {s k : ℕ} (theta : Fin s → S) (v : Fin (k + 1))
    (p : MvPolynomial (Fin (s + (k + 1))) R)
    (hp : parameterSpecializationOver phi theta (trailingCoefficient (v.natAdd s) p) ≠ 0) :
    parameterSpecializationOver phi theta (trailingCoefficient (v.natAdd s) p) =
      trailingCoefficient v (parameterSpecializationOver phi theta p) := by
  classical
  have hs : p.support.Nonempty := by
    by_contra h
    simp [trailingCoefficient, h, parameterSpecializationOver] at hp
  let j := (p.support.image (fun e => e (v.natAdd s))).min' (hs.image _)
  have htc : trailingCoefficient (v.natAdd s) p = coefficientIn (v.natAdd s) j p := by
    simp [trailingCoefficient, hs, j]
  rw [htc, parameterSpecializationOver_coefficientIn] at hp ⊢
  symm
  apply trailingCoefficient_eq_of_min v _ j hp
  intro i hi
  rw [← parameterSpecializationOver_coefficientIn]
  have hz : coefficientIn (v.natAdd s) i p = 0 := by
    by_contra h
    obtain ⟨e, he, hv⟩ := (coefficientIn_ne_zero_iff (v.natAdd s) i p).mp h
    have hji : j ≤ i := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨e, he, hv⟩)
    omega
  simp [hz, parameterSpecializationOver]

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main

lemma field_parameter_zero_slice_eval {k K : Type} [CommRing k] [CommRing K] [Algebra k K] {s q : ℕ}
    (Q : MvPolynomial (Fin (s+(q+1))) k) (theta : Fin s → K) :
    MvPolynomial.eval₂ (algebraMap k K) theta
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.addCases MvPolynomial.X (fun _ : Fin (q+1) => 0)) Q) =
      MvPolynomial.eval (fun _ : Fin (q+1) => (0 : K))
        (parameterSpecializationOver (algebraMap k K) theta Q) := by
  let freeze : MvPolynomial (Fin (s+(q+1))) k →+* MvPolynomial (Fin s) k :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (Fin.addCases MvPolynomial.X (fun _ : Fin (q+1) => 0))
  have hComp :
      (MvPolynomial.eval₂Hom (algebraMap k K) theta).comp freeze =
        (MvPolynomial.eval (fun _ : Fin (q+1) => (0 : K))).comp
          (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap k K))
            (Fin.addCases (fun i => MvPolynomial.C (theta i)) MvPolynomial.X)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [freeze]
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [freeze]
  exact congrArg (fun f : MvPolynomial (Fin (s+(q+1))) k →+* K => f Q) hComp

end APSCounting893.Main
end Component_4

section Component_5
namespace APSCounting893.Main
noncomputable def resultantCriterionOver {K : Type} [CommRing K]
    (R : MvPolynomial (Fin 4) K) : Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 4 => if i = 3 then Polynomial.X else 0)
    (nestedTrailing [0,1,2] R)

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main

lemma field_resultant_criterion_eval_zero {K : Type} [CommRing K] (R : MvPolynomial (Fin 4) K) :
    (resultantCriterionOver R).eval 0 =
      MvPolynomial.eval (fun _ : Fin 4 => (0 : K)) (nestedTrailing [0,1,2] R) := by
  let h : MvPolynomial (Fin 4) K →+* Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => if i=3 then Polynomial.X else 0)
  have hComp : (Polynomial.evalRingHom (0 : K)).comp h =
      MvPolynomial.eval (fun _ : Fin 4 => (0 : K)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [h]
    · intro i
      by_cases hi : i=3 <;> simp [h,hi]
  exact congrArg (fun f : MvPolynomial (Fin 4) K →+* K => f (nestedTrailing [0,1,2] R)) hComp

end APSCounting893.Main
end Component_6

section Component_7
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
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma field_symbolic_resultant_criterion_proof
    (k : Type) [Field k] [Countable k] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) k) (D : ℕ)
    (hn : 0 < n) (hD : 2 ≤ D) (hF : ∀ i,(F i).totalDegree ≤ D)
    (hDim : RSCapacity.algDim (imageClosure (fun j =>
      MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (F j))) =
        ((n : ℕ∞) : WithBot ℕ∞)) :
    (0 : Affine (AlgebraicClosure k) (n+1)) ∈ imageClosure (fun j =>
      MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (F j)) ↔
      MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.addCases MvPolynomial.X (fun _ : Fin 4 => 0))
        (nestedTrailing (List.ofFn (fun i : Fin 3 => i.castSucc.natAdd (n+n+(n+1))))
          (fieldSymbolicAuxiliaryResultant F (fun _ => D))) = 0 := by
  classical
  obtain ⟨K,hK,aK,hAlg,hUncountable⟩ := generic_algebraically_closed_extension_exists k
  letI : Field K := hK
  letI : Algebra k K := aK
  letI : IsAlgClosed K := hAlg
  letI : Uncountable K := hUncountable
  let G : FieldGeometry.ReducedMap K :=
    { n := n
      F := fun j => MvPolynomial.map (algebraMap k K) (F j)
      d := D
      positive := hn
      degree_ge_two := hD
      degree_bound := fun j => (FieldGeometry.coefficient_map_totalDegree_le _ _).trans (hF j)
      dimension := (image_dimension_field_extension k K (AlgebraicClosure k) F).trans hDim }
  let s := n+n+(n+1)
  let R := fieldSymbolicAuxiliaryResultant F (fun _ => D)
  let Q := nestedTrailing (List.ofFn (fun i : Fin 3 => i.castSucc.natAdd s)) R
  let p : MvPolynomial (Fin s) k := MvPolynomial.eval₂Hom MvPolynomial.C
    (Fin.addCases MvPolynomial.X (fun _ : Fin 4 => 0)) Q
  have hR : R ≠ 0 := field_symbolic_auxiliary_resultant_nonzero k F D (by omega) hF
  obtain ⟨data,lam,hSeparate,hIndependent⟩ := generic_field_resultant_parameters k K G
  let theta : Fin s → K := Fin.addCases (Fin.addCases data.c data.alpha) lam
  have hTheta : AlgebraicIndependent k theta :=
    field_sample_parameter_independence data.c data.alpha lam hIndependent
  have hSpecial : parameterSpecializationOver (k:=3) (algebraMap k K) theta R =
      auxiliaryResultant G.F data.c data.alpha lam (fun _ => D) := by
    have h := field_symbolic_auxiliary_resultant_specialization (algebraMap k K)
      F (fun _ => D) theta
    simpa only [parameterSpecializationOver,R,G,theta,Fin.addCases_left,Fin.addCases_right] using h
  have hStable := independent_nested_trailing_specialization k K theta hTheta
    ([0,1,2] : List (Fin 4)) R hR
  have hOrder : ([0,1,2] : List (Fin 4)).map (Fin.natAdd s) =
      List.ofFn (fun i : Fin 3 => i.castSucc.natAdd s) := by
    simp only [List.ofFn_succ,List.ofFn_zero,List.map_cons,List.map_nil]
    rfl
  rw [hOrder] at hStable
  change parameterSpecializationOver (algebraMap k K) theta Q =
    nestedTrailing [0,1,2] (parameterSpecializationOver (algebraMap k K) theta R) at hStable
  have hEval : MvPolynomial.eval₂ (algebraMap k K) theta p =
      (resultantCriterionOver (auxiliaryResultant G.F data.c data.alpha lam (fun _ => D))).eval 0 := by
    rw [field_resultant_criterion_eval_zero]
    have hSlice := field_parameter_zero_slice_eval (q:=3) Q theta
    rw [hStable,hSpecial] at hSlice
    exact hSlice
  have hCriterion := field_resultant_aps_root_criterion K G data lam hSeparate
    (fun _ => D) (fun _ => by omega)
    (fun i => FieldGeometry.affineLineEquations_degree_bound G data.c data.alpha _)
  change (0 : Affine K (n+1)) ∈ imageClosure G.F ↔
    (resultantCriterionOver (auxiliaryResultant G.F data.c data.alpha lam (fun _ => D))).eval 0 = 0
    at hCriterion
  have hOrigin : (0 : Affine (AlgebraicClosure k) (n+1)) ∈ imageClosure
      (fun j => MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (F j)) ↔
      (0 : Affine K (n+1)) ∈ imageClosure G.F :=
    (origin_relations_descent (E:=AlgebraicClosure k) F).trans
      (origin_relations_descent (E:=K) F).symm
  change _ ↔ p = 0
  rw [hOrigin,hCriterion]
  constructor
  · intro h
    apply hTheta.eq_zero_of_aeval_eq_zero p
    rw [MvPolynomial.aeval_def,hEval]
    exact h
  · intro hp
    rw [←hEval,hp,MvPolynomial.eval₂_zero]
end APSCounting893.Main
end Component_8

open APSCounting893.Main
theorem solution
    (k : Type) [Field k] [Countable k] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) k) (D : ℕ)
    (hn : 0 < n) (hD : 2 ≤ D) (hF : ∀ i,(F i).totalDegree ≤ D)
    (hDim : RSCapacity.algDim (imageClosure (fun j =>
      MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (F j))) =
        ((n : ℕ∞) : WithBot ℕ∞)) :
    (0 : Affine (AlgebraicClosure k) (n+1)) ∈ imageClosure (fun j =>
      MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (F j)) ↔
      MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.addCases MvPolynomial.X (fun _ : Fin 4 => 0))
        (nestedTrailing (List.ofFn (fun i : Fin 3 => i.castSucc.natAdd (n+n+(n+1))))
          (fieldSymbolicAuxiliaryResultant F (fun _ => D))) = 0 := by
  exact field_symbolic_resultant_criterion_proof k F D hn hD hF hDim

