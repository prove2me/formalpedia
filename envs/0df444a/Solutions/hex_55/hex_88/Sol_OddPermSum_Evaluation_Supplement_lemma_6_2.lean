-- Prove2me | solution 1 for OddPermSum.Evaluation.Supplement.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:10:43.334859+00:00
-- url     : https://prove2.me/submissions/a2004e5a-6d80-4773-b9cd-c8c5f89c0564

import Definitions.hex_ac.hex_ee.Def_OddPermSum_Evaluation_Supplement_truncatedRing
import Definitions.hex_49.hex_95.Def_OddPermSum_Evaluation_Supplement_rowUpdate
import Definitions.hex_a7.hex_c4.Def_OddPermSum_Evaluation_gradient

set_option autoImplicit false

open OddPermSum.Evaluation OddPermSum.Evaluation.Supplement

namespace P2M_5588680f

open Equiv

lemma phi_eq {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    phi A = ∑ π : Perm (Fin n), if Perm.sign π = -1 then ∏ i, A i (π i) else 0 := by
  unfold phi oddPolynomial
  rw [map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  split_ifs <;> simp

/-- Extension of a permutation of `Fin n` to `Fin (n+1)` fixing `last`. -/
noncomputable def extP {n : ℕ} (σ : Perm (Fin n)) : Perm (Fin (n+1)) :=
  σ.viaFintypeEmbedding Fin.castSuccEmb

lemma extP_castSucc {n : ℕ} (σ : Perm (Fin n)) (k : Fin n) :
    extP σ k.castSucc = (σ k).castSucc := by
  unfold extP
  exact Perm.viaFintypeEmbedding_apply_image σ Fin.castSuccEmb k

lemma extP_last {n : ℕ} (σ : Perm (Fin n)) : extP σ (Fin.last n) = Fin.last n := by
  unfold extP
  apply Perm.viaFintypeEmbedding_apply_notMem_range
  rintro ⟨k, hk⟩
  exact Fin.castSucc_ne_last k hk

lemma sign_extP {n : ℕ} (σ : Perm (Fin n)) : Perm.sign (extP σ) = Perm.sign σ := by
  unfold extP
  exact Perm.viaFintypeEmbedding_sign σ Fin.castSuccEmb

lemma ne_last_of_fix {n : ℕ} (π : Perm (Fin (n+1))) (h : π (Fin.last n) = Fin.last n)
    (k : Fin n) : π k.castSucc ≠ Fin.last n := by
  intro h'
  exact Fin.castSucc_ne_last k (π.injective (h'.trans h.symm))

lemma symm_fix {n : ℕ} (π : Perm (Fin (n+1))) (h : π (Fin.last n) = Fin.last n) :
    π.symm (Fin.last n) = Fin.last n :=
  (Equiv.symm_apply_eq π).mpr h.symm

/-- Restriction of a permutation fixing `last`. -/
def restrP {n : ℕ} (π : Perm (Fin (n+1))) (h : π (Fin.last n) = Fin.last n) :
    Perm (Fin n) where
  toFun k := (π k.castSucc).castPred (ne_last_of_fix π h k)
  invFun k := (π.symm k.castSucc).castPred (ne_last_of_fix π.symm (symm_fix π h) k)
  left_inv k := by simp
  right_inv k := by simp

lemma castSucc_restrP {n : ℕ} (π : Perm (Fin (n+1))) (h : π (Fin.last n) = Fin.last n)
    (k : Fin n) : (restrP π h k).castSucc = π k.castSucc := by
  simp [restrP]

lemma extP_restrP {n : ℕ} (π : Perm (Fin (n+1))) (h : π (Fin.last n) = Fin.last n) :
    extP (restrP π h) = π := by
  ext k
  induction k using Fin.lastCases with
  | last => rw [extP_last, h]
  | cast k => rw [extP_castSucc, castSucc_restrP]

lemma restrP_extP {n : ℕ} (σ : Perm (Fin n)) (h : extP σ (Fin.last n) = Fin.last n) :
    restrP (extP σ) h = σ := by
  ext k
  have := castSucc_restrP (extP σ) h k
  rw [extP_castSucc] at this
  exact congrArg Fin.val (Fin.castSucc_injective _ this)

/-- The key affine identity in characteristic two. -/
lemma key {R : Type*} [CommRing R] (h2 : (2 : R) = 0) {n : ℕ}
    (M0 M1 : Matrix (Fin (n+1)) (Fin (n+1)) R) (X : Matrix (Fin n) (Fin n) R)
    (hX0 : ∀ i j, M0 i.castSucc j.castSucc = X i j)
    (hX1 : ∀ i j, M1 i.castSucc j.castSucc = X i j)
    (h01 : ∀ i j, ¬ (i = Fin.last n ∧ j = Fin.last n) → M0 i j = M1 i j)
    (hc0 : M0 (Fin.last n) (Fin.last n) = 0) (hc1 : M1 (Fin.last n) (Fin.last n) = 1) :
    phi M0 + phi M1 = phi X := by
  rw [phi_eq, phi_eq, phi_eq, ← Finset.sum_add_distrib]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun π : Perm (Fin (n+1)) => π (Fin.last n) = Fin.last n)]
  have hzero : ∑ π ∈ Finset.univ.filter
      (fun π : Perm (Fin (n+1)) => ¬ π (Fin.last n) = Fin.last n),
      ((if Perm.sign π = -1 then ∏ i, M0 i (π i) else 0) +
        (if Perm.sign π = -1 then ∏ i, M1 i (π i) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    have : ∏ i, M0 i (π i) = ∏ i, M1 i (π i) := by
      apply Finset.prod_congr rfl
      intro i _
      apply h01
      rintro ⟨rfl, h⟩
      exact hπ h
    rw [this]
    split_ifs
    · rw [← two_mul, h2, zero_mul]
    · simp
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij' (fun σ _ => extP σ)
    (fun π hπ => restrP π (by simpa using hπ)) ?_ ?_ ?_ ?_ ?_
  · intro σ _
    simpa using extP_last σ
  · intro π _
    exact Finset.mem_univ _
  · intro σ _
    exact restrP_extP σ _
  · intro π hπ
    exact extP_restrP π _
  · intro σ _
    have hfix := extP_last σ
    have hp : ∀ (M : Matrix (Fin (n+1)) (Fin (n+1)) R),
        (∀ i j, M i.castSucc j.castSucc = X i j) →
        ∏ i, M i (extP σ i) = (∏ k, X k (σ k)) * M (Fin.last n) (Fin.last n) := by
      intro M hM
      rw [Fin.prod_univ_castSucc, hfix]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [extP_castSucc, hM]
    rw [hp M0 hX0, hp M1 hX1, hc0, hc1, sign_extP]
    split_ifs <;> ring

lemma pderiv_prod_X {R : Type*} [CommRing R] {n : ℕ} (π : Perm (Fin n)) (i j : Fin n) :
    MvPolynomial.pderiv (i, j)
      (∏ k, (MvPolynomial.X (k, π k) : MvPolynomial (Fin n × Fin n) R)) =
      (if π i = j then 1 else 0) *
        ∏ k ∈ Finset.univ.erase i, (MvPolynomial.X (k, π k) : MvPolynomial (Fin n × Fin n) R) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [Derivation.leibniz]
  have h0 : MvPolynomial.pderiv (i, j) (∏ k ∈ Finset.univ.erase i,
      (MvPolynomial.X (k, π k) : MvPolynomial (Fin n × Fin n) R)) = 0 := by
    apply Finset.prod_induction _ (fun p => MvPolynomial.pderiv (i, j) p = 0)
    · intro a b ha hb
      rw [Derivation.leibniz, ha, hb]
      simp
    · exact MvPolynomial.pderiv_one
    · intro k hk
      apply MvPolynomial.pderiv_X_of_ne
      intro hkj
      exact (Finset.ne_of_mem_erase hk) (congrArg Prod.fst hkj)
  rw [h0, MvPolynomial.pderiv_X]
  by_cases h : π i = j
  · subst h
    simp
  · have : (i, π i) ≠ (i, j) := fun e => h (congrArg Prod.snd e)
    simp [this, h]

lemma gradient_eq {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    gradient A j i = phi (A.updateRow i (Pi.single j 1)) := by
  rw [phi_eq]
  unfold OddPermSum.Evaluation.gradient oddPolynomial
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  split_ifs with h
  · rw [pderiv_prod_X]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [map_mul, map_prod]
    simp only [Matrix.updateRow_self]
    congr 1
    · by_cases hj : π i = j
      · subst hj; simp
      · simp [hj]
    · refine Finset.prod_congr rfl fun k hk => ?_
      rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hk)]
      simp
  · simp

lemma fb_cs_cs {R : Type*} [CommRing R] {n : ℕ} (u : Fin n) (X : Matrix (Fin n) (Fin n) R)
    (b : R) (a c : Fin n) : fixedBorder u X b a.castSucc c.castSucc = X a c := by
  simp [fixedBorder, border]

lemma fb_cs_last {R : Type*} [CommRing R] {n : ℕ} (u : Fin n) (X : Matrix (Fin n) (Fin n) R)
    (b : R) (a : Fin n) : fixedBorder u X b a.castSucc (Fin.last n) = if a = u then 1 else 0 := by
  simp [fixedBorder, border]

lemma fb_last_cs {R : Type*} [CommRing R] {n : ℕ} (u : Fin n) (X : Matrix (Fin n) (Fin n) R)
    (b : R) (c : Fin n) : fixedBorder u X b (Fin.last n) c.castSucc = if c = u then 1 else 0 := by
  simp [fixedBorder, border]

lemma fb_last_last {R : Type*} [CommRing R] {n : ℕ} (u : Fin n) (X : Matrix (Fin n) (Fin n) R)
    (b : R) : fixedBorder u X b (Fin.last n) (Fin.last n) = b := by
  simp [fixedBorder, border]

lemma fb_indep {R : Type*} [CommRing R] {n : ℕ} (u : Fin n) (X : Matrix (Fin n) (Fin n) R)
    (b b' : R) (i j : Fin (n+1)) (h : ¬ (i = Fin.last n ∧ j = Fin.last n)) :
    fixedBorder u X b i j = fixedBorder u X b' i j := by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact absurd ⟨rfl, rfl⟩ h
    | cast c => rw [fb_last_cs, fb_last_cs]
  | cast a =>
    induction j using Fin.lastCases with
    | last => rw [fb_cs_last, fb_cs_last]
    | cast c => rw [fb_cs_cs, fb_cs_cs]

lemma part1 {R : Type*} [CommRing R] (h2 : (2 : R) = 0) {n : ℕ} (u : Fin n)
    (X : Matrix (Fin n) (Fin n) R) :
    phi X = phi (fixedBorder u X 0) + phi (fixedBorder u X 1) := by
  symm
  apply key h2
  · exact fb_cs_cs u X 0
  · exact fb_cs_cs u X 1
  · exact fb_indep u X 0 1
  · exact fb_last_last u X 0
  · exact fb_last_last u X 1

lemma part2 {R : Type*} [CommRing R] (h2 : (2 : R) = 0) {n : ℕ} (u : Fin n)
    (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    gradient X j i =
      gradient (fixedBorder u X 0) (Fin.castAdd 1 j) (Fin.castAdd 1 i) +
      gradient (fixedBorder u X 1) (Fin.castAdd 1 j) (Fin.castAdd 1 i) := by
  rw [gradient_eq, gradient_eq, gradient_eq]
  symm
  have hcs : ∀ k : Fin n, Fin.castAdd 1 k = k.castSucc := fun _ => rfl
  simp only [hcs]
  have hX : ∀ (b : R) (a c : Fin n),
      ((fixedBorder u X b).updateRow i.castSucc (Pi.single j.castSucc 1)) a.castSucc c.castSucc =
        (X.updateRow i (Pi.single j 1)) a c := by
    intro b a c
    by_cases ha : a = i
    · subst ha
      simp only [Matrix.updateRow_self]
      by_cases hc : c = j
      · subst hc; simp
      · have : c.castSucc ≠ j.castSucc := fun e => hc (Fin.castSucc_injective _ e)
        simp [hc, this]
    · have : a.castSucc ≠ i.castSucc := fun e => ha (Fin.castSucc_injective _ e)
      rw [Matrix.updateRow_ne this, Matrix.updateRow_ne ha, fb_cs_cs]
  have hlast : ∀ (b : R),
      ((fixedBorder u X b).updateRow i.castSucc (Pi.single j.castSucc 1)) (Fin.last n) (Fin.last n)
        = b := by
    intro b
    rw [Matrix.updateRow_ne (Fin.castSucc_ne_last i).symm, fb_last_last]
  apply key h2
  · exact hX 0
  · exact hX 1
  · intro a c hac
    by_cases ha : a = i.castSucc
    · subst ha
      simp only [Matrix.updateRow_self]
    · rw [Matrix.updateRow_ne ha, Matrix.updateRow_ne ha]
      exact fb_indep u X 0 1 a c hac
  · exact hlast 0
  · exact hlast 1

/-- Evaluation at `0` (the constant coefficient) on the truncated ring. -/
noncomputable def eps (F : Type*) [Field F] (r : ℕ) : Trunc F r →+* F :=
  Ideal.Quotient.lift _ (Polynomial.evalRingHom 0) (by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨q, rfl⟩ := ha
    simp)

lemma eps_mk {F : Type*} [Field F] {r : ℕ} (p : Polynomial F) :
    eps F r (Ideal.Quotient.mk _ p) = p.eval 0 := by
  unfold eps
  rw [Ideal.Quotient.lift_mk]
  rfl

lemma truncCoeff_zero_eq {F : Type*} [Field F] {r : ℕ} (a : Trunc F r) :
    truncCoeff a 0 = eps F r a := by
  unfold truncCoeff
  conv_rhs => rw [← Ideal.Quotient.mk_out a]
  rw [eps_mk, Polynomial.coeff_zero_eq_eval_zero, Polynomial.modByMonic_eq_sub_mul_div]
  simp

lemma isUnit_of_eps {F : Type*} [Field F] {r : ℕ} (a : Trunc F r) (h : eps F r a ≠ 0) :
    IsUnit a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [eps_mk] at h
  have hX : ¬ Polynomial.X ∣ p := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact h
  have hcop : IsCoprime (Polynomial.X ^ (r+1)) p :=
    ((Polynomial.irreducible_X.coprime_iff_not_dvd).mpr hX).pow_left
  obtain ⟨s, t, hst⟩ := hcop
  have hXr : Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ (r+1) : Polynomial F)})
      (Polynomial.X ^ (r+1) : Polynomial F) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hkey : Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ (r+1) : Polynomial F)}) t *
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ (r+1) : Polynomial F)}) p = 1 := by
    have h1 : Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ (r+1) : Polynomial F)})
        (s * Polynomial.X ^ (r+1) + t * p) = 1 := by rw [hst, map_one]
    rw [map_add, map_mul, map_mul, hXr, mul_zero, zero_add] at h1
    exact h1
  exact IsUnit.of_mul_eq_one_right _ hkey

lemma permMatrix_apply' {F : Type*} [Field F] {m : ℕ} (σ : Perm (Fin m)) (i j : Fin m) :
    σ.permMatrix F i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

lemma eps_fb {F : Type*} [Field F] {r n : ℕ} (u : Fin n)
    (X : Matrix (Fin n) (Fin n) (Trunc F r))
    (hX : constantMatrix X = fun i j => (if i = j then 1 else 0) -
        (if i = u ∧ j = u then 1 else 0))
    (b : Trunc F r) :
    (eps F r).mapMatrix (fixedBorder u X b) =
      fun i j => (Equiv.swap (Fin.castSucc u) (Fin.last n)).permMatrix F i j +
        (if i = Fin.last n ∧ j = Fin.last n then eps F r b else 0) := by
  ext i j
  have hc : ∀ a c : Fin n, eps F r (X a c) =
      (if a = c then 1 else 0) - (if a = u ∧ c = u then 1 else 0) := by
    intro a c
    rw [← truncCoeff_zero_eq]
    exact congrFun (congrFun hX a) c
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, permMatrix_apply']
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      rw [fb_last_last]
      simp [Equiv.swap_apply_right, (Fin.castSucc_ne_last u)]
    | cast c =>
      rw [fb_last_cs]
      have : Fin.castSucc c ≠ Fin.last n := Fin.castSucc_ne_last c
      by_cases hcu : c = u
      · subst hcu; simp
      · have h2 : u.castSucc ≠ c.castSucc := fun e => hcu (Fin.castSucc_injective _ e).symm
        simp [hcu, h2, this]
  | cast a =>
    have ha : Fin.castSucc a ≠ Fin.last n := Fin.castSucc_ne_last a
    induction j using Fin.lastCases with
    | last =>
      rw [fb_cs_last]
      by_cases hau : a = u
      · subst hau; simp
      · have h2 : a.castSucc ≠ u.castSucc := fun e => hau (Fin.castSucc_injective _ e)
        rw [Equiv.swap_apply_of_ne_of_ne h2 ha]
        simp [hau, ha]
    | cast c =>
      rw [fb_cs_cs, hc]
      have hc' : Fin.castSucc c ≠ Fin.last n := Fin.castSucc_ne_last c
      by_cases hau : a = u
      · subst hau
        rw [Equiv.swap_apply_left]
        by_cases hca : a = c
        · subst hca; simp [hc', Ne.symm hc']
        · simp [hca, hc'.symm, Ne.symm hca]
      · have h2 : a.castSucc ≠ u.castSucc := fun e => hau (Fin.castSucc_injective _ e)
        rw [Equiv.swap_apply_of_ne_of_ne h2 ha]
        simp [hau, ha]

lemma det_aux {F : Type*} [Field F] {n : ℕ} (u : Fin n) (e : F) (he : e = 0 ∨ e = 1) :
    Matrix.det (fun i j : Fin (n+1) =>
      (Equiv.swap (Fin.castSucc u) (Fin.last n)).permMatrix F i j +
        (if i = Fin.last n ∧ j = Fin.last n then e else 0)) = -1 := by
  set τ := Equiv.swap (Fin.castSucc u) (Fin.last n) with hτdef
  have hτ : Perm.sign τ = -1 := Equiv.Perm.sign_swap (Fin.castSucc_ne_last u)
  rcases he with rfl | rfl
  · have : (fun i j : Fin (n+1) => τ.permMatrix F i j +
        (if i = Fin.last n ∧ j = Fin.last n then (0:F) else 0)) = τ.permMatrix F := by
      ext i j; simp
    rw [this, Matrix.det_permutation, hτ]
    simp
  · have : (fun i j : Fin (n+1) => τ.permMatrix F i j +
        (if i = Fin.last n ∧ j = Fin.last n then (1:F) else 0)) =
        (τ.permMatrix F).updateRow (Fin.last n)
          (τ.permMatrix F (Fin.last n) + Pi.single (Fin.last n) 1) := by
      ext i j
      by_cases hi : i = Fin.last n
      · subst hi
        rw [Matrix.updateRow_self, Pi.add_apply]
        congr 1
        by_cases hj : j = Fin.last n
        · subst hj; simp
        · simp [hj]
      · rw [Matrix.updateRow_ne hi]
        simp [hi]
    rw [this, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_permutation, hτ]
    have h0 : ((τ.permMatrix F).updateRow (Fin.last n) (Pi.single (Fin.last n) 1)).det = 0 := by
      apply Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last u)
      ext j
      rw [Matrix.updateRow_ne (Fin.castSucc_ne_last u), Matrix.updateRow_self, permMatrix_apply',
        hτdef, Equiv.swap_apply_left]
      by_cases hj : j = Fin.last n
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    rw [h0]
    simp

lemma part3 {F : Type*} [Field F] {n r : ℕ} (u : Fin n)
    (X : Matrix (Fin n) (Fin n) (Trunc F r))
    (hX : constantMatrix X = fun i j => (if i = j then 1 else 0) -
        (if i = u ∧ j = u then 1 else 0))
    (b : Trunc F r) (hb : eps F r b = 0 ∨ eps F r b = 1) :
    IsUnit (fixedBorder u X b).det := by
  apply isUnit_of_eps
  rw [RingHom.map_det, eps_fb u X hX b, det_aux u _ hb]
  exact neg_ne_zero.mpr one_ne_zero

lemma two_eq_zero_trunc {F : Type*} [Field F] [CharP F 2] {r : ℕ} : (2 : Trunc F r) = 0 := by
  have : (2 : Trunc F r) = algebraMap F (Trunc F r) 2 := (map_ofNat _ 2).symm
  rw [this, CharTwo.two_eq_zero, map_zero]

end P2M_5588680f

open P2M_5588680f

theorem solution {F : Type*} [Field F] [CharP F 2] {n r : ℕ}
    (u : Fin n) (X : Matrix (Fin n) (Fin n) (Trunc F r)) :
    phi X = phi (fixedBorder u X 0) + phi (fixedBorder u X 1) ∧
    (∀ i j : Fin n, gradient X j i =
      gradient (fixedBorder u X 0) (Fin.castAdd 1 j) (Fin.castAdd 1 i) +
      gradient (fixedBorder u X 1) (Fin.castAdd 1 j) (Fin.castAdd 1 i)) ∧
    ((constantMatrix X = fun i j => (if i = j then 1 else 0) -
        (if i = u ∧ j = u then 1 else 0)) →
      IsUnit (fixedBorder u X 0).det ∧ IsUnit (fixedBorder u X 1).det) := by
  have h2 : (2 : Trunc F r) = 0 := two_eq_zero_trunc
  refine ⟨part1 h2 u X, fun i j => part2 h2 u X i j, fun hX => ⟨?_, ?_⟩⟩
  · exact part3 u X hX 0 (Or.inl (map_zero _))
  · exact part3 u X hX 1 (Or.inr (map_one _))
