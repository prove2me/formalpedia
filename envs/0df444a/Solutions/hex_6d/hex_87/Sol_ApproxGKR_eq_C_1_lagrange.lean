-- Prove2me | solution 1 for ApproxGKR.eq_C_1_lagrange
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:23:20.769266+00:00
-- url     : https://prove2.me/submissions/c23d0427-124b-4840-b8f0-d27c5bb80e11

import Mathlib
import Definitions.hex_a0.hex_4f.Def_ApproxGKR_lagrangeBasis

open ApproxGKR

lemma approxGKR_root_eq_pow (h a : ℕ) :
    root h a = Complex.exp (2 * Real.pi * Complex.I / h) ^ a := by
  rw [root, ← Complex.exp_nat_mul]; congr 1; ring

lemma approxGKR_isPrimitiveRoot (h : ℕ) (hh : 1 ≤ h) :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / h)) h :=
  Complex.isPrimitiveRoot_exp h (by omega)

lemma approxGKR_root_pow_h (h a : ℕ) (hh : 1 ≤ h) : root h a ^ h = 1 := by
  rw [approxGKR_root_eq_pow, pow_right_comm, (approxGKR_isPrimitiveRoot h hh).pow_eq_one, one_pow]

lemma approxGKR_root_ne_zero (h a : ℕ) : root h a ≠ 0 := Complex.exp_ne_zero _

lemma approxGKR_root_inj (h : ℕ) (hh : 1 ≤ h) (a a' : Fin h) (he : root h a.val = root h a'.val) :
    a = a' := by
  rw [approxGKR_root_eq_pow, approxGKR_root_eq_pow] at he
  exact Fin.ext ((approxGKR_isPrimitiveRoot h hh).pow_inj a.isLt a'.isLt he)

lemma approxGKR_lagrange_eval (h : ℕ) (hh : 1 ≤ h) (a a' : Fin h) :
    (lagrangeBasis h a).eval (root h a'.val) = if a = a' then 1 else 0 := by
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  simp only [lagrangeBasis, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_pow, Polynomial.eval_X]
  set w := (root h a.val)⁻¹ * root h a'.val
  split_ifs with hae
  · subst hae
    have : w = 1 := inv_mul_cancel₀ (approxGKR_root_ne_zero _ _)
    rw [this]; simp [hh0]
  · have hw1 : w ≠ 1 := by
      intro hw
      apply hae
      apply approxGKR_root_inj h hh
      have := congrArg (fun x => root h a.val * x) hw
      simp only [w, ← mul_assoc, mul_inv_cancel₀ (approxGKR_root_ne_zero _ _), one_mul,
        mul_one] at this
      exact this.symm
    have hwh : w ^ h = 1 := by
      simp only [w, mul_pow, inv_pow, approxGKR_root_pow_h h _ hh, inv_one, one_mul]
    rw [geom_sum_eq hw1, hwh, sub_self, zero_div, mul_zero]

lemma approxGKR_eval_aeval_X {m : ℕ} (x : Fin m → ℂ) (j : Fin m) (p : Polynomial ℂ) :
    MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X j) p) = p.eval (x j) := by
  have := Polynomial.aeval_algHom_apply (MvPolynomial.aeval x) (MvPolynomial.X j) p
  rw [MvPolynomial.aeval_X] at this
  rw [← MvPolynomial.coe_aeval_eq_eval]
  exact this.symm.trans (by rw [Polynomial.aeval_def, Polynomial.eval, Algebra.algebraMap_self])

lemma approxGKR_chi_eval (h m : ℕ) (hh : 1 ≤ h) (g g' : Fin m → Fin h) :
    MvPolynomial.eval (labelPoint g') (chi g) = if g = g' then 1 else 0 := by
  simp only [chi, map_prod, approxGKR_eval_aeval_X, labelPoint, approxGKR_lagrange_eval h hh]
  split_ifs with hg
  · subst hg; simp
  · obtain ⟨j, hj⟩ : ∃ j, g j ≠ g' j := by
      by_contra hc; push Not at hc; exact hg (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

lemma approxGKR_extension_eval (h m : ℕ) (hh : 1 ≤ h) (f : (Fin m → Fin h) → ℂ)
    (g : Fin m → Fin h) : MvPolynomial.eval (labelPoint g) (extension f) = f g := by
  simp [extension, map_sum, approxGKR_chi_eval h m hh]

lemma approxGKR_lagrange_natDegree (h : ℕ) (a : Fin h) :
    (lagrangeBasis h a).natDegree ≤ h - 1 := by
  unfold lagrangeBasis
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun t ht => ?_)
  refine (Polynomial.natDegree_pow_le).trans ?_
  have : (Polynomial.C (root h a.val)⁻¹ * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have ht' := Finset.mem_range.mp ht
  calc t * _ ≤ t * 1 := Nat.mul_le_mul_left _ this
    _ ≤ h - 1 := by omega

lemma approxGKR_degreeOf_aeval_X {m : ℕ} (i j : Fin m) (p : Polynomial ℂ) :
    (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin m) ℂ) p).degreeOf i ≤
      if i = j then p.natDegree else 0 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun n hn => ?_)
  have hn' := Finset.mem_range.mp hn
  rw [MvPolynomial.smul_eq_C_mul]
  refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ?_
  refine (MvPolynomial.degreeOf_pow_le _ _ _).trans ?_
  rw [MvPolynomial.degreeOf_X]
  split_ifs <;> simp; omega

lemma approxGKR_chi_degreeOf (h m : ℕ) (g : Fin m → Fin h) (i : Fin m) :
    (chi g).degreeOf i ≤ h - 1 := by
  unfold chi
  refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
  calc ∑ j, (Polynomial.aeval (MvPolynomial.X j) (lagrangeBasis h (g j))).degreeOf i
      ≤ ∑ j : Fin m, if i = j then h - 1 else 0 := by
        refine Finset.sum_le_sum fun j _ => (approxGKR_degreeOf_aeval_X i j _).trans ?_
        split_ifs
        · exact approxGKR_lagrange_natDegree h _
        · exact le_rfl
    _ = h - 1 := by simp

lemma approxGKR_extension_degreeOf (h m : ℕ) (f : (Fin m → Fin h) → ℂ) (i : Fin m) :
    (extension f).degreeOf i ≤ h - 1 := by
  unfold extension
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun g _ => ?_)
  exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (approxGKR_chi_degreeOf h m g i)

lemma approxGKR_card_Omega (h : ℕ) (hh : 1 ≤ h) : (Omega h).card = h := by
  classical
  unfold Omega
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb he
  have := approxGKR_root_inj h hh ⟨a, Finset.mem_range.mp ha⟩ ⟨b, Finset.mem_range.mp hb⟩ he
  exact congrArg Fin.val this

lemma approxGKR_unique (h m : ℕ) (hh : 1 ≤ h) (f : (Fin m → Fin h) → ℂ)
    (P : MvPolynomial (Fin m) ℂ) (hP : ∀ j, P.degreeOf j ≤ h - 1)
    (hev : ∀ g : Fin m → Fin h, MvPolynomial.eval (labelPoint g) P = f g) :
    P = extension f := by
  rw [← sub_eq_zero]
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ (fun _ => Omega h) (fun i => ?_) ?_
  · rw [approxGKR_card_Omega h hh]
    have := (MvPolynomial.degreeOf_sub_le i P (extension f)).trans
      (max_le (hP i) (approxGKR_extension_degreeOf h m f i))
    omega
  · intro x hx
    classical
    have hx' : ∀ i, ∃ a : Fin h, root h a.val = x i := by
      intro i
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp (hx i)
      exact ⟨⟨a, Finset.mem_range.mp ha⟩, he⟩
    choose g hg using hx'
    have : x = labelPoint g := funext fun i => (hg i).symm
    subst this
    rw [map_sub, hev, approxGKR_extension_eval h m hh, sub_self]

theorem solution (h m : ℕ) (hh : 1 ≤ h) (f : (Fin m → Fin h) → ℂ) :
    (∀ a a' : Fin h, (ApproxGKR.lagrangeBasis h a).eval (ApproxGKR.root h a'.val) =
      if a = a' then 1 else 0) ∧
    (∀ g g' : Fin m → Fin h,
      MvPolynomial.eval (ApproxGKR.labelPoint g') (ApproxGKR.chi g) = if g = g' then 1 else 0) ∧
    (∀ g : Fin m → Fin h, MvPolynomial.eval (ApproxGKR.labelPoint g) (ApproxGKR.extension f) = f g) ∧
    (∀ j : Fin m, (ApproxGKR.extension f).degreeOf j ≤ h - 1) ∧
    (∀ P : MvPolynomial (Fin m) ℂ, (∀ j, P.degreeOf j ≤ h - 1) →
      (∀ g : Fin m → Fin h, MvPolynomial.eval (ApproxGKR.labelPoint g) P = f g) →
        P = ApproxGKR.extension f) :=
  ⟨approxGKR_lagrange_eval h hh, approxGKR_chi_eval h m hh, approxGKR_extension_eval h m hh f,
    approxGKR_extension_degreeOf h m f, fun P hP hev => approxGKR_unique h m hh f P hP hev⟩
