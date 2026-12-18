-- Prove2me | solution 1 for GaussConstCopies.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:06:22.863972+00:00
-- url     : https://prove2.me/submissions/b804a5e9-0886-43e0-9470-051b0c0a5663

import Definitions.hex_23.hex_f5.Def_GaussConstCopies_Boson

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

open GaussConstCopies

namespace L62
open MvPolynomial

section Poly
variable {m : ℕ}

abbrev Var (m : ℕ) := Fin m ⊕ Fin m

/-- The rotation generator `L = ∑ⱼ (Yⱼ ∂_{Xⱼ} - Xⱼ ∂_{Yⱼ})`. -/
noncomputable def Lop (F : MvPolynomial (Var m) ℂ) : MvPolynomial (Var m) ℂ :=
  ∑ j : Fin m, (X (Sum.inr j) * pderiv (Sum.inl j) F - X (Sum.inl j) * pderiv (Sum.inr j) F)

lemma Lop_add (p q : MvPolynomial (Var m) ℂ) : Lop (p + q) = Lop p + Lop q := by
  simp only [Lop, map_add, mul_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

lemma Lop_C (a : ℂ) : Lop (C a : MvPolynomial (Var m) ℂ) = 0 := by
  simp [Lop, pderiv_C]

lemma Lop_mul_X (p : MvPolynomial (Var m) ℂ) (i : Var m) :
    Lop (p * X i) = Lop p * X i + p * Lop (X i) := by
  simp only [Lop, Derivation.leibniz, smul_eq_mul]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

lemma Lop_X_inl (j : Fin m) : Lop (X (Sum.inl j) : MvPolynomial (Var m) ℂ) = X (Sum.inr j) := by
  classical
  simp only [Lop, pderiv_X, Pi.single_apply]
  simp

lemma Lop_X_inr (j : Fin m) : Lop (X (Sum.inr j) : MvPolynomial (Var m) ℂ) = -X (Sum.inl j) := by
  classical
  simp only [Lop, pderiv_X, Pi.single_apply]
  simp

/-- The rotation `(x, y) ↦ (cos θ x + sin θ y, -sin θ x + cos θ y)`. -/
noncomputable def rot (θ : ℝ) (z : Var m → ℂ) : Var m → ℂ :=
  Sum.elim (fun j => (Real.cos θ : ℂ) * z (Sum.inl j) + (Real.sin θ : ℂ) * z (Sum.inr j))
    (fun j => -(Real.sin θ : ℂ) * z (Sum.inl j) + (Real.cos θ : ℂ) * z (Sum.inr j))

lemma hasDerivAt_cosC (θ : ℝ) : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (-(Real.sin θ : ℂ)) θ := by
  have := (Real.hasDerivAt_cos θ).ofReal_comp
  simpa using this

lemma hasDerivAt_sinC (θ : ℝ) : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) ((Real.cos θ : ℂ)) θ := by
  have := (Real.hasDerivAt_sin θ).ofReal_comp
  simpa using this

lemma hasDerivAt_rot (z : Var m → ℂ) (θ : ℝ) (i : Var m) :
    HasDerivAt (fun t => rot t z i) (eval (rot θ z) (Lop (X i))) θ := by
  cases i with
  | inl j =>
    rw [Lop_X_inl, eval_X]
    have h := ((hasDerivAt_cosC θ).mul_const (z (Sum.inl j))).add
      ((hasDerivAt_sinC θ).mul_const (z (Sum.inr j)))
    have efun : (fun t => rot t z (Sum.inl j)) =
        (fun t => (Real.cos t : ℂ) * z (Sum.inl j) + (Real.sin t : ℂ) * z (Sum.inr j)) := by
      funext t; simp only [rot, Sum.elim_inl]
    rw [efun]
    refine h.congr_deriv ?_
    simp only [rot, Sum.elim_inr]
  | inr j =>
    rw [Lop_X_inr, map_neg, eval_X]
    have h := ((hasDerivAt_sinC θ).mul_const (z (Sum.inl j))).neg.add
      ((hasDerivAt_cosC θ).mul_const (z (Sum.inr j)))
    have efun : (fun t => rot t z (Sum.inr j)) =
        (fun t => -((Real.sin t : ℂ) * z (Sum.inl j)) + (Real.cos t : ℂ) * z (Sum.inr j)) := by
      funext t; simp only [rot, Sum.elim_inr]; ring
    rw [efun]
    refine h.congr_deriv ?_
    simp only [rot, Sum.elim_inl]
    ring

lemma hasDerivAt_eval_rot (F : MvPolynomial (Var m) ℂ) (z : Var m → ℂ) (θ : ℝ) :
    HasDerivAt (fun t => eval (rot t z) F) (eval (rot θ z) (Lop F)) θ := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [Lop_C]
    simp only [eval_C, map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    rw [Lop_add]
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [Lop_mul_X]
    simp only [map_add, map_mul, eval_X]
    exact hp.mul (hasDerivAt_rot z θ i)

lemma rot_zero (z : Var m → ℂ) : rot 0 z = z := by
  funext v
  cases v <;> simp [rot]

lemma eval_rot_invariant (F : MvPolynomial (Var m) ℂ) (hF : Lop F = 0) (z : Var m → ℂ) :
    eval (rot (Real.pi / 2) z) F = eval z F := by
  have hd : ∀ θ, HasDerivAt (fun t => eval (rot t z) F) 0 θ := by
    intro θ
    have := hasDerivAt_eval_rot F z θ
    rwa [hF, map_zero] at this
  have := is_const_of_deriv_eq_zero (fun θ => (hd θ).differentiableAt) (fun θ => (hd θ).deriv)
    (Real.pi / 2) 0
  rw [this, rot_zero]

/-- The substitution `X ↦ Y`, `Y ↦ -X`. -/
noncomputable def sig : Var m → MvPolynomial (Var m) ℂ :=
  Sum.elim (fun j => X (Sum.inr j)) (fun j => -X (Sum.inl j))

lemma aeval_sig_eq (F : MvPolynomial (Var m) ℂ) (hF : Lop F = 0) : aeval sig F = F := by
  apply MvPolynomial.funext
  intro z
  have h1 : eval z (aeval sig F) = eval (fun v => eval z (sig v)) F := by
    rw [← aeval_eq_eval, aeval_eq_bind₁, aeval_bind₁]
    rfl
  have h2 : (fun v => eval z (sig v)) = rot (Real.pi / 2) z := by
    funext v
    cases v <;> simp [sig, rot]
  rw [h1, h2, eval_rot_invariant F hF z]

/-- The exponent of `X^k Y^{k'}`. -/
noncomputable def expo (k k' : FockIdx m) : Var m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim k k')

@[simp] lemma expo_inl (k k' : FockIdx m) (j : Fin m) : expo k k' (Sum.inl j) = k j := rfl
@[simp] lemma expo_inr (k k' : FockIdx m) (j : Fin m) : expo k k' (Sum.inr j) = k' j := rfl

lemma eq_expo (μ : Var m →₀ ℕ) : μ = expo (fun j => μ (Sum.inl j)) (fun j => μ (Sum.inr j)) := by
  ext v; cases v <;> rfl

lemma expo_inj {k k' a b : FockIdx m} (h : expo k k' = expo a b) : k = a ∧ k' = b := by
  constructor
  · funext j; have := congrArg (fun μ => μ (Sum.inl j)) h; simpa using this
  · funext j; have := congrArg (fun μ => μ (Sum.inr j)) h; simpa using this

lemma monomial_expo (k k' : FockIdx m) (c : ℂ) :
    monomial (expo k k') c = C c * ((∏ j, X (Sum.inl j) ^ k j) * ∏ j, X (Sum.inr j) ^ k' j) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fintype.prod_sum_type]
  rfl

lemma aeval_sig_monomial (k k' : FockIdx m) (c : ℂ) :
    aeval sig (monomial (expo k k') c) =
      monomial (expo k' k) ((-1 : ℂ) ^ (∑ j, k' j) * c) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fintype.prod_sum_type,
    monomial_expo]
  simp only [sig, Sum.elim_inl, Sum.elim_inr, expo_inl, expo_inr]
  rw [Finset.prod_congr rfl (fun j _ => neg_pow (X (Sum.inl j) : MvPolynomial (Var m) ℂ) (k' j)),
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, algebraMap_eq, map_mul, map_pow, map_neg,
    map_one]
  ring

/-- The sector-`N` generating polynomial `∑_{k ≤ N} d(k, N-k) X^k Y^{N-k}`. -/
noncomputable def polyN (d : FockIdx m × FockIdx m → ℂ) (N : FockIdx m) : MvPolynomial (Var m) ℂ :=
  ∑ k ∈ Finset.Iic N, monomial (expo k (N - k)) (d (k, N - k))

lemma add_eq_iff (a b N : FockIdx m) : a + b = N ↔ a ≤ N ∧ N - a = b := by
  constructor
  · intro h
    have h' : ∀ j, a j + b j = N j := fun j => by
      have := congrFun h j; simpa using this
    refine ⟨fun j => ?_, funext fun j => ?_⟩
    · have h3 := h' j
      show a j ≤ N j
      omega
    · have h3 := h' j
      show N j - a j = b j
      omega
  · rintro ⟨h1, h2⟩
    funext j
    have := congrFun h2 j
    have := h1 j
    simp only [Pi.add_apply, Pi.sub_apply] at *
    omega

lemma coeff_polyN (d : FockIdx m × FockIdx m → ℂ) (N a b : FockIdx m) :
    coeff (expo a b) (polyN d N) = if a + b = N then d (a, b) else 0 := by
  classical
  rw [polyN, coeff_sum]
  simp_rw [coeff_monomial]
  by_cases hab : a + b = N
  · rw [if_pos hab]
    obtain ⟨h1, h2⟩ := (add_eq_iff a b N).mp hab
    rw [Finset.sum_eq_single a]
    · rw [if_pos (by rw [h2])]; rw [h2]
    · intro k _ hk
      rw [if_neg]
      intro h
      exact hk (expo_inj h).1
    · intro ha
      exact absurd (Finset.mem_Iic.mpr h1) ha
  · rw [if_neg hab]
    apply Finset.sum_eq_zero
    intro k hk
    rw [if_neg]
    intro h
    obtain ⟨h1, h2⟩ := expo_inj h
    apply hab
    rw [add_eq_iff]
    rw [← h1]
    exact ⟨Finset.mem_Iic.mp hk, h2⟩

lemma sym_of_Lop (d : FockIdx m × FockIdx m → ℂ) (N : FockIdx m) (hL : Lop (polyN d N) = 0)
    (a b : FockIdx m) (hab : a + b = N) : d (a, b) = (-1 : ℂ) ^ (∑ j, a j) * d (b, a) := by
  classical
  have h := aeval_sig_eq _ hL
  have h2 := congrArg (coeff (expo a b)) h
  rw [coeff_polyN, if_pos hab] at h2
  rw [← h2, polyN, map_sum, coeff_sum]
  simp_rw [aeval_sig_monomial, coeff_monomial]
  have hba : b + a = N := by rw [add_comm]; exact hab
  obtain ⟨h3, h4⟩ := (add_eq_iff b a N).mp hba
  rw [Finset.sum_eq_single b]
  · rw [if_pos (by rw [h4])]; rw [h4]
  · intro k _ hk
    rw [if_neg]
    intro h5
    obtain ⟨h6, h7⟩ := expo_inj h5
    apply hk
    rw [← h7]
  · intro hb
    exact absurd (Finset.mem_Iic.mpr h3) hb

lemma expo_shift_plus (n n' : FockIdx m) (j : Fin m) (h : n' j ≠ 0) :
    expo n n' - Finsupp.single (Sum.inr j) 1 + Finsupp.single (Sum.inl j) 1 =
      expo (Function.update n j (n j + 1)) (Function.update n' j (n' j - 1)) := by
  classical
  ext v
  cases v with
  | inl i =>
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, expo_inl,
      Finsupp.single_apply, Sum.inl.injEq, reduceCtorEq, if_false, Function.update_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (Ne.symm hij), if_neg hij]; simp
  | inr i =>
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, expo_inr,
      Finsupp.single_apply, Sum.inr.injEq, reduceCtorEq, if_false, Function.update_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (Ne.symm hij), if_neg hij]; simp

lemma expo_shift_minus (n n' : FockIdx m) (j : Fin m) (h : n j ≠ 0) :
    expo n n' - Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr j) 1 =
      expo (Function.update n j (n j - 1)) (Function.update n' j (n' j + 1)) := by
  classical
  ext v
  cases v with
  | inl i =>
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, expo_inl,
      Finsupp.single_apply, Sum.inl.injEq, reduceCtorEq, if_false, Function.update_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (Ne.symm hij), if_neg hij]; simp
  | inr i =>
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, expo_inr,
      Finsupp.single_apply, Sum.inr.injEq, reduceCtorEq, if_false, Function.update_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (Ne.symm hij), if_neg hij]; simp

lemma sector_plus (n n' : FockIdx m) (j : Fin m) (h : n' j ≠ 0) :
    Function.update n j (n j + 1) + Function.update n' j (n' j - 1) = n + n' := by
  funext i
  simp only [Pi.add_apply, Function.update_apply]
  by_cases hij : i = j
  · subst hij; simp; omega
  · simp [hij]

lemma sector_minus (n n' : FockIdx m) (j : Fin m) (h : n j ≠ 0) :
    Function.update n j (n j - 1) + Function.update n' j (n' j + 1) = n + n' := by
  funext i
  simp only [Pi.add_apply, Function.update_apply]
  by_cases hij : i = j
  · subst hij; simp; omega
  · simp [hij]

lemma coeff_term_plus (d : FockIdx m × FockIdx m → ℂ) (N n n' : FockIdx m) (j : Fin m) :
    coeff (expo n n') (X (Sum.inr j) * pderiv (Sum.inl j) (polyN d N)) =
      if n' j ≠ 0 then (if n + n' = N then
        d (Function.update n j (n j + 1), Function.update n' j (n' j - 1)) else 0) *
          ((n j : ℂ) + 1) else 0 := by
  classical
  rw [coeff_X_mul']
  by_cases h : n' j = 0
  · rw [if_neg, if_neg]
    · simp [h]
    · simp [Finsupp.mem_support_iff, h]
  · rw [if_pos (by simp [Finsupp.mem_support_iff, h]), if_pos h, coeff_pderiv,
      expo_shift_plus n n' j h, coeff_polyN, sector_plus n n' j h]
    congr 1
    simp

lemma coeff_term_minus (d : FockIdx m × FockIdx m → ℂ) (N n n' : FockIdx m) (j : Fin m) :
    coeff (expo n n') (X (Sum.inl j) * pderiv (Sum.inr j) (polyN d N)) =
      if n j ≠ 0 then (if n + n' = N then
        d (Function.update n j (n j - 1), Function.update n' j (n' j + 1)) else 0) *
          ((n' j : ℂ) + 1) else 0 := by
  classical
  rw [coeff_X_mul']
  by_cases h : n j = 0
  · rw [if_neg, if_neg]
    · simp [h]
    · simp [Finsupp.mem_support_iff, h]
  · rw [if_pos (by simp [Finsupp.mem_support_iff, h]), if_pos h, coeff_pderiv,
      expo_shift_minus n n' j h, coeff_polyN, sector_minus n n' j h]
    congr 1
    simp

/-- `√(k!)` for a multi-index. -/
noncomputable def sfact (k : FockIdx m) : ℝ := Real.sqrt (∏ j, ((k j).factorial : ℝ))

lemma prod_fact_pos (k : FockIdx m) : 0 < ∏ j, ((k j).factorial : ℝ) :=
  Finset.prod_pos (fun j _ => by exact_mod_cast Nat.factorial_pos _)

lemma sfact_pos (k : FockIdx m) : 0 < sfact k := Real.sqrt_pos.mpr (prod_fact_pos k)

lemma prod_update (k : FockIdx m) (j : Fin m) (v : ℕ) :
    ∏ i, ((Function.update k j v i).factorial : ℝ) =
      (v.factorial : ℝ) * ∏ i ∈ Finset.univ.erase j, ((k i).factorial : ℝ) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma prod_split (k : FockIdx m) (j : Fin m) :
    ∏ i, ((k i).factorial : ℝ) = ((k j).factorial : ℝ) * ∏ i ∈ Finset.univ.erase j, ((k i).factorial : ℝ) :=
  (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm

lemma sfact_succ (n : FockIdx m) (j : Fin m) :
    sfact (Function.update n j (n j + 1)) = sfact n * Real.sqrt ((n j : ℝ) + 1) := by
  unfold sfact
  rw [prod_update, prod_split n j, ← Real.sqrt_mul (by positivity), Nat.factorial_succ]
  congr 1
  push_cast
  ring

lemma sfact_pred (n : FockIdx m) (j : Fin m) (h : n j ≠ 0) :
    sfact (Function.update n j (n j - 1)) * Real.sqrt (n j : ℝ) = sfact n := by
  unfold sfact
  rw [prod_update, prod_split n j, ← Real.sqrt_mul (by positivity)]
  congr 1
  have h1 : (n j).factorial = n j * (n j - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
  rw [h1]
  push_cast
  ring

/-- Bargmann coefficients `d(k, k') = F(k, k') / √(k! k'!)`. -/
noncomputable def dco (F : FockIdx m × FockIdx m → ℂ) (p : FockIdx m × FockIdx m) : ℂ :=
  F p / ((sfact p.1 * sfact p.2 : ℝ) : ℂ)

lemma term_plus_eq (F : FockIdx m × FockIdx m → ℂ) (n n' : FockIdx m) (j : Fin m) :
    (if n' j ≠ 0 then dco F (Function.update n j (n j + 1), Function.update n' j (n' j - 1)) *
        ((n j : ℂ) + 1) else 0) =
      ((Real.sqrt ((n j : ℝ) + 1) * Real.sqrt (n' j : ℝ) : ℝ) : ℂ) *
        F (Function.update n j (n j + 1), Function.update n' j (n' j - 1)) /
          ((sfact n * sfact n' : ℝ) : ℂ) := by
  by_cases h : n' j = 0
  · rw [if_neg (by simp [h])]; simp [h]
  · rw [if_pos h, dco]
    simp only
    have h1 := sfact_succ n j
    have h2 := sfact_pred n' j h
    have hs1 := sfact_pos n
    have hs2 := sfact_pos n'
    have hs3 := sfact_pos (Function.update n' j (n' j - 1))
    have hq1 : 0 < Real.sqrt ((n j : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hq2 : 0 < Real.sqrt (n' j : ℝ) := Real.sqrt_pos.mpr (by
      have : 0 < n' j := Nat.pos_of_ne_zero h
      exact_mod_cast this)
    have hsq : Real.sqrt ((n j : ℝ) + 1) ^ 2 = (n j : ℝ) + 1 := Real.sq_sqrt (by positivity)
    rw [h1, ← h2]
    have e : ((n j : ℂ) + 1) = ((Real.sqrt ((n j : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
      rw [hsq]; push_cast; ring
    rw [e]
    have c1 : ((Real.sqrt ((n j : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq1.ne'
    have c2 : ((Real.sqrt (n' j : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq2.ne'
    have c3 : ((sfact n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs1.ne'
    have c4 : ((sfact (Function.update n' j (n' j - 1)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs3.ne'
    push_cast
    field_simp

lemma term_minus_eq (F : FockIdx m × FockIdx m → ℂ) (n n' : FockIdx m) (j : Fin m) :
    (if n j ≠ 0 then dco F (Function.update n j (n j - 1), Function.update n' j (n' j + 1)) *
        ((n' j : ℂ) + 1) else 0) =
      ((Real.sqrt (n j : ℝ) * Real.sqrt ((n' j : ℝ) + 1) : ℝ) : ℂ) *
        F (Function.update n j (n j - 1), Function.update n' j (n' j + 1)) /
          ((sfact n * sfact n' : ℝ) : ℂ) := by
  by_cases h : n j = 0
  · rw [if_neg (by simp [h])]; simp [h]
  · rw [if_pos h, dco]
    simp only
    have h1 := sfact_succ n' j
    have h2 := sfact_pred n j h
    have hs1 := sfact_pos n
    have hs2 := sfact_pos n'
    have hs3 := sfact_pos (Function.update n j (n j - 1))
    have hq1 : 0 < Real.sqrt ((n' j : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hq2 : 0 < Real.sqrt (n j : ℝ) := Real.sqrt_pos.mpr (by
      have : 0 < n j := Nat.pos_of_ne_zero h
      exact_mod_cast this)
    have hsq : Real.sqrt ((n' j : ℝ) + 1) ^ 2 = (n' j : ℝ) + 1 := Real.sq_sqrt (by positivity)
    rw [h1, ← h2]
    have e : ((n' j : ℂ) + 1) = ((Real.sqrt ((n' j : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
      rw [hsq]; push_cast; ring
    rw [e]
    have c1 : ((Real.sqrt ((n' j : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq1.ne'
    have c2 : ((Real.sqrt (n j : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq2.ne'
    have c3 : ((sfact n' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs2.ne'
    have c4 : ((sfact (Function.update n j (n j - 1)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs3.ne'
    push_cast
    field_simp

lemma Lop_polyN_zero (F : FockIdx m × FockIdx m → ℂ) (hF : lamB m F = 0) (N : FockIdx m) :
    Lop (polyN (dco F) N) = 0 := by
  classical
  ext μ
  rw [coeff_zero, eq_expo μ]
  set n : FockIdx m := fun j => μ (Sum.inl j)
  set n' : FockIdx m := fun j => μ (Sum.inr j)
  rw [Lop, coeff_sum]
  simp only [coeff_sub, coeff_term_plus, coeff_term_minus]
  by_cases hN : n + n' = N
  · simp only [hN, if_true]
    rw [Finset.sum_congr rfl (fun j _ => by rw [term_plus_eq, term_minus_eq])]
    have hl := congrFun hF (n, n')
    simp only [lamB, Pi.zero_apply] at hl
    have hl2 : ∑ j : Fin m, (onFst (annB j) (onSnd (creB j) F) (n, n') -
        onFst (creB j) (onSnd (annB j) F) (n, n')) = 0 := by
      rcases mul_eq_zero.mp hl with h | h
      · exact absurd h Complex.I_ne_zero
      · exact h
    have e : ∀ j : Fin m, onFst (annB j) (onSnd (creB j) F) (n, n') -
        onFst (creB j) (onSnd (annB j) F) (n, n') =
        ((Real.sqrt ((n j : ℝ) + 1) * Real.sqrt (n' j : ℝ) : ℝ) : ℂ) *
          F (Function.update n j (n j + 1), Function.update n' j (n' j - 1)) -
        ((Real.sqrt (n j : ℝ) * Real.sqrt ((n' j : ℝ) + 1) : ℝ) : ℂ) *
          F (Function.update n j (n j - 1), Function.update n' j (n' j + 1)) := by
      intro j
      simp only [onFst, onSnd, annB, creB]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun j _ => e j)] at hl2
    rw [Finset.sum_congr rfl (fun j _ => (sub_div _ _ _).symm), ← Finset.sum_div, hl2, zero_div]
  · simp [hN]

lemma sym_lamB (F : FockIdx m × FockIdx m → ℂ) (hF : lamB m F = 0) (a b : FockIdx m) :
    F (a, b) = (-1 : ℂ) ^ (∑ j, a j) * F (b, a) := by
  have h := sym_of_Lop (dco F) (a + b) (Lop_polyN_zero F hF (a + b)) a b rfl
  simp only [dco] at h
  have ha := sfact_pos a
  have hb := sfact_pos b
  have c : ((sfact a * sfact b : ℝ) : ℂ) ≠ 0 := by
    have : sfact a * sfact b ≠ 0 := by positivity
    exact_mod_cast this
  have c' : ((sfact b * sfact a : ℝ) : ℂ) = ((sfact a * sfact b : ℝ) : ℂ) := by rw [mul_comm]
  rw [c'] at h
  field_simp at h
  linear_combination h

end Poly

section Op
variable {m : ℕ}
open scoped ComplexConjugate

lemma inner_eq' {α : Type*} (f g : Ell2 α) : inner ℂ f g = ∑' a, conj (f a) * g a := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun a => ?_
  exact RCLike.inner_apply' _ _

/-- The parity sign `(-1)^{|a|}`. -/
noncomputable def sgn (a : FockIdx m) : ℂ := (-1 : ℂ) ^ (∑ j, a j)

lemma norm_sgn (a : FockIdx m) : ‖sgn a‖ = 1 := by
  unfold sgn; simp

lemma conj_sgn_mul (a : FockIdx m) : conj (sgn a) * sgn a = 1 := by
  unfold sgn
  rw [map_pow, map_neg, map_one, ← mul_pow]
  norm_num

/-- The signed swap `(TΨ)(a, b) = (-1)^{|a|} Ψ(b, a)`, i.e. `U_{π/2}`. -/
noncomputable def Tvec (Ψ : Ell2 (FockIdx m × FockIdx m)) : Ell2 (FockIdx m × FockIdx m) :=
  ⟨fun p => sgn p.1 * Ψ (p.2, p.1), by
    refine (memℓp_two_iff _).2 ?_
    have h : Summable (fun q : FockIdx m × FockIdx m => ‖Ψ q‖ ^ 2) := (memℓp_two_iff _).1 Ψ.2
    have h2 := ((Equiv.prodComm (FockIdx m) (FockIdx m)).summable_iff
      (f := fun q => ‖Ψ q‖ ^ 2)).2 h
    refine h2.congr (fun p => ?_)
    simp [norm_mul, norm_sgn]
    rfl⟩

lemma Tvec_apply (Ψ : Ell2 (FockIdx m × FockIdx m)) (p : FockIdx m × FockIdx m) :
    Tvec Ψ p = sgn p.1 * Ψ (p.2, p.1) := rfl

lemma inner_Tvec (u v : Ell2 (FockIdx m × FockIdx m)) :
    inner ℂ (Tvec u) (Tvec v) = inner ℂ u v := by
  rw [inner_eq', inner_eq']
  have e : ∀ p : FockIdx m × FockIdx m, conj (Tvec u p) * Tvec v p =
      conj (u (p.2, p.1)) * v (p.2, p.1) := by
    intro p
    rw [Tvec_apply, Tvec_apply, map_mul]
    calc conj (sgn p.1) * conj (u (p.2, p.1)) * (sgn p.1 * v (p.2, p.1))
        = (conj (sgn p.1) * sgn p.1) * (conj (u (p.2, p.1)) * v (p.2, p.1)) := by ring
      _ = _ := by rw [conj_sgn_mul, one_mul]
  rw [tsum_congr e]
  exact (Equiv.prodComm (FockIdx m) (FockIdx m)).tsum_eq (fun q => conj (u q) * v q)

lemma norm_Tvec (u : Ell2 (FockIdx m × FockIdx m)) : ‖Tvec u‖ = ‖u‖ := by
  have h := inner_Tvec u u
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖Tvec u‖ ^ 2 = ‖u‖ ^ 2 := by exact_mod_cast h
  have := norm_nonneg (Tvec u)
  have := norm_nonneg u
  nlinarith [sq_nonneg (‖Tvec u‖ - ‖u‖), sq_nonneg (‖Tvec u‖ + ‖u‖)]

noncomputable def Top (m : ℕ) : Ell2 (FockIdx m × FockIdx m) →L[ℂ] Ell2 (FockIdx m × FockIdx m) :=
  LinearMap.mkContinuous
    { toFun := Tvec
      map_add' := fun x y => by ext p; simp [Tvec_apply, mul_add]
      map_smul' := fun c x => by ext p; simp [Tvec_apply]; ring }
    1 (fun x => by rw [one_mul]; exact le_of_eq (norm_Tvec x))

lemma Top_apply (Ψ : Ell2 (FockIdx m × FockIdx m)) : Top m Ψ = Tvec Ψ := rfl

/-- The parity operator `(Jv)(a) = (-1)^{|a|} v(a)`. -/
noncomputable def Jvec (v : Ell2 (FockIdx m)) : Ell2 (FockIdx m) :=
  ⟨fun a => sgn a * v a, by
    refine (memℓp_two_iff _).2 ?_
    have h : Summable (fun a => ‖v a‖ ^ 2) := (memℓp_two_iff _).1 v.2
    refine h.congr (fun a => ?_)
    simp [norm_mul, norm_sgn]⟩

lemma norm_Jvec (v : Ell2 (FockIdx m)) : ‖Jvec v‖ = ‖v‖ := by
  have h1 := norm_sq_eq_tsum (Jvec v)
  have h2 := norm_sq_eq_tsum v
  have e : ∀ a, ‖(Jvec v) a‖ ^ 2 = ‖v a‖ ^ 2 := by
    intro a
    show ‖sgn a * v a‖ ^ 2 = _
    rw [norm_mul, norm_sgn, one_mul]
  rw [tsum_congr e, ← h2] at h1
  have := norm_nonneg (Jvec v)
  have := norm_nonneg v
  nlinarith [sq_nonneg (‖Jvec v‖ - ‖v‖), sq_nonneg (‖Jvec v‖ + ‖v‖)]

lemma Top_tensor (u v : Ell2 (FockIdx m)) : Top m (tensorVec u v) = tensorVec (Jvec v) u := by
  ext p
  show sgn p.1 * (u p.2 * v p.1) = sgn p.1 * v p.1 * u p.2
  ring

lemma Top_fix_ker (Ψ : Ell2 (FockIdx m × FockIdx m)) (hΨ : Ψ ∈ kerLamB m) : Top m Ψ = Ψ := by
  ext p
  rw [Top_apply, Tvec_apply]
  have h := sym_lamB (fun x => Ψ x) hΨ p.1 p.2
  simp only at h
  rw [h, sgn]

lemma Top_fix_P0 (x : Ell2 (FockIdx m × FockIdx m)) : Top m (P0 m x) = P0 m x := by
  have hmem : P0 m x ∈ ((Submodule.span ℂ (kerLamB m)).closure : Submodule ℂ _) :=
    Submodule.starProjection_apply_mem _ x
  have hle : (Submodule.span ℂ (kerLamB m)).topologicalClosure ≤
      LinearMap.ker (Top m - 1 : Ell2 (FockIdx m × FockIdx m) →L[ℂ]
        Ell2 (FockIdx m × FockIdx m)).toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · rw [Submodule.span_le]
      intro Ψ hΨ
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
      rw [Top_fix_ker Ψ hΨ, sub_self]
    · exact ContinuousLinearMap.isClosed_ker _
  have h := hle hmem
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply] at h
  exact sub_eq_zero.mp h

lemma summable_norm_mul {α : Type*} (f g : Ell2 α) : Summable fun a => ‖f a‖ * ‖g a‖ := by
  have hf := (memℓp_two_iff _).1 f.2
  have hg := (memℓp_two_iff _).1 g.2
  refine Summable.of_nonneg_of_le (fun a => by positivity) (fun a => ?_) ((hf.add hg).div_const 2)
  have := sq_nonneg (‖f a‖ - ‖g a‖)
  show ‖f a‖ * ‖g a‖ ≤ (‖(f : α → ℂ) a‖ ^ 2 + ‖(g : α → ℂ) a‖ ^ 2) / 2
  nlinarith

lemma inner_tensorVec {γ δ : Type*} (u u' : Ell2 γ) (v v' : Ell2 δ) :
    inner ℂ (tensorVec u v) (tensorVec u' v') = inner ℂ u u' * inner ℂ v v' := by
  rw [inner_eq', inner_eq', inner_eq']
  have h1 : Summable fun a => ‖conj (u a) * u' a‖ := by
    simpa [norm_mul] using summable_norm_mul u u'
  have h2 : Summable fun b => ‖conj (v b) * v' b‖ := by
    simpa [norm_mul] using summable_norm_mul v v'
  rw [tsum_mul_tsum_of_summable_norm h1 h2]
  refine tsum_congr fun p => ?_
  show conj (u p.1 * v p.2) * (u' p.1 * v' p.2) = _
  rw [map_mul]
  ring

lemma re_inner_T_ge (x : Ell2 (FockIdx m × FockIdx m)) (hx : ‖x‖ = 1) :
    2 * acc (P0 m) x - 1 ≤ RCLike.re (inner ℂ x (Top m x)) := by
  set K : Submodule ℂ (Ell2 (FockIdx m × FockIdx m)) :=
    (Submodule.span ℂ (kerLamB m)).closure.toSubmodule with hK
  have hP : ∀ y, P0 m y = K.starProjection y := fun y => rfl
  set a := P0 m x with ha
  set b := x - a with hb
  have haK : a ∈ K := by rw [ha, hP]; exact Submodule.starProjection_apply_mem K x
  have hbK : b ∈ Kᗮ := by rw [hb, ha, hP]; exact Submodule.sub_starProjection_mem_orthogonal x
  have hba : inner ℂ b a = 0 := Submodule.inner_left_of_mem_orthogonal haK hbK
  have hab : inner ℂ a b = 0 := Submodule.inner_right_of_mem_orthogonal haK hbK
  have hxab : x = a + b := by rw [hb]; abel
  have hTa : Top m a = a := Top_fix_P0 x
  have hTx : Top m x = a + Top m b := by
    conv_lhs => rw [hxab]
    rw [map_add, hTa]
  have hTab : inner ℂ a (Top m b) = 0 := by
    rw [← hTa, Top_apply, Top_apply, inner_Tvec]; exact hab
  have hacc : acc (P0 m) x = ‖a‖ ^ 2 := by
    unfold acc
    rw [← ha]
    conv_lhs => rw [hxab]
    rw [inner_add_left, hba, add_zero]
    have := inner_self_eq_norm_sq (𝕜 := ℂ) a
    rw [RCLike.re_to_complex] at this
    exact this
  have hpyth : ‖x‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [hxab]
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) a b hab
    rw [← sq, ← sq, ← sq] at this
    exact this
  have hbb : -(‖b‖ ^ 2) ≤ RCLike.re (inner ℂ b (Top m b)) := by
    have h1 := RCLike.abs_re_le_norm (inner ℂ b (Top m b))
    have h2 := norm_inner_le_norm (𝕜 := ℂ) b (Top m b)
    rw [Top_apply, norm_Tvec] at h2
    rw [Top_apply] at h1 ⊢
    have h3 := neg_abs_le (RCLike.re (inner ℂ b (Tvec b)))
    nlinarith
  rw [hTx]
  conv_rhs => rw [hxab]
  rw [inner_add_left, inner_add_right, inner_add_right, hTab, hba, map_add, map_add, map_add]
  have h4 := inner_self_eq_norm_sq (𝕜 := ℂ) a
  rw [hx] at hpyth
  simp only [map_zero, add_zero, zero_add]
  rw [h4, hacc]
  nlinarith

lemma re_inner_T_tensor_le {κ : Type*} [DecidableEq κ] (e : κ → FockB m) (he : Orthonormal ℂ e)
    (k l : κ) :
    RCLike.re (inner ℂ (tensorVec (e k) (e l)) (Top m (tensorVec (e k) (e l)))) ≤
      if k = l then 1 else 0 := by
  rw [Top_tensor, inner_tensorVec]
  have hkl := (orthonormal_iff_ite.mp he) l k
  by_cases h : k = l
  · rw [if_pos h]
    calc RCLike.re (inner ℂ (e k) (Jvec (e l)) * inner ℂ (e l) (e k))
        ≤ ‖inner ℂ (e k) (Jvec (e l)) * inner ℂ (e l) (e k)‖ := RCLike.re_le_norm _
      _ = ‖inner ℂ (e k) (Jvec (e l))‖ * ‖inner ℂ (e l) (e k)‖ := norm_mul _ _
      _ ≤ (‖e k‖ * ‖Jvec (e l)‖) * (‖e l‖ * ‖e k‖) :=
          mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) (norm_nonneg _)
            (by positivity)
      _ = 1 := by rw [norm_Jvec, he.1 k, he.1 l]; ring
  · rw [if_neg h, hkl, if_neg (Ne.symm h), mul_zero, map_zero]

lemma acc_P0_bounds (x : Ell2 (FockIdx m × FockIdx m)) (hx : ‖x‖ = 1) :
    0 ≤ acc (P0 m) x ∧ acc (P0 m) x ≤ 1 := by
  set K : Submodule ℂ (Ell2 (FockIdx m × FockIdx m)) :=
    (Submodule.span ℂ (kerLamB m)).closure.toSubmodule with hK
  have hP : ∀ y, P0 m y = K.starProjection y := fun y => rfl
  set a := P0 m x with ha
  set b := x - a with hb
  have haK : a ∈ K := by rw [ha, hP]; exact Submodule.starProjection_apply_mem K x
  have hbK : b ∈ Kᗮ := by rw [hb, ha, hP]; exact Submodule.sub_starProjection_mem_orthogonal x
  have hba : inner ℂ b a = 0 := Submodule.inner_left_of_mem_orthogonal haK hbK
  have hab : inner ℂ a b = 0 := Submodule.inner_right_of_mem_orthogonal haK hbK
  have hxab : x = a + b := by rw [hb]; abel
  have hacc : acc (P0 m) x = ‖a‖ ^ 2 := by
    unfold acc
    rw [← ha]
    conv_lhs => rw [hxab]
    rw [inner_add_left, hba, add_zero]
    have := inner_self_eq_norm_sq (𝕜 := ℂ) a
    rw [RCLike.re_to_complex] at this
    exact this
  have hpyth : ‖x‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [hxab]
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) a b hab
    rw [← sq, ← sq, ← sq] at this
    exact this
  rw [hacc]
  rw [hx] at hpyth
  constructor
  · positivity
  · nlinarith [sq_nonneg ‖b‖]

end Op

end L62

/-- **Lemma 6.2** (arXiv:2610.06794v2, Lemma 6.2, p. 14). Let `ρ ∈ S(H_m)` be a density operator
on the `m`-mode bosonic space, written in its spectral decomposition `ρ = ∑_k w_k |e_k⟩⟨e_k|`
(`(e_k)` orthonormal, `w_k ≥ 0`, `∑_k w_k = 1`), so that
`tr[P₀ ρ^{⊗2}] = ∑_{k,l} w_k w_l ⟨e_k ⊗ e_l, P₀ (e_k ⊗ e_l)⟩` and `‖ρ‖_∞ = sup_k w_k`.
If `tr[P₀ ρ^{⊗2}] ≥ 1 − τ`, then `‖ρ‖_∞ ≥ 1 − 2τ`. -/
theorem solution (m : ℕ) {κ : Type*} (e : κ → FockB m) (he : Orthonormal ℂ e) (w : κ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hsum : HasSum w 1) (τ : ℝ)
    (h : 1 - τ ≤ ∑' kl : κ × κ, w kl.1 * w kl.2 * acc (P0 m) (tensorVec (e kl.1) (e kl.2))) :
    1 - 2 * τ ≤ ⨆ k, w k := by
  classical
  set a : κ × κ → ℝ := fun kl => acc (P0 m) (tensorVec (e kl.1) (e kl.2)) with ha
  set r : κ × κ → ℝ := fun kl => RCLike.re (inner ℂ (tensorVec (e kl.1) (e kl.2))
    (L62.Top m (tensorVec (e kl.1) (e kl.2)))) with hr
  set W : κ × κ → ℝ := fun kl => w kl.1 * w kl.2 with hW
  have hws : Summable w := hsum.summable
  have hWs : Summable W := Summable.mul_of_nonneg hws hws hw hw
  have hWsum : HasSum W 1 := by
    have := hsum.mul hsum hWs
    rwa [one_mul] at this
  have hW0 : ∀ kl, 0 ≤ W kl := fun kl => mul_nonneg (hw kl.1) (hw kl.2)
  have hunit : ∀ kl : κ × κ, ‖tensorVec (e kl.1) (e kl.2)‖ = 1 := by
    intro kl; rw [norm_tensorVec, he.1, he.1, one_mul]
  have ha01 : ∀ kl, 0 ≤ a kl ∧ a kl ≤ 1 := fun kl => L62.acc_P0_bounds _ (hunit kl)
  have hr1 : ∀ kl, |r kl| ≤ 1 := by
    intro kl
    have h1 := RCLike.abs_re_le_norm (inner ℂ (tensorVec (e kl.1) (e kl.2))
      (L62.Top m (tensorVec (e kl.1) (e kl.2))))
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (tensorVec (e kl.1) (e kl.2))
      (L62.Top m (tensorVec (e kl.1) (e kl.2)))
    rw [L62.Top_apply, L62.norm_Tvec, hunit kl, one_mul] at h2
    rw [L62.Top_apply] at h1
    show |RCLike.re (inner ℂ (tensorVec (e kl.1) (e kl.2)) (L62.Top m (tensorVec (e kl.1) (e kl.2))))| ≤ 1
    rw [L62.Top_apply]
    linarith
  have hWa : Summable (fun kl => W kl * a kl) :=
    Summable.of_nonneg_of_le (fun kl => mul_nonneg (hW0 kl) (ha01 kl).1)
      (fun kl => by have := (ha01 kl).2; have := hW0 kl; nlinarith) hWs
  have hWr : Summable (fun kl => W kl * r kl) := by
    refine Summable.of_norm_bounded hWs (fun kl => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW0 kl)]
    have := hr1 kl
    have := hW0 kl
    nlinarith [abs_nonneg (r kl)]
  set D : κ × κ → ℝ := fun kl => if kl.1 = kl.2 then W kl else 0 with hD
  have hDs : Summable D :=
    Summable.of_nonneg_of_le (fun kl => by simp only [hD]; split_ifs <;> simp [hW0 kl])
      (fun kl => by simp only [hD]; split_ifs <;> simp [hW0 kl]) hWs
  -- termwise chain
  have hchain1 : ∀ kl, W kl * (2 * a kl - 1) ≤ W kl * r kl := by
    intro kl
    apply mul_le_mul_of_nonneg_left _ (hW0 kl)
    exact L62.re_inner_T_ge _ (hunit kl)
  have hchain2 : ∀ kl, W kl * r kl ≤ D kl := by
    intro kl
    have h := L62.re_inner_T_tensor_le e he kl.1 kl.2
    simp only [hD]
    split_ifs with hkl
    · rw [if_pos hkl] at h
      have := hW0 kl
      show W kl * r kl ≤ W kl
      nlinarith
    · rw [if_neg hkl] at h
      have := hW0 kl
      show W kl * r kl ≤ 0
      nlinarith
  have hS1 : ∑' kl, W kl * (2 * a kl - 1) = 2 * (∑' kl, W kl * a kl) - 1 := by
    have e1 : (fun kl => W kl * (2 * a kl - 1)) = fun kl => 2 * (W kl * a kl) - W kl := by
      funext kl; ring
    rw [e1, (hWa.mul_left 2).tsum_sub hWs, tsum_mul_left, hWsum.tsum_eq]
  have hle1 : ∑' kl, W kl * (2 * a kl - 1) ≤ ∑' kl, D kl :=
    Summable.tsum_le_tsum (fun kl => (hchain1 kl).trans (hchain2 kl))
      (by
        have e1 : (fun kl => W kl * (2 * a kl - 1)) = fun kl => 2 * (W kl * a kl) - W kl := by
          funext kl; ring
        rw [e1]; exact (hWa.mul_left 2).sub hWs) hDs
  -- the diagonal sum
  have hw1 : ∀ k, w k ≤ 1 := fun k => le_hasSum hsum k (fun j _ => hw j)
  have hbdd : BddAbove (Set.range w) := ⟨1, by rintro _ ⟨k, rfl⟩; exact hw1 k⟩
  have hDdiag : ∑' kl, D kl = ∑' k, w k * w k := by
    have hinj : Function.Injective (fun k : κ => (k, k)) := fun k k' h => (Prod.mk.inj h).1
    have hsupp : Function.support D ⊆ Set.range (fun k : κ => (k, k)) := by
      intro kl hkl
      simp only [Function.mem_support, hD] at hkl
      split_ifs at hkl with h
      · exact ⟨kl.1, Prod.ext rfl h⟩
      · exact absurd rfl hkl
    rw [← hinj.tsum_eq hsupp]
    refine tsum_congr (fun k => ?_)
    simp [hD, hW]
  have hdiag_le : ∑' k, w k * w k ≤ ⨆ k, w k := by
    have hsq : Summable (fun k => w k * w k) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (hw k) (hw k))
        (fun k => by have := hw1 k; have := hw k; nlinarith) hws
    calc ∑' k, w k * w k ≤ ∑' k, (⨆ i, w i) * w k :=
          Summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right (le_ciSup hbdd k) (hw k)) hsq
            (hws.mul_left _)
      _ = (⨆ i, w i) * ∑' k, w k := tsum_mul_left
      _ = ⨆ i, w i := by rw [hsum.tsum_eq, mul_one]
  have hS : 1 - τ ≤ ∑' kl, W kl * a kl := h
  linarith
