-- Prove2me | solution 1 for StreamDQI.lemma_C_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:20:07.400057+00:00
-- url     : https://prove2.me/submissions/a5a3e355-950c-4610-a8c6-17737ddce15b

import Mathlib
import Definitions.hex_65.hex_90.Def_StreamDQI_Interpolation

set_option autoImplicit false

open Polynomial

open StreamDQI

namespace C2Aux

/-- Elimination coefficients: `∑_{k ∈ [ℓ, i]} cc ℓ j k * binom(i, k) = binom(i, j)` for `i ≥ ℓ`. -/
def cc (ℓ j : ℕ) (i : ℕ) : ℤ :=
  (i.choose j : ℤ) - ∑ k ∈ (Finset.Ico ℓ i).attach, cc ℓ j k.1 * (i.choose k.1 : ℤ)
termination_by i
decreasing_by exact (Finset.mem_Ico.mp k.2).2

theorem cc_spec (ℓ j i : ℕ) (hi : ℓ ≤ i) :
    ∑ k ∈ Finset.Icc ℓ i, cc ℓ j k * (i.choose k : ℤ) = (i.choose j : ℤ) := by
  have h1 : Finset.Icc ℓ i = insert i (Finset.Ico ℓ i) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [h1, Finset.sum_insert (by simp)]
  have h2 : cc ℓ j i = (i.choose j : ℤ) - ∑ k ∈ Finset.Ico ℓ i, cc ℓ j k * (i.choose k : ℤ) := by
    rw [cc]
    rw [Finset.sum_attach (Finset.Ico ℓ i) (fun k => cc ℓ j k * (i.choose k : ℤ))]
  rw [h2, Nat.choose_self]
  push_cast
  ring

theorem cc_spec_zmod (q ℓ j i : ℕ) (hi : ℓ ≤ i) :
    ∑ k ∈ Finset.Icc ℓ i, ((cc ℓ j k : ℤ) : ZMod q) * (i.choose k : ZMod q) = (i.choose j : ZMod q) := by
  have := congrArg (fun z : ℤ => (z : ZMod q)) (cc_spec ℓ j i hi)
  simpa using this

/-- Taylor coefficients of a shifted Hasse derivative. -/
theorem coeff_shift_hasse {q : ℕ} (P : (ZMod q)[X]) (u : ZMod q) (j i : ℕ) :
    ((hasseDeriv j P).comp (X + C u)).coeff i =
      ((i + j).choose i : ZMod q) * (hasseDeriv (i + j) P).eval u := by
  rw [← taylor_apply, taylor_coeff]
  have := LinearMap.congr_fun (hasseDeriv_comp i j) P
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at this
  rw [this, eval_smul, nsmul_eq_mul]

/-- Multi-indices `ν ∈ ℕ^ℓ` with `|ν| ≤ s`, as an image of `Sym (Fin (ℓ+1)) s`. -/
noncomputable def NuSet (ℓ s : ℕ) : Finset (Fin ℓ → ℕ) := by
  classical
  exact (@Finset.univ (Sym (Fin (ℓ + 1)) s) _).image
    (fun m : Sym (Fin (ℓ + 1)) s => fun i : Fin ℓ => Multiset.count (Fin.castSucc i) m.1)

theorem card_NuSet (ℓ s : ℕ) : (NuSet ℓ s).card ≤ (s + ℓ).choose ℓ := by
  classical
  unfold NuSet
  refine (Finset.card_image_le).trans ?_
  rw [Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
  have : ℓ + 1 + s - 1 = s + ℓ := by omega
  rw [this, Nat.choose_symm_add]

theorem mem_NuSet (ℓ s : ℕ) (ν : Fin ℓ → ℕ) (hν : ∑ i, ν i ≤ s) : ν ∈ NuSet ℓ s := by
  classical
  unfold NuSet
  rw [Finset.mem_image]
  let M : Multiset (Fin (ℓ + 1)) :=
    (∑ i : Fin ℓ, ν i • ({Fin.castSucc i} : Multiset (Fin (ℓ + 1)))) +
      (s - ∑ i, ν i) • ({Fin.last ℓ} : Multiset (Fin (ℓ + 1)))
  have hM : Multiset.card M = s := by
    simp only [M, Multiset.card_add, Multiset.card_sum, Multiset.card_nsmul, Multiset.card_singleton,
      mul_one]
    omega
  refine ⟨(⟨M, hM⟩ : Sym (Fin (ℓ + 1)) s), Finset.mem_univ _, ?_⟩
  funext i
  simp only [M, Multiset.count_add, Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton]
  have h1 : (Fin.castSucc i = Fin.last ℓ) = False := by
    simp [Fin.castSucc_ne_last]
  simp [Fin.castSucc_inj, Fin.castSucc_ne_last]

section Subst

/-- `A_j(Z) = ∑_{j ≤ i < ℓ} binom(i, j) y_i Z^{i-j}` in `Z = X none`. -/
noncomputable def Amv {q ℓ : ℕ} (r : ℕ) (y : Sym q ℓ) (j : ℕ) : MvPolynomial (IVar r) (ZMod q) :=
  ∑ i : Fin ℓ, if j ≤ (i : ℕ) then
    MvPolynomial.C (((i : ℕ).choose j : ZMod q) * y i) * MvPolynomial.X none ^ ((i : ℕ) - j) else 0

noncomputable def Apol {q ℓ : ℕ} (y : Sym q ℓ) (j : ℕ) : (ZMod q)[X] :=
  ∑ i : Fin ℓ, if j ≤ (i : ℕ) then C (((i : ℕ).choose j : ZMod q) * y i) * X ^ ((i : ℕ) - j) else 0

noncomputable def Tmv (q ℓ r j : ℕ) : MvPolynomial (IVar r) (ZMod q) :=
  ∑ k : Fin (r + 1), if ℓ ≤ (k : ℕ) then
    MvPolynomial.C ((cc ℓ j k : ℤ) : ZMod q) * MvPolynomial.X none ^ ((k : ℕ) - j) *
      MvPolynomial.X (some k) else 0

noncomputable def shiftD {q : ℕ} (P : (ZMod q)[X]) (u : ZMod q) (k : ℕ) : (ZMod q)[X] :=
  (hasseDeriv k P).comp (X + C u)

noncomputable def Tpol {q : ℕ} (ℓ r : ℕ) (P : (ZMod q)[X]) (u : ZMod q) (j : ℕ) : (ZMod q)[X] :=
  ∑ k : Fin (r + 1), if ℓ ≤ (k : ℕ) then
    C ((cc ℓ j k : ℤ) : ZMod q) * X ^ ((k : ℕ) - j) * shiftD P u k else 0

noncomputable def eFun {q ℓ : ℕ} (r : ℕ) (P : (ZMod q)[X]) (u : ZMod q) (y : Sym q ℓ) (j : ℕ) :
    (ZMod q)[X] :=
  shiftD P u j - Apol y j - Tpol ℓ r P u j

noncomputable def sigmaFun {q ℓ : ℕ} (r : ℕ) (u : ZMod q) (y : Sym q ℓ) :
    IVar r → MvPolynomial (IVar r) (ZMod q)
  | none => MvPolynomial.C u + MvPolynomial.X none
  | some j => if (j : ℕ) < ℓ then Amv r y j + MvPolynomial.X (some j) + Tmv q ℓ r j
      else MvPolynomial.X (some j)

noncomputable def evFun {q ℓ : ℕ} (r : ℕ) (P : (ZMod q)[X]) (u : ZMod q) (y : Sym q ℓ) :
    IVar r → (ZMod q)[X]
  | none => X
  | some j => if (j : ℕ) < ℓ then eFun r P u y j else shiftD P u j

theorem aeval_Amv {q ℓ : ℕ} (r : ℕ) (P : (ZMod q)[X]) (u : ZMod q) (y : Sym q ℓ) (j : ℕ) :
    MvPolynomial.aeval (evFun r P u y) (Amv r y j) = Apol y j := by
  unfold Amv Apol
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs
  · simp [evFun]
  · simp

theorem aeval_Tmv {q ℓ : ℕ} (r : ℕ) (P : (ZMod q)[X]) (u : ZMod q) (y : Sym q ℓ) (j : ℕ) :
    MvPolynomial.aeval (evFun r P u y) (Tmv q ℓ r j) = Tpol ℓ r P u j := by
  unfold Tmv Tpol
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs with hk
  · have hk' : ¬ ((k : ℕ) < ℓ) := by omega
    simp [evFun, hk']
  · simp

theorem key_comp {q ℓ : ℕ} (r : ℕ) (P : (ZMod q)[X]) (u : ZMod q) (y : Sym q ℓ)
    (Q : MvPolynomial (IVar r) (ZMod q)) :
    (specialize P Q).comp (X + C u) =
      MvPolynomial.aeval (evFun r P u y) (MvPolynomial.aeval (sigmaFun r u y) Q) := by
  have h : (Polynomial.aeval (X + C u)).comp
      (MvPolynomial.aeval (fun v : IVar r => Option.elim v X (fun j => hasseDeriv (j : ℕ) P))) =
      (MvPolynomial.aeval (evFun r P u y)).comp (MvPolynomial.aeval (sigmaFun r u y)) := by
    apply MvPolynomial.algHom_ext
    intro v
    rcases v with _ | j
    · simp [sigmaFun, evFun]
      ring
    · by_cases hj : (j : ℕ) < ℓ
      · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Option.elim, sigmaFun, hj, if_true,
          map_add, aeval_Amv, aeval_Tmv, evFun, eFun]
        rw [← comp_eq_aeval]
        simp only [shiftD]
        ring
      · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Option.elim, sigmaFun, hj, if_false,
          evFun, shiftD]
        rw [← comp_eq_aeval]
  have := congrArg (fun φ => φ Q) h
  simp only [AlgHom.comp_apply] at this
  rw [comp_eq_aeval]
  exact this

end Subst

section Div

theorem coeff_Apol {q ℓ : ℕ} (y : Sym q ℓ) (j i : ℕ) :
    (Apol y j).coeff i =
      if h : i + j < ℓ then ((i + j).choose j : ZMod q) * y ⟨i + j, h⟩ else 0 := by
  unfold Apol
  rw [finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i + j, h⟩]
    · simp only [Fin.val_mk, Nat.le_add_left, if_true, Nat.add_sub_cancel]
      rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
    · intro t _ ht
      split_ifs with h2
      · rw [coeff_C_mul, coeff_X_pow]
        have : i ≠ (t : ℕ) - j := by
          intro h3; apply ht; ext; simp only; omega
        simp [this]
      · simp
    · simp
  · apply Finset.sum_eq_zero
    intro t _
    split_ifs with h2
    · rw [coeff_C_mul, coeff_X_pow]
      have : i ≠ (t : ℕ) - j := by have := t.isLt; omega
      simp [this]
    · simp

theorem coeff_Tpol {q : ℕ} (ℓ r : ℕ) (P : (ZMod q)[X]) (u : ZMod q) (j i : ℕ) (hj : j < ℓ)
    (hij : i + j ≤ r) :
    (Tpol ℓ r P u j).coeff i =
      ∑ k ∈ Finset.Icc ℓ (i + j), ((cc ℓ j k : ℤ) : ZMod q) * ((i + j).choose k : ZMod q) *
        (hasseDeriv (i + j) P).eval u := by
  unfold Tpol
  rw [finsetSum_coeff]
  have hterm : ∀ k : Fin (r + 1),
      (if ℓ ≤ (k : ℕ) then C ((cc ℓ j k : ℤ) : ZMod q) * X ^ ((k : ℕ) - j) * shiftD P u k
        else 0).coeff i
      = if ℓ ≤ (k : ℕ) ∧ (k : ℕ) ≤ i + j then ((cc ℓ j k : ℤ) : ZMod q) *
          ((i + j).choose k : ZMod q) * (hasseDeriv (i + j) P).eval u else 0 := by
    intro k
    by_cases hk : ℓ ≤ (k : ℕ)
    · rw [if_pos hk, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      by_cases hk2 : (k : ℕ) ≤ i + j
      · rw [if_pos (by omega : (k : ℕ) - j ≤ i), if_pos ⟨hk, hk2⟩, shiftD, coeff_shift_hasse]
        have e1 : i - ((k : ℕ) - j) + (k : ℕ) = i + j := by omega
        rw [e1]
        have e2 : (i + j).choose (i - ((k : ℕ) - j)) = (i + j).choose k := by
          rw [show i - ((k : ℕ) - j) = (i + j) - k by omega]; exact Nat.choose_symm (by omega)
        rw [e2]; ring
      · rw [if_neg (by omega : ¬ ((k : ℕ) - j ≤ i)), if_neg (by omega)]; ring
    · rw [if_neg hk, if_neg (by omega)]; simp
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  rw [Fin.sum_univ_eq_sum_range (fun k => if ℓ ≤ k ∧ k ≤ i + j then ((cc ℓ j k : ℤ) : ZMod q) *
          ((i + j).choose k : ZMod q) * (hasseDeriv (i + j) P).eval u else 0) (r + 1)]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  · intro k _; rfl

theorem X_pow_dvd_eFun {q ℓ : ℕ} (r : ℕ) (hr : ℓ ≤ r) (P : (ZMod q)[X]) (u : ZMod q)
    (y : Sym q ℓ) (hy : jet ℓ P u = y) (j : ℕ) (hj : j < ℓ) :
    X ^ (r - ℓ + 1) ∣ eFun r P u y j := by
  rw [X_pow_dvd_iff]
  intro i hi
  have hij : i + j ≤ r := by omega
  unfold eFun
  rw [coeff_sub, coeff_sub, coeff_Apol, coeff_Tpol ℓ r P u j i hj hij, ← Finset.sum_mul]
  have hsh : (shiftD P u j).coeff i =
      ((i + j).choose j : ZMod q) * (hasseDeriv (i + j) P).eval u := by
    rw [shiftD, coeff_shift_hasse, Nat.choose_symm_add]
  rw [hsh]
  split_ifs with h
  · have hE : Finset.Icc ℓ (i + j) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hE, Finset.sum_empty]
    have hy' : (hasseDeriv (i + j) P).eval u = y ⟨i + j, h⟩ := by
      rw [← hy]; simp [jet]
    rw [hy']; ring
  · rw [cc_spec_zmod q ℓ j (i + j) (by omega)]; ring

end Div

section Book

/-- Total `Y`-degree, as an additive map to `ℤ`. -/
def F1 (r : ℕ) : (IVar r →₀ ℕ) →+ ℤ where
  toFun μ := ∑ j : Fin (r + 1), (μ (some j) : ℤ)
  map_zero' := by simp
  map_add' μ ν := by simp [Finset.sum_add_distrib]

/-- Tail weight minus `Z`-degree, as an additive map to `ℤ`. -/
def F2 (ℓ r : ℕ) : (IVar r →₀ ℕ) →+ ℤ where
  toFun μ := ∑ k : Fin (r + 1), (((k : ℕ) - ℓ : ℕ) : ℤ) * (μ (some k) : ℤ) - (μ none : ℤ)
  map_zero' := by simp
  map_add' μ ν := by simp [Finset.sum_add_distrib, mul_add]; ring

variable {σ' : Type} [DecidableEq σ'] {R' : Type} [CommRing R']

/-- Every monomial in the support of `p` has `F`-value at most `a`. -/
def SB (F : (σ' →₀ ℕ) →+ ℤ) (p : MvPolynomial σ' R') (a : ℤ) : Prop :=
  ∀ μ ∈ p.support, F μ ≤ a

theorem SB.mul {F : (σ' →₀ ℕ) →+ ℤ} {p q : MvPolynomial σ' R'} {a b : ℤ}
    (hp : SB F p a) (hq : SB F q b) : SB F (p * q) (a + b) := by
  intro μ hμ
  obtain ⟨μ1, h1, μ2, h2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hμ)
  rw [map_add]; exact add_le_add (hp _ h1) (hq _ h2)

theorem SB.mono {F : (σ' →₀ ℕ) →+ ℤ} {p : MvPolynomial σ' R'} {a b : ℤ}
    (hp : SB F p a) (hab : a ≤ b) : SB F p b := fun μ hμ => (hp μ hμ).trans hab

theorem SB.C (F : (σ' →₀ ℕ) →+ ℤ) (c : R') : SB F (MvPolynomial.C c : MvPolynomial σ' R') 0 := by
  intro μ hμ
  rw [MvPolynomial.C_apply] at hμ
  have := MvPolynomial.support_monomial_subset hμ
  rw [Finset.mem_singleton] at this
  rw [this, map_zero]

theorem SB.X (F : (σ' →₀ ℕ) →+ ℤ) (v : σ') :
    SB F (MvPolynomial.X v : MvPolynomial σ' R') (F (Finsupp.single v 1)) := by
  intro μ hμ
  change μ ∈ (MvPolynomial.monomial (Finsupp.single v 1) (1 : R')).support at hμ
  have := MvPolynomial.support_monomial_subset hμ
  rw [Finset.mem_singleton] at this
  rw [this]

theorem SB.add {F : (σ' →₀ ℕ) →+ ℤ} {p q : MvPolynomial σ' R'} {a : ℤ}
    (hp : SB F p a) (hq : SB F q a) : SB F (p + q) a := by
  intro μ hμ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h | h
  exacts [hp μ h, hq μ h]

theorem SB.zero (F : (σ' →₀ ℕ) →+ ℤ) (a : ℤ) : SB F (0 : MvPolynomial σ' R') a := by
  intro μ hμ; simp at hμ

theorem SB.pow {F : (σ' →₀ ℕ) →+ ℤ} {p : MvPolynomial σ' R'} {a : ℤ} (hp : SB F p a) (n : ℕ) :
    SB F (p ^ n) (n * a) := by
  induction n with
  | zero =>
    have := SB.C F (1 : R') (σ' := σ')
    simpa using this
  | succ n ih =>
    rw [pow_succ]
    have := ih.mul hp
    convert this using 1
    push_cast; ring

theorem SB.sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ' R') {F : (σ' →₀ ℕ) →+ ℤ} {a : ℤ}
    (h : ∀ i ∈ s, SB F (f i) a) : SB F (∑ i ∈ s, f i) a := by
  intro μ hμ
  have := MvPolynomial.support_sum hμ
  rw [Finset.mem_biUnion] at this
  obtain ⟨i, hi, hμi⟩ := this
  exact h i hi μ hμi

theorem SB.prod {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → MvPolynomial σ' R') (a : ι → ℤ)
    {F : (σ' →₀ ℕ) →+ ℤ} (h : ∀ i ∈ s, SB F (f i) (a i)) : SB F (∏ i ∈ s, f i) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty =>
    have := SB.C F (1 : R') (σ' := σ')
    simpa using this
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self _ _)).mul (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem SB.aeval_monomial [Fintype σ'] (F : (σ' →₀ ℕ) →+ ℤ) (g : σ' → MvPolynomial σ' R')
    (b : σ' → ℤ) (hg : ∀ v, SB F (g v) (b v)) (m : σ' →₀ ℕ) (c : R') :
    SB F (MvPolynomial.aeval g (MvPolynomial.monomial m c)) (∑ v, (m v : ℤ) * b v) := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have h1 := SB.C F c (σ' := σ')
  have h2 := SB.prod Finset.univ (fun v => g v ^ m v) (fun v => (m v : ℤ) * b v)
    (fun v _ => (hg v).pow (m v))
  have := h1.mul h2
  simpa [MvPolynomial.algebraMap_eq] using this

end Book

section Book2

def b1 (r : ℕ) : IVar r → ℤ
  | none => 0
  | some _ => 1

def b2 (ℓ r : ℕ) : IVar r → ℤ
  | none => 0
  | some k => (((k : ℕ) - ℓ : ℕ) : ℤ)

theorem F1_none (r : ℕ) : F1 r (Finsupp.single none 1) = 0 := by
  simp [F1]

theorem F1_some (r : ℕ) (j : Fin (r + 1)) : F1 r (Finsupp.single (some j) 1) = 1 := by
  simp [F1, Finsupp.single_apply]

theorem F2_none (ℓ r : ℕ) : F2 ℓ r (Finsupp.single none 1) = -1 := by
  simp [F2]

theorem F2_some (ℓ r : ℕ) (k : Fin (r + 1)) :
    F2 ℓ r (Finsupp.single (some k) 1) = (((k : ℕ) - ℓ : ℕ) : ℤ) := by
  simp [F2, Finsupp.single_apply]

theorem SB_sigma_F1 {q ℓ : ℕ} [Fact q.Prime] (r : ℕ) (u : ZMod q) (y : Sym q ℓ) (v : IVar r) :
    SB (F1 r) (sigmaFun r u y v) (b1 r v) := by
  rcases v with _ | j
  · show SB (F1 r) (MvPolynomial.C u + MvPolynomial.X none) 0
    refine (SB.C _ u).add ?_
    have := SB.X (R' := ZMod q) (F1 r) (none : IVar r)
    rwa [F1_none] at this
  · show SB (F1 r) (if (j : ℕ) < ℓ then Amv r y j + MvPolynomial.X (some j) + Tmv q ℓ r j
      else MvPolynomial.X (some j)) 1
    have hX : SB (F1 r) (MvPolynomial.X (some j) : MvPolynomial (IVar r) (ZMod q)) 1 := by
      have := SB.X (R' := ZMod q) (F1 r) (some j : IVar r)
      rwa [F1_some] at this
    split_ifs with hj
    · refine ((?_ : SB _ _ 1).add hX).add ?_
      · unfold Amv
        refine SB.sum _ _ (fun i _ => ?_)
        split_ifs
        · have h1 := SB.C (R' := ZMod q) (σ' := IVar r) (F1 r) (((i : ℕ).choose j : ZMod q) * y i)
          have h2 := (SB.X (R' := ZMod q) (F1 r) (none : IVar r)).pow ((i : ℕ) - j)
          rw [F1_none] at h2
          exact (h1.mul h2).mono (by simp)
        · exact SB.zero _ _
      · unfold Tmv
        refine SB.sum _ _ (fun k _ => ?_)
        split_ifs
        · have h1 := SB.C (R' := ZMod q) (σ' := IVar r) (F1 r) ((cc ℓ j k : ℤ) : ZMod q)
          have h2 := (SB.X (R' := ZMod q) (F1 r) (none : IVar r)).pow ((k : ℕ) - j)
          rw [F1_none] at h2
          have h3 := SB.X (R' := ZMod q) (F1 r) (some k : IVar r)
          rw [F1_some] at h3
          exact ((h1.mul h2).mul h3).mono (by simp)
        · exact SB.zero _ _
    · exact hX

theorem SB_sigma_F2 {q ℓ : ℕ} [Fact q.Prime] (r : ℕ) (u : ZMod q) (y : Sym q ℓ) (v : IVar r) :
    SB (F2 ℓ r) (sigmaFun r u y v) (b2 ℓ r v) := by
  rcases v with _ | j
  · show SB (F2 ℓ r) (MvPolynomial.C u + MvPolynomial.X none) 0
    refine (SB.C _ u).add ?_
    have := SB.X (R' := ZMod q) (F2 ℓ r) (none : IVar r)
    rw [F2_none] at this
    exact this.mono (by norm_num)
  · show SB (F2 ℓ r) (if (j : ℕ) < ℓ then Amv r y j + MvPolynomial.X (some j) + Tmv q ℓ r j
      else MvPolynomial.X (some j)) (((j : ℕ) - ℓ : ℕ) : ℤ)
    have hX : SB (F2 ℓ r) (MvPolynomial.X (some j) : MvPolynomial (IVar r) (ZMod q))
        (((j : ℕ) - ℓ : ℕ) : ℤ) := by
      have := SB.X (R' := ZMod q) (F2 ℓ r) (some j : IVar r)
      rwa [F2_some] at this
    split_ifs with hj
    · have h0 : (((j : ℕ) - ℓ : ℕ) : ℤ) = 0 := by omega
      rw [h0] at hX ⊢
      refine ((?_ : SB _ _ 0).add hX).add ?_
      · unfold Amv
        refine SB.sum _ _ (fun i _ => ?_)
        split_ifs
        · have h1 := SB.C (R' := ZMod q) (σ' := IVar r) (F2 ℓ r) (((i : ℕ).choose j : ZMod q) * y i)
          have h2 := (SB.X (R' := ZMod q) (F2 ℓ r) (none : IVar r)).pow ((i : ℕ) - j)
          rw [F2_none] at h2
          exact (h1.mul h2).mono (by push_cast; omega)
        · exact SB.zero _ _
      · unfold Tmv
        refine SB.sum _ _ (fun k _ => ?_)
        split_ifs with hk
        · have h1 := SB.C (R' := ZMod q) (σ' := IVar r) (F2 ℓ r) ((cc ℓ j k : ℤ) : ZMod q)
          have h2 := (SB.X (R' := ZMod q) (F2 ℓ r) (none : IVar r)).pow ((k : ℕ) - j)
          rw [F2_none] at h2
          have h3 := SB.X (R' := ZMod q) (F2 ℓ r) (some k : IVar r)
          rw [F2_some] at h3
          exact ((h1.mul h2).mul h3).mono (by push_cast; omega)
        · exact SB.zero _ _
    · exact hX

theorem support_subset_of_mem_monoSpan {q r : ℕ} (Ms : Finset (IVar r →₀ ℕ))
    (Q : MvPolynomial (IVar r) (ZMod q)) (hQ : Q ∈ monoSpan q r Ms) : Q.support ⊆ Ms := by
  classical
  unfold monoSpan at hQ
  induction hQ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    intro μ hμ
    have := MvPolynomial.support_monomial_subset hμ
    rw [Finset.mem_singleton] at this
    rw [this]; exact hm
  | zero => simp
  | add x y _ _ hx hy => exact MvPolynomial.support_add.trans (Finset.union_subset hx hy)
  | smul a x _ hx => exact (MvPolynomial.support_smul).trans hx

theorem book {q ℓ : ℕ} [Fact q.Prime] (r : ℕ) (B W : ℕ) (Ms : Finset (IVar r →₀ ℕ))
    (hMs : ∀ m ∈ Ms, monoYDeg m ≤ B ∧ monoTailWt ℓ m ≤ W) (u : ZMod q) (y : Sym q ℓ)
    (Q : MvPolynomial (IVar r) (ZMod q)) (hQ : Q ∈ monoSpan q r Ms) :
    SB (F1 r) (MvPolynomial.aeval (sigmaFun r u y) Q) B ∧
      SB (F2 ℓ r) (MvPolynomial.aeval (sigmaFun r u y) Q) W := by
  have hsupp := support_subset_of_mem_monoSpan Ms Q hQ
  rw [MvPolynomial.as_sum Q, map_sum]
  constructor
  · refine SB.sum _ _ (fun m hm => ?_)
    have := SB.aeval_monomial (F1 r) (sigmaFun r u y) (b1 r) (SB_sigma_F1 r u y) m
      (MvPolynomial.coeff m Q)
    refine this.mono ?_
    have hm' := (hMs m (hsupp hm)).1
    rw [Fintype.sum_option]
    simp only [b1, mul_zero, zero_add, mul_one]
    unfold monoYDeg at hm'
    exact_mod_cast hm'
  · refine SB.sum _ _ (fun m hm => ?_)
    have := SB.aeval_monomial (F2 ℓ r) (sigmaFun r u y) (b2 ℓ r) (SB_sigma_F2 r u y) m
      (MvPolynomial.coeff m Q)
    refine this.mono ?_
    have hm' := (hMs m (hsupp hm)).2
    rw [Fintype.sum_option]
    simp only [b2, mul_zero, zero_add]
    unfold monoTailWt at hm'
    have : ∑ k : Fin (r + 1), ((m (some k) : ℕ) : ℤ) * (((k : ℕ) - ℓ : ℕ) : ℤ) =
        ((∑ k : Fin (r + 1), ((k : ℕ) - ℓ) * m (some k) : ℕ) : ℤ) := by
      push_cast; exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [this]; exact_mod_cast hm'

end Book2

section Assembly

noncomputable def mk (ℓ r : ℕ) (t : ℕ × (Fin ℓ → ℕ) × ℕ × (Fin (r - ℓ + 1 - 1) → ℕ)) :
    IVar r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun x => match x with
    | none => t.1
    | some j => if h : (j : ℕ) < ℓ then t.2.1 ⟨j, h⟩
        else if h2 : (j : ℕ) = ℓ then t.2.2.1
        else t.2.2.2 ⟨(j : ℕ) - ℓ - 1, by have := j.isLt; omega⟩)

def tup (ℓ r : ℕ) (hr : ℓ ≤ r) (μ : IVar r →₀ ℕ) :
    ℕ × (Fin ℓ → ℕ) × ℕ × (Fin (r - ℓ + 1 - 1) → ℕ) :=
  (μ none, fun i => μ (some ⟨i, by have := i.isLt; omega⟩), μ (some ⟨ℓ, by omega⟩),
    fun t => μ (some ⟨ℓ + 1 + t, by have := t.isLt; omega⟩))

theorem mk_tup (ℓ r : ℕ) (hr : ℓ ≤ r) (μ : IVar r →₀ ℕ) : mk ℓ r (tup ℓ r hr μ) = μ := by
  ext x
  rcases x with _ | j
  · simp [mk, tup]
  · simp only [mk, tup, Finsupp.coe_equivFunOnFinite_symm]
    split_ifs with h1 h2
    · rfl
    · congr 2; exact Fin.ext h2.symm
    · congr 2; apply Fin.ext; simp only; omega

theorem sum_lt_ell (ℓ r : ℕ) (hr : ℓ ≤ r) (f : Fin (r + 1) → ℕ) :
    ∑ i : Fin ℓ, f ⟨i, by have := i.isLt; omega⟩ =
      ∑ j : Fin (r + 1), if (j : ℕ) < ℓ then f j else 0 := by
  let g : ℕ → ℕ := fun i => if h : i < r + 1 then f ⟨i, h⟩ else 0
  have h1 : ∑ i : Fin ℓ, f ⟨i, by have := i.isLt; omega⟩ = ∑ i : Fin ℓ, g i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [g, dif_pos (show (i : ℕ) < r + 1 by have := i.isLt; omega)]
  have h2 : ∑ j : Fin (r + 1), (if (j : ℕ) < ℓ then f j else 0) =
      ∑ j : Fin (r + 1), (if (j : ℕ) < ℓ then g j else 0) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hj : (j : ℕ) ≤ r := Nat.lt_succ_iff.mp j.isLt
    simp [g, hj]
  rw [h1, h2, Fin.sum_univ_eq_sum_range g ℓ,
    Fin.sum_univ_eq_sum_range (fun j => if j < ℓ then g j else 0) (r + 1), ← Finset.sum_filter]
  apply Finset.sum_congr
  · ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  · intro k _; rfl

theorem tail_le (ℓ r : ℕ) (hr : ℓ ≤ r) (f : Fin (r + 1) → ℕ) :
    ∑ t : Fin (r - ℓ + 1 - 1), ((t : ℕ) + 1) * f ⟨ℓ + 1 + t, by have := t.isLt; omega⟩ ≤
      ∑ k : Fin (r + 1), ((k : ℕ) - ℓ) * f k := by
  classical
  let e : Fin (r - ℓ + 1 - 1) → Fin (r + 1) := fun t => ⟨ℓ + 1 + t, by have := t.isLt; omega⟩
  have he : Function.Injective e := by
    intro a b hab; simp only [e, Fin.mk.injEq] at hab; exact Fin.ext (by omega)
  calc ∑ t : Fin (r - ℓ + 1 - 1), ((t : ℕ) + 1) * f (e t)
        = ∑ t : Fin (r - ℓ + 1 - 1), (((e t : Fin (r + 1)) : ℕ) - ℓ) * f (e t) := by
          refine Finset.sum_congr rfl (fun t _ => ?_); simp only [e]; congr 1; omega
    _ = ∑ k ∈ Finset.univ.image e, ((k : ℕ) - ℓ) * f k := by
          rw [Finset.sum_image (fun a _ b _ h => he h)]
    _ ≤ ∑ k : Fin (r + 1), ((k : ℕ) - ℓ) * f k :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end Assembly

end C2Aux

open C2Aux in
theorem solution (q ℓ r : ℕ) [Fact q.Prime] (hℓ : 1 ≤ ℓ) (hr : ℓ ≤ r) (D B W : ℕ)
    (hD : 1 ≤ D) (Ms : Finset (IVar r →₀ ℕ))
    (hMs : ∀ m ∈ Ms, monoYDeg m ≤ B ∧ monoTailWt ℓ m ≤ W) (u : ZMod q) (y : Sym q ℓ) :
    ∃ cond : Finset (monoSpan q r Ms →ₗ[ZMod q] ZMod q),
      cond.card ≤ D * (B + 1) * (⌈(D : ℝ) / ((r - ℓ + 1 : ℕ) : ℝ)⌉₊ + ℓ).choose ℓ *
        LambdaR (r - ℓ + 1) ((W : ℤ) + D) ∧
      ∀ Q : monoSpan q r Ms, (∀ φ ∈ cond, φ Q = 0) → ∀ P : (ZMod q)[X], jet ℓ P u = y →
        X ^ D ∣ (specialize P (Q : MvPolynomial (IVar r) (ZMod q))).comp (X + C u) := by
  classical
  set s : ℕ := ⌈(D : ℝ) / ((r - ℓ + 1 : ℕ) : ℝ)⌉₊ with hs
  let σL : monoSpan q r Ms →ₗ[ZMod q] MvPolynomial (IVar r) (ZMod q) :=
    (MvPolynomial.aeval (sigmaFun r u y)).toLinearMap ∘ₗ (monoSpan q r Ms).subtype
  let φ : (IVar r →₀ ℕ) → (monoSpan q r Ms →ₗ[ZMod q] ZMod q) :=
    fun μ => (MvPolynomial.lcoeff (ZMod q) μ) ∘ₗ σL
  let Pset := (Finset.range D) ×ˢ (NuSet ℓ s) ×ˢ (Finset.range (B + 1)) ×ˢ
    (lambdaSet (r - ℓ + 1) (W + D))
  refine ⟨Pset.image (fun t => φ (mk ℓ r t)), ?_, ?_⟩
  · refine (Finset.card_image_le).trans ?_
    have hΛ : LambdaR (r - ℓ + 1) ((W : ℤ) + D) = (lambdaSet (r - ℓ + 1) (W + D)).card := by
      unfold LambdaR
      rw [if_neg (by omega), show ((W : ℤ) + D).toNat = W + D by omega]
    rw [hΛ]
    simp only [Pset, Finset.card_product, Finset.card_range]
    have hN := card_NuSet ℓ s
    calc D * ((NuSet ℓ s).card * ((B + 1) * (lambdaSet (r - ℓ + 1) (W + D)).card))
        ≤ D * ((s + ℓ).choose ℓ * ((B + 1) * (lambdaSet (r - ℓ + 1) (W + D)).card)) := by
          gcongr
      _ = D * (B + 1) * (s + ℓ).choose ℓ * (lambdaSet (r - ℓ + 1) (W + D)).card := by ring
  · rintro ⟨Q, hQmem⟩ hQ P hP
    show X ^ D ∣ (specialize P Q).comp (X + C u)
    rw [key_comp r P u y Q]
    have hbook := book r B W Ms hMs u y Q hQmem
    set G := MvPolynomial.aeval (sigmaFun r u y) Q with hG
    rw [MvPolynomial.as_sum G, map_sum]
    apply Finset.dvd_sum
    intro μ hμ
    rw [MvPolynomial.aeval_monomial]
    set nu : ℕ := ∑ j : Fin (r + 1), if (j : ℕ) < ℓ then μ (some j) else 0 with hnu
    by_cases hlow : μ none + (r - ℓ + 1) * nu < D
    · have hmem : φ μ ∈ Pset.image (fun t => φ (mk ℓ r t)) := by
        rw [Finset.mem_image]
        refine ⟨tup ℓ r hr μ, ?_, by rw [mk_tup]⟩
        simp only [Pset, Finset.mem_product, Finset.mem_range]
        refine ⟨by simp only [tup]; omega, ?_, ?_, ?_⟩
        · apply mem_NuSet
          have h1 : ∑ i : Fin ℓ, (tup ℓ r hr μ).2.1 i = nu := by
            simp only [tup]; rw [hnu]; exact sum_lt_ell ℓ r hr (fun j => μ (some j))
          rw [h1]
          have hR : (0 : ℝ) < ((r - ℓ + 1 : ℕ) : ℝ) := by positivity
          have h2 : ((r - ℓ + 1 : ℕ) : ℝ) * nu < D := by
            exact_mod_cast (by omega : (r - ℓ + 1) * nu < D)
          have h3 : (nu : ℝ) < (D : ℝ) / ((r - ℓ + 1 : ℕ) : ℝ) := by
            rw [lt_div_iff₀ hR]; linarith
          have h4 := Nat.le_ceil ((D : ℝ) / ((r - ℓ + 1 : ℕ) : ℝ))
          have h5 : (nu : ℝ) < s := lt_of_lt_of_le h3 h4
          exact_mod_cast h5.le
        · have h1 : (∑ j : Fin (r + 1), (μ (some j) : ℤ)) ≤ B := hbook.1 μ hμ
          have h2 : (μ (some ⟨ℓ, by omega⟩) : ℤ) ≤ ∑ j : Fin (r + 1), (μ (some j) : ℤ) :=
            Finset.single_le_sum (f := fun j => (μ (some j) : ℤ)) (fun j _ => by positivity)
              (Finset.mem_univ _)
          simp only [tup]
          omega
        · have h1 : (∑ k : Fin (r + 1), (((k : ℕ) - ℓ : ℕ) : ℤ) * (μ (some k) : ℤ) -
              (μ none : ℤ)) ≤ W := hbook.2 μ hμ
          have h2 := tail_le ℓ r hr (fun k => μ (some k))
          have h3 : ∑ k : Fin (r + 1), (((k : ℕ) - ℓ) * μ (some k)) < W + D := by
            have : ((∑ k : Fin (r + 1), (((k : ℕ) - ℓ) * μ (some k)) : ℕ) : ℤ) =
                ∑ k : Fin (r + 1), (((k : ℕ) - ℓ : ℕ) : ℤ) * (μ (some k) : ℤ) := by
              push_cast; rfl
            omega
          have htw : tailWeight (tup ℓ r hr μ).2.2.2 < W + D := by
            unfold tailWeight; simp only [tup]; omega
          unfold lambdaSet
          rw [Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨fun t => ?_, by omega⟩
          rw [Finset.mem_range]
          have : (tup ℓ r hr μ).2.2.2 t ≤ tailWeight (tup ℓ r hr μ).2.2.2 := by
            unfold tailWeight
            calc (tup ℓ r hr μ).2.2.2 t ≤ ((t : ℕ) + 1) * (tup ℓ r hr μ).2.2.2 t :=
                  Nat.le_mul_of_pos_left _ (by omega)
              _ ≤ _ := Finset.single_le_sum
                  (f := fun t : Fin (r - ℓ + 1 - 1) => ((t : ℕ) + 1) * (tup ℓ r hr μ).2.2.2 t)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
          omega
      have hzero := hQ (φ μ) hmem
      have hc : MvPolynomial.coeff μ G = 0 := hzero
      rw [hc]; simp
    · push Not at hlow
      apply Dvd.dvd.mul_left
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fintype.prod_option]
      have hX : (X : (ZMod q)[X]) ^ (μ none + (r - ℓ + 1) * nu) ∣
          evFun r P u y none ^ μ none * ∏ j : Fin (r + 1), evFun r P u y (some j) ^ μ (some j) := by
        rw [pow_add]
        apply mul_dvd_mul
        · simp [evFun]
        · have : (X : (ZMod q)[X]) ^ ((r - ℓ + 1) * nu) =
              ∏ j : Fin (r + 1), (if (j : ℕ) < ℓ then X ^ ((r - ℓ + 1) * μ (some j)) else 1) := by
            rw [hnu, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
            refine Finset.prod_congr rfl (fun j _ => ?_)
            split_ifs <;> simp
          rw [this]
          apply Finset.prod_dvd_prod_of_dvd
          intro j _
          split_ifs with hj
          · simp only [evFun, if_pos hj]
            rw [pow_mul]
            exact pow_dvd_pow_of_dvd (X_pow_dvd_eFun r hr P u y hP j hj) _
          · exact one_dvd _
      exact (pow_dvd_pow X hlow).trans hX
