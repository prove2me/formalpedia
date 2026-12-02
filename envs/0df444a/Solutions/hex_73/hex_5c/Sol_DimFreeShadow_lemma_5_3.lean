-- Prove2me | solution 1 for DimFreeShadow.lemma_5_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:32:37.015123+00:00
-- url     : https://prove2.me/submissions/d41d6f16-a81e-4d74-9c87-b37f7fe2b7f3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_17.hex_00.Def_ShadowTomography_UpperBound_tensorPow
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_b9.hex_63.Def_DimFreeShadow_traceDistance
import Theorems.hex_71.hex_58.Thm_DimFreeShadow_lemma_b_1

section
namespace DimFreeShadow.Dev.Psd

open scoped ComplexOrder
open ShadowTomography.UpperBound (tensorPow)

theorem tensorPow_posSemidef {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ)
    (hρ : ρ.PosSemidef) : ∀ k : ℕ, (tensorPow ρ k).PosSemidef := by
  intro k
  induction k with
  | zero =>
    have : tensorPow ρ 0 = 1 := by
      ext x y; simp [tensorPow, Matrix.one_apply, Subsingleton.elim x y]
    rw [this]; exact Matrix.PosSemidef.one
  | succ k ih =>
    have hk := hρ.kronecker ih
    have : tensorPow ρ (k+1) = (Matrix.kroneckerMap (· * ·) ρ (tensorPow ρ k)).submatrix
        (fun x : Fin (k+1) → n => (x 0, Fin.tail x)) (fun x : Fin (k+1) → n => (x 0, Fin.tail x)) := by
      ext x y
      simp [tensorPow, Matrix.kroneckerMap_apply, Fin.prod_univ_succ, Fin.tail]
    rw [this]
    exact hk.submatrix _
end DimFreeShadow.Dev.Psd

namespace DimFreeShadow.Dev.Psd
open scoped ComplexOrder MatrixOrder

end DimFreeShadow.Dev.Psd
end

section
namespace DimFreeShadow.Dev.Chan

open scoped ComplexOrder MatrixOrder
open Matrix QAlgorithms

theorem isChannel_conj {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (A : Matrix β α ℂ) (h : Aᴴ * A = 1) : IsChannel (conjSuperop A) := by
  refine ⟨1, fun _ => A, ?_, ?_⟩
  · simp [IsKrausFamily, h]
  · intro X; simp [conjSuperop, krausApply]

theorem isChannel_reindex {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : IsChannel (fun X : Matrix α α ℂ => (fun y y' => X (e.symm y) (e.symm y') : Matrix β β ℂ)) := by
  have hK : IsChannel (conjSuperop ((1 : Matrix β β ℂ).submatrix id e)) := by
    apply isChannel_conj
    ext x x'
    simp [Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  have : (fun X : Matrix α α ℂ => (fun y y' => X (e.symm y) (e.symm y') : Matrix β β ℂ)) =
      conjSuperop ((1 : Matrix β β ℂ).submatrix id e) := by
    funext X
    ext y y'
    have h1 : ∀ (z : β) (x : α), (z = e x) ↔ (x = e.symm z) := fun z x => by
      rw [Equiv.eq_symm_apply]; exact eq_comm
    simp [conjSuperop, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, h1]
    have h2 : ∀ j, (e j = y') ↔ (j = e.symm y') := fun j => by rw [Equiv.eq_symm_apply]
    simp [h2]
  rw [this]; exact hK


theorem isChannel_kronRight {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
    (τ : Matrix n n ℂ) (hτ : τ.PosSemidef) (htr : τ.trace = 1) :
    IsChannel (fun X : Matrix d d ℂ => Matrix.kroneckerMap (· * ·) X τ) := by
  set S : Matrix n n ℂ := CFC.sqrt τ with hSdef
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg τ)
  have hSS : S * S = τ := CFC.sqrt_mul_sqrt_self τ (Matrix.nonneg_iff_posSemidef.mpr hτ)
  have hSh : Sᴴ = S := hS.1.eq
  let K : n → Matrix (d × n) d ℂ := fun a => Matrix.of fun p j => if p.1 = j then S p.2 a else 0
  let e := Fintype.equivFin n
  refine ⟨Fintype.card n, fun t => K (e.symm t), ?_, ?_⟩
  · have hre : ∀ f : n → Matrix d d ℂ, ∑ t : Fin (Fintype.card n), f (e.symm t) = ∑ a, f a :=
      fun f => e.symm.sum_comp f
    unfold IsKrausFamily
    rw [hre (fun a => (K a)ᴴ * K a)]
    ext j j'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply]
    have hstar : ∀ u a, star (S u a) = S a u := fun u a => by
      have := congrFun (congrFun hSh a) u
      simpa [Matrix.conjTranspose_apply] using this
    have htrS : ∑ a, ∑ u, (starRingEnd ℂ) (S u a) * S u a = 1 := by
      have h1 : Matrix.trace (S * S) = 1 := by rw [hSS]; exact htr
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => ?_
      have := hstar u a
      rw [Complex.star_def] at this
      rw [this]
    by_cases hjj : j = j'
    · subst hjj
      simp only [if_true]
      simp [Finset.sum_ite_eq, htrS]
    · have : ∀ x : d, ¬ (x = j ∧ x = j') := fun x ⟨h1, h2⟩ => hjj (h1.symm.trans h2)
      simp only [hjj, if_false]
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro u _
      by_cases h1 : x = j
      · have h2 : ¬ x = j' := fun h2 => this x ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
  · intro X
    have hre : ∀ f : n → Matrix (d × n) (d × n) ℂ, ∑ t : Fin (Fintype.card n), f (e.symm t) = ∑ a, f a :=
      fun f => e.symm.sum_comp f
    unfold krausApply
    rw [hre (fun a => K a * X * (K a)ᴴ)]
    ext ⟨i, u⟩ ⟨i', u'⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      Matrix.kroneckerMap_apply]
    have hstar : ∀ u a, star (S u a) = S a u := fun u a => by
      have := congrFun (congrFun hSh a) u
      simpa [Matrix.conjTranspose_apply] using this
    have hτ' : τ u u' = ∑ c, S u c * star (S u' c) := by
      rw [← hSS, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hstar]
    rw [hτ', Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [mul_ite, apply_ite (starRingEnd ℂ), Finset.sum_ite_eq]
    ring

theorem isChannel_kronLeft {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
    (τ : Matrix d d ℂ) (hτ : τ.PosSemidef) (htr : τ.trace = 1) :
    IsChannel (fun X : Matrix n n ℂ => Matrix.kroneckerMap (· * ·) τ X) := by
  set S : Matrix d d ℂ := CFC.sqrt τ with hSdef
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg τ)
  have hSS : S * S = τ := CFC.sqrt_mul_sqrt_self τ (Matrix.nonneg_iff_posSemidef.mpr hτ)
  have hSh : Sᴴ = S := hS.1.eq
  let K : d → Matrix (d × n) n ℂ := fun a => Matrix.of fun p j => if p.2 = j then S p.1 a else 0
  let e := Fintype.equivFin d
  refine ⟨Fintype.card d, fun t => K (e.symm t), ?_, ?_⟩
  · have hre : ∀ f : d → Matrix n n ℂ, ∑ t : Fin (Fintype.card d), f (e.symm t) = ∑ a, f a :=
      fun f => e.symm.sum_comp f
    unfold IsKrausFamily
    rw [hre (fun a => (K a)ᴴ * K a)]
    ext j j'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply]
    have hstar : ∀ u a, star (S u a) = S a u := fun u a => by
      have := congrFun (congrFun hSh a) u
      simpa [Matrix.conjTranspose_apply] using this
    have htrS : ∑ a, ∑ u, (starRingEnd ℂ) (S u a) * S u a = 1 := by
      have h1 : Matrix.trace (S * S) = 1 := by rw [hSS]; exact htr
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => ?_
      have := hstar u a
      rw [Complex.star_def] at this
      rw [this]
    by_cases hjj : j = j'
    · subst hjj
      simp only [if_true]
      simp [Finset.sum_ite_eq, htrS]
    · have : ∀ x : n, ¬ (x = j ∧ x = j') := fun x ⟨h1, h2⟩ => hjj (h1.symm.trans h2)
      simp only [hjj, if_false]
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro u _
      by_cases h1 : u = j
      · have h2 : ¬ u = j' := fun h2 => this u ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
  · intro X
    have hre : ∀ f : d → Matrix (d × n) (d × n) ℂ, ∑ t : Fin (Fintype.card d), f (e.symm t) = ∑ a, f a :=
      fun f => e.symm.sum_comp f
    unfold krausApply
    rw [hre (fun a => K a * X * (K a)ᴴ)]
    ext ⟨i, u⟩ ⟨i', u'⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      Matrix.kroneckerMap_apply]
    have hstar : ∀ u a, star (S u a) = S a u := fun u a => by
      have := congrFun (congrFun hSh a) u
      simpa [Matrix.conjTranspose_apply] using this
    have hτ' : τ i i' = ∑ c, S i c * star (S i' c) := by
      rw [← hSS, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hstar]
    rw [hτ', Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [mul_ite, apply_ite (starRingEnd ℂ), Finset.sum_ite_eq]
    ring


end DimFreeShadow.Dev.Chan
end

section
open scoped ComplexOrder
open ShadowTomography.UpperBound (tensorPow)

namespace DimFreeShadow.Dev.T53

open WildeQIT

section
variable {n : Type} [Fintype n] [DecidableEq n]

theorem var_bound (ρ σ : Matrix n n ℂ) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (E : Matrix n n ℂ) (hE : QAlgorithms.IsEffect E) :
    ‖(E * (ρ - σ)).trace‖ ≤ traceDistance ρ σ :=
  ((@DimFreeShadow.lemma_b_1 PUnit PUnit n n _ _ _ _ _ _ _ _).2.1 ρ σ hρ hσ).1 E hE

theorem contract {m : Type} [Fintype m] [DecidableEq m] (Φ : QAlgorithms.Superop n m)
    (hΦ : QAlgorithms.IsChannel Φ) (ρ σ : Matrix n n ℂ) (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) : traceDistance (Φ ρ) (Φ σ) ≤ traceDistance ρ σ :=
  (@DimFreeShadow.lemma_b_1 PUnit PUnit n m _ _ _ _ _ _ _ _).2.2.1 Φ hΦ ρ σ hρ hσ

theorem tri (ρ σ τ : Matrix n n ℂ) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (hτ : IsDensityOperator τ) : traceDistance ρ τ ≤ traceDistance ρ σ + traceDistance σ τ := by
  obtain ⟨E, hE, hEq⟩ := ((@DimFreeShadow.lemma_b_1 PUnit PUnit n n _ _ _ _ _ _ _ _).2.1 ρ τ hρ hτ).2
  rw [← hEq]
  have : E * (ρ - τ) = E * (ρ - σ) + E * (σ - τ) := by rw [← mul_add]; congr 1; abel
  rw [this, Matrix.trace_add]
  exact (norm_add_le _ _).trans (add_le_add (var_bound ρ σ hρ hσ E hE) (var_bound σ τ hσ hτ E hE))

end

theorem tensorPow_trace {n : Type} [Fintype n] (ρ : Matrix n n ℂ) (k : ℕ) :
    (tensorPow ρ k).trace = ρ.trace ^ k := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorPow]
  have h := Finset.prod_univ_sum (t := fun _ : Fin k => (Finset.univ : Finset n)) (fun _ x => ρ x x)
  rw [Fintype.piFinset_univ] at h
  simpa using h.symm

theorem tensorPow_density {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ)
    (hρ : IsDensityOperator ρ) (k : ℕ) : IsDensityOperator (tensorPow ρ k) :=
  ⟨DimFreeShadow.Dev.Psd.tensorPow_posSemidef ρ hρ.1 k, by rw [tensorPow_trace, hρ.2, one_pow]⟩

theorem kron_density {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (ρ : Matrix n n ℂ) (τ : Matrix m m ℂ) (hρ : IsDensityOperator ρ) (hτ : IsDensityOperator τ) :
    IsDensityOperator (Matrix.kroneckerMap (· * ·) ρ τ) :=
  ⟨hρ.1.kronecker hτ.1, by rw [Matrix.trace_kronecker, hρ.2, hτ.2, one_mul]⟩

def consEq (d : Type) (k : ℕ) : (d × (Fin k → d)) ≃ (Fin (k+1) → d) where
  toFun p := Fin.cons p.1 p.2
  invFun y := (y 0, Fin.tail y)
  left_inv p := by simp
  right_inv y := by simp

theorem tensorPow_succ {d : Type} (ρ : Matrix d d ℂ) (k : ℕ) :
    tensorPow ρ (k+1) = fun y y' => Matrix.kroneckerMap (· * ·) ρ (tensorPow ρ k)
      ((consEq d k).symm y) ((consEq d k).symm y') := by
  ext y y'
  simp [tensorPow, consEq, Fin.prod_univ_succ, Matrix.kroneckerMap_apply, Fin.tail]

theorem tensorPow_zero {d : Type} (ρ : Matrix d d ℂ) : tensorPow ρ 0 = 1 := by
  ext x y; simp [tensorPow, Matrix.one_apply, Subsingleton.elim x y]

theorem traceDistance_self {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) :
    traceDistance ρ ρ = 0 := by
  simp [traceDistance, WildeQIT.traceNorm]

theorem tensor_hybrid {d : Type} [Fintype d] [DecidableEq d] (s : ℝ) (ρ σ : Matrix d d ℂ)
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) (hs : traceDistance ρ σ ≤ s) :
    ∀ k : ℕ, traceDistance (tensorPow ρ k) (tensorPow σ k) ≤ k * s := by
  intro k
  induction k with
  | zero => simp [tensorPow_zero, traceDistance_self]
  | succ k ih =>
    have hρk := tensorPow_density ρ hρ k
    have hσk := tensorPow_density σ hσ k
    have h1 := contract _ (DimFreeShadow.Dev.Chan.isChannel_reindex (consEq d k))
      (Matrix.kroneckerMap (· * ·) ρ (tensorPow ρ k)) (Matrix.kroneckerMap (· * ·) σ (tensorPow σ k))
      (kron_density _ _ hρ hρk) (kron_density _ _ hσ hσk)
    have h2 := contract _ (DimFreeShadow.Dev.Chan.isChannel_kronRight (d := d) (tensorPow ρ k)
      hρk.1 hρk.2) ρ σ hρ hσ
    have h3 := contract _ (DimFreeShadow.Dev.Chan.isChannel_kronLeft (n := Fin k → d) σ
      hσ.1 hσ.2) (tensorPow ρ k) (tensorPow σ k) hρk hσk
    have h4 := tri (Matrix.kroneckerMap (· * ·) ρ (tensorPow ρ k))
      (Matrix.kroneckerMap (· * ·) σ (tensorPow ρ k))
      (Matrix.kroneckerMap (· * ·) σ (tensorPow σ k)) (kron_density _ _ hρ hρk)
      (kron_density _ _ hσ hρk) (kron_density _ _ hσ hσk)
    rw [tensorPow_succ, tensorPow_succ]
    push_cast
    linarith
end DimFreeShadow.Dev.T53

namespace DimFreeShadow

open WildeQIT Dev.T53

theorem chk_lemma_5_3 {d : Type} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (hσ : WildeQIT.IsDensityOperator σ) (s : ℝ)
    (hs : traceDistance ρ σ ≤ s) (M : ℕ) (E : Fin M → Matrix d d ℂ)
    (hE : ∀ j, QAlgorithms.IsEffect (E j)) :
    (∀ j, |(E j * ρ).trace.re - (E j * σ).trace.re| ≤ s) ∧
    (∀ T : ℕ, 1 ≤ T → traceDistance (tensorPow ρ T) (tensorPow σ T) ≤ T * s) ∧
    (∀ T : ℕ, 1 ≤ T → ∀ (Z : Type) (_ : Fintype Z) (Nz : Z → Matrix (Fin T → d) (Fin T → d) ℂ),
      QAlgorithms.IsPOVM Nz → ∀ Aev : Finset Z,
        |∑ z ∈ Aev, (Nz z * tensorPow ρ T).trace.re - ∑ z ∈ Aev, (Nz z * tensorPow σ T).trace.re|
          ≤ T * s) := by
  classical
  refine ⟨?_, fun T _ => tensor_hybrid s ρ σ hρ hσ hs T, ?_⟩
  · intro j
    have h := var_bound ρ σ hρ hσ (E j) (hE j)
    have h2 : |(E j * ρ).trace.re - (E j * σ).trace.re| = |((E j * (ρ - σ)).trace).re| := by
      rw [mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [h2]
    exact (Complex.abs_re_le_norm _).trans (h.trans hs)
  · intro T hT Z _ Nz hN Aev
    have hρT := tensorPow_density ρ hρ T
    have hσT := tensorPow_density σ hσ T
    set EA : Matrix (Fin T → d) (Fin T → d) ℂ := ∑ z ∈ Aev, Nz z with hEA
    have hpsd : ∀ B : Finset Z, (∑ z ∈ B, Nz z).PosSemidef := fun B =>
      Finset.sum_induction _ (fun X : Matrix (Fin T → d) (Fin T → d) ℂ => X.PosSemidef)
        (fun a b ha hb => ha.add hb) Matrix.PosSemidef.zero (fun z _ => hN.1 z)
    have heff : QAlgorithms.IsEffect EA := by
      refine ⟨hpsd Aev, ?_⟩
      have : 1 - EA = ∑ z ∈ Aevᶜ, Nz z := by
        have h1 := hN.2
        rw [← Finset.sum_compl_add_sum Aev] at h1
        rw [hEA, sub_eq_iff_eq_add]; exact h1.symm
      rw [this]; exact hpsd _
    have h := var_bound _ _ hρT hσT EA heff
    have h2 : ∑ z ∈ Aev, (Nz z * tensorPow ρ T).trace.re - ∑ z ∈ Aev, (Nz z * tensorPow σ T).trace.re
        = ((EA * (tensorPow ρ T - tensorPow σ T)).trace).re := by
      rw [hEA, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [h2]
    exact (Complex.abs_re_le_norm _).trans (h.trans (tensor_hybrid s ρ σ hρ hσ hs T))

end DimFreeShadow
end
theorem solution : type_of% @DimFreeShadow.chk_lemma_5_3 := @DimFreeShadow.chk_lemma_5_3
