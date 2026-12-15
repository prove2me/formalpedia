-- Prove2me | solution 1 for HarrowNielsenRobust.property_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:04:01.287046+00:00
-- url     : https://prove2.me/submissions/15b31cf1-c96d-4693-b138-02b76cd0fde7

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness
import Definitions.hex_9c.hex_be.Def_HarrowNielsenRobust_Gates

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

lemma isSeparableOp_of_fintype {a b ι : Type*} [Fintype a] [Fintype b] [Fintype ι]
    (E : MatrixMap (a × b) (a × b) ℂ) (K : ι → Matrix a a ℂ) (L : ι → Matrix b b ℂ)
    (h : ∀ X, E X = ∑ i, (K i ⊗ₖ L i) * X * (K i ⊗ₖ L i)ᴴ) : IsSeparableOp E := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => K (e.symm j), fun j => L (e.symm j), fun X => ?_⟩
  rw [h X]
  exact (Equiv.sum_comp e.symm (fun i => (K i ⊗ₖ L i) * X * (K i ⊗ₖ L i)ᴴ)).symm

lemma tensorC_eq_sum {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] {m : ℕ} (v : Fin m → c → ℂ) (X : Matrix (a × b) (a × b) ℂ) :
    tensorC X (∑ w, vecMulVec (v w) (star (v w))) =
      ∑ w, ((1 : Matrix a a ℂ) ⊗ₖ (Matrix.of fun (p : b × c) (y : b) =>
          if p.1 = y then v w p.2 else 0)) * X *
        ((1 : Matrix a a ℂ) ⊗ₖ (Matrix.of fun (p : b × c) (y : b) =>
          if p.1 = y then v w p.2 else 0))ᴴ := by
  ext p q
  simp [tensorC, Matrix.sum_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, vecMulVec_apply, Finset.mul_sum]
  simp only [apply_ite (starRingEnd ℂ), map_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma ptraceC_eq_sum {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] (Y : Matrix (a × (b × c)) (a × (b × c)) ℂ) :
    ptraceC Y = ∑ z, ((1 : Matrix a a ℂ) ⊗ₖ (Matrix.of fun (y : b) (p : b × c) =>
          if p = (y, z) then (1 : ℂ) else 0)) * Y *
        ((1 : Matrix a a ℂ) ⊗ₖ (Matrix.of fun (y : b) (p : b × c) =>
          if p = (y, z) then (1 : ℂ) else 0))ᴴ := by
  ext p q
  simp [ptraceC, Matrix.sum_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  simp [apply_ite (starRingEnd ℂ), ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma isSeparableOp_reduceMap {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c]
    (G : MatrixMap (a × (b × c)) (a × (b × c)) ℂ) (hG : IsSeparableOp G)
    (σ : Matrix c c ℂ) (hσ : σ.PosSemidef) : IsSeparableOp (reduceMap G σ) := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hσ
  obtain ⟨N, K, L, hKL⟩ := hG
  let J : Fin m → Matrix (b × c) b ℂ := fun w =>
    Matrix.of fun (p : b × c) (y : b) => if p.1 = y then v w p.2 else 0
  let P : c → Matrix b (b × c) ℂ := fun z =>
    Matrix.of fun (y : b) (p : b × c) => if p = (y, z) then (1 : ℂ) else 0
  refine isSeparableOp_of_fintype (ι := c × Fin N × Fin m) _ (fun i => K i.2.1)
    (fun i => P i.1 * L i.2.1 * J i.2.2) fun X => ?_
  have hk : ∀ z j w, K j ⊗ₖ (P z * L j * J w) =
      ((1 : Matrix a a ℂ) ⊗ₖ P z) * (K j ⊗ₖ L j) * ((1 : Matrix a a ℂ) ⊗ₖ J w) := by
    intro z j w
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  show ptraceC (G (tensorC X σ)) = _
  rw [hv, tensorC_eq_sum, hKL, ptraceC_eq_sum]
  simp only [Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun w _ => ?_
  rw [hk]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rfl

lemma reduceMap_add_smul {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    (F D : MatrixMap (a × (b × c)) (a × (b × c)) ℂ) (σ : Matrix c c ℂ) (t : ℂ) :
    reduceMap (F + t • D) σ = reduceMap F σ + t • reduceMap D σ := by
  refine LinearMap.ext fun X => ?_
  ext p q
  simp [reduceMap, ptraceC, Finset.sum_add_distrib, Finset.mul_sum]

lemma reduceMap_depol {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Nonempty c] (σ : Matrix c c ℂ) (hσ : σ.trace = 1) :
    reduceMap (depol (a × (b × c))) σ = depol (a × b) := by
  refine LinearMap.ext fun X => ?_
  have htr : (tensorC X σ).trace = X.trace := by
    simp only [Matrix.trace, Matrix.diag, tensorC, Matrix.of_apply, Fintype.sum_prod_type]
    rw [← mul_one (∑ x, ∑ y, X (x, y) (x, y)), ← hσ]
    simp [Matrix.trace, Finset.sum_mul, Finset.mul_sum]
    exact ((Finset.sum_comm).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)).symm
  have hc : (Fintype.card c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext p q
  simp only [reduceMap, depol, LinearMap.coe_mk, AddHom.coe_mk, ptraceC, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, htr, Matrix.one_apply, Fintype.card_prod]
  by_cases h : p = q
  · subst h
    simp [Finset.card_univ]
    field_simp
  · have h' : ∀ z : c, ¬ ((p.1, (p.2, z)) = (q.1, (q.2, z))) := fun z hz =>
      h (Prod.ext (Prod.mk.inj hz).1 (Prod.mk.inj (Prod.mk.inj hz).2).1)
    simp [h, h']

theorem property_6' {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Nonempty a] [Nonempty b] [Nonempty c]
    (F : MatrixMap (a × (b × c)) (a × (b × c)) ℂ)
    (σ : Matrix c c ℂ) (hσ : IsDensity σ) :
    randomRob (reduceMap F σ) ≤ randomRob F := by
  unfold randomRob relRob
  refine le_iInf₂ fun t ht => iInf₂_le t ?_
  have h := isSeparableOp_reduceMap _ ht σ hσ.1
  rwa [reduceMap_add_smul, reduceMap_depol σ hσ.2] at h

end HarrowNielsenRobust

theorem solution {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Nonempty a] [Nonempty b] [Nonempty c]
    (F : MatrixMap (a × (b × c)) (a × (b × c)) ℂ) (_hF : HarrowNielsenRobust.IsChannel F)
    (σ : Matrix c c ℂ) (hσ : HarrowNielsenRobust.IsDensity σ) :
    HarrowNielsenRobust.randomRob (HarrowNielsenRobust.reduceMap F σ) ≤
      HarrowNielsenRobust.randomRob F :=
  HarrowNielsenRobust.property_6' F σ hσ
