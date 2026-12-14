-- Prove2me | solution 1 for SimpleOmega94.laurent_lift_and_star
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T13:42:19.411227+00:00
-- url     : https://prove2.me/submissions/cd3b47f3-28eb-41e8-8a7d-d73d2ca035b9

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Theorems.hex_f9.hex_64.Thm_SimpleOmega94_laurent_poly_kron
import Theorems.hex_1f.hex_20.Thm_SimpleOmega94_laurent_ext_val
import Theorems.hex_ad.hex_3c.Thm_SimpleOmega94_valued_price_star
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Rat.Defs
import Mathlib.Order.WithBot
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

noncomputable section

open PiTensorProduct TensorProduct BigOperators Filter Topology
open scoped Classical

namespace SimpleOmega94.LaurentLift

/-! ## Section 0: Coordinate tensor algebra and restrictions -/

private def kronCoord {A : Type} [CommSemiring A] {k : ℕ} {n₁ n₂ : Fin k → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (∀ s, Fin (n₁ s * n₂ s)) → A :=
  fun idx =>
    c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
    c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)

private def kronPowCoord {A : Type} [CommSemiring A] {k : ℕ} {dims : Fin k → ℕ}
    (c : (∀ s, Fin (dims s)) → A) : ∀ m : ℕ, (∀ s, Fin (dims s ^ m)) → A :=
  Nat.rec (motive := fun m => (∀ s, Fin (dims s ^ m)) → A)
    (fun _ => 1) (fun _ ih => kronCoord ih c)

private def addCoord {A : Type} [Zero A] {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (∀ s, Fin (n₁ s + n₂ s)) → A :=
  fun idx =>
    if h1 : ∀ s, (idx s).1 < n₁ s then
      c₁ (fun s => ⟨(idx s).1, h1 s⟩)
    else if h2 : ∀ s, n₁ s ≤ (idx s).1 then
      c₂ (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩)
    else 0

private def diagCoord (A : Type) [Zero A] [One A] (d q : ℕ) : (∀ _ : Fin d, Fin q) → A :=
  fun idx => if ∀ s t : Fin d, idx s = idx t then 1 else 0

private def closeCoord {A : Type} [CommSemiring A] {d m : ℕ} {dims : Fin (d + m) → ℕ}
    (c : (∀ s : Fin (d + m), Fin (dims s)) → A)
    (ξ : ∀ r : Fin m, Fin (dims (Fin.natAdd d r)) → A) :
    (∀ i : Fin d, Fin (dims (Fin.castAdd m i))) → A :=
  fun idx_d =>
    ∑ idx_m : (∀ r : Fin m, Fin (dims (Fin.natAdd d r))),
      c (Fin.addCases (motive := fun s => Fin (dims s)) idx_d idx_m) *
      ∏ r : Fin m, ξ r (idx_m r)

private lemma kronPowCoord_zero {A : Type} [CommSemiring A] {k : ℕ} {dims : Fin k → ℕ}
    (c : (∀ s, Fin (dims s)) → A) :
    kronPowCoord c 0 = fun _ => 1 := rfl

private lemma kronPowCoord_succ {A : Type} [CommSemiring A] {k : ℕ} {dims : Fin k → ℕ}
    (c : (∀ s, Fin (dims s)) → A) (m : ℕ) :
    kronPowCoord c (m + 1) = kronCoord (kronPowCoord c m) c := rfl

private lemma map_kronCoord {A B : Type} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) {k : ℕ} {n₁ n₂ : Fin k → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (fun idx => f (kronCoord c₁ c₂ idx)) = kronCoord (fun idx => f (c₁ idx)) (fun idx => f (c₂ idx)) := by
  funext idx; simp [kronCoord, map_mul]

private lemma map_kronPowCoord {A B : Type} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) {k : ℕ} {dims : Fin k → ℕ}
    (c : (∀ s, Fin (dims s)) → A) (m : ℕ) :
    (fun idx => f (kronPowCoord c m idx)) = kronPowCoord (fun idx => f (c idx)) m := by
  induction m with
  | zero => funext idx; simp [kronPowCoord_zero]
  | succ m ih =>
    funext idx
    change f (kronCoord (kronPowCoord c m) c idx) =
      kronCoord (kronPowCoord (fun i => f (c i)) m) (fun i => f (c i)) idx
    simp only [kronCoord, map_mul]
    rw [← congrFun ih]

private lemma map_addCoord {A B : Type} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (fun idx => f (addCoord c₁ c₂ idx)) = addCoord (fun idx => f (c₁ idx)) (fun idx => f (c₂ idx)) := by
  funext idx
  simp only [addCoord]
  split_ifs <;> simp

private lemma kronCoord_ne_zero {A : Type} [CommRing A] [NoZeroDivisors A] {k : ℕ}
    {n₁ n₂ : Fin k → ℕ} {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A}
    (h₁ : ∃ idx, c₁ idx ≠ 0) (h₂ : ∃ idx, c₂ idx ≠ 0) :
    ∃ idx, kronCoord c₁ c₂ idx ≠ 0 := by
  obtain ⟨i₁, hi₁⟩ := h₁
  obtain ⟨i₂, hi₂⟩ := h₂
  refine ⟨fun s => finProdFinEquiv (i₁ s, i₂ s), ?_⟩
  simp [kronCoord, mul_ne_zero hi₁ hi₂]

private lemma kronPowCoord_ne_zero {A : Type} [CommRing A] [NoZeroDivisors A] [Nontrivial A]
    {k : ℕ} {dims : Fin k → ℕ} {c : (∀ s, Fin (dims s)) → A}
    (hc : ∃ idx, c idx ≠ 0) (m : ℕ) :
    ∃ idx, kronPowCoord c m idx ≠ 0 := by
  induction m with
  | zero => exact ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, one_ne_zero⟩
  | succ m ih => exact kronCoord_ne_zero ih hc

/-- Coordinate matrix restriction over a subset `S ⊆ A`. -/
private def CoordRestrictOver {A : Type} [CommSemiring A] (S : Set A) {d : ℕ}
    {n₁ n₂ : Fin d → ℕ} (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) : Prop :=
  ∃ M : ∀ s : Fin d, Fin (n₁ s) → Fin (n₂ s) → A,
    (∀ s i j, M s i j ∈ S) ∧
    ∀ idx₁, c₁ idx₁ = ∑ idx₂, c₂ idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)

private lemma coordRestrictOver_refl {A : Type} [CommSemiring A] {S : Set A}
    (h0 : (0 : A) ∈ S) (h1 : (1 : A) ∈ S) {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → A) : CoordRestrictOver S c c := by
  refine ⟨fun s i j => if i = j then 1 else 0, fun s i j => by dsimp only; split_ifs <;> assumption,
    fun idx₁ => ?_⟩
  rw [Finset.sum_eq_single idx₁]
  · simp
  · intro idx₂ _ hne
    have : ∃ s, idx₁ s ≠ idx₂ s := by
      by_contra h; push Not at h; exact hne (funext h).symm
    obtain ⟨s₀, hs₀⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma coordRestrictOver_trans {A : Type} [CommSemiring A] {S : Set A}
    (h0 : (0 : A) ∈ S) (hadd : ∀ a b, a ∈ S → b ∈ S → a + b ∈ S)
    (hmul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S) {d : ℕ} {n₁ n₂ n₃ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A} {c₃ : (∀ s, Fin (n₃ s)) → A}
    (h12 : CoordRestrictOver S c₁ c₂) (h23 : CoordRestrictOver S c₂ c₃) :
    CoordRestrictOver S c₁ c₃ := by
  obtain ⟨M₁, hM₁S, hM₁⟩ := h12
  obtain ⟨M₂, hM₂S, hM₂⟩ := h23
  refine ⟨fun s i k => ∑ j : Fin (n₂ s), M₁ s i j * M₂ s j k, ?_, fun idx₁ => ?_⟩
  · intro s i k
    exact Finset.sum_induction _ (· ∈ S) hadd h0 fun j _ => hmul _ _ (hM₁S s i j) (hM₂S s j k)
  · rw [hM₁ idx₁]
    simp_rw [hM₂, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx₃ _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => mul_comm _ _

private lemma coordRestrictOver_of_equiv {A : Type} [CommSemiring A] {S : Set A}
    (h0 : (0 : A) ∈ S) (h1 : (1 : A) ∈ S) {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (e : ∀ s : Fin d, Fin (n₁ s) ≃ Fin (n₂ s))
    (c₂ : (∀ s, Fin (n₂ s)) → A) :
    CoordRestrictOver S (fun idx₁ => c₂ (fun s => e s (idx₁ s))) c₂ := by
  refine ⟨fun s i j => if e s i = j then 1 else 0,
    fun s i j => by dsimp only; split_ifs <;> assumption, fun idx₁ => ?_⟩
  rw [Finset.sum_eq_single (fun s => e s (idx₁ s))]
  · simp
  · intro idx₂ _ hne
    have : ∃ s, e s (idx₁ s) ≠ idx₂ s := by
      by_contra h; push Not at h; exact hne (funext h).symm
    obtain ⟨s₀, hs₀⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma coordRestrictOver_kron {A : Type} [CommSemiring A] {S : Set A}
    (hmul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S) {d : ℕ} {n₁ n₂ m₁ m₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A}
    {d₁ : (∀ s, Fin (m₁ s)) → A} {d₂ : (∀ s, Fin (m₂ s)) → A}
    (hc : CoordRestrictOver S c₁ c₂) (hd : CoordRestrictOver S d₁ d₂) :
    CoordRestrictOver S (kronCoord c₁ d₁) (kronCoord c₂ d₂) := by
  obtain ⟨M, hMS, hM⟩ := hc
  obtain ⟨N, hNS, hN⟩ := hd
  refine ⟨fun s i j =>
    M s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
    N s (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2,
    fun s i j => hmul _ _ (hMS _ _ _) (hNS _ _ _), fun idx₁ => ?_⟩
  simp only [kronCoord, hM, hN, Finset.sum_mul, Finset.mul_sum]
  let eIdx : ((∀ s, Fin (n₂ s)) × (∀ s, Fin (m₂ s))) ≃ (∀ s, Fin (n₂ s * m₂ s)) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => finProdFinEquiv)
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Equiv.sum_comp eIdx]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [eIdx, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
    Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply,
    Finset.prod_mul_distrib]
  ring

private lemma tprod_basis_coord {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s : Fin d, Fin (n s)) → K) (idx : ∀ s : Fin d, Fin (n s)) :
    (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (coordTensor K n c).t) = c idx := by
  show (constantBaseRingEquiv (Fin d) K)
    (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
      (∑ j : ∀ s : Fin d, Fin (n s),
        c j • tprod K (s := finSpace K n) (fun s => Pi.single (j s) (1 : K)))) = c idx
  rw [map_sum, map_sum, Finset.sum_eq_single idx]
  · simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
      LinearMap.proj_apply, Pi.single_eq_same, Finset.prod_const_one, smul_eq_mul, mul_one]
  · intro j _ hji
    have hex : ∃ s : Fin d, j s ≠ idx s := by
      by_contra hall; push Not at hall; exact hji (funext hall)
    obtain ⟨s₀, hs₀⟩ := hex
    simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
      LinearMap.proj_apply, smul_eq_mul]
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [Pi.single_eq_of_ne (Ne.symm hs₀)]),
      mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma coordTensor_ext_t {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    {t₁ t₂ : PiTensorProduct K (finSpace K n)}
    (h : ∀ idx : ∀ s : Fin d, Fin (n s),
      (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t₁) =
      (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t₂)) :
    t₁ = t₂ := by
  let b : ∀ s : Fin d, Module.Basis (Fin (n s)) K (finSpace K n s) :=
    fun s => Pi.basisFun K (Fin (n s))
  let B := Basis.piTensorProduct b
  apply B.repr.injective
  ext idx
  have hcoord : ∀ t : PiTensorProduct K (finSpace K n),
      (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t) =
      B.repr t idx := by
    intro t
    have key : ((constantBaseRingEquiv (Fin d) K).toLinearMap ∘ₗ
        PiTensorProduct.map (fun s => LinearMap.proj (idx s))) = B.coord idx := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext; intro v
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
        PiTensorProduct.map_tprod, AlgEquiv.toLinearMap_apply, constantBaseRingEquiv_tprod,
        Module.Basis.coord_apply, LinearMap.proj_apply]
      have hb := (Basis.piTensorProduct_repr_tprod_apply b v idx).symm
      simp [b, B, Pi.basisFun_repr]
    simpa [Module.Basis.coord_apply] using LinearMap.congr_fun key t
  rw [← hcoord t₁, ← hcoord t₂, h idx]

private lemma coordTensor_eq_t {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (t : PiTensorProduct K (finSpace K n)) :
    t = (coordTensor K n (fun idx =>
      (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t))).t := by
  apply coordTensor_ext_t; intro idx; rw [tprod_basis_coord]

private lemma coordTensor_t_ne_zero_iff {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s : Fin d, Fin (n s)) → K) :
    (coordTensor K n c).t ≠ 0 ↔ ∃ idx, c idx ≠ 0 := by
  constructor
  · intro hne
    by_contra hall; push Not at hall; apply hne
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord, hall idx]
    show (0 : K) = (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (0 : PiTensorProduct K (finSpace K n)))
    rw [map_zero, map_zero]
  · rintro ⟨idx, hidx⟩ h0
    have := tprod_basis_coord c idx
    have h0' : (coordTensor K n c).t = (0 : PiTensorProduct K (finSpace K n)) := h0
    rw [h0', map_zero, map_zero] at this
    exact hidx this.symm

private lemma coordTensor_restrict_iff {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K) :
    MME.TensorObj.Restrict (coordTensor K n₁ c₁) (coordTensor K n₂ c₂) ↔
      CoordRestrictOver Set.univ c₁ c₂ := by
  constructor
  · rintro ⟨g, hg⟩
    let g' : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s := g
    refine ⟨fun s i j => g' s (Pi.single j (1 : K)) i, fun _ _ _ => trivial, fun idx₁ => ?_⟩
    have hL := tprod_basis_coord c₁ idx₁
    rw [← hg] at hL
    have hL' : (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx₁ s))
          (PiTensorProduct.map g'
            (∑ idx₂ : ∀ s : Fin d, Fin (n₂ s),
              c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K))))) = c₁ idx₁ := hL
    rw [← hL', map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
      LinearMap.proj_apply, smul_eq_mul]
  · rintro ⟨M, _, hM⟩
    let g : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s := fun s =>
      { toFun := fun v i => ∑ j : Fin (n₂ s), M s i j * v j
        map_add' := fun u v => by ext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a v => by ext i; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring }
    refine ⟨g, ?_⟩
    apply coordTensor_ext_t; intro idx₁
    rw [tprod_basis_coord, hM idx₁]
    change (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx₁ s))
        (PiTensorProduct.map g
          (∑ idx₂ : ∀ s : Fin d, Fin (n₂ s),
            c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K))))) = _
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
      LinearMap.proj_apply, smul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (idx₂ s)]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma exists_iso_coordTensor {K : Type} [Field K] {d : ℕ} (X : MME.TensorObj K d) :
    ∃ (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K),
      MME.TensorObj.Isomorphic X (coordTensor K n c) := by
  let _ := X.acg; let _ := X.mod; let _ := X.fin
  let n : Fin d → ℕ := fun s => Module.finrank K (X.V s)
  let b : ∀ s : Fin d, Module.Basis (Fin (n s)) K (X.V s) := fun s => Module.finBasis K (X.V s)
  let e : ∀ s : Fin d, X.V s ≃ₗ[K] finSpace K n s := fun s => (b s).equivFun
  let t' : PiTensorProduct K (finSpace K n) := PiTensorProduct.map (fun s => (e s).toLinearMap) X.t
  let c : (∀ s : Fin d, Fin (n s)) → K := fun idx =>
    (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t')
  have ht' : t' = (coordTensor K n c).t := coordTensor_eq_t t'
  refine ⟨n, c, ⟨fun s => (e s).symm.toLinearMap, ?_⟩, ⟨fun s => (e s).toLinearMap, ?_⟩⟩
  · show PiTensorProduct.map (fun s => (e s).symm.toLinearMap) (coordTensor K n c).t = X.t
    rw [← ht']
    dsimp only [t']
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    have hid : (fun s => (e s).symm.toLinearMap ∘ₗ (e s).toLinearMap) =
        (fun s => (LinearMap.id : X.V s →ₗ[K] X.V s)) := by funext s; ext v; simp
    rw [hid, PiTensorProduct.map_id]; rfl
  · exact ht'

private lemma coordTensor_kron_iso {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K) :
    MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
      (coordTensor K (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂)) := by
  let fwd : ∀ s : Fin d,
      finSpace K (fun s => n₁ s * n₂ s) s →ₗ[K] (finSpace K n₁ s ⊗[K] finSpace K n₂ s) := fun s =>
    { toFun := fun v => ∑ p : Fin (n₁ s) × Fin (n₂ s),
        v (finProdFinEquiv p) • (Pi.single p.1 (1 : K) ⊗ₜ[K] Pi.single p.2 (1 : K))
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by simp [Finset.smul_sum, smul_smul] }
  let bwd : ∀ s : Fin d,
      (finSpace K n₁ s ⊗[K] finSpace K n₂ s) →ₗ[K] finSpace K (fun s => n₁ s * n₂ s) s := fun s =>
    TensorProduct.lift
      { toFun := fun u =>
          { toFun := fun v r => u (finProdFinEquiv.symm r).1 * v (finProdFinEquiv.symm r).2
            map_add' := fun v₁ v₂ => by ext r; simp [mul_add]
            map_smul' := fun a v => by ext r; simp; ring }
        map_add' := fun u₁ u₂ => by ext v r; simp [add_mul]
        map_smul' := fun a u => by ext v r; simp; ring }
  have hfwd_single : ∀ (s : Fin d) (r : Fin (n₁ s * n₂ s)),
      fwd s (Pi.single r (1 : K)) =
        Pi.single (finProdFinEquiv.symm r).1 (1 : K) ⊗ₜ[K]
        Pi.single (finProdFinEquiv.symm r).2 (1 : K) := by
    intro s r
    simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (finProdFinEquiv.symm r)]
    · rw [Equiv.apply_symm_apply, Pi.single_eq_same, one_smul]
    · intro p _ hp
      have hne : finProdFinEquiv p ≠ r := fun h => hp (by rw [← h, Equiv.symm_apply_apply])
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbwd_single : ∀ (s : Fin d) (a : Fin (n₁ s)) (b : Fin (n₂ s)),
      bwd s (Pi.single a (1 : K) ⊗ₜ[K] Pi.single b (1 : K)) =
        Pi.single (finProdFinEquiv (a, b)) (1 : K) := by
    intro s a b; ext r
    simp only [bwd, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
    by_cases hr : r = finProdFinEquiv (a, b)
    · subst hr; simp
    · have hne : finProdFinEquiv.symm r ≠ (a, b) := fun hp => hr (by rw [← hp, Equiv.apply_symm_apply])
      rw [if_neg hr]
      by_cases h1 : (finProdFinEquiv.symm r).1 = a
      · have h2 : (finProdFinEquiv.symm r).2 ≠ b := fun h2 => hne (Prod.ext h1 h2)
        rw [if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  have hinter : ∀ (v₁ : ∀ s, finSpace K n₁ s) (v₂ : ∀ s, finSpace K n₂ s),
      MME.interchange (tprod K v₁) (tprod K v₂) = tprod K (fun s => v₁ s ⊗ₜ[K] v₂ s) := by
    intro v₁ v₂
    show (MME.interchange (tprod K v₁)) (tprod K v₂) = _
    unfold MME.interchange; rw [PiTensorProduct.lift.tprod]
    show (PiTensorProduct.lift (MME.interchangeInner v₁)) (tprod K v₂) = _
    rw [PiTensorProduct.lift.tprod]; rfl
  let eIdx : (∀ s, Fin (n₁ s) × Fin (n₂ s)) ≃ (∀ s, Fin (n₁ s * n₂ s)) :=
    Equiv.piCongrRight fun _ => finProdFinEquiv
  let eSplit : (∀ s, Fin (n₁ s)) × (∀ s, Fin (n₂ s)) ≃ (∀ s, Fin (n₁ s) × Fin (n₂ s)) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm
  constructor
  · refine ⟨fwd, ?_⟩
    show PiTensorProduct.map fwd (coordTensor K (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂)).t =
      MME.interchange (coordTensor K n₁ c₁).t (coordTensor K n₂ c₂).t
    change PiTensorProduct.map fwd
      (∑ idx : ∀ s, Fin (n₁ s * n₂ s), kronCoord c₁ c₂ idx • PiTensorProduct.tprod K _) =
      MME.interchange (∑ i₁, c₁ i₁ • PiTensorProduct.tprod K _) (∑ i₂, c₂ i₂ • PiTensorProduct.tprod K _)
    rw [map_sum, map_sum]
    simp only [LinearMap.sum_apply, map_sum, map_smul, LinearMap.smul_apply,
      PiTensorProduct.map_tprod, hfwd_single, hinter, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (f := fun i₂ i₁ => _), ← Fintype.sum_prod_type',
      ← Equiv.sum_comp (eSplit.trans eIdx)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [kronCoord, eSplit, eIdx, Equiv.arrowProdEquivProdArrow, mul_comm]
  · refine ⟨bwd, ?_⟩
    show PiTensorProduct.map bwd (MME.interchange (coordTensor K n₁ c₁).t (coordTensor K n₂ c₂).t) =
      (coordTensor K (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂)).t
    change PiTensorProduct.map bwd
      (MME.interchange (∑ i₁, c₁ i₁ • PiTensorProduct.tprod K _) (∑ i₂, c₂ i₂ • PiTensorProduct.tprod K _)) =
      ∑ idx : ∀ s, Fin (n₁ s * n₂ s), kronCoord c₁ c₂ idx • PiTensorProduct.tprod K _
    rw [map_sum]
    simp only [LinearMap.sum_apply, map_sum, map_smul, LinearMap.smul_apply,
      hinter, PiTensorProduct.map_tprod, hbwd_single, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Equiv.sum_comp (eSplit.trans eIdx)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [kronCoord, eSplit, eIdx, Equiv.arrowProdEquivProdArrow, mul_comm]

private lemma coordTensor_add_iso {K : Type} [Field K] {d : ℕ} (h0d : 0 < d)
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K) :
    MME.TensorObj.Isomorphic
      (MME.TensorObj.add (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
      (coordTensor K (fun s => n₁ s + n₂ s) (addCoord c₁ c₂)) := by
  let fwd : ∀ s : Fin d,
      finSpace K (fun s => n₁ s + n₂ s) s →ₗ[K] (finSpace K n₁ s × finSpace K n₂ s) := fun s =>
    { toFun := fun v => (fun i => v ⟨i.1, Nat.lt_add_right _ i.2⟩,
                         fun j => v ⟨n₁ s + j.1, Nat.add_lt_add_left j.2 _⟩)
      map_add' := fun u v => by ext <;> rfl
      map_smul' := fun a v => by ext <;> rfl }
  let bwd : ∀ s : Fin d,
      (finSpace K n₁ s × finSpace K n₂ s) →ₗ[K] finSpace K (fun s => n₁ s + n₂ s) s := fun s =>
    { toFun := fun p k =>
        if h : k.1 < n₁ s then p.1 ⟨k.1, h⟩
        else p.2 ⟨k.1 - n₁ s, by have hk : k.1 < n₁ s + n₂ s := k.2; omega⟩
      map_add' := fun p q => by ext k; dsimp; split_ifs <;> rfl
      map_smul' := fun a p => by ext k; dsimp; split_ifs <;> rfl }
  have hbwd_eq : PiTensorProduct.map bwd (MME.TensorObj.add (coordTensor K n₁ c₁) (coordTensor K n₂ c₂)).t =
      (coordTensor K (fun s => n₁ s + n₂ s) (addCoord c₁ c₂)).t := by
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord]
    let t1 : PiTensorProduct K (fun s => finSpace K n₁ s × finSpace K n₂ s) :=
      PiTensorProduct.map (fun s => LinearMap.inl K (finSpace K n₁ s) (finSpace K n₂ s)) (coordTensor K n₁ c₁).t
    let t2 : PiTensorProduct K (fun s => finSpace K n₁ s × finSpace K n₂ s) :=
      PiTensorProduct.map (fun s => LinearMap.inr K (finSpace K n₁ s) (finSpace K n₂ s)) (coordTensor K n₂ c₂).t
    change (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (PiTensorProduct.map bwd (t1 + t2))) = addCoord c₁ c₂ idx
    rw [map_add, map_add, map_add]
    have hL1 : (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (PiTensorProduct.map bwd t1)) =
        if h1 : ∀ s, (idx s).1 < n₁ s then c₁ (fun s => ⟨(idx s).1, h1 s⟩) else 0 := by
      change (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
          (PiTensorProduct.map bwd (PiTensorProduct.map (fun s => LinearMap.inl K _ _)
            (∑ j, c₁ j • tprod K (fun s => Pi.single (j s) (1 : K)))))) = _
      rw [map_sum, map_sum, map_sum, map_sum]
      by_cases h1 : ∀ s, (idx s).1 < n₁ s
      · rw [dif_pos h1, Finset.sum_eq_single (fun s => ⟨(idx s).1, h1 s⟩)]
        · simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
            LinearMap.proj_apply, smul_eq_mul, bwd, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.inl_apply, dif_pos (h1 _), Pi.single_eq_same, Finset.prod_const_one, mul_one]
        · intro j _ hj
          have hex : ∃ s, j s ≠ ⟨(idx s).1, h1 s⟩ := by
            by_contra hall; push Not at hall; exact hj (funext hall)
          obtain ⟨s₀, hs₀⟩ := hex
          simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
            LinearMap.proj_apply, smul_eq_mul, bwd, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.inl_apply]
          rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [h1 s₀, Pi.single_eq_of_ne (Ne.symm hs₀)]),
            mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg h1]
        push Not at h1; obtain ⟨s₀, hs₀⟩ := h1
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
          LinearMap.proj_apply, smul_eq_mul, bwd, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.inl_apply]
        have hlt : ¬ (idx s₀).1 < n₁ s₀ := not_lt.mpr hs₀
        rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hlt]), mul_zero]
    have hL2 : (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (PiTensorProduct.map bwd t2)) =
        if h2 : ∀ s, n₁ s ≤ (idx s).1 then
          c₂ (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩) else 0 := by
      change (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
          (PiTensorProduct.map bwd (PiTensorProduct.map (fun s => LinearMap.inr K _ _)
            (∑ j, c₂ j • tprod K (fun s => Pi.single (j s) (1 : K)))))) = _
      rw [map_sum, map_sum, map_sum, map_sum]
      by_cases h2 : ∀ s, n₁ s ≤ (idx s).1
      · rw [dif_pos h2, Finset.sum_eq_single (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩)]
        · simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
            LinearMap.proj_apply, smul_eq_mul, bwd, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.inr_apply]
          have : ∀ s, ¬ (idx s).1 < n₁ s := fun s => not_lt.mpr (h2 s)
          simp [this]
        · intro j _ hj
          have hex : ∃ s, j s ≠ ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩ := by
            by_contra hall; push Not at hall; exact hj (funext hall)
          obtain ⟨s₀, hs₀⟩ := hex
          simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
            LinearMap.proj_apply, smul_eq_mul, bwd, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.inr_apply]
          have hlt : ¬ (idx s₀).1 < n₁ s₀ := not_lt.mpr (h2 s₀)
          rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hlt, Pi.single_eq_of_ne (Ne.symm hs₀)]),
            mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg h2]
        push Not at h2; obtain ⟨s₀, hs₀⟩ := h2
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
          LinearMap.proj_apply, smul_eq_mul, bwd, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.inr_apply]
        rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]
    rw [hL1, hL2]
    dsimp only [addCoord]
    by_cases h1 : ∀ s, (idx s).1 < n₁ s
    · have h2 : ¬ ∀ s, n₁ s ≤ (idx s).1 := fun h2 =>
        absurd (h1 ⟨0, h0d⟩) (not_lt.mpr (h2 ⟨0, h0d⟩))
      simp [h1, h2]
    · by_cases h2 : ∀ s, n₁ s ≤ (idx s).1
      · simp [h1, h2]
      · simp [h1, h2]
  have hfwd_bwd : ∀ s, fwd s ∘ₗ bwd s = LinearMap.id := fun s => by
    apply LinearMap.ext; rintro ⟨p1, p2⟩
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp [fwd, bwd]
    · simp [fwd, bwd]
  constructor
  · refine ⟨fwd, ?_⟩
    let X := (MME.TensorObj.add (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
    change PiTensorProduct.map fwd (coordTensor K (fun s => n₁ s + n₂ s) (addCoord c₁ c₂)).t = X.t
    have hbwd' : PiTensorProduct.map bwd X.t =
        (coordTensor K (fun s => n₁ s + n₂ s) (addCoord c₁ c₂)).t := hbwd_eq
    rw [← hbwd']
    have hcomp := LinearMap.congr_fun (PiTensorProduct.map_comp fwd bwd).symm X.t
    have hid : (fun s => fwd s ∘ₗ bwd s) = fun s => LinearMap.id := funext hfwd_bwd
    exact hcomp.trans (by rw [hid, PiTensorProduct.map_id]; rfl)
  · exact ⟨bwd, hbwd_eq⟩

private lemma diagObj_eq_coordTensor {K : Type} [Field K] {d : ℕ} (h0d : 0 < d) (q : ℕ) :
    MME.TensorObj.Isomorphic (MME.TensorObj.diagObj K d q)
      (coordTensor K (fun _ => q) (diagCoord K d q)) := by
  let s₀ : Fin d := ⟨0, h0d⟩
  have ht_eq : (MME.TensorObj.diagObj K d q).t =
      (coordTensor K (fun _ => q) (diagCoord K d q)).t := by
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord]
    show (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (∑ k : Fin q, tprod K (s := fun _ : Fin d => Fin q → K) (fun _ => Pi.single k (1 : K)))) = _
    rw [map_sum, map_sum]
    dsimp only [diagCoord]
    by_cases hall : ∀ s t : Fin d, idx s = idx t
    · rw [if_pos hall, Finset.sum_eq_single (idx s₀)]
      · simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
        refine Finset.prod_eq_one fun s _ => ?_
        rw [hall s s₀, Pi.single_eq_same]
      · intro k _ hk
        simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [Pi.single_eq_of_ne (Ne.symm hk)])
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hall]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
      have hex : ∃ s : Fin d, idx s ≠ k := by
        by_contra h; push Not at h; exact hall fun s t => (h s).trans (h t).symm
      obtain ⟨s, hs⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [Pi.single_eq_of_ne hs])
  refine ⟨⟨fun _ => LinearMap.id, ?_⟩, ⟨fun _ => LinearMap.id, ?_⟩⟩
  · show PiTensorProduct.map (fun _ => LinearMap.id) _ = _; rw [PiTensorProduct.map_id]; exact ht_eq.symm
  · show PiTensorProduct.map (fun _ => LinearMap.id) _ = _; rw [PiTensorProduct.map_id]; exact ht_eq

private lemma oneObj_iso_coordTensor {K : Type} [Field K] {d : ℕ} (h0d : 0 < d) :
    MME.TensorObj.Isomorphic (MME.TensorObj.oneObj : MME.TensorObj K d)
      (coordTensor K (fun _ => 1) (fun _ => (1 : K))) := by
  have h1 : MME.TensorObj.Isomorphic (MME.TensorObj.oneObj : MME.TensorObj K d)
      (MME.TensorObj.diagObj K d 1) := by
    have : MME.TensorQ.toQ (MME.TensorObj.oneObj : MME.TensorObj K d) =
        MME.TensorQ.toQ (MME.TensorObj.diagObj K d 1) := by
      rw [← MME.TensorQ.toQ_one]; show (1 : MME.TensorQ K d) = ((1 : ℕ) : MME.TensorQ K d); simp
    exact MME.TensorQ.toQ_eq_iff.mp this
  refine MME.TensorObj.Isomorphic.trans h1 ?_
  have h2 := diagObj_eq_coordTensor (K := K) h0d 1
  have hdiag : diagCoord K d 1 = fun _ => (1 : K) := by
    funext idx; simp only [diagCoord]; rw [if_pos (fun s t => Subsingleton.elim _ _)]
  rwa [hdiag] at h2

private lemma kronPow_iso_kronPowCoord {K : Type} [Field K] {d : ℕ} (h0d : 0 < d)
    {n : Fin d → ℕ} (c : (∀ s : Fin d, Fin (n s)) → K) (m : ℕ) :
    MME.TensorObj.Isomorphic (kronPow (coordTensor K n c) m)
      (coordTensor K (fun s => n s ^ m) (kronPowCoord c m)) := by
  induction m with
  | zero => exact oneObj_iso_coordTensor h0d
  | succ m ih =>
    show MME.TensorObj.Isomorphic (MME.TensorObj.kron (kronPow (coordTensor K n c) m) (coordTensor K n c))
      (coordTensor K (fun s => n s ^ m * n s) (kronCoord (kronPowCoord c m) c))
    have hk : MME.TensorObj.Isomorphic
        (MME.TensorObj.kron (kronPow (coordTensor K n c) m) (coordTensor K n c))
        (MME.TensorObj.kron (coordTensor K (fun s => n s ^ m) (kronPowCoord c m)) (coordTensor K n c)) := by
      rw [← MME.TensorQ.toQ_eq_iff, ← MME.TensorQ.toQ_mul, ← MME.TensorQ.toQ_mul,
        MME.TensorQ.toQ_eq_iff.mpr ih]
    exact MME.TensorObj.Isomorphic.trans hk (coordTensor_kron_iso (kronPowCoord c m) c)

private lemma coordTensor_smul_iso {K : Type} [Field K] {d : ℕ} (h0d : 0 < d)
    {n : Fin d → ℕ} (a : K) (ha : a ≠ 0) (c : (∀ s, Fin (n s)) → K) :
    MME.TensorObj.Isomorphic (coordTensor K n (fun idx => a * c idx)) (coordTensor K n c) := by
  let s₀ : Fin d := ⟨0, h0d⟩
  have hfwd : CoordRestrictOver Set.univ (fun idx => a * c idx) c := by
    refine ⟨fun s i j => if i = j then (if s = s₀ then a else 1) else 0,
      fun _ _ _ => trivial, fun idx₁ => ?_⟩
    rw [Finset.sum_eq_single idx₁]
    · simp only [↓reduceIte, Finset.prod_ite_eq', Finset.mem_univ, mul_comm]
    · intro idx₂ _ hne
      have : ∃ s, idx₁ s ≠ idx₂ s := by by_contra h; push Not at h; exact hne (funext h).symm
      obtain ⟨s, hs⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbwd : CoordRestrictOver Set.univ c (fun idx => a * c idx) := by
    refine ⟨fun s i j => if i = j then (if s = s₀ then a⁻¹ else 1) else 0,
      fun _ _ _ => trivial, fun idx₁ => ?_⟩
    rw [Finset.sum_eq_single idx₁]
    · simp only [↓reduceIte, Finset.prod_ite_eq', Finset.mem_univ]
      rw [mul_comm (a * c idx₁), ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    · intro idx₂ _ hne
      have : ∃ s, idx₁ s ≠ idx₂ s := by by_contra h; push Not at h; exact hne (funext h).symm
      obtain ⟨s, hs⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨(coordTensor_restrict_iff _ _).mpr hfwd, (coordTensor_restrict_iff _ _).mpr hbwd⟩

private lemma coordTensor_restrict_diag_prod {A : Type} [CommSemiring A] (S : Set A)
    (h0 : (0 : A) ∈ S) (h1 : (1 : A) ∈ S) {d : ℕ} (h0d : 0 < d) {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → A) (hcS : ∀ idx, c idx ∈ S) :
    CoordRestrictOver S c (diagCoord A d (∏ s : Fin d, n s)) := by
  let s₀ : Fin d := ⟨0, h0d⟩
  let e : (∀ s : Fin d, Fin (n s)) ≃ Fin (∏ s : Fin d, n s) :=
    (Fintype.equivFin (∀ s : Fin d, Fin (n s))).trans
      (finCongr (by simp [Fintype.card_pi]))
  refine ⟨fun s i j =>
      if (e.symm j) s = i then (if s = s₀ then c (e.symm j) else 1) else 0,
    fun s i j => by dsimp only; split_ifs; exact hcS _; exact h1; exact h0, fun idx₁ => ?_⟩
  rw [Finset.sum_eq_single (fun _ => e idx₁)]
  · simp [diagCoord]
  · intro idx₂ _ hne
    dsimp only [diagCoord]
    by_cases hall : ∀ s t : Fin d, idx₂ s = idx₂ t
    · rw [if_pos hall, one_mul]
      let q := idx₂ s₀
      have hq : e.symm q ≠ idx₁ := by
        intro heq
        apply hne; funext s
        rw [hall s s₀, ← heq, Equiv.apply_symm_apply]
      have hex : ∃ s, (e.symm q) s ≠ idx₁ s := by
        by_contra h; push Not at h; exact hq (funext h)
      obtain ⟨s, hs⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hall s s₀, if_neg hs])
    · rw [if_neg hall, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h


/-! ## Section 1: Unpacking `laurent_ext_val` and `laurent_poly_kron` -/

section ExtValWrappers

private abbrev FieldE (F U_idx : Type) [Field F] := FractionRing (MvPolynomial U_idx F)
private abbrev RingR (F U_idx : Type) [Field F] := AddMonoidAlgebra (FieldE F U_idx) ℚ
private abbrev FieldK (F U_idx : Type) [Field F] := FractionRing (RingR F U_idx)

private lemma algebraMap_fieldE_ringR {F U_idx : Type} [Field F] (e : FieldE F U_idx) :
    algebraMap (FieldE F U_idx) (RingR F U_idx) e = AddMonoidAlgebra.single 0 e := rfl

private def valR {F U_idx : Type} [Field F] (a : RingR F U_idx) : WithTop ℚ :=
  a.coeff.support.min

private lemma valR_zero {F U_idx : Type} [Field F] :
    valR (0 : RingR F U_idx) = ⊤ := by
  simp [valR]

private lemma valR_eq_min' {F U_idx : Type} [Field F] {a : RingR F U_idx} (ha : a ≠ 0) :
    valR a = ↑(a.coeff.support.min' (Finsupp.support_nonempty_iff.mpr
      (fun h => ha (AddMonoidAlgebra.coeff_injective (by simpa using h))))) :=
  (Finset.coe_min' (s := a.coeff.support) _).symm

private lemma valR_single {F U_idx : Type} [Field F] (q : ℚ) {e : FieldE F U_idx} (he : e ≠ 0) :
    valR (AddMonoidAlgebra.single q e : RingR F U_idx) = ↑q := by
  simp [valR, AddMonoidAlgebra.coeff_single, Finsupp.support_single (hb := he)]

private lemma valR_eq_coe_of_ne_zero {F U_idx : Type} [Field F] {g : RingR F U_idx} (hg : g ≠ 0) :
    ∃ q : ℚ, valR g = ↑q := by
  have hne : g.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => hg (AddMonoidAlgebra.coeff_injective (by simp [h]))
  exact ⟨g.coeff.support.min' hne, valR_eq_min' hg⟩

variable {F : Type} [Field F] [Infinite F] {U_idx : Type}
variable {d : ℕ} {hd : 1 < d} (H : ScalePrice F d hd)

private def scalePriceE : ScalePrice (FieldE F U_idx) d hd :=
  (SimpleOmega94.laurent_ext_val F U_idx hd H).choose

private def valK : FieldK F U_idx → WithTop ℚ :=
  (SimpleOmega94.laurent_ext_val F U_idx hd H).choose_spec.choose

private def sigmaE : Equiv.Perm U_idx → (FieldE F U_idx ≃+* FieldE F U_idx) :=
  (SimpleOmega94.laurent_ext_val F U_idx hd H).choose_spec.choose_spec.choose

private def sigmaR : Equiv.Perm U_idx → (RingR F U_idx ≃+* RingR F U_idx) :=
  (SimpleOmega94.laurent_ext_val F U_idx hd H).choose_spec.choose_spec.choose_spec.choose

private def sigmaK : Equiv.Perm U_idx → (FieldK F U_idx ≃+* FieldK F U_idx) :=
  (SimpleOmega94.laurent_ext_val F U_idx hd H).choose_spec.choose_spec.choose_spec.choose_spec.choose

private abbrev extValSpec {F : Type} [Field F] [Infinite F] {U_idx : Type}
    {d : ℕ} {hd : 1 < d} (H : ScalePrice F d hd) :=
  (SimpleOmega94.laurent_ext_val F U_idx hd H).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

private lemma scalePriceE_scale : (scalePriceE (U_idx := U_idx) H).scale = H.scale :=
  (extValSpec (U_idx := U_idx) H).1.1

private lemma scalePriceE_eval_F {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → F}
    (hc : ∃ idx, c idx ≠ 0) :
    Price.eval (some (scalePriceE (U_idx := U_idx) H))
      (coordTensor (FieldE F U_idx) n (fun idx => algebraMap F (FieldE F U_idx) (c idx))) =
      Price.eval (some H) (coordTensor F n c) :=
  (extValSpec (U_idx := U_idx) H).1.2.1 n c hc

private lemma scalePriceE_eval_poly {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → MvPolynomial U_idx F}
    (hc : ∃ idx, c idx ≠ 0) :
    Price.eval (some (scalePriceE (U_idx := U_idx) H))
      (coordTensor (FieldE F U_idx) n (fun idx => algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (c idx))) =
      sSup { r : ℝ | ∃ a : U_idx → F,
        (∃ idx, MvPolynomial.eval a (c idx) ≠ 0) ∧
        r = Price.eval (some H) (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) } :=
  (extValSpec (U_idx := U_idx) H).1.2.2.1 n c hc

private lemma scalePriceE_sigmaE (π : Equiv.Perm U_idx) {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → FieldE F U_idx) :
    (scalePriceE (U_idx := U_idx) H).point
      (MME.TensorQ.toQ (coordTensor (FieldE F U_idx) n (fun idx => sigmaE H π (c idx)))) =
      (scalePriceE (U_idx := U_idx) H).point (MME.TensorQ.toQ (coordTensor (FieldE F U_idx) n c)) :=
  (extValSpec (U_idx := U_idx) H).1.2.2.2 π n c

private lemma valK_zero : valK (U_idx := U_idx) H 0 = ⊤ :=
  (extValSpec (U_idx := U_idx) H).2.1.1

private lemma valK_eq_top_iff (x : FieldK F U_idx) : valK H x = ⊤ ↔ x = 0 :=
  (extValSpec (U_idx := U_idx) H).2.1.2.1 x

private lemma valK_algebraMap (a : RingR F U_idx) :
    valK H (algebraMap (RingR F U_idx) (FieldK F U_idx) a) = valR a :=
  (extValSpec (U_idx := U_idx) H).2.1.2.2.1 a

private lemma valK_mul (x y : FieldK F U_idx) : valK H (x * y) = valK H x + valK H y :=
  (extValSpec (U_idx := U_idx) H).2.1.2.2.2.1 x y

private lemma valK_add (x y : FieldK F U_idx) : min (valK H x) (valK H y) ≤ valK H (x + y) :=
  (extValSpec (U_idx := U_idx) H).2.1.2.2.2.2.1 x y

private lemma valK_neg (x : FieldK F U_idx) : valK H (-x) = valK H x :=
  (extValSpec (U_idx := U_idx) H).2.1.2.2.2.2.2.1 x

private lemma valK_tPow (q : ℚ) :
    valK H (algebraMap (RingR F U_idx) (FieldK F U_idx) (AddMonoidAlgebra.single q (1 : FieldE F U_idx))) = ↑q :=
  (extValSpec (U_idx := U_idx) H).2.1.2.2.2.2.2.2.1 q

private lemma valK_fieldE (e : FieldE F U_idx) (he : e ≠ 0) :
    valK H (algebraMap (FieldE F U_idx) (FieldK F U_idx) e) = 0 :=
  (extValSpec (U_idx := U_idx) H).2.1.2.2.2.2.2.2.2.1 e he

private lemma valK_varU (u : U_idx) :
    valK H (algebraMap (FieldE F U_idx) (FieldK F U_idx)
      (algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (MvPolynomial.X u))) = 0 :=
  (extValSpec (U_idx := U_idx) H).2.1.2.2.2.2.2.2.2.2 u

private lemma sigmaK_base (π : Equiv.Perm U_idx) (a : F) :
    sigmaK H π (algebraMap F (FieldK F U_idx) a) = algebraMap F (FieldK F U_idx) a :=
  (extValSpec (U_idx := U_idx) H).2.2.1 π a

private lemma sigmaK_tPow (π : Equiv.Perm U_idx) (q : ℚ) :
    sigmaK H π (algebraMap (RingR F U_idx) (FieldK F U_idx)
      (AddMonoidAlgebra.single q (1 : FieldE F U_idx))) =
      algebraMap (RingR F U_idx) (FieldK F U_idx) (AddMonoidAlgebra.single q (1 : FieldE F U_idx)) :=
  (extValSpec (U_idx := U_idx) H).2.2.2.1 π q

private lemma sigmaK_varU (π : Equiv.Perm U_idx) (u : U_idx) :
    sigmaK H π (algebraMap (FieldE F U_idx) (FieldK F U_idx)
      (algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (MvPolynomial.X u))) =
      algebraMap (FieldE F U_idx) (FieldK F U_idx)
        (algebraMap (MvPolynomial U_idx F) (FieldE F U_idx) (MvPolynomial.X (π u))) :=
  (extValSpec (U_idx := U_idx) H).2.2.2.2.1 π u

private lemma valK_sigmaK (π : Equiv.Perm U_idx) (x : FieldK F U_idx) :
    valK H (sigmaK H π x) = valK H x :=
  (extValSpec (U_idx := U_idx) H).2.2.2.2.2.1 π x

private lemma sigmaK_one : sigmaK (U_idx := U_idx) H 1 = RingEquiv.refl (FieldK F U_idx) :=
  (extValSpec (U_idx := U_idx) H).2.2.2.2.2.2.1

private lemma sigmaK_mul (π₁ π₂ : Equiv.Perm U_idx) (x : FieldK F U_idx) :
    sigmaK H (π₁ * π₂) x = sigmaK H π₁ (sigmaK H π₂ x) :=
  (extValSpec (U_idx := U_idx) H).2.2.2.2.2.2.2.1 π₁ π₂ x

private lemma sigmaK_finite_support (x : FieldK F U_idx) :
    ∃ S : Finset U_idx, ∀ π : Equiv.Perm U_idx, (∀ v ∈ S, π v = v) → sigmaK H π x = x :=
  (extValSpec (U_idx := U_idx) H).2.2.2.2.2.2.2.2.1 x

private lemma sigmaK_algebraMap (π : Equiv.Perm U_idx) (r : RingR F U_idx) :
    sigmaK H π (algebraMap (RingR F U_idx) (FieldK F U_idx) r) =
      algebraMap (RingR F U_idx) (FieldK F U_idx) (sigmaR H π r) :=
  (extValSpec (U_idx := U_idx) H).2.2.2.2.2.2.2.2.2.1 π r

private lemma sigmaR_coeff (π : Equiv.Perm U_idx) (r : RingR F U_idx) (q : ℚ) :
    (sigmaR H π r).coeff q = sigmaE H π (r.coeff q) :=
  (extValSpec (U_idx := U_idx) H).2.2.2.2.2.2.2.2.2.2 π r q

private lemma valR_mul (H : ScalePrice F d hd) (a b : RingR F U_idx) :
    valR (a * b) = valR a + valR b := by
  rw [← valK_algebraMap H, map_mul, valK_mul H, valK_algebraMap H, valK_algebraMap H]

private lemma valR_sigmaR (π : Equiv.Perm U_idx) (a : RingR F U_idx) :
    valR (sigmaR H π a) = valR a := by
  rw [← valK_algebraMap H, ← sigmaK_algebraMap H, valK_sigmaK H, valK_algebraMap H]

private lemma valK_div {x y : FieldK F U_idx} {qx qy : ℚ}
    (hx : valK H x = ↑qx) (hy : valK H y = ↑qy) :
    valK H (x / y) = ↑(qx - qy) := by
  have hy_ne : y ≠ 0 := fun h0 => WithTop.top_ne_coe (by rw [← hy, h0, valK_zero H])
  have hx_ne : x ≠ 0 := fun h0 => WithTop.top_ne_coe (by rw [← hx, h0, valK_zero H])
  have hxy_ne : x / y ≠ 0 := div_ne_zero hx_ne hy_ne
  have hnt : valK H (x / y) ≠ ⊤ := fun h => hxy_ne ((valK_eq_top_iff H _).mp h)
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp hnt
  have hmul : valK H (x / y * y) = valK H (x / y) + valK H y := valK_mul H (x / y) y
  rw [div_mul_cancel₀ _ hy_ne, hx, ← hq, hy, ← WithTop.coe_add] at hmul
  have : q + qy = qx := WithTop.coe_eq_coe.mp hmul.symm
  rw [← hq]; exact congrArg WithTop.some (by linarith)

private def valRingO : Set (FieldK F U_idx) :=
  { x : FieldK F U_idx | (0 : WithTop ℚ) ≤ valK H x }

private lemma valRingO_zero : (0 : FieldK F U_idx) ∈ valRingO (U_idx := U_idx) H := by
  simp [valRingO, valK_zero H]

private lemma valRingO_one : (1 : FieldK F U_idx) ∈ valRingO (U_idx := U_idx) H := by
  have h1 : (1 : FieldK F U_idx) =
      algebraMap (RingR F U_idx) (FieldK F U_idx) (AddMonoidAlgebra.single 0 (1 : FieldE F U_idx)) := by
    have : (AddMonoidAlgebra.single (0 : ℚ) (1 : FieldE F U_idx) : RingR F U_idx) = 1 := rfl
    rw [this, map_one]
  change (0 : WithTop ℚ) ≤ valK H 1
  rw [h1, valK_tPow H]; exact le_rfl

end ExtValWrappers

/-! ## Section 3A: `phiE`, coordinate Kronecker laws, `N_R`, `pRing`, `N_P`, `pPoly` -/

section LaurentNorms

variable {F : Type} [Field F] [Infinite F] {U_idx : Type}
variable {d : ℕ} {hd : 1 < d} (H : ScalePrice F d hd)

private def phiE (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → FieldE F U_idx) : ℝ :=
  (scalePriceE (U_idx := U_idx) H).point
    (MME.TensorQ.toQ (coordTensor (FieldE F U_idx) n c))

private lemma phiE_nonneg (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → FieldE F U_idx) :
    0 ≤ phiE H n c :=
  (scalePriceE H).point.nonneg _

private lemma phiE_eq_zero_of_zero {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → FieldE F U_idx}
    (hc : ∀ idx, c idx = 0) : phiE H n c = 0 := by
  have ht : (coordTensor (FieldE F U_idx) n c).t = 0 := by
    by_contra hne; obtain ⟨idx, hidx⟩ := (coordTensor_t_ne_zero_iff c).mp hne
    exact hidx (hc idx)
  have hq : MME.TensorQ.toQ (coordTensor (FieldE F U_idx) n c) = 0 := by
    apply Quotient.sound
    refine ⟨⟨fun _ => 0, ?_⟩, ⟨fun _ => 0, ?_⟩⟩
    · have hz : (MME.TensorObj.zeroObj : MME.TensorObj (FieldE F U_idx) d).t = 0 := rfl
      show PiTensorProduct.map (fun _ => 0) _ = _; rw [hz, ht, map_zero]
    · have hz : (MME.TensorObj.zeroObj : MME.TensorObj (FieldE F U_idx) d).t = 0 := rfl
      show PiTensorProduct.map (fun _ => 0) _ = _; rw [hz, ht, map_zero]
  rw [phiE, hq, map_zero]

private lemma one_le_phiE {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → FieldE F U_idx}
    (hc : ∃ idx, c idx ≠ 0) : 1 ≤ phiE H n c := by
  have ht : (coordTensor (FieldE F U_idx) n c).t ≠ 0 := (coordTensor_t_ne_zero_iff c).mpr hc
  have hne : MME.TensorQ.toQ (coordTensor (FieldE F U_idx) n c) ≠ 0 := by
    intro hq; obtain ⟨g, hg⟩ := (MME.TensorQ.toQ_eq_iff.mp hq).1
    have hz : (MME.TensorObj.zeroObj : MME.TensorObj (FieldE F U_idx) d).t = 0 := rfl
    rw [hz, map_zero] at hg; exact ht hg.symm
  rcases (MME.TensorQ.tensorStrassen (FieldE F U_idx) d hd).lower_archimedean _ with h | h
  · exact absurd h hne
  · have := (scalePriceE H).point.monotone' h; rwa [map_one] at this

private lemma phiE_eq_exp_eval {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → FieldE F U_idx}
    (hc : ∃ idx, c idx ≠ 0) :
    phiE H n c = Real.exp (Price.eval (some (scalePriceE (U_idx := U_idx) H))
      (coordTensor (FieldE F U_idx) n c) / H.scale) := by
  have hpos : 0 < phiE H n c := lt_of_lt_of_le zero_lt_one (one_le_phiE H hc)
  show phiE H n c = Real.exp ((scalePriceE (U_idx := U_idx) H).scale * Real.log (phiE H n c) / H.scale)
  rw [scalePriceE_scale H, mul_div_cancel_left₀ _ (ne_of_gt H.scale_pos), Real.exp_log hpos]

private lemma phiE_mono {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → FieldE F U_idx} {c₂ : (∀ s, Fin (n₂ s)) → FieldE F U_idx}
    (hres : CoordRestrictOver Set.univ c₁ c₂) :
    phiE H n₁ c₁ ≤ phiE H n₂ c₂ :=
  (scalePriceE H).point.monotone' ((MME.TensorQ.le_toQ _ _).mpr ((coordTensor_restrict_iff c₁ c₂).mpr hres))

private lemma phiE_kron {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → FieldE F U_idx) (c₂ : (∀ s, Fin (n₂ s)) → FieldE F U_idx) :
    phiE H (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) = phiE H n₁ c₁ * phiE H n₂ c₂ := by
  have hq := MME.TensorQ.toQ_eq_iff.mpr (coordTensor_kron_iso c₁ c₂).symm
  rw [phiE, hq, ← MME.TensorQ.toQ_mul, map_mul]; rfl

private lemma phiE_add {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → FieldE F U_idx) (c₂ : (∀ s, Fin (n₂ s)) → FieldE F U_idx) :
    phiE H (fun s => n₁ s + n₂ s) (addCoord c₁ c₂) = phiE H n₁ c₁ + phiE H n₂ c₂ := by
  have hq := MME.TensorQ.toQ_eq_iff.mpr (coordTensor_add_iso (by omega) c₁ c₂).symm
  rw [phiE, hq, ← MME.TensorQ.toQ_add, map_add]; rfl

private lemma phiE_add_le {n : Fin d → ℕ}
    (c₁ c₂ : (∀ s, Fin (n s)) → FieldE F U_idx) :
    phiE H n (fun idx => c₁ idx + c₂ idx) ≤ phiE H n c₁ + phiE H n c₂ := by
  rw [← phiE_add H c₁ c₂]
  apply phiE_mono H
  refine ⟨fun s i j =>
    if h1 : j.1 < n s then (if i.1 = j.1 then 1 else 0)
    else (if i.1 = j.1 - n s then 1 else 0),
    fun _ _ _ => trivial, fun idx₁ => ?_⟩
  let idxL : ∀ s, Fin (n s + n s) := fun s => ⟨(idx₁ s).1, Nat.lt_add_right _ (idx₁ s).2⟩
  let idxR : ∀ s, Fin (n s + n s) := fun s => ⟨n s + (idx₁ s).1, Nat.add_lt_add_left (idx₁ s).2 _⟩
  have hneLR : idxL ≠ idxR := by
    intro h
    have h0 := congrArg (fun f => (f ⟨0, by omega⟩).1) h
    dsimp only [idxL, idxR] at h0
    have := (idx₁ ⟨0, by omega⟩).2; omega
  rw [Finset.sum_eq_add idxL idxR hneLR]
  · have hL : addCoord c₁ c₂ idxL = c₁ idx₁ := by
      simp only [addCoord, idxL]
      rw [dif_pos (fun s => (idx₁ s).2)]
    have hR : addCoord c₁ c₂ idxR = c₂ idx₁ := by
      simp only [addCoord, idxR]
      have hnot : ¬ ∀ s, n s + (idx₁ s).1 < n s := fun h => by
        have := h ⟨0, by omega⟩; omega
      rw [dif_neg hnot, dif_pos (fun s => Nat.le_add_right _ _)]
      congr 1; funext s; apply Fin.ext; simp
    have hpL : (∏ s : Fin d, if h1 : (idxL s).1 < n s then
        (if (idx₁ s).1 = (idxL s).1 then (1 : FieldE F U_idx) else 0)
        else (if (idx₁ s).1 = (idxL s).1 - n s then 1 else 0)) = 1 :=
      Finset.prod_eq_one fun s _ => by simp [idxL, (idx₁ s).2]
    have hpR : (∏ s : Fin d, if h1 : (idxR s).1 < n s then
        (if (idx₁ s).1 = (idxR s).1 then (1 : FieldE F U_idx) else 0)
        else (if (idx₁ s).1 = (idxR s).1 - n s then 1 else 0)) = 1 :=
      Finset.prod_eq_one fun s _ => by
        have hnot : ¬ n s + (idx₁ s).1 < n s := by omega
        simp [idxR, hnot]
    rw [hL, hR, hpL, hpR, mul_one, mul_one]
  · intro idx₂ _ ⟨hL, hR⟩
    dsimp only [addCoord]
    by_cases h1 : ∀ s, (idx₂ s).1 < n s
    · rw [dif_pos h1]
      have hex : ∃ s, (idx₁ s).1 ≠ (idx₂ s).1 := by
        by_contra hall; push Not at hall; apply hL; funext s; apply Fin.ext; exact (hall s).symm
      obtain ⟨s, hs⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [h1 s, hs]), mul_zero]
    · by_cases h2 : ∀ s, n s ≤ (idx₂ s).1
      · rw [dif_neg h1, dif_pos h2]
        have hex : ∃ s, (idx₁ s).1 ≠ (idx₂ s).1 - n s := by
          by_contra hall; push Not at hall; apply hR; funext s; apply Fin.ext
          have := hall s; have := h2 s; dsimp [idxR]; omega
        obtain ⟨s, hs⟩ := hex
        have hnot : ¬ (idx₂ s).1 < n s := not_lt.mpr (h2 s)
        rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hnot, hs]), mul_zero]
      · rw [dif_neg h1, dif_neg h2, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma phiE_sum_le {ι : Type*} (S : Finset ι) {n : Fin d → ℕ}
    (f : ι → (∀ s, Fin (n s)) → FieldE F U_idx) :
    phiE H n (fun idx => ∑ i ∈ S, f i idx) ≤ ∑ i ∈ S, phiE H n (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [phiE_eq_zero_of_zero H (fun _ => rfl)]
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact le_trans (phiE_add_le H (f a) (fun idx => ∑ i ∈ S, f i idx))
      (add_le_add (le_refl _) ih)

private lemma phiE_smul_le (e : FieldE F U_idx) {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → FieldE F U_idx) :
    phiE H n (fun idx => e * c idx) ≤ phiE H n c := by
  by_cases he : e = 0
  · subst he
    have : phiE H n (fun idx => 0 * c idx) = 0 := phiE_eq_zero_of_zero H fun _ => zero_mul _
    rw [this]; exact phiE_nonneg H n c
  · have hq := MME.TensorQ.toQ_eq_iff.mpr (coordTensor_smul_iso (by omega) e he c)
    exact le_of_eq (congrArg (scalePriceE H).point hq)

private lemma phiE_sigmaE (π : Equiv.Perm U_idx) {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → FieldE F U_idx) :
    phiE H n (fun idx => sigmaE H π (c idx)) = phiE H n c :=
  scalePriceE_sigmaE H π c

/-! ### Coordinate Kronecker associativity, commutativity, and `kronPowCoord` laws -/

private def EquivCoord {A : Type} {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) : Prop :=
  ∃ e : ∀ s : Fin d, Fin (n₁ s) ≃ Fin (n₂ s), ∀ idx, c₁ idx = c₂ (fun s => e s (idx s))

private lemma equivCoord_refl {A : Type} {d : ℕ} {n : Fin d → ℕ} (c : (∀ s, Fin (n s)) → A) :
    EquivCoord c c := ⟨fun _ => Equiv.refl _, fun _ => rfl⟩

private lemma equivCoord_symm {A : Type} {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A}
    (h : EquivCoord c₁ c₂) : EquivCoord c₂ c₁ := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun s => (e s).symm, fun idx => ?_⟩
  rw [he]; simp

private lemma equivCoord_trans {A : Type} {d : ℕ} {n₁ n₂ n₃ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A} {c₃ : (∀ s, Fin (n₃ s)) → A}
    (h12 : EquivCoord c₁ c₂) (h23 : EquivCoord c₂ c₃) : EquivCoord c₁ c₃ := by
  obtain ⟨e₁, he₁⟩ := h12; obtain ⟨e₂, he₂⟩ := h23
  exact ⟨fun s => (e₁ s).trans (e₂ s), fun idx => (he₁ idx).trans (he₂ _)⟩

private lemma equivCoord_kron {A : Type} [CommSemiring A] {d : ℕ} {n₁ n₂ m₁ m₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A}
    {d₁ : (∀ s, Fin (m₁ s)) → A} {d₂ : (∀ s, Fin (m₂ s)) → A}
    (hc : EquivCoord c₁ c₂) (hd : EquivCoord d₁ d₂) :
    EquivCoord (kronCoord c₁ d₁) (kronCoord c₂ d₂) := by
  obtain ⟨ec, hec⟩ := hc; obtain ⟨ed, hed⟩ := hd
  refine ⟨fun s => finProdFinEquiv.symm.trans ((Equiv.prodCongr (ec s) (ed s)).trans finProdFinEquiv),
    fun idx => ?_⟩
  simp [kronCoord, hec, hed]

private lemma equivCoord_kron_assoc {A : Type} [CommSemiring A] {d : ℕ} {n₁ n₂ n₃ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) (c₃ : (∀ s, Fin (n₃ s)) → A) :
    EquivCoord (kronCoord (kronCoord c₁ c₂) c₃) (kronCoord c₁ (kronCoord c₂ c₃)) := by
  refine ⟨fun s =>
    finProdFinEquiv.symm.trans
      ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans
          ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv))),
    fun idx => ?_⟩
  simp [kronCoord, mul_assoc]

private lemma equivCoord_kron_comm {A : Type} [CommSemiring A] {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    EquivCoord (kronCoord c₁ c₂) (kronCoord c₂ c₁) := by
  refine ⟨fun s => finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv),
    fun idx => ?_⟩
  simp [kronCoord, mul_comm]

private lemma equivCoord_kron_one_right {A : Type} [CommSemiring A] {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → A) :
    EquivCoord (kronCoord c (fun _ : ∀ _ : Fin d, Fin 1 => (1 : A))) c := by
  refine ⟨fun s => finProdFinEquiv.symm.trans
    { toFun := fun p => p.1
      invFun := fun i => (i, ⟨0, Nat.zero_lt_one⟩)
      left_inv := fun ⟨i, j⟩ => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }, fun idx => ?_⟩
  simp [kronCoord]

private lemma equivCoord_kronPow_add {A : Type} [CommSemiring A] {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → A) (a b : ℕ) :
    EquivCoord (kronPowCoord c (a + b)) (kronCoord (kronPowCoord c a) (kronPowCoord c b)) := by
  induction b with
  | zero => exact equivCoord_symm (equivCoord_kron_one_right (kronPowCoord c a))
  | succ b ih =>
    show EquivCoord (kronCoord (kronPowCoord c (a + b)) c)
      (kronCoord (kronPowCoord c a) (kronCoord (kronPowCoord c b) c))
    exact equivCoord_trans (equivCoord_kron ih (equivCoord_refl c))
      (equivCoord_kron_assoc (kronPowCoord c a) (kronPowCoord c b) c)

private lemma equivCoord_kronPow_kron {A : Type} [CommSemiring A] {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) (m : ℕ) :
    EquivCoord (kronPowCoord (kronCoord c₁ c₂) m)
      (kronCoord (kronPowCoord c₁ m) (kronPowCoord c₂ m)) := by
  induction m with
  | zero => exact equivCoord_symm (equivCoord_kron_one_right (fun _ => (1 : A)))
  | succ m ih =>
    show EquivCoord (kronCoord (kronPowCoord (kronCoord c₁ c₂) m) (kronCoord c₁ c₂))
      (kronCoord (kronCoord (kronPowCoord c₁ m) c₁) (kronCoord (kronPowCoord c₂ m) c₂))
    refine equivCoord_trans (equivCoord_kron ih (equivCoord_refl _)) ?_
    -- `(A ⊗ B) ⊗ (C ⊗ D) ≃ (A ⊗ C) ⊗ (B ⊗ D)`
    have h1 := equivCoord_kron_assoc (kronPowCoord c₁ m) (kronPowCoord c₂ m) (kronCoord c₁ c₂)
    have h2 := equivCoord_kron (equivCoord_refl (kronPowCoord c₁ m))
      (equivCoord_symm (equivCoord_kron_assoc (kronPowCoord c₂ m) c₁ c₂))
    have h3 := equivCoord_kron (equivCoord_refl (kronPowCoord c₁ m))
      (equivCoord_kron (equivCoord_kron_comm (kronPowCoord c₂ m) c₁) (equivCoord_refl c₂))
    have h4 := equivCoord_kron (equivCoord_refl (kronPowCoord c₁ m))
      (equivCoord_kron_assoc c₁ (kronPowCoord c₂ m) c₂)
    have h5 := equivCoord_symm (equivCoord_kron_assoc (kronPowCoord c₁ m) c₁ (kronCoord (kronPowCoord c₂ m) c₂))
    exact equivCoord_trans h1 (equivCoord_trans h2 (equivCoord_trans h3 (equivCoord_trans h4 h5)))

private lemma equivCoord_restrict {A : Type} [CommSemiring A] {S : Set A}
    (h0 : (0 : A) ∈ S) (h1 : (1 : A) ∈ S) {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A}
    (h : EquivCoord c₁ c₂) : CoordRestrictOver S c₁ c₂ := by
  obtain ⟨e, he⟩ := h
  have hfun : c₁ = fun idx => c₂ (fun s => e s (idx s)) := funext he
  rw [hfun]
  exact coordRestrictOver_of_equiv h0 h1 e c₂

private lemma equivCoord_map {A B : Type} {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (f : A → B) {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A}
    (h : EquivCoord c₁ c₂) :
    EquivCoord (fun idx => f (c₁ idx)) (fun idx => f (c₂ idx)) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun idx => congrArg f (he idx)⟩

private def bigKronCoord {A : Type} [CommSemiring A] {d : ℕ} {dims : Fin d → ℕ} :
    {m : ℕ} → (Fin m → ((∀ s, Fin (dims s)) → A)) → ((∀ s, Fin (dims s ^ m)) → A)
  | 0, _ => fun _ => 1
  | m + 1, B => kronCoord (bigKronCoord (fun i => B i.castSucc)) (B (Fin.last m))

/-! ### `N_R` and `pRing` on `R = AddMonoidAlgebra E ℚ` -/

private def suppR {n : Fin d → ℕ} (c : (∀ s, Fin (n s)) → RingR F U_idx) : Finset ℚ :=
  Finset.univ.biUnion fun idx => (c idx).coeff.support

private def normR (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → RingR F U_idx) : ℝ :=
  ∑ j ∈ suppR c, Real.exp (-(j : ℝ) / H.scale) * phiE H n (fun idx => (c idx).coeff j)

private lemma normR_eq_sum_of_subset {n : Fin d → ℕ} (c : (∀ s, Fin (n s)) → RingR F U_idx)
    (S : Finset ℚ) (hS : suppR c ⊆ S) :
    normR H n c = ∑ j ∈ S, Real.exp (-(j : ℝ) / H.scale) * phiE H n (fun idx => (c idx).coeff j) := by
  rw [normR]
  refine Finset.sum_subset hS fun j _ hj => ?_
  have hzero : ∀ idx, (c idx).coeff j = 0 := fun idx => by
    by_contra hne
    exact hj (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hne⟩)
  rw [phiE_eq_zero_of_zero H hzero, mul_zero]

private lemma normR_nonneg (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → RingR F U_idx) :
    0 ≤ normR H n c :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (phiE_nonneg H _ _)

private lemma normR_equiv {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → RingR F U_idx} {c₂ : (∀ s, Fin (n₂ s)) → RingR F U_idx}
    (h : EquivCoord c₁ c₂) : normR H n₁ c₁ = normR H n₂ c₂ := by
  let S := suppR c₁ ∪ suppR c₂
  rw [normR_eq_sum_of_subset H c₁ S Finset.subset_union_left,
    normR_eq_sum_of_subset H c₂ S Finset.subset_union_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have h1 := equivCoord_map (fun a : RingR F U_idx => a.coeff j) h
  exact le_antisymm
    (phiE_mono H (equivCoord_restrict (S := Set.univ) trivial trivial h1))
    (phiE_mono H (equivCoord_restrict (S := Set.univ) trivial trivial (equivCoord_symm h1)))

private lemma normR_kron {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → RingR F U_idx) (c₂ : (∀ s, Fin (n₂ s)) → RingR F U_idx) :
    normR H (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) ≤ normR H n₁ c₁ * normR H n₂ c₂ := by
  let S₁ := suppR c₁
  let S₂ := suppR c₂
  let S₁₂ := (S₁ ×ˢ S₂).image (fun p => p.1 + p.2)
  have hsub : suppR (kronCoord c₁ c₂) ⊆ S₁₂ := by
    intro k hk
    obtain ⟨idx, _, hidx⟩ := Finset.mem_biUnion.mp hk
    have hne : (kronCoord c₁ c₂ idx).coeff k ≠ 0 := Finsupp.mem_support_iff.mp hidx
    rw [kronCoord, AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hne
    obtain ⟨m₁, hm₁, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finsupp.sum] at hne1
    obtain ⟨m₂, hm₂, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
    have hsum : m₁ + m₂ = k := by by_contra h; simp [h] at hne2
    exact Finset.mem_image.mpr ⟨(m₁, m₂), Finset.mem_product.mpr
      ⟨Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hm₁⟩,
       Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hm₂⟩⟩, hsum⟩
  rw [normR_eq_sum_of_subset H (kronCoord c₁ c₂) S₁₂ hsub]
  have hcoeff : ∀ k : ℚ,
      (fun idx => (kronCoord c₁ c₂ idx).coeff k) =
      (fun idx => ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p => p.1 + p.2 = k),
        kronCoord (fun i₁ => (c₁ i₁).coeff p.1) (fun i₂ => (c₂ i₂).coeff p.2) idx) := by
    intro k; funext idx
    rw [kronCoord, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    have hs1 : (c₁ (fun s => (finProdFinEquiv.symm (idx s)).1)).coeff.support ⊆ S₁ :=
      fun m hm => Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hm⟩
    have hs2 : (c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)).coeff.support ⊆ S₂ :=
      fun m hm => Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hm⟩
    rw [Finset.sum_subset hs1 (fun m₁ _ hm1 => by
      rw [Finsupp.notMem_support_iff.mp hm1]
      exact Finset.sum_eq_zero fun _ _ => by simp)]
    have hinner : ∀ m₁ ∈ S₁,
        (c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)).coeff.sum
          (fun m₂ r₂ => if m₁ + m₂ = k then (c₁ (fun s => (finProdFinEquiv.symm (idx s)).1)).coeff m₁ * r₂ else 0) =
        ∑ m₂ ∈ S₂, if m₁ + m₂ = k then
          (c₁ (fun s => (finProdFinEquiv.symm (idx s)).1)).coeff m₁ *
          (c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)).coeff m₂ else 0 := fun m₁ _ => by
      rw [Finsupp.sum]
      exact Finset.sum_subset hs2 (fun m₂ _ hm2 => by
        rw [Finsupp.notMem_support_iff.mp hm2]; split_ifs <;> simp)
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_product', ← Finset.sum_filter]
    rfl
  calc ∑ k ∈ S₁₂, Real.exp (-(k : ℝ) / H.scale) * phiE H _ (fun idx => (kronCoord c₁ c₂ idx).coeff k)
      ≤ ∑ k ∈ S₁₂, Real.exp (-(k : ℝ) / H.scale) *
          ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p => p.1 + p.2 = k),
            phiE H _ (kronCoord (fun i₁ => (c₁ i₁).coeff p.1) (fun i₂ => (c₂ i₂).coeff p.2)) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
        rw [hcoeff k]; exact phiE_sum_le H _ _
    _ = ∑ k ∈ S₁₂, ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p => p.1 + p.2 = k),
          (Real.exp (-(p.1 : ℝ) / H.scale) * phiE H n₁ (fun i₁ => (c₁ i₁).coeff p.1)) *
          (Real.exp (-(p.2 : ℝ) / H.scale) * phiE H n₂ (fun i₂ => (c₂ i₂).coeff p.2)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpk : p.1 + p.2 = k := (Finset.mem_filter.mp hp).2
        rw [phiE_kron H, ← hpk]
        have hexp : Real.exp (-((p.1 + p.2 : ℚ) : ℝ) / H.scale) =
            Real.exp (-(p.1 : ℝ) / H.scale) * Real.exp (-(p.2 : ℝ) / H.scale) := by
          rw [Rat.cast_add, ← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
    _ = ∑ p ∈ S₁ ×ˢ S₂,
          (Real.exp (-(p.1 : ℝ) / H.scale) * phiE H n₁ (fun i₁ => (c₁ i₁).coeff p.1)) *
          (Real.exp (-(p.2 : ℝ) / H.scale) * phiE H n₂ (fun i₂ => (c₂ i₂).coeff p.2)) := by
        exact Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩) _
    _ = normR H n₁ c₁ * normR H n₂ c₂ := by
        dsimp only [S₁, S₂]
        rw [Finset.sum_product, normR, normR, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm

private lemma normR_add {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → RingR F U_idx) (c₂ : (∀ s, Fin (n₂ s)) → RingR F U_idx) :
    normR H (fun s => n₁ s + n₂ s) (addCoord c₁ c₂) = normR H n₁ c₁ + normR H n₂ c₂ := by
  let S := suppR c₁ ∪ suppR c₂
  have hsub : suppR (addCoord c₁ c₂) ⊆ S := by
    intro j hj
    obtain ⟨idx, _, hidx⟩ := Finset.mem_biUnion.mp hj
    dsimp only [addCoord] at hidx
    split_ifs at hidx
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hidx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hidx⟩)
    · simp at hidx
  rw [normR_eq_sum_of_subset H (addCoord c₁ c₂) S hsub,
    normR_eq_sum_of_subset H c₁ S Finset.subset_union_left,
    normR_eq_sum_of_subset H c₂ S Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfun : (fun idx => (addCoord c₁ c₂ idx).coeff j) =
      addCoord (fun idx => (c₁ idx).coeff j) (fun idx => (c₂ idx).coeff j) := by
    funext idx; simp only [addCoord]; split_ifs <;> simp
  rw [hfun, phiE_add H, mul_add]

private lemma normR_smul_single (q : ℚ) {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → RingR F U_idx) :
    normR H n (fun idx => AddMonoidAlgebra.single q (1 : FieldE F U_idx) * c idx) =
      Real.exp (-(q : ℝ) / H.scale) * normR H n c := by
  have hcoeff : ∀ (idx : ∀ s, Fin (n s)) (k : ℚ),
      (AddMonoidAlgebra.single q (1 : FieldE F U_idx) * c idx).coeff k = (c idx).coeff (k - q) := by
    intro idx k
    rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    rw [Finsupp.sum]
    by_cases hmem : k - q ∈ (c idx).coeff.support
    · rw [Finset.sum_eq_single (k - q)]
      · simp
      · intro m₂ _ hne
        have : q + m₂ ≠ k := fun h => hne (by linarith)
        simp [this]
      · intro h; exact absurd hmem h
    · have h0 : (c idx).coeff (k - q) = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [h0]
      refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
      have hne : q + m₂ ≠ k := fun h => hmem (by convert hm₂ using 1; linarith)
      simp [hne]
  have hsupp : suppR (fun idx => AddMonoidAlgebra.single q (1 : FieldE F U_idx) * c idx) =
      (suppR c).image (fun j => q + j) := by
    ext k; simp only [suppR, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finsupp.mem_support_iff, hcoeff]
    constructor
    · rintro ⟨idx, hne⟩; exact ⟨k - q, ⟨idx, hne⟩, by ring⟩
    · rintro ⟨j, ⟨idx, hne⟩, rfl⟩; exact ⟨idx, by simpa using hne⟩
  rw [normR, hsupp, Finset.sum_image (fun a _ b _ h => add_left_cancel h), normR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc_eq : (fun idx => (AddMonoidAlgebra.single q (1 : FieldE F U_idx) * c idx).coeff (q + j)) =
      fun idx => (c idx).coeff j := by funext idx; rw [hcoeff]; simp
  rw [hc_eq]
  have hexp : Real.exp (-((q + j : ℚ) : ℝ) / H.scale) =
      Real.exp (-(q : ℝ) / H.scale) * Real.exp (-(j : ℝ) / H.scale) := by
    rw [Rat.cast_add, ← Real.exp_add]; congr 1; ring
  rw [hexp, mul_assoc]

private lemma normR_sigmaR (π : Equiv.Perm U_idx) {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → RingR F U_idx) :
    normR H n (fun idx => sigmaR H π (c idx)) = normR H n c := by
  have hsupp : suppR (fun idx => sigmaR H π (c idx)) = suppR c := by
    ext j; simp [suppR, Finsupp.mem_support_iff, sigmaR_coeff H]
  rw [normR, hsupp, normR]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp_rw [sigmaR_coeff H]
  exact phiE_sigmaE H π _

private lemma normR_kronPow_lower {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → RingR F U_idx}
    (hc : ∃ idx, c idx ≠ 0) :
    ∃ q₀ : ℚ, ∀ m : ℕ, 0 < m →
      Real.exp (-((m : ℝ) * (q₀ : ℝ)) / H.scale) ≤ normR H (fun s => n s ^ m) (kronPowCoord c m) := by
  obtain ⟨idx₀, hidx₀⟩ := hc
  have hne : (c idx₀).coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    fun h => hidx₀ (AddMonoidAlgebra.coeff_injective (by simp [h]))
  let q₀ := (c idx₀).coeff.support.min' hne
  have hval : valR (c idx₀) = ↑q₀ := valR_eq_min' hidx₀
  have hex_pow : ∀ m : ℕ, ∃ idx_m : ∀ s, Fin (n s ^ m), kronPowCoord c m idx_m = (c idx₀) ^ m := by
    intro m; induction m with
    | zero => exact ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, rfl⟩
    | succ m ih =>
      obtain ⟨idx_m, hidx_m⟩ := ih
      refine ⟨fun s => finProdFinEquiv (idx_m s, idx₀ s), ?_⟩
      change kronCoord (kronPowCoord c m) c _ = _
      simp [kronCoord, hidx_m, pow_succ]
  have hval_pow : ∀ m : ℕ, valR ((c idx₀) ^ m) = ↑((m : ℚ) * q₀) := by
    intro m; induction m with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      have : (1 : RingR F U_idx) = AddMonoidAlgebra.single 0 1 := rfl
      rw [this, valR_single 0 one_ne_zero]
    | succ m ih =>
      rw [pow_succ, valR_mul H, ih, hval, ← WithTop.coe_add, WithTop.coe_eq_coe]
      push_cast; ring
  refine ⟨q₀, fun m _ => ?_⟩
  obtain ⟨idx_m, hidx_m⟩ := hex_pow m
  have hval_pow_m := hval_pow m
  have hpow_ne : (c idx₀) ^ m ≠ 0 := pow_ne_zero m hidx₀
  have hcoeff_ne : ((c idx₀) ^ m).coeff ((m : ℚ) * q₀) ≠ 0 := by
    have hne' : ((c idx₀) ^ m).coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
      fun h => hpow_ne (AddMonoidAlgebra.coeff_injective (by simp [h]))
    have hmin := valR_eq_min' hpow_ne
    rw [hval_pow_m] at hmin
    have hmin_eq : ((c idx₀) ^ m).coeff.support.min' hne' = (m : ℚ) * q₀ :=
      WithTop.coe_injective hmin.symm
    have hmem := Finset.min'_mem _ hne'
    rw [hmin_eq] at hmem
    exact Finsupp.mem_support_iff.mp hmem
  have hmem_supp : (m : ℚ) * q₀ ∈ suppR (kronPowCoord c m) :=
    Finset.mem_biUnion.mpr ⟨idx_m, Finset.mem_univ _,
      Finsupp.mem_support_iff.mpr (by rw [hidx_m]; exact hcoeff_ne)⟩
  have h1 : 1 ≤ phiE H _ (fun idx => (kronPowCoord c m idx).coeff ((m : ℚ) * q₀)) :=
    one_le_phiE H ⟨idx_m, by rw [hidx_m]; exact hcoeff_ne⟩
  have hterm : Real.exp (-((m : ℝ) * (q₀ : ℝ)) / H.scale) ≤
      Real.exp (-(((m : ℚ) * q₀ : ℚ) : ℝ) / H.scale) *
        phiE H _ (fun idx => (kronPowCoord c m idx).coeff ((m : ℚ) * q₀)) := by
    rw [Rat.cast_mul, Rat.cast_natCast]
    exact le_mul_of_one_le_right (le_of_lt (Real.exp_pos _)) h1
  exact le_trans hterm (Finset.single_le_sum (f := fun j : ℚ =>
    Real.exp (-(j : ℝ) / H.scale) * phiE H _ (fun idx => (kronPowCoord c m idx).coeff j))
    (fun _ _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (phiE_nonneg H _ _)) hmem_supp)

private lemma normR_kronPow_pos {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → RingR F U_idx}
    (hc : ∃ idx, c idx ≠ 0) (m : ℕ) :
    0 < normR H (fun s => n s ^ m) (kronPowCoord c m) := by
  by_cases hm : m = 0
  · subst hm
    have h0 : kronPowCoord c 0 = fun _ => (1 : RingR F U_idx) := rfl
    rw [h0]
    have h1 : (1 : RingR F U_idx) = AddMonoidAlgebra.single 0 1 := rfl
    have hmem : (0 : ℚ) ∈ suppR (fun _ : ∀ s : Fin d, Fin (n s ^ 0) => (1 : RingR F U_idx)) := by
      refine Finset.mem_biUnion.mpr ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _, ?_⟩
      rw [h1, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single]; simp
    have hphi : 1 ≤ phiE H _ (fun _ : ∀ s : Fin d, Fin (n s ^ 0) => (1 : RingR F U_idx).coeff 0) :=
      one_le_phiE H ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, by rw [h1, AddMonoidAlgebra.coeff_single]; simp⟩
    have hle := Finset.single_le_sum (f := fun j : ℚ =>
      Real.exp (-(j : ℝ) / H.scale) * phiE H _ (fun _ : ∀ s : Fin d, Fin (n s ^ 0) => (1 : RingR F U_idx).coeff j))
      (fun _ _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (phiE_nonneg H _ _)) hmem
    have hpos : 0 < Real.exp (-(0 : ℚ) / H.scale) *
        phiE H _ (fun _ : ∀ s : Fin d, Fin (n s ^ 0) => (1 : RingR F U_idx).coeff 0) :=
      mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one hphi)
    exact lt_of_lt_of_le hpos hle
  · obtain ⟨q₀, hq₀⟩ := normR_kronPow_lower H hc
    exact lt_of_lt_of_le (Real.exp_pos _) (hq₀ m (Nat.pos_of_ne_zero hm))

private lemma logNormR_subadditive {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → RingR F U_idx}
    (hc : ∃ idx, c idx ≠ 0) :
    Subadditive (fun m : ℕ => H.scale * Real.log (normR H (fun s => n s ^ m) (kronPowCoord c m))) := by
  intro a b
  rw [← mul_add, ← Real.log_mul (ne_of_gt (normR_kronPow_pos H hc a)) (ne_of_gt (normR_kronPow_pos H hc b))]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (normR_kronPow_pos H hc (a + b)) ?_) (le_of_lt H.scale_pos)
  rw [normR_equiv H (equivCoord_kronPow_add c a b)]
  exact normR_kron H _ _

private lemma logNormR_bddBelow {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → RingR F U_idx}
    (hc : ∃ idx, c idx ≠ 0) :
    BddBelow (Set.range fun m : ℕ =>
      (H.scale * Real.log (normR H (fun s => n s ^ m) (kronPowCoord c m))) / (m : ℝ)) := by
  obtain ⟨q₀, hq₀⟩ := normR_kronPow_lower H hc
  refine ⟨min 0 (-(q₀ : ℝ)), ?_⟩
  rintro _ ⟨m, rfl⟩
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hlog : -((m : ℝ) * (q₀ : ℝ)) / H.scale ≤
        Real.log (normR H (fun s => n s ^ m) (kronPowCoord c m)) := by
      have h := Real.log_le_log (Real.exp_pos _) (hq₀ m (Nat.pos_of_ne_zero hm))
      rwa [Real.log_exp] at h
    have hmul : -((m : ℝ) * (q₀ : ℝ)) ≤
        H.scale * Real.log (normR H (fun s => n s ^ m) (kronPowCoord c m)) := by
      have := mul_le_mul_of_nonneg_left hlog (le_of_lt H.scale_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt H.scale_pos)] at this
    have hdiv : -(q₀ : ℝ) ≤
        (H.scale * Real.log (normR H (fun s => n s ^ m) (kronPowCoord c m))) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]; linarith
    exact le_trans (min_le_right _ _) hdiv

private def pRing (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → RingR F U_idx) : ℝ :=
  if hc : ∃ idx, c idx ≠ 0 then
    (logNormR_subadditive H hc).lim
  else 0

private lemma tendsto_pRing {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → RingR F U_idx}
    (hc : ∃ idx, c idx ≠ 0) :
    Tendsto (fun m : ℕ =>
      (H.scale * Real.log (normR H (fun s => n s ^ m) (kronPowCoord c m))) / (m : ℝ))
      atTop (𝓝 (pRing H n c)) := by
  simp only [pRing, dif_pos hc]
  exact (logNormR_subadditive H hc).tendsto_lim (logNormR_bddBelow H hc)

private lemma pRing_le_div {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → RingR F U_idx}
    (hc : ∃ idx, c idx ≠ 0) (m : ℕ) (hm : 0 < m) :
    pRing H n c ≤ (H.scale * Real.log (normR H (fun s => n s ^ m) (kronPowCoord c m))) / (m : ℝ) := by
  simp only [pRing, dif_pos hc]
  exact (logNormR_subadditive H hc).lim_le_div (logNormR_bddBelow H hc) (Nat.ne_of_gt hm)

private lemma pRing_equiv {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → RingR F U_idx} {c₂ : (∀ s, Fin (n₂ s)) → RingR F U_idx}
    (h : EquivCoord c₁ c₂) : pRing H n₁ c₁ = pRing H n₂ c₂ := by
  have hiff : (∃ idx, c₁ idx ≠ 0) ↔ (∃ idx, c₂ idx ≠ 0) := by
    obtain ⟨e, he⟩ := h
    constructor
    · rintro ⟨idx, hidx⟩; exact ⟨fun s => e s (idx s), by rwa [← he]⟩
    · rintro ⟨idx, hidx⟩; refine ⟨fun s => (e s).symm (idx s), ?_⟩
      rw [he]; simpa using hidx
  by_cases hc₁ : ∃ idx, c₁ idx ≠ 0
  · have hc₂ := hiff.mp hc₁
    have hpow : ∀ m : ℕ, EquivCoord (kronPowCoord c₁ m) (kronPowCoord c₂ m) := fun m => by
      induction m with
      | zero => exact equivCoord_refl _
      | succ m ih => exact equivCoord_kron ih h
    have h1 := tendsto_pRing H hc₁
    have h2 := tendsto_pRing H hc₂
    have heq : (fun m : ℕ => (H.scale * Real.log (normR H _ (kronPowCoord c₁ m))) / (m : ℝ)) =
        (fun m : ℕ => (H.scale * Real.log (normR H _ (kronPowCoord c₂ m))) / (m : ℝ)) := by
      funext m; rw [normR_equiv H (hpow m)]
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  · have hc₂ : ¬ ∃ idx, c₂ idx ≠ 0 := fun h2 => hc₁ (hiff.mpr h2)
    simp [pRing, hc₁, hc₂]

private lemma pRing_kron_le {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → RingR F U_idx} {c₂ : (∀ s, Fin (n₂ s)) → RingR F U_idx}
    (h₁ : ∃ idx, c₁ idx ≠ 0) (h₂ : ∃ idx, c₂ idx ≠ 0) :
    pRing H (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) ≤ pRing H n₁ c₁ + pRing H n₂ c₂ := by
  have h12 := kronCoord_ne_zero h₁ h₂
  have ht12 := tendsto_pRing H h12
  have ht1 := tendsto_pRing H h₁
  have ht2 := tendsto_pRing H h₂
  refine le_of_tendsto_of_tendsto ht12 (ht1.add ht2) (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
  dsimp only
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [← add_div, ← mul_add, ← Real.log_mul (ne_of_gt (normR_kronPow_pos H h₁ m))
    (ne_of_gt (normR_kronPow_pos H h₂ m))]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.log_le_log (normR_kronPow_pos H h12 m) ?_) (le_of_lt H.scale_pos)) (le_of_lt hm_pos)
  rw [normR_equiv H (equivCoord_kronPow_kron c₁ c₂ m)]
  exact normR_kron H _ _

private lemma pRing_smul_single (q : ℚ) {n : Fin d → ℕ}
    {c : (∀ s, Fin (n s)) → RingR F U_idx} (hc : ∃ idx, c idx ≠ 0) :
    pRing H n (fun idx => AddMonoidAlgebra.single q (1 : FieldE F U_idx) * c idx) =
      pRing H n c - (q : ℝ) := by
  have hsing_ne : (AddMonoidAlgebra.single q (1 : FieldE F U_idx) : RingR F U_idx) ≠ 0 := by
    intro h0
    have := congrArg (fun x : RingR F U_idx => x.coeff q) h0
    simp [AddMonoidAlgebra.coeff_single] at this
  have hc' : ∃ idx, AddMonoidAlgebra.single q (1 : FieldE F U_idx) * c idx ≠ 0 := by
    obtain ⟨idx, hidx⟩ := hc; exact ⟨idx, mul_ne_zero hsing_ne hidx⟩
  have hpow : ∀ m : ℕ,
      kronPowCoord (fun idx => AddMonoidAlgebra.single q (1 : FieldE F U_idx) * c idx) m =
      fun idx => AddMonoidAlgebra.single ((m : ℚ) * q) (1 : FieldE F U_idx) * kronPowCoord c m idx := by
    intro m; induction m with
    | zero =>
      funext idx; simp [kronPowCoord_zero]
      rfl
    | succ m ih =>
      funext idx
      simp only [kronPowCoord_succ, kronCoord, ih]
      have hmul_sing : (AddMonoidAlgebra.single ((m : ℚ) * q) (1 : FieldE F U_idx) : RingR F U_idx) *
          AddMonoidAlgebra.single q 1 = AddMonoidAlgebra.single (((m + 1 : ℕ) : ℚ) * q) 1 := by
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1; push_cast; ring
      rw [← hmul_sing]; ring
  have ht1 := tendsto_pRing H hc'
  have ht2 : Tendsto (fun m : ℕ =>
      (H.scale * Real.log (normR H _ (kronPowCoord c m))) / (m : ℝ) - (q : ℝ))
      atTop (𝓝 (pRing H n c - (q : ℝ))) := (tendsto_pRing H hc).sub tendsto_const_nhds
  refine tendsto_nhds_unique ht1 (ht2.congr' (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩))
  dsimp only
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  rw [hpow m, normR_smul_single H ((m : ℚ) * q),
    Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (normR_kronPow_pos H hc m)),
    Real.log_exp, mul_add, add_div, Rat.cast_mul, Rat.cast_natCast]
  field_simp [ne_of_gt H.scale_pos, hm_ne]
  ring

private lemma pRing_sigmaR (π : Equiv.Perm U_idx) {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → RingR F U_idx) :
    pRing H n (fun idx => sigmaR H π (c idx)) = pRing H n c := by
  have hiff : (∃ idx, sigmaR H π (c idx) ≠ 0) ↔ (∃ idx, c idx ≠ 0) := by
    constructor <;> rintro ⟨idx, h⟩ <;> exact ⟨idx, by simpa using h⟩
  by_cases hc : ∃ idx, c idx ≠ 0
  · have hc' := hiff.mpr hc
    have h1 := tendsto_pRing H hc'
    have h2 := tendsto_pRing H hc
    have heq : (fun m : ℕ => (H.scale * Real.log (normR H _ (kronPowCoord (fun idx => sigmaR H π (c idx)) m))) / (m : ℝ)) =
        (fun m : ℕ => (H.scale * Real.log (normR H _ (kronPowCoord c m))) / (m : ℝ)) := by
      funext m
      have hmap : kronPowCoord (fun idx => sigmaR H π (c idx)) m =
          fun idx => sigmaR H π (kronPowCoord c m idx) :=
        (map_kronPowCoord (sigmaR H π).toRingHom c m).symm
      rw [hmap, normR_sigmaR H π]
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  · simp [pRing, hc]

omit [Infinite F] in
private lemma suppR_kronPow_card_le {n : Fin d → ℕ} (c : (∀ s, Fin (n s)) → RingR F U_idx) (m : ℕ) :
    (suppR (kronPowCoord c m)).card ≤ (m + 1) ^ (suppR c).card := by
  let S := suppR c
  let Φ : (S → Fin (m + 1)) → ℚ := fun f => ∑ x : S, (f x : ℚ) * x.1
  have hsub : suppR (kronPowCoord c m) ⊆ Finset.univ.image Φ := by
    induction m with
    | zero =>
      intro j hj
      obtain ⟨idx, _, hidx⟩ := Finset.mem_biUnion.mp hj
      have h1 : kronPowCoord c 0 idx = AddMonoidAlgebra.single 0 (1 : FieldE F U_idx) := rfl
      rw [h1, AddMonoidAlgebra.coeff_single] at hidx
      have hj0 : j = 0 := by
        have := Finsupp.support_single_subset hidx; exact Finset.mem_singleton.mp this
      subst hj0
      refine Finset.mem_image.mpr ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _, ?_⟩
      simp [Φ]
    | succ m ih =>
      intro k hk
      obtain ⟨idx, _, hidx⟩ := Finset.mem_biUnion.mp hk
      have hne : (kronPowCoord c (m + 1) idx).coeff k ≠ 0 := Finsupp.mem_support_iff.mp hidx
      change (kronCoord (kronPowCoord c m) c idx).coeff k ≠ 0 at hne
      dsimp only [kronCoord] at hne
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hne
      obtain ⟨j₁, hj₁, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finsupp.sum] at hne1
      obtain ⟨j₂, hj₂, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
      have hsum : j₁ + j₂ = k := by by_contra h; simp [h] at hne2
      have hj1_mem : j₁ ∈ suppR (kronPowCoord c m) :=
        Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hj₁⟩
      have hj2_mem : j₂ ∈ S := Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hj₂⟩
      obtain ⟨f, _, hf⟩ := Finset.mem_image.mp (ih hj1_mem)
      let f' : S → Fin (m + 2) := fun x =>
        if x.1 = j₂ then ⟨(f x).1 + 1, Nat.succ_lt_succ (f x).2⟩
        else ⟨(f x).1, Nat.lt_succ_of_lt (f x).2⟩
      refine Finset.mem_image.mpr ⟨f', Finset.mem_univ _, ?_⟩
      rw [← hsum, ← hf]
      dsimp only [Φ]
      have hsplit : ∑ x : S, ((f' x).1 : ℚ) * x.1 =
          ∑ x : S, ((f x).1 : ℚ) * x.1 + j₂ := by
        have hdiff : ∀ x : S, ((f' x).1 : ℚ) * x.1 =
            ((f x).1 : ℚ) * x.1 + if x = ⟨j₂, hj2_mem⟩ then j₂ else 0 := fun x => by
          dsimp only [f']
          by_cases hx : x = ⟨j₂, hj2_mem⟩
          · subst hx; simp [add_mul]
          · have hne' : x.1 ≠ j₂ := fun h => hx (Subtype.ext h)
            simp [hx, hne']
        simp_rw [hdiff]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      exact hsplit
  calc (suppR (kronPowCoord c m)).card
      ≤ (Finset.univ.image Φ).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (S → Fin (m + 1))).card := Finset.card_image_le
    _ = (m + 1) ^ S.card := by simp

/-- Laurent limit formula on `R = AddMonoidAlgebra E ℚ`. -/
private lemma tendsto_pRing_max {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → RingR F U_idx}
    (hc : ∃ idx, c idx ≠ 0) :
    Tendsto
      (fun m : ℕ =>
        sSup { r : ℝ | ∃ j : ℚ,
          (∃ idx, (kronPowCoord c m idx).coeff j ≠ 0) ∧
          r = Price.eval (some (scalePriceE (U_idx := U_idx) H))
                (coordTensor (FieldE F U_idx) (fun s => n s ^ m)
                  (fun idx => (kronPowCoord c m idx).coeff j)) - (j : ℝ) } / (m : ℝ))
      atTop (𝓝 (pRing H n c)) := by
  let fMax (m : ℕ) : ℝ :=
    sSup { r : ℝ | ∃ j : ℚ,
      (∃ idx, (kronPowCoord c m idx).coeff j ≠ 0) ∧
      r = Price.eval (some (scalePriceE (U_idx := U_idx) H))
            (coordTensor (FieldE F U_idx) (fun s => n s ^ m)
              (fun idx => (kronPowCoord c m idx).coeff j)) - (j : ℝ) }
  have hsand : ∀ m : ℕ, 0 < m →
      fMax m / (m : ℝ) ≤
        (H.scale * Real.log (normR H (fun s => n s ^ m) (kronPowCoord c m))) / (m : ℝ) ∧
      (H.scale * Real.log (normR H (fun s => n s ^ m) (kronPowCoord c m))) / (m : ℝ) ≤
        fMax m / (m : ℝ) + ((suppR c).card : ℝ) * H.scale * Real.log (m + 1 : ℝ) / (m : ℝ) := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let Sm := suppR (kronPowCoord c m)
    have hpow_ne := kronPowCoord_ne_zero hc m
    obtain ⟨idx₀, hidx₀⟩ := hpow_ne
    have hsupp_ne : (kronPowCoord c m idx₀).coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h => hidx₀ (AddMonoidAlgebra.coeff_injective (by simp [h]))
    obtain ⟨j₀, hj₀⟩ := hsupp_ne
    have hj₀_ne : ∃ idx, (kronPowCoord c m idx).coeff j₀ ≠ 0 :=
      ⟨idx₀, Finsupp.mem_support_iff.mp hj₀⟩
    let setM : Set ℝ := { r : ℝ | ∃ j : ℚ,
      (∃ idx, (kronPowCoord c m idx).coeff j ≠ 0) ∧
      r = Price.eval (some (scalePriceE (U_idx := U_idx) H))
            (coordTensor (FieldE F U_idx) (fun s => n s ^ m)
              (fun idx => (kronPowCoord c m idx).coeff j)) - (j : ℝ) }
    have hsetM_ne : setM.Nonempty := ⟨_, j₀, hj₀_ne, rfl⟩
    have hsetM_bdd : BddAbove setM := by
      refine ⟨H.scale * Real.log (normR H (fun s => n s ^ m) (kronPowCoord c m)), ?_⟩
      rintro _ ⟨j, hj_ne, rfl⟩
      have hj_mem : j ∈ Sm := by
        obtain ⟨idx, hidx⟩ := hj_ne
        exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hidx⟩
      have hterm : Real.exp (-(j : ℝ) / H.scale) * phiE H _ (fun idx => (kronPowCoord c m idx).coeff j) ≤
          normR H (fun s => n s ^ m) (kronPowCoord c m) :=
        Finset.single_le_sum (f := fun j : ℚ =>
          Real.exp (-(j : ℝ) / H.scale) * phiE H _ (fun idx => (kronPowCoord c m idx).coeff j))
          (fun _ _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (phiE_nonneg H _ _)) hj_mem
      rw [phiE_eq_exp_eval H hj_ne, ← Real.exp_add] at hterm
      have hlog := Real.log_le_log (Real.exp_pos _) hterm
      rw [Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt H.scale_pos)
      have hlhs : H.scale * (-(j : ℝ) / H.scale + Price.eval (some (scalePriceE H))
          (coordTensor (FieldE F U_idx) (fun s => n s ^ m)
            (fun idx => (kronPowCoord c m idx).coeff j)) / H.scale) =
          Price.eval (some (scalePriceE H))
            (coordTensor (FieldE F U_idx) (fun s => n s ^ m)
              (fun idx => (kronPowCoord c m idx).coeff j)) - (j : ℝ) := by
        field_simp [ne_of_gt H.scale_pos]; ring
      linarith
    constructor
    · refine div_le_div_of_nonneg_right (csSup_le hsetM_ne ?_) (le_of_lt hm_pos)
      rintro r hr
      -- Already proved as the upper bound in `hsetM_bdd`!
      obtain ⟨j, hj_ne, rfl⟩ := hr
      have hj_mem : j ∈ Sm := by
        obtain ⟨idx, hidx⟩ := hj_ne
        exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hidx⟩
      have hterm : Real.exp (-(j : ℝ) / H.scale) * phiE H _ (fun idx => (kronPowCoord c m idx).coeff j) ≤
          normR H (fun s => n s ^ m) (kronPowCoord c m) :=
        Finset.single_le_sum (f := fun j : ℚ =>
          Real.exp (-(j : ℝ) / H.scale) * phiE H _ (fun idx => (kronPowCoord c m idx).coeff j))
          (fun _ _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (phiE_nonneg H _ _)) hj_mem
      rw [phiE_eq_exp_eval H hj_ne, ← Real.exp_add] at hterm
      have hlog := Real.log_le_log (Real.exp_pos _) hterm
      rw [Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt H.scale_pos)
      have hlhs : H.scale * (-(j : ℝ) / H.scale + Price.eval (some (scalePriceE H))
          (coordTensor (FieldE F U_idx) (fun s => n s ^ m)
            (fun idx => (kronPowCoord c m idx).coeff j)) / H.scale) =
          Price.eval (some (scalePriceE H))
            (coordTensor (FieldE F U_idx) (fun s => n s ^ m)
              (fun idx => (kronPowCoord c m idx).coeff j)) - (j : ℝ) := by
        field_simp [ne_of_gt H.scale_pos]; ring
      linarith
    · have hsum_le : normR H (fun s => n s ^ m) (kronPowCoord c m) ≤
          ((m + 1 : ℝ) ^ (suppR c).card) * Real.exp (fMax m / H.scale) := by
        calc normR H (fun s => n s ^ m) (kronPowCoord c m)
            = ∑ j ∈ Sm, Real.exp (-(j : ℝ) / H.scale) * phiE H _ (fun idx => (kronPowCoord c m idx).coeff j) := rfl
          _ ≤ ∑ _j ∈ Sm, Real.exp (fMax m / H.scale) := by
              refine Finset.sum_le_sum fun j _ => ?_
              by_cases hj : ∃ idx, (kronPowCoord c m idx).coeff j ≠ 0
              · rw [phiE_eq_exp_eval H hj, ← Real.exp_add]
                apply Real.exp_le_exp.mpr
                have hle : Price.eval (some (scalePriceE H))
                    (coordTensor (FieldE F U_idx) (fun s => n s ^ m)
                      (fun idx => (kronPowCoord c m idx).coeff j)) - (j : ℝ) ≤ fMax m :=
                  le_csSup hsetM_bdd ⟨j, hj, rfl⟩
                have : -(j : ℝ) / H.scale + Price.eval (some (scalePriceE H))
                    (coordTensor (FieldE F U_idx) (fun s => n s ^ m)
                      (fun idx => (kronPowCoord c m idx).coeff j)) / H.scale =
                    (Price.eval (some (scalePriceE H))
                      (coordTensor (FieldE F U_idx) (fun s => n s ^ m)
                        (fun idx => (kronPowCoord c m idx).coeff j)) - (j : ℝ)) / H.scale := by
                  field_simp [ne_of_gt H.scale_pos]; ring
                rw [this]
                exact div_le_div_of_nonneg_right hle (le_of_lt H.scale_pos)
              · push Not at hj
                rw [phiE_eq_zero_of_zero H hj, mul_zero]
                exact le_of_lt (Real.exp_pos _)
          _ = (Sm.card : ℝ) * Real.exp (fMax m / H.scale) := by simp
          _ ≤ ((m + 1 : ℝ) ^ (suppR c).card) * Real.exp (fMax m / H.scale) := by
              refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
              exact_mod_cast suppR_kronPow_card_le c m
      have hlog := Real.log_le_log (normR_kronPow_pos H hc m) hsum_le
      rw [Real.log_mul (ne_of_gt (pow_pos (by positivity) _)) (ne_of_gt (Real.exp_pos _)),
        Real.log_pow, Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt H.scale_pos)
      rw [mul_add, mul_div_cancel₀ _ (ne_of_gt H.scale_pos)] at hmul
      rw [← add_div]
      refine div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_pos)
  have hlog_zero : Tendsto (fun m : ℕ => ((suppR c).card : ℝ) * H.scale * Real.log (m + 1 : ℝ) / (m : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun m : ℕ => Real.log (m + 1 : ℝ) / (m + 1 : ℝ)) atTop (𝓝 0) :=
      h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hratio : Tendsto (fun m : ℕ => ((m + 1 : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
      have : Tendsto (fun m : ℕ => (1 : ℝ) + 1 / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at this
      exact this.congr' (eventually_atTop.mpr ⟨1, fun m hm => by
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
        field_simp [hm0]⟩)
    have h3 : Tendsto (fun m : ℕ => Real.log (m + 1 : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
      have := h2.mul hratio; rw [mul_one] at this
      exact this.congr' (eventually_atTop.mpr ⟨1, fun m hm => by
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hm0, hm1]⟩)
    have h4 := h3.const_mul (((suppR c).card : ℝ) * H.scale)
    rw [mul_zero] at h4
    exact h4.congr fun m => by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_pRing H hc).sub hlog_zero)
    (tendsto_pRing H hc)
    (eventually_atTop.mpr ⟨1, fun m hm => by linarith [(hsand m hm).2]⟩)
    (eventually_atTop.mpr ⟨1, fun m hm => (hsand m hm).1⟩)

/-- `eval1` bound: evaluating `t ↦ 1` on an `R`-tensor with exponents `≤ M₀` obeys `H_E(c(1)) ≤ pRing c + M₀`. -/
private lemma eval1_le_pRing_add {n : Fin d → ℕ} {c_R : (∀ s, Fin (n s)) → RingR F U_idx}
    (hc : ∃ idx, c_R idx ≠ 0) (M₀ : ℚ)
    (hM₀ : ∀ idx, ∀ j ∈ (c_R idx).coeff.support, j ≤ M₀)
    (heval1_ne : ∃ idx, (c_R idx).coeff.sum (fun _ e => e) ≠ 0) :
    Price.eval (some (scalePriceE (U_idx := U_idx) H))
      (coordTensor (FieldE F U_idx) n (fun idx => (c_R idx).coeff.sum (fun _ e => e))) ≤
    pRing H n c_R + (M₀ : ℝ) := by
  let ev1 : RingR F U_idx →+* FieldE F U_idx :=
    { toFun := fun a => a.coeff.sum (fun _ e => e)
      map_one' := by
        have : (1 : RingR F U_idx) = AddMonoidAlgebra.single 0 1 := rfl
        rw [this, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]
      map_mul' := fun a b => by
        have h : ∀ (x y : RingR F U_idx), (x * y).coeff.sum (fun _ e => e) =
            (x.coeff.sum fun _ e => e) * (y.coeff.sum fun _ e => e) := fun x y => by
          rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          let S := (x.coeff.support ×ˢ y.coeff.support).image (fun p => p.1 + p.2)
          have hsub : (x * y).coeff.support ⊆ S := by
            intro k hk
            have hne := Finsupp.mem_support_iff.mp hk
            rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hne
            obtain ⟨m₁, hm₁, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            rw [Finsupp.sum] at hne1
            obtain ⟨m₂, hm₂, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
            have hsum : m₁ + m₂ = k := by by_contra h; simp [h] at hne2
            exact Finset.mem_image.mpr ⟨(m₁, m₂), Finset.mem_product.mpr ⟨hm₁, hm₂⟩, hsum⟩
          rw [Finset.sum_subset hsub (fun k _ hk => Finsupp.notMem_support_iff.mp hk)]
          calc ∑ k ∈ S, (x * y).coeff k
              = ∑ k ∈ S, ∑ p ∈ (x.coeff.support ×ˢ y.coeff.support).filter (fun p => p.1 + p.2 = k),
                  x.coeff p.1 * y.coeff p.2 := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
                simp_rw [Finsupp.sum]
                rw [← Finset.sum_product', Finset.sum_filter]
            _ = ∑ p ∈ x.coeff.support ×ˢ y.coeff.support, x.coeff p.1 * y.coeff p.2 :=
                Finset.sum_fiberwise_of_maps_to (g := fun p : ℚ × ℚ => p.1 + p.2)
                  (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩) _
            _ = ∑ m₁ ∈ x.coeff.support, ∑ m₂ ∈ y.coeff.support, x.coeff m₁ * y.coeff m₂ :=
                Finset.sum_product ..
        exact h a b
      map_zero' := by simp
      map_add' := fun a b => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] }
  have hbound_pow : ∀ m : ℕ, ∀ j ∈ suppR (kronPowCoord c_R m), j ≤ (m : ℚ) * M₀ := by
    intro m; induction m with
    | zero =>
      intro j hj
      obtain ⟨idx, _, hidx⟩ := Finset.mem_biUnion.mp hj
      have h1 : kronPowCoord c_R 0 idx = AddMonoidAlgebra.single 0 (1 : FieldE F U_idx) := rfl
      rw [h1, AddMonoidAlgebra.coeff_single] at hidx
      have hj0 : j = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hidx)
      subst hj0; simp
    | succ m ih =>
      intro k hk
      obtain ⟨idx, _, hidx⟩ := Finset.mem_biUnion.mp hk
      have hne := Finsupp.mem_support_iff.mp hidx
      change (kronCoord (kronPowCoord c_R m) c_R idx).coeff k ≠ 0 at hne
      dsimp only [kronCoord] at hne
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hne
      obtain ⟨j₁, hj₁, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finsupp.sum] at hne1
      obtain ⟨j₂, hj₂, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
      have hsum : j₁ + j₂ = k := by by_contra h; simp [h] at hne2
      have h1 := ih j₁ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hj₁⟩)
      have h2 := hM₀ _ j₂ hj₂
      push_cast; linarith
  have hpow_q_all : ∀ k : ℕ,
      MME.TensorQ.toQ (kronPow (coordTensor (FieldE F U_idx) n (fun idx => ev1 (c_R idx))) k) =
      MME.TensorQ.toQ (coordTensor (FieldE F U_idx) n (fun idx => ev1 (c_R idx))) ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ k ihk =>
      show MME.TensorQ.toQ (MME.TensorObj.kron _ _) = _
      rw [← MME.TensorQ.toQ_mul, ihk, pow_succ]
  have hphi_pow : ∀ m : ℕ, 0 < m →
      phiE H n (fun idx => ev1 (c_R idx)) ^ m ≤
        Real.exp ((m : ℝ) * (M₀ : ℝ) / H.scale) * normR H (fun s => n s ^ m) (kronPowCoord c_R m) := by
    intro m _
    have hpow_phi : phiE H n (fun idx => ev1 (c_R idx)) ^ m =
        phiE H (fun s => n s ^ m) (kronPowCoord (fun idx => ev1 (c_R idx)) m) := by
      have hiso := kronPow_iso_kronPowCoord (K := FieldE F U_idx) (by omega)
        (fun idx => ev1 (c_R idx)) m
      have hq := MME.TensorQ.toQ_eq_iff.mpr hiso
      rw [phiE, phiE, ← hq, hpow_q_all m, map_pow]
    rw [hpow_phi, ← map_kronPowCoord ev1 c_R m]
    have hsum_eq : (fun idx => ev1 (kronPowCoord c_R m idx)) =
        (fun idx => ∑ j ∈ suppR (kronPowCoord c_R m), (kronPowCoord c_R m idx).coeff j) := by
      funext idx
      change (kronPowCoord c_R m idx).coeff.sum (fun _ e => e) = _
      rw [Finsupp.sum]
      exact Finset.sum_subset (fun j hj => Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, hj⟩)
        (fun j _ hj => Finsupp.notMem_support_iff.mp hj)
    rw [hsum_eq]
    calc phiE H _ (fun idx => ∑ j ∈ suppR (kronPowCoord c_R m), (kronPowCoord c_R m idx).coeff j)
        ≤ ∑ j ∈ suppR (kronPowCoord c_R m), phiE H _ (fun idx => (kronPowCoord c_R m idx).coeff j) :=
          phiE_sum_le H _ _
      _ ≤ ∑ j ∈ suppR (kronPowCoord c_R m),
            Real.exp ((m : ℝ) * (M₀ : ℝ) / H.scale) *
            (Real.exp (-(j : ℝ) / H.scale) * phiE H _ (fun idx => (kronPowCoord c_R m idx).coeff j)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [← mul_assoc, ← Real.exp_add]
          refine le_mul_of_one_le_left (phiE_nonneg H _ _) ?_
          rw [Real.one_le_exp_iff]
          have hjle : (j : ℝ) ≤ (m : ℝ) * (M₀ : ℝ) := by
            exact_mod_cast hbound_pow m j hj
          have : (m : ℝ) * (M₀ : ℝ) / H.scale + -(j : ℝ) / H.scale =
              ((m : ℝ) * (M₀ : ℝ) - (j : ℝ)) / H.scale := by ring
          rw [this]
          exact div_nonneg (by linarith) (le_of_lt H.scale_pos)
      _ = Real.exp ((m : ℝ) * (M₀ : ℝ) / H.scale) * normR H _ (kronPowCoord c_R m) :=
          (Finset.mul_sum _ _ _).symm
  have ht := (tendsto_pRing H hc).add_const (M₀ : ℝ)
  refine ge_of_tendsto ht (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hphi_pos : 0 < phiE H n (fun idx => ev1 (c_R idx)) :=
    lt_of_lt_of_le zero_lt_one (one_le_phiE H heval1_ne)
  have hlog := Real.log_le_log (pow_pos hphi_pos m) (hphi_pow m hm)
  rw [Real.log_pow, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (normR_kronPow_pos H hc m)),
    Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt H.scale_pos)
  rw [mul_add, mul_div_cancel₀ _ (ne_of_gt H.scale_pos)] at hmul
  have hlhs : H.scale * ((m : ℝ) * Real.log (phiE H n (fun idx => ev1 (c_R idx)))) =
      (m : ℝ) * Price.eval (some (scalePriceE (U_idx := U_idx) H))
        (coordTensor (FieldE F U_idx) n (fun idx => ev1 (c_R idx))) := by
    show H.scale * ((m : ℝ) * Real.log (phiE H n _)) =
      (m : ℝ) * ((scalePriceE (U_idx := U_idx) H).scale * Real.log (phiE H n _))
    rw [scalePriceE_scale H]; ring
  rw [hlhs] at hmul
  have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hm_pos)
  rw [mul_div_cancel_left₀ _ (ne_of_gt hm_pos), add_div, mul_div_cancel_left₀ _ (ne_of_gt hm_pos)] at hdiv
  change Price.eval (some (scalePriceE (U_idx := U_idx) H))
    (coordTensor (FieldE F U_idx) n (fun idx => ev1 (c_R idx))) ≤ _
  linarith

/-! ### `N_P b` and `pPoly b` on `Polynomial (FieldE F U_idx)` -/

private def degBound {n : Fin d → ℕ} (c : (∀ s, Fin (n s)) → Polynomial (FieldE F U_idx)) : ℕ :=
  Finset.univ.sup fun idx => (c idx).natDegree

private def normP (b : ℝ) (n : Fin d → ℕ)
    (c : (∀ s, Fin (n s)) → Polynomial (FieldE F U_idx)) : ℝ :=
  ∑ i ∈ Finset.range (degBound c + 1),
    Real.exp (-b * (i : ℝ) / H.scale) * phiE H n (fun idx => (c idx).coeff i)


private def pPoly (b : ℝ) (n : Fin d → ℕ)
    (c : (∀ s, Fin (n s)) → Polynomial (FieldE F U_idx)) : ℝ :=
  (SimpleOmega94.laurent_poly_kron (FieldE F U_idx) hd (scalePriceE (U_idx := U_idx) H)).choose b n c

private lemma tendsto_pPoly (b : ℝ) {n : Fin d → ℕ}
    {c : (∀ s, Fin (n s)) → Polynomial (FieldE F U_idx)} (hc : ∃ idx, c idx ≠ 0) :
    Tendsto (fun m : ℕ =>
      (H.scale * Real.log (normP H b (fun s => n s ^ m) (kronPowCoord c m))) / (m : ℝ))
      atTop (𝓝 (pPoly H b n c)) := by
  have hspec :=
    (SimpleOmega94.laurent_poly_kron (FieldE F U_idx) hd (scalePriceE (U_idx := U_idx) H)).choose_spec.1
      b n c hc
  refine hspec.congr fun m => ?_
  dsimp only [normP, degBound, phiE]
  rw [scalePriceE_scale H]
  rfl

private lemma pPoly_kron_eq {b : ℝ} (hb : 0 < b) {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → Polynomial (FieldE F U_idx)}
    {c₂ : (∀ s, Fin (n₂ s)) → Polynomial (FieldE F U_idx)}
    (h₁ : ∃ idx, c₁ idx ≠ 0) (h₂ : ∃ idx, c₂ idx ≠ 0) :
    pPoly H b (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) = pPoly H b n₁ c₁ + pPoly H b n₂ c₂ :=
  (SimpleOmega94.laurent_poly_kron (FieldE F U_idx) hd (scalePriceE (U_idx := U_idx) H)).choose_spec.2.1
    b hb n₁ n₂ c₁ c₂ h₁ h₂

private lemma pPoly_mono {b : ℝ} (hb : 0 < b) {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → Polynomial (FieldE F U_idx)}
    {c₂ : (∀ s, Fin (n₂ s)) → Polynomial (FieldE F U_idx)}
    (hc₁ : ∃ idx, c₁ idx ≠ 0)
    (hres : CoordRestrictOver Set.univ c₁ c₂) :
    pPoly H b n₁ c₁ ≤ pPoly H b n₂ c₂ := by
  obtain ⟨M, _, hM⟩ := hres
  exact (SimpleOmega94.laurent_poly_kron (FieldE F U_idx) hd (scalePriceE (U_idx := U_idx) H)).choose_spec.2.2
    b hb n₁ n₂ c₁ c₂ hc₁ ⟨M, hM⟩

/-- Embed `Polynomial E` into `R = AddMonoidAlgebra E ℚ` via `x ↦ t^(1/k)` (`k > 0`). -/
private def polyToRingR (k : ℕ) : Polynomial (FieldE F U_idx) →+* RingR F U_idx :=
  Polynomial.eval₂RingHom (algebraMap (FieldE F U_idx) (RingR F U_idx))
    (AddMonoidAlgebra.single (1 / (k : ℚ)) (1 : FieldE F U_idx))

omit [Infinite F] in
private lemma polyToRingR_coeff {k : ℕ} (hk : 0 < k) (p : Polynomial (FieldE F U_idx)) (q : ℚ) :
    (polyToRingR k p).coeff q =
      if hex : ∃ i : ℕ, (i : ℚ) / (k : ℚ) = q then
        p.coeff (Classical.choose hex)
      else 0 := by
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hpow : ∀ i : ℕ, (AddMonoidAlgebra.single (1 / (k : ℚ)) (1 : FieldE F U_idx) : RingR F U_idx) ^ i =
      AddMonoidAlgebra.single ((i : ℚ) / (k : ℚ)) 1 := fun i => by
    induction i with
    | zero => simp; rfl
    | succ i ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1; push_cast; ring
  have hsum : polyToRingR k p =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        AddMonoidAlgebra.single ((i : ℚ) / (k : ℚ)) (p.coeff i) := by
    rw [polyToRingR, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpow i, algebraMap_fieldE_ringR, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → RingR F U_idx),
      (∑ i ∈ s, f i).coeff q = ∑ i ∈ s, (f i).coeff q := fun s f => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  rw [hsum, hsum_coeff]
  by_cases hex : ∃ i : ℕ, (i : ℚ) / (k : ℚ) = q
  · rw [dif_pos hex]
    set i₀ := Classical.choose hex
    have hi₀ : (i₀ : ℚ) / (k : ℚ) = q := Classical.choose_spec hex
    by_cases hlt : i₀ < p.natDegree + 1
    · rw [Finset.sum_eq_single i₀]
      · rw [AddMonoidAlgebra.coeff_single, hi₀, Finsupp.single_eq_same]
      · intro i _ hne
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
        intro heq; apply hne
        have : (i₀ : ℚ) = (i : ℚ) := (div_left_inj' hk_ne).mp (hi₀.trans heq)
        exact (by exact_mod_cast this : i₀ = i).symm
      · intro h; exact absurd (Finset.mem_range.mpr hlt) h
    · have hzero : p.coeff i₀ = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hzero]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
      intro heq
      have : (i₀ : ℚ) = (i : ℚ) := (div_left_inj' hk_ne).mp (hi₀.trans heq)
      have hi_eq : i = i₀ := (by exact_mod_cast this : i₀ = i).symm
      exact hlt (hi_eq ▸ Finset.mem_range.mp hi)
  · rw [dif_neg hex]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (fun h => hex ⟨i, h.symm⟩)]

private lemma normR_polyToRingR {k : ℕ} (hk : 0 < k) {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → Polynomial (FieldE F U_idx)) :
    normR H n (fun idx => polyToRingR k (c idx)) = normP H (1 / (k : ℝ)) n c := by
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  let S : Finset ℚ := (Finset.range (degBound c + 1)).image (fun i : ℕ => (i : ℚ) / (k : ℚ))
  have hsub : suppR (fun idx => polyToRingR k (c idx)) ⊆ S := by
    intro q hq
    obtain ⟨idx, _, hidx⟩ := Finset.mem_biUnion.mp hq
    have hne := Finsupp.mem_support_iff.mp hidx
    rw [polyToRingR_coeff hk] at hne
    by_cases hex : ∃ i : ℕ, (i : ℚ) / (k : ℚ) = q
    · rw [dif_pos hex] at hne
      set i₀ := Classical.choose hex
      have hi₀ : (i₀ : ℚ) / (k : ℚ) = q := Classical.choose_spec hex
      have hle : i₀ ≤ (c idx).natDegree := Polynomial.le_natDegree_of_ne_zero hne
      have hle' : i₀ ≤ degBound c := le_trans hle (Finset.le_sup (f := fun i => (c i).natDegree) (Finset.mem_univ idx))
      exact Finset.mem_image.mpr ⟨i₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hle'), hi₀⟩
    · rw [dif_neg hex] at hne; exact absurd rfl hne
  rw [normR_eq_sum_of_subset H _ S hsub, Finset.sum_image (fun a _ b _ h => by
    have : (a : ℚ) = (b : ℚ) := (div_left_inj' hk_ne).mp h
    exact_mod_cast this), normP]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcoeff_eq : (fun idx => (polyToRingR k (c idx)).coeff ((i : ℚ) / (k : ℚ))) =
      fun idx => (c idx).coeff i := by
    funext idx
    rw [polyToRingR_coeff hk, dif_pos ⟨i, rfl⟩]
    have hch : Classical.choose (⟨i, rfl⟩ : ∃ j : ℕ, (j : ℚ) / (k : ℚ) = (i : ℚ) / (k : ℚ)) = i := by
      have h := Classical.choose_spec (⟨i, rfl⟩ : ∃ j : ℕ, (j : ℚ) / (k : ℚ) = (i : ℚ) / (k : ℚ))
      exact_mod_cast (div_left_inj' hk_ne).mp h
    rw [hch]
  rw [hcoeff_eq]
  congr 2; push_cast; ring

private lemma pRing_polyToRingR {k : ℕ} (hk : 0 < k) {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → Polynomial (FieldE F U_idx)) (hc : ∃ idx, c idx ≠ 0) :
    pRing H n (fun idx => polyToRingR k (c idx)) = pPoly H (1 / (k : ℝ)) n c := by
  have hinj : Function.Injective (polyToRingR (F := F) (U_idx := U_idx) k) := by
    intro p q hpq
    ext i
    have h1 := congrArg (fun x : RingR F U_idx => x.coeff ((i : ℚ) / (k : ℚ))) hpq
    rw [polyToRingR_coeff hk, polyToRingR_coeff hk, dif_pos ⟨i, rfl⟩, dif_pos ⟨i, rfl⟩] at h1
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    have hch : Classical.choose (⟨i, rfl⟩ : ∃ j : ℕ, (j : ℚ) / (k : ℚ) = (i : ℚ) / (k : ℚ)) = i := by
      have h := Classical.choose_spec (⟨i, rfl⟩ : ∃ j : ℕ, (j : ℚ) / (k : ℚ) = (i : ℚ) / (k : ℚ))
      exact_mod_cast (div_left_inj' hk_ne).mp h
    rwa [hch] at h1
  have hiff : (∃ idx, polyToRingR k (c idx) ≠ 0) ↔ (∃ idx, c idx ≠ 0) := by
    constructor
    · rintro ⟨idx, h⟩; exact ⟨idx, fun h0 => h (by rw [h0, map_zero])⟩
    · rintro ⟨idx, h⟩; exact ⟨idx, fun h0 => h ((map_eq_zero_iff _ hinj).mp h0)⟩
  have hc' := hiff.mpr hc
  have h1 := tendsto_pRing H hc'
  have h2 := tendsto_pPoly H (1 / (k : ℝ)) hc
  have heq : (fun m : ℕ => (H.scale * Real.log (normR H _ (kronPowCoord (fun idx => polyToRingR k (c idx)) m))) / (m : ℝ)) =
      (fun m : ℕ => (H.scale * Real.log (normP H (1 / (k : ℝ)) _ (kronPowCoord c m))) / (m : ℝ)) := by
    funext m
    rw [← map_kronPowCoord (polyToRingR k) c m, normR_polyToRingR H hk]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

end LaurentNorms

section UnrollHelpers

private def unrollEquiv (a : ℕ) : ∀ m : ℕ, Fin (a ^ m) ≃ (Fin m → Fin a)
  | 0 =>
    { toFun := fun _ q => Fin.elim0 q
      invFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      left_inv := fun i => Fin.ext (by have := i.2; simp only [pow_zero] at this; dsimp only; omega)
      right_inv := fun f => funext fun q => Fin.elim0 q }
  | m + 1 =>
    { toFun := fun i =>
        let p := finProdFinEquiv.symm (Fin.cast (Nat.pow_succ a m) i)
        Fin.snoc (α := fun _ => Fin a) (unrollEquiv a m p.1) p.2
      invFun := fun f =>
        Fin.cast (Nat.pow_succ a m).symm
          (finProdFinEquiv ((unrollEquiv a m).symm (fun q => f q.castSucc), f (Fin.last m)))
      left_inv := fun i => by
        dsimp only
        have h1 : (fun q : Fin m =>
            Fin.snoc (α := fun _ => Fin a)
              (unrollEquiv a m (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ a m) i)).1)
              (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ a m) i)).2 q.castSucc) =
            unrollEquiv a m (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ a m) i)).1 := by
          funext q; exact Fin.snoc_castSucc _ _ q
        rw [h1, Equiv.symm_apply_apply, Fin.snoc_last, Prod.mk.eta, Equiv.apply_symm_apply]
        exact Fin.ext rfl
      right_inv := fun f => by
        dsimp only
        have hcast : Fin.cast (Nat.pow_succ a m) (Fin.cast (Nat.pow_succ a m).symm
            (finProdFinEquiv ((unrollEquiv a m).symm (fun q => f q.castSucc), f (Fin.last m)))) =
            finProdFinEquiv ((unrollEquiv a m).symm (fun q => f q.castSucc), f (Fin.last m)) :=
          Fin.ext rfl
        rw [hcast, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        funext q; refine Fin.lastCases ?_ ?_ q
        · exact Fin.snoc_last _ _
        · intro i; exact Fin.snoc_castSucc _ _ i }

private lemma bigKronCoord_eq_prod {d : ℕ} {A : Type} [CommSemiring A] {dims : Fin d → ℕ} :
    ∀ (m : ℕ) (B : Fin m → ((∀ s, Fin (dims s)) → A)) (idx : ∀ s, Fin (dims s ^ m)),
      bigKronCoord B idx = ∏ q : Fin m, B q (fun s => unrollEquiv (dims s) m (idx s) q)
  | 0, _, _ => by simp [bigKronCoord]
  | m + 1, B, idx => by
    change kronCoord (bigKronCoord (fun i => B i.castSucc)) (B (Fin.last m)) idx = _
    dsimp only [kronCoord]
    rw [bigKronCoord_eq_prod m (fun i => B i.castSucc), Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun q _ => ?_
      congr 1; funext s
      have hcast : Fin.cast (Nat.pow_succ (dims s) m) (idx s) = idx s := Fin.ext rfl
      show unrollEquiv (dims s) m (finProdFinEquiv.symm (idx s)).1 q =
        Fin.snoc (α := fun _ => Fin (dims s))
          (unrollEquiv (dims s) m (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ (dims s) m) (idx s))).1)
          (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ (dims s) m) (idx s))).2 q.castSucc
      rw [Fin.snoc_castSucc, hcast]
    · congr 1; funext s
      have hcast : Fin.cast (Nat.pow_succ (dims s) m) (idx s) = idx s := Fin.ext rfl
      show (finProdFinEquiv.symm (idx s)).2 =
        Fin.snoc (α := fun _ => Fin (dims s))
          (unrollEquiv (dims s) m (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ (dims s) m) (idx s))).1)
          (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ (dims s) m) (idx s))).2 (Fin.last m)
      rw [Fin.snoc_last, hcast]

private lemma kronPowCoord_eq_prod {d : ℕ} {A : Type} [CommSemiring A] {dims : Fin d → ℕ}
    (c : (∀ s, Fin (dims s)) → A) (m : ℕ) (idx : ∀ s, Fin (dims s ^ m)) :
    kronPowCoord c m idx = ∏ q : Fin m, c (fun s => unrollEquiv (dims s) m (idx s) q) := by
  have heq : ∀ k : ℕ, kronPowCoord c k = bigKronCoord (fun _ : Fin k => c) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      funext i
      change kronCoord (kronPowCoord c k) c i = kronCoord (bigKronCoord (fun _ : Fin k => c)) c i
      rw [ih]
  rw [heq m, bigKronCoord_eq_prod]

/-- Coordinate reindexing `Fin ((n₁ s * n₂ s) ^ m) ≃ Fin (n₁ s ^ m * n₂ s ^ m)`. -/
private def unrollKronEquiv {d : ℕ} {n₁ n₂ : Fin d → ℕ} (m : ℕ) (s : Fin d) :
    Fin ((n₁ s * n₂ s) ^ m) ≃ Fin (n₁ s ^ m * n₂ s ^ m) :=
  (unrollEquiv (n₁ s * n₂ s) m).trans
    ((Equiv.piCongrRight fun _ => finProdFinEquiv.symm).trans
      ((Equiv.arrowProdEquivProdArrow _ _ _).trans
        ((Equiv.prodCongr (unrollEquiv (n₁ s) m).symm (unrollEquiv (n₂ s) m).symm).trans
          finProdFinEquiv)))

end UnrollHelpers

section LaurentNormsMult

variable {F : Type} [Field F] [Infinite F] {U_idx : Type}
variable {d : ℕ} {hd : 1 < d} (H : ScalePrice F d hd)

private lemma pRing_kron_eq {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → RingR F U_idx} {c₂ : (∀ s, Fin (n₂ s)) → RingR F U_idx}
    (h₁ : ∃ idx, c₁ idx ≠ 0) (h₂ : ∃ idx, c₂ idx ≠ 0) :
    pRing H (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) = pRing H n₁ c₁ + pRing H n₂ c₂ := by
  let S := suppR c₁ ∪ suppR c₂
  have hS_ne : S.Nonempty := by
    obtain ⟨idx, hidx⟩ := h₁
    have hne : (c₁ idx).coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h => hidx (AddMonoidAlgebra.coeff_injective (by simp [h]))
    obtain ⟨q, hq⟩ := hne
    exact ⟨q, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, hq⟩)⟩
  let q₀ : ℚ := S.min' hS_ne
  let k : ℕ := ∏ q ∈ S, (q - q₀).den
  have hk_pos : 0 < k := Finset.prod_pos fun q _ => (q - q₀).pos
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
  have hshift_poly : ∀ {n : Fin d → ℕ} (c : (∀ s, Fin (n s)) → RingR F U_idx), suppR c ⊆ S →
      ∃ P : (∀ s, Fin (n s)) → Polynomial (FieldE F U_idx),
        ∀ idx, polyToRingR k (P idx) = AddMonoidAlgebra.single (-q₀) (1 : FieldE F U_idx) * c idx := by
    intro n c hcS
    have hex_nat : ∀ q ∈ S, ∃ i : ℕ, (i : ℚ) / (k : ℚ) = q - q₀ := fun q hq => by
      set x := q - q₀
      have hge : 0 ≤ x := sub_nonneg.mpr (Finset.min'_le S q hq)
      have hnum_nn : 0 ≤ x.num := Rat.num_nonneg.mpr hge
      have hden_dvd : x.den ∣ k := Finset.dvd_prod_of_mem (fun y => (y - q₀).den) hq
      obtain ⟨m_div, hm_div⟩ := hden_dvd
      refine ⟨x.num.toNat * m_div, ?_⟩
      have hnum_eq : (x.num.toNat : ℚ) = (x.num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnum_nn
      have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have hm_ne : (m_div : ℚ) ≠ 0 := by
        intro h0; apply hk_ne; rw [hm_div]; push_cast; rw [h0, mul_zero]
      rw [hm_div]; push_cast; rw [hnum_eq]
      have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      conv_rhs => rw [hx]
      field_simp [hden_ne, hm_ne]
    refine ⟨fun idx => ∑ q ∈ S.attach,
        Polynomial.C ((c idx).coeff q.1) *
          Polynomial.X ^ (Classical.choose (hex_nat q.1 q.2)),
      fun idx => ?_⟩
    have hpow : ∀ i : ℕ, (AddMonoidAlgebra.single (1 / (k : ℚ)) (1 : FieldE F U_idx) : RingR F U_idx) ^ i =
        AddMonoidAlgebra.single ((i : ℚ) / (k : ℚ)) 1 := fun i => by
      induction i with
      | zero => simp; rfl
      | succ i ih =>
        rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1; push_cast; ring
    have hP_eval : polyToRingR k (∑ q ∈ S.attach,
        Polynomial.C ((c idx).coeff q.1) * Polynomial.X ^ (Classical.choose (hex_nat q.1 q.2))) =
        ∑ q ∈ S, AddMonoidAlgebra.single (q - q₀) ((c idx).coeff q) := by
      rw [map_sum]
      conv_lhs =>
        arg 2; ext q
        rw [map_mul, map_pow, polyToRingR, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.eval₂_X, algebraMap_fieldE_ringR, hpow,
          Classical.choose_spec (hex_nat q.1 q.2), AddMonoidAlgebra.single_mul_single,
          zero_add, mul_one]
      exact Finset.sum_attach S (fun q => AddMonoidAlgebra.single (q - q₀) ((c idx).coeff q))
    rw [hP_eval]
    have hc_sum : c idx = ∑ q ∈ S, AddMonoidAlgebra.single q ((c idx).coeff q) := by
      apply AddMonoidAlgebra.coeff_injective
      ext r
      have hsum_c : ∀ (T : Finset ℚ) (f : ℚ → RingR F U_idx),
          (∑ q ∈ T, f q).coeff r = ∑ q ∈ T, (f q).coeff r := fun T f => by
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, ih]
      rw [hsum_c]
      by_cases hr : r ∈ S
      · rw [Finset.sum_eq_single r]
        · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        · intro q _ hqr; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hqr.symm]
        · intro h; exact absurd hr h
      · have hzero : (c idx).coeff r = 0 := by
          by_contra hne
          exact hr (hcS (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hne⟩))
        rw [hzero]
        refine (Finset.sum_eq_zero fun q hq => ?_).symm
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (fun (h : r = q) => hr (h ▸ hq))]
    conv_rhs => rw [hc_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [AddMonoidAlgebra.single_mul_single, one_mul, neg_add_eq_sub]
  obtain ⟨P₁, hP₁⟩ := hshift_poly c₁ Finset.subset_union_left
  obtain ⟨P₂, hP₂⟩ := hshift_poly c₂ Finset.subset_union_right
  have hsing_ne : ∀ r : ℚ, (AddMonoidAlgebra.single r (1 : FieldE F U_idx) : RingR F U_idx) ≠ 0 := by
    intro r h0
    have := congrArg (fun x : RingR F U_idx => x.coeff r) h0
    simp [AddMonoidAlgebra.coeff_single] at this
  have hP₁_ne : ∃ idx, P₁ idx ≠ 0 := by
    obtain ⟨idx, hidx⟩ := h₁
    refine ⟨idx, fun h0 => ?_⟩
    have h1 := hP₁ idx; rw [h0, map_zero] at h1
    exact mul_ne_zero (hsing_ne (-q₀)) hidx h1.symm
  have hP₂_ne : ∃ idx, P₂ idx ≠ 0 := by
    obtain ⟨idx, hidx⟩ := h₂
    refine ⟨idx, fun h0 => ?_⟩
    have h1 := hP₂ idx; rw [h0, map_zero] at h1
    exact mul_ne_zero (hsing_ne (-q₀)) hidx h1.symm
  have hkron_eq : (fun idx => polyToRingR k (kronCoord P₁ P₂ idx)) =
      (fun idx => AddMonoidAlgebra.single (-q₀ + -q₀) (1 : FieldE F U_idx) * kronCoord c₁ c₂ idx) := by
    funext idx
    simp only [kronCoord, map_mul, hP₁, hP₂]
    have hsing : (AddMonoidAlgebra.single (-q₀) (1 : FieldE F U_idx) : RingR F U_idx) *
        AddMonoidAlgebra.single (-q₀) 1 = AddMonoidAlgebra.single (-q₀ + -q₀) 1 := by
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
    rw [← hsing]; ring
  have h1_val : pPoly H (1 / (k : ℝ)) n₁ P₁ = pRing H n₁ c₁ - ((-q₀ : ℚ) : ℝ) := by
    rw [← pRing_polyToRingR H hk_pos P₁ hP₁_ne]
    have : (fun idx => polyToRingR k (P₁ idx)) =
        (fun idx => AddMonoidAlgebra.single (-q₀) (1 : FieldE F U_idx) * c₁ idx) := funext hP₁
    rw [this, pRing_smul_single H (-q₀) h₁]
  have h2_val : pPoly H (1 / (k : ℝ)) n₂ P₂ = pRing H n₂ c₂ - ((-q₀ : ℚ) : ℝ) := by
    rw [← pRing_polyToRingR H hk_pos P₂ hP₂_ne]
    have : (fun idx => polyToRingR k (P₂ idx)) =
        (fun idx => AddMonoidAlgebra.single (-q₀) (1 : FieldE F U_idx) * c₂ idx) := funext hP₂
    rw [this, pRing_smul_single H (-q₀) h₂]
  have h12_val : pPoly H (1 / (k : ℝ)) (fun s => n₁ s * n₂ s) (kronCoord P₁ P₂) =
      pRing H (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) - ((-q₀ + -q₀ : ℚ) : ℝ) := by
    rw [← pRing_polyToRingR H hk_pos (kronCoord P₁ P₂) (kronCoord_ne_zero hP₁_ne hP₂_ne), hkron_eq,
      pRing_smul_single H (-q₀ + -q₀) (kronCoord_ne_zero h₁ h₂)]
  have hb_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hmult := pPoly_kron_eq H hb_pos hP₁_ne hP₂_ne
  rw [h1_val, h2_val, h12_val, Rat.cast_add] at hmult
  linarith

/-- Valuation scaling of `pRing`: for `g ∈ R` with `valR g = ↑q` and nonzero `c`,
`pRing (g • c) = pRing c - q`. -/
private lemma pRing_smul_eq {g : RingR F U_idx} {q : ℚ} (hg : valR g = ↑q)
    {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → RingR F U_idx} (hc : ∃ idx, c idx ≠ 0) :
    pRing H n (fun idx => g * c idx) = pRing H n c - (q : ℝ) := by
  have hg_ne : g ≠ 0 := by
    intro h0; rw [h0, valR_zero] at hg; exact WithTop.top_ne_coe hg
  let u1 : (∀ _ : Fin d, Fin 1) → RingR F U_idx := fun _ => g
  have hu1_ne : ∃ idx, u1 idx ≠ 0 := ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, hg_ne⟩
  have hp_u1 : pRing H (fun _ => 1) u1 = -(q : ℝ) := by
    have hpow_u1 : ∀ m : ℕ, kronPowCoord u1 m = fun _ => g ^ m := fun m => by
      induction m with
      | zero => funext _; rfl
      | succ m ih =>
        funext idx
        change kronCoord (kronPowCoord u1 m) u1 idx = g ^ (m + 1)
        simp only [kronCoord, ih, u1, pow_succ]
    have hval1 : valR (1 : RingR F U_idx) = (0 : WithTop ℚ) := by
      have h1 : (1 : RingR F U_idx) = AddMonoidAlgebra.single 0 (1 : FieldE F U_idx) := rfl
      rw [h1, valR, AddMonoidAlgebra.coeff_single, Finsupp.support_single (hb := one_ne_zero)]
      rfl
    have hval_pow : ∀ m : ℕ, valR (g ^ m) = ↑((m : ℚ) * q) := fun m => by
      induction m with
      | zero => simp [hval1]
      | succ m ih =>
        rw [pow_succ, valR_mul H, ih, hg, ← WithTop.coe_add]
        congr 1; push_cast; ring
    have heval_scalar : ∀ (m : ℕ) (e : FieldE F U_idx), e ≠ 0 →
        Price.eval (some (scalePriceE (U_idx := U_idx) H))
          (coordTensor (FieldE F U_idx) (fun _ => 1 ^ m) (fun _ => e)) = 0 := by
      intro m e he
      have heq1 : EquivCoord (fun _ : ∀ _ : Fin d, Fin (1 ^ m) => e)
          (fun _ : ∀ _ : Fin d, Fin 1 => e) :=
        ⟨fun _ => finCongr (one_pow m), fun _ => rfl⟩
      have hphi1 : phiE H (fun _ => 1 ^ m) (fun _ => e) = phiE H (fun _ => 1) (fun _ => e) :=
        le_antisymm (phiE_mono H (equivCoord_restrict (S := Set.univ) trivial trivial heq1))
          (phiE_mono H (equivCoord_restrict (S := Set.univ) trivial trivial (equivCoord_symm heq1)))
      have hiso2 : MME.TensorObj.Isomorphic
          (coordTensor (FieldE F U_idx) (fun _ : Fin d => 1) (fun _ => e))
          (coordTensor (FieldE F U_idx) (fun _ : Fin d => 1) (fun _ => (1 : FieldE F U_idx))) := by
        simpa [mul_one] using (coordTensor_smul_iso (K := FieldE F U_idx) (Nat.zero_lt_of_lt hd)
          e he (fun _ : ∀ _ : Fin d, Fin 1 => (1 : FieldE F U_idx)))
      have hiso3 := (oneObj_iso_coordTensor (K := FieldE F U_idx) (Nat.zero_lt_of_lt hd)).symm
      have hq : MME.TensorQ.toQ (coordTensor (FieldE F U_idx) (fun _ => 1) (fun _ => e)) =
          (1 : MME.TensorQ (FieldE F U_idx) d) := by
        calc MME.TensorQ.toQ (coordTensor (FieldE F U_idx) (fun _ => 1) (fun _ => e))
            = MME.TensorQ.toQ (coordTensor (FieldE F U_idx) (fun _ => 1) (fun _ => 1)) :=
              MME.TensorQ.toQ_eq_iff.mpr hiso2
          _ = MME.TensorQ.toQ (MME.TensorObj.oneObj : MME.TensorObj (FieldE F U_idx) d) :=
              MME.TensorQ.toQ_eq_iff.mpr hiso3
          _ = 1 := rfl
      have hphi := phiE_eq_exp_eval H (n := fun _ => 1 ^ m)
        (c := fun _ => e) ⟨fun _ => ⟨0, by simp⟩, he⟩
      have hphi_eq1 : phiE H (fun _ => 1 ^ m) (fun _ => e) = 1 := by
        rw [hphi1, phiE, hq, map_one]
      rw [hphi_eq1] at hphi
      have hlog := congrArg Real.log hphi
      rw [Real.log_one, Real.log_exp] at hlog
      exact (div_eq_zero_iff.mp hlog.symm).resolve_right (ne_of_gt H.scale_pos)
    have ht := tendsto_pRing_max H hu1_ne
    have hconst : Tendsto (fun _ : ℕ => -(q : ℝ)) atTop (𝓝 (-(q : ℝ))) := tendsto_const_nhds
    refine tendsto_nhds_unique ht (hconst.congr' (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩))
    dsimp only
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    have hmin_eq : (g ^ m).coeff.support.min = ↑((m : ℚ) * q) := hval_pow m
    have hmem_min : (m : ℚ) * q ∈ (g ^ m).coeff.support := Finset.mem_of_min hmin_eq
    have hsup_eq : sSup { r : ℝ | ∃ j : ℚ,
        (∃ idx : ∀ _ : Fin d, Fin (1 ^ m), (kronPowCoord u1 m idx).coeff j ≠ 0) ∧
        r = Price.eval (some (scalePriceE (U_idx := U_idx) H))
              (coordTensor (FieldE F U_idx) (fun _ => 1 ^ m)
                (fun idx => (kronPowCoord u1 m idx).coeff j)) - (j : ℝ) } =
        -((m : ℝ) * (q : ℝ)) := by
      apply le_antisymm
      · refine csSup_le ⟨-((m : ℝ) * (q : ℝ)), (m : ℚ) * q, ?_, ?_⟩ ?_
        · exact ⟨fun _ => ⟨0, by simp⟩, by rw [hpow_u1]; exact Finsupp.mem_support_iff.mp hmem_min⟩
        · simp only [hpow_u1]
          rw [heval_scalar m _ (Finsupp.mem_support_iff.mp hmem_min), zero_sub,
            Rat.cast_mul, Rat.cast_natCast]
        · rintro _ ⟨j, ⟨idx, hj_ne⟩, rfl⟩
          rw [hpow_u1] at hj_ne ⊢
          rw [heval_scalar m _ hj_ne, zero_sub]
          have hj_mem : j ∈ (g ^ m).coeff.support := Finsupp.mem_support_iff.mpr hj_ne
          have hle_q : (m : ℚ) * q ≤ j := by
            have := Finset.min_le hj_mem
            rw [hmin_eq] at this
            exact WithTop.coe_le_coe.mp this
          have hle_r : (m : ℝ) * (q : ℝ) ≤ (j : ℝ) := by
            simpa [Rat.cast_mul, Rat.cast_natCast] using (Rat.cast_le (K := ℝ).mpr hle_q)
          linarith
      · refine le_csSup ?_ ⟨(m : ℚ) * q,
          ⟨fun _ => ⟨0, by simp⟩, by rw [hpow_u1]; exact Finsupp.mem_support_iff.mp hmem_min⟩, ?_⟩
        · refine ⟨-((m : ℝ) * (q : ℝ)), ?_⟩
          rintro _ ⟨j, ⟨idx, hj_ne⟩, rfl⟩
          rw [hpow_u1] at hj_ne ⊢
          rw [heval_scalar m _ hj_ne, zero_sub]
          have hj_mem : j ∈ (g ^ m).coeff.support := Finsupp.mem_support_iff.mpr hj_ne
          have hle_q : (m : ℚ) * q ≤ j := by
            have := Finset.min_le hj_mem
            rw [hmin_eq] at this
            exact WithTop.coe_le_coe.mp this
          have hle_r : (m : ℝ) * (q : ℝ) ≤ (j : ℝ) := by
            simpa [Rat.cast_mul, Rat.cast_natCast] using (Rat.cast_le (K := ℝ).mpr hle_q)
          linarith
        · simp only [hpow_u1]
          rw [heval_scalar m _ (Finsupp.mem_support_iff.mp hmem_min), zero_sub,
            Rat.cast_mul, Rat.cast_natCast]
    rw [hsup_eq]
    field_simp [hm_ne]
  have heq_coord : EquivCoord (fun idx => g * c idx) (kronCoord u1 c) := by
    refine ⟨fun s =>
      { toFun := fun i => finProdFinEquiv (⟨0, Nat.zero_lt_one⟩, i)
        invFun := fun j => (finProdFinEquiv.symm j).2
        left_inv := fun i => by simp
        right_inv := fun j => by
          have h1 : (finProdFinEquiv.symm j).1 = ⟨0, Nat.zero_lt_one⟩ :=
            Fin.ext (by have := (finProdFinEquiv.symm j).1.2; omega)
          have hpair : (⟨0, Nat.zero_lt_one⟩, (finProdFinEquiv.symm j).2) = finProdFinEquiv.symm j :=
            Prod.ext h1.symm rfl
          dsimp only; rw [hpair, Equiv.apply_symm_apply] }, fun idx => ?_⟩
    simp [kronCoord, u1]
  rw [pRing_equiv H heq_coord, pRing_kron_eq H hu1_ne hc, hp_u1]
  ring


end LaurentNormsMult


/-! ## Section 3: Valued price `p` on `K` and all valued-price axioms -/

section ValuedPriceK

section CommonDenomAndMasks

variable {F : Type} [Field F] {U_idx : Type}
/-- Clear a common denominator in `RingR` for any finite family in `FieldK`. -/
private lemma exists_common_denom_R {ι : Type} [Fintype ι] (c : ι → FieldK F U_idx) :
    ∃ (g : RingR F U_idx) (_ : g ≠ 0) (A : ι → RingR F U_idx),
      ∀ i, algebraMap (RingR F U_idx) (FieldK F U_idx) g * c i =
        algebraMap (RingR F U_idx) (FieldK F U_idx) (A i) := by
  classical
  choose num den hden hfrac using fun i => IsFractionRing.div_surjective (RingR F U_idx) (c i)
  have hden_ne : ∀ i, den i ≠ 0 := fun i => mem_nonZeroDivisors_iff_ne_zero.mp (hden i)
  let g : RingR F U_idx := ∏ i : ι, den i
  have hg_ne : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hden_ne i
  refine ⟨g, hg_ne, fun i => (∏ j ∈ Finset.univ.erase i, den j) * num i, fun i => ?_⟩
  have hg_split : g = (∏ j ∈ Finset.univ.erase i, den j) * den i :=
    (Finset.prod_erase_mul Finset.univ den (Finset.mem_univ i)).symm
  have hden_k : algebraMap (RingR F U_idx) (FieldK F U_idx) (den i) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hden_ne i)
  rw [hg_split, ← hfrac i, map_mul, map_mul, mul_assoc, mul_div_cancel₀ _ hden_k]

/-- Polymorphic coordinate direct sum over any commutative semiring. -/
private def addCoordA {A : Type} [CommSemiring A] {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (∀ s, Fin (n₁ s + n₂ s)) → A :=
  fun idx =>
    if h1 : ∀ s, (idx s).1 < n₁ s then
      c₁ (fun s => ⟨(idx s).1, h1 s⟩)
    else if h2 : ∀ s, n₁ s ≤ (idx s).1 then
      c₂ (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩)
    else 0

private lemma map_addCoordA {A B : Type} [CommSemiring A] [CommSemiring B] (f : A →+* B)
    {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (fun idx => f (addCoordA c₁ c₂ idx)) = addCoordA (fun idx => f (c₁ idx)) (fun idx => f (c₂ idx)) := by
  funext idx
  dsimp only [addCoordA]
  split_ifs <;> simp

/-- Predicate for a coordinate index matching a Bool mask in `(A ⊕ B)^{⊗ m}`. -/
private def maskOk {d : ℕ} {n₁ n₂ : Fin d → ℕ} {m : ℕ}
    (mask : Fin m → Bool) (s : Fin d) (i : Fin ((n₁ s + n₂ s) ^ m)) : Prop :=
  ∀ q : Fin m, if mask q then n₁ s ≤ (unrollEquiv (n₁ s + n₂ s) m i q).1
               else (unrollEquiv (n₁ s + n₂ s) m i q).1 < n₁ s

/-- The `mask`-block slice of `kronPowCoord (addCoordA A B) m`. -/
private def maskBlock {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (A : (∀ s, Fin (n₁ s)) → RingR F U_idx) (B : (∀ s, Fin (n₂ s)) → RingR F U_idx)
    {m : ℕ} (mask : Fin m → Bool) : (∀ s, Fin ((n₁ s + n₂ s) ^ m)) → RingR F U_idx :=
  fun idx => if ∀ s, maskOk (n₁ := n₁) (n₂ := n₂) mask s (idx s) then kronPowCoord (addCoordA A B) m idx else 0


end CommonDenomAndMasks

section ValuedPriceDef

variable {F : Type} [Field F] [Infinite F] {U_idx : Type}
variable {d : ℕ} {hd : 1 < d} (H : ScalePrice F d hd)

/-- Valued price `pK` on coordinate tensors over `K = Frac(R)`. -/
private def pK (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → FieldK F U_idx) : ℝ :=
  if _hc : ∃ idx, c idx ≠ 0 then
    let hex := exists_common_denom_R c
    let hg := (Classical.choose_spec hex).1
    let A := Classical.choose (Classical.choose_spec hex).2
    let q_g := Classical.choose (valR_eq_coe_of_ne_zero hg)
    pRing H n A + (q_g : ℝ)
  else 0

/-- Well-definedness of `pK`: independent of the chosen denominator `g ∈ R`. -/
private lemma pK_eq_of_denom {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → FieldK F U_idx}
    (hc : ∃ idx, c idx ≠ 0) {g : RingR F U_idx} {q_g : ℚ} (hg : valR g = ↑q_g)
    (A : (∀ s, Fin (n s)) → RingR F U_idx)
    (hA : ∀ idx, algebraMap (RingR F U_idx) (FieldK F U_idx) g * c idx =
      algebraMap (RingR F U_idx) (FieldK F U_idx) (A idx)) :
    pK H n c = pRing H n A + (q_g : ℝ) := by
  have hg_ne : g ≠ 0 := fun h0 => WithTop.top_ne_coe (by rw [← hg, h0, valR_zero])
  simp only [pK, dif_pos hc]
  let hex := exists_common_denom_R c
  let g₀ := Classical.choose hex
  have hg₀_ne : g₀ ≠ 0 := (Classical.choose_spec hex).1
  let A₀ := Classical.choose (Classical.choose_spec hex).2
  have hA₀ : ∀ idx, algebraMap (RingR F U_idx) (FieldK F U_idx) g₀ * c idx =
      algebraMap (RingR F U_idx) (FieldK F U_idx) (A₀ idx) :=
    Classical.choose_spec (Classical.choose_spec hex).2
  let q₀ := Classical.choose (valR_eq_coe_of_ne_zero hg₀_ne)
  have hq₀ : valR g₀ = ↑q₀ := Classical.choose_spec (valR_eq_coe_of_ne_zero hg₀_ne)
  change pRing H n A₀ + (q₀ : ℝ) = pRing H n A + (q_g : ℝ)
  have hcross : (fun idx => g₀ * A idx) = fun idx => g * A₀ idx := by
    funext idx
    apply IsFractionRing.injective (RingR F U_idx) (FieldK F U_idx)
    rw [map_mul, map_mul, ← hA idx, ← hA₀ idx]; ring
  have hA_ne : ∃ idx, A idx ≠ 0 := by
    obtain ⟨idx, hidx⟩ := hc
    refine ⟨idx, fun h0 => ?_⟩
    have h1 := hA idx; rw [h0, map_zero] at h1
    have hgk : algebraMap (RingR F U_idx) (FieldK F U_idx) g ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg_ne
    exact mul_ne_zero hgk hidx h1
  have hA₀_ne : ∃ idx, A₀ idx ≠ 0 := by
    obtain ⟨idx, hidx⟩ := hc
    refine ⟨idx, fun h0 => ?_⟩
    have h1 := hA₀ idx; rw [h0, map_zero] at h1
    have hgk : algebraMap (RingR F U_idx) (FieldK F U_idx) g₀ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg₀_ne
    exact mul_ne_zero hgk hidx h1
  have h1 := pRing_smul_eq H hq₀ hA_ne
  have h2 := pRing_smul_eq H hg hA₀_ne
  rw [hcross] at h1
  linarith

private lemma pK_ringR {n : Fin d → ℕ} (c_R : (∀ s, Fin (n s)) → RingR F U_idx) :
    pK H n (fun idx => algebraMap (RingR F U_idx) (FieldK F U_idx) (c_R idx)) = pRing H n c_R := by
  have hiff : (∃ idx, algebraMap (RingR F U_idx) (FieldK F U_idx) (c_R idx) ≠ 0) ↔ ∃ idx, c_R idx ≠ 0 := by
    constructor <;> rintro ⟨idx, h⟩
    · exact ⟨idx, fun h0 => h (by rw [h0, map_zero])⟩
    · exact ⟨idx, (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr h⟩
  by_cases hc : ∃ idx, c_R idx ≠ 0
  · have hval1 : valR (1 : RingR F U_idx) = ↑(0 : ℚ) := by
      have h1 : (1 : RingR F U_idx) = AddMonoidAlgebra.single 0 (1 : FieldE F U_idx) := rfl
      rw [h1, valR_single 0 one_ne_zero]
    rw [pK_eq_of_denom H (hiff.mpr hc) hval1 c_R (fun idx => by rw [map_one, one_mul])]
    simp
  · simp [pK, pRing, hc]

private lemma pK_fieldE {n : Fin d → ℕ} {c_E : (∀ s, Fin (n s)) → FieldE F U_idx}
    (hc : ∃ idx, c_E idx ≠ 0) :
    pK H n (fun idx => algebraMap (FieldE F U_idx) (FieldK F U_idx) (c_E idx)) =
      Price.eval (some (scalePriceE (U_idx := U_idx) H)) (coordTensor (FieldE F U_idx) n c_E) := by
  let c_R : (∀ s, Fin (n s)) → RingR F U_idx := fun idx => algebraMap (FieldE F U_idx) (RingR F U_idx) (c_E idx)
  have hmap : (fun idx => algebraMap (FieldE F U_idx) (FieldK F U_idx) (c_E idx)) =
      fun idx => algebraMap (RingR F U_idx) (FieldK F U_idx) (c_R idx) := by
    funext idx
    exact IsScalarTower.algebraMap_apply (FieldE F U_idx) (RingR F U_idx) (FieldK F U_idx) (c_E idx)
  rw [hmap, pK_ringR H c_R]
  have hc_R : ∃ idx, c_R idx ≠ 0 := by
    obtain ⟨idx, hidx⟩ := hc
    refine ⟨idx, fun h0 => hidx ?_⟩
    have := congrArg (fun x : RingR F U_idx => x.coeff 0) h0
    simpa [c_R, algebraMap_fieldE_ringR, AddMonoidAlgebra.coeff_single] using this
  have hpow_R : ∀ m : ℕ, kronPowCoord c_R m =
      fun idx => AddMonoidAlgebra.single (0 : ℚ) (kronPowCoord c_E m idx) := fun m => by
    have h1 := (map_kronPowCoord (algebraMap (FieldE F U_idx) (RingR F U_idx)) c_E m).symm
    exact h1
  have hnorm_pow : ∀ m : ℕ, normR H (fun s => n s ^ m) (kronPowCoord c_R m) = (phiE H n c_E) ^ m := by
    intro m
    rw [hpow_R m]
    have hsub : suppR (fun idx => AddMonoidAlgebra.single (0 : ℚ) (kronPowCoord c_E m idx)) ⊆ {0} := by
      intro q hq
      obtain ⟨idx, _, hidx⟩ := Finset.mem_biUnion.mp hq
      rw [AddMonoidAlgebra.coeff_single] at hidx
      exact Finsupp.support_single_subset hidx
    rw [normR_eq_sum_of_subset H _ {0} hsub, Finset.sum_singleton]
    simp only [Rat.cast_zero, neg_zero, zero_div, Real.exp_zero, one_mul,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    have hiso := kronPow_iso_kronPowCoord (K := FieldE F U_idx) (Nat.zero_lt_of_lt hd) c_E m
    have hq := MME.TensorQ.toQ_eq_iff.mpr hiso
    have hpow_q : ∀ k : ℕ,
        MME.TensorQ.toQ (kronPow (coordTensor (FieldE F U_idx) n c_E) k) =
        MME.TensorQ.toQ (coordTensor (FieldE F U_idx) n c_E) ^ k := fun k => by
      induction k with
      | zero => rfl
      | succ k ihk =>
        show MME.TensorQ.toQ (MME.TensorObj.kron _ _) = _
        rw [← MME.TensorQ.toQ_mul, ihk, pow_succ]
    rw [phiE, phiE, ← hq, hpow_q m, map_pow]
  have hphi_eq := phiE_eq_exp_eval H hc
  have ht := tendsto_pRing H hc_R
  have hconst : Tendsto (fun _ : ℕ => Price.eval (some (scalePriceE (U_idx := U_idx) H))
      (coordTensor (FieldE F U_idx) n c_E)) atTop
      (𝓝 (Price.eval (some (scalePriceE (U_idx := U_idx) H)) (coordTensor (FieldE F U_idx) n c_E))) :=
    tendsto_const_nhds
  refine tendsto_nhds_unique ht (hconst.congr' (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩))
  dsimp only
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  rw [hnorm_pow m, Real.log_pow, hphi_eq, Real.log_exp]
  field_simp [ne_of_gt H.scale_pos, hm_ne]

private lemma pK_diag (q : ℕ) (hq : 0 < q) :
    pK H (fun _ => q) (diagCoord (FieldK F U_idx) d q) = H.scale * Real.log (q : ℝ) := by
  have hmap : diagCoord (FieldK F U_idx) d q =
      fun idx => algebraMap (FieldE F U_idx) (FieldK F U_idx) (diagCoord (FieldE F U_idx) d q idx) := by
    funext idx; dsimp only [diagCoord]; split_ifs <;> simp
  have hne : ∃ idx : ∀ _ : Fin d, Fin q, diagCoord (FieldE F U_idx) d q idx ≠ 0 := by
    refine ⟨fun _ => ⟨0, hq⟩, ?_⟩; simp [diagCoord]
  rw [hmap, pK_fieldE H hne]
  have hiso := diagObj_eq_coordTensor (K := FieldE F U_idx) (Nat.zero_lt_of_lt hd) q
  have hq_eq : MME.TensorQ.toQ (coordTensor (FieldE F U_idx) (fun _ => q) (diagCoord (FieldE F U_idx) d q)) =
      (q : MME.TensorQ (FieldE F U_idx) d) := by
    rw [← MME.TensorQ.toQ_eq_iff.mpr hiso]; rfl
  have hphi := phiE_eq_exp_eval H hne
  have hphi_q : phiE H (fun _ => q) (diagCoord (FieldE F U_idx) d q) = (q : ℝ) := by
    rw [phiE, hq_eq, map_natCast]
  rw [hphi_q] at hphi
  have hlog := congrArg Real.log hphi
  rw [Real.log_exp] at hlog
  have hmul := congrArg (H.scale * ·) hlog
  rw [mul_div_cancel₀ _ (ne_of_gt H.scale_pos)] at hmul
  exact hmul.symm

private lemma pK_smul {a : FieldK F U_idx} {q : ℚ} (ha : (valK H) a = ↑q)
    {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → FieldK F U_idx} (hc : ∃ idx, c idx ≠ 0) :
    pK H n (fun idx => a * c idx) = pK H n c - (q : ℝ) := by
  have ha_ne : a ≠ 0 := fun h0 => WithTop.top_ne_coe (by rw [← ha, h0, (valK_zero H)])
  obtain ⟨na, da, hda, ha_div⟩ := IsFractionRing.div_surjective (RingR F U_idx) a
  have hda_ne : da ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hda
  have hda_k : algebraMap (RingR F U_idx) (FieldK F U_idx) da ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hda_ne
  have hna_ne : na ≠ 0 := by
    intro h0; apply ha_ne; rw [← ha_div, h0, map_zero, zero_div]
  obtain ⟨q_na, hq_na⟩ := valR_eq_coe_of_ne_zero hna_ne
  obtain ⟨q_da, hq_da⟩ := valR_eq_coe_of_ne_zero hda_ne
  have hq_eq : q = q_na - q_da := by
    have h1 := valK_div H (x := algebraMap (RingR F U_idx) (FieldK F U_idx) na)
      (y := algebraMap (RingR F U_idx) (FieldK F U_idx) da)
      (by rw [(valK_algebraMap H)]; exact hq_na) (by rw [(valK_algebraMap H)]; exact hq_da)
    rw [ha_div, ha] at h1
    exact WithTop.coe_eq_coe.mp h1
  obtain ⟨g, hg_ne, A, hA⟩ := exists_common_denom_R c
  obtain ⟨q_g, hq_g⟩ := valR_eq_coe_of_ne_zero hg_ne
  have hA_ne : ∃ idx, A idx ≠ 0 := by
    obtain ⟨idx, hidx⟩ := hc
    refine ⟨idx, fun h0 => ?_⟩
    have h1 := hA idx; rw [h0, map_zero] at h1
    exact mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg_ne) hidx h1
  have hc' : ∃ idx, a * c idx ≠ 0 := by
    obtain ⟨idx, hidx⟩ := hc; exact ⟨idx, mul_ne_zero ha_ne hidx⟩
  have hval_dg : valR (da * g) = ↑(q_da + q_g) := by
    rw [(valR_mul H), hq_da, hq_g, ← WithTop.coe_add]
  have hA' : ∀ idx, algebraMap (RingR F U_idx) (FieldK F U_idx) (da * g) * (a * c idx) =
      algebraMap (RingR F U_idx) (FieldK F U_idx) (na * A idx) := by
    intro idx
    rw [map_mul, map_mul, ← hA idx, ← ha_div]
    field_simp [hda_k]
  rw [pK_eq_of_denom H hc' hval_dg (fun idx => na * A idx) hA',
    pK_eq_of_denom H hc hq_g A hA, pRing_smul_eq H hq_na hA_ne, hq_eq]
  push_cast; ring

private lemma pK_sigmaK (π : Equiv.Perm U_idx) {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → FieldK F U_idx) :
    pK H n (fun idx => (sigmaK H) π (c idx)) = pK H n c := by
  have hiff : (∃ idx, (sigmaK H) π (c idx) ≠ 0) ↔ ∃ idx, c idx ≠ 0 := by
    constructor <;> rintro ⟨idx, h⟩ <;> exact ⟨idx, by simpa using h⟩
  by_cases hc : ∃ idx, c idx ≠ 0
  · obtain ⟨g, hg_ne, A, hA⟩ := exists_common_denom_R c
    obtain ⟨q_g, hq_g⟩ := valR_eq_coe_of_ne_zero hg_ne
    have hval' : valR ((sigmaR H) π g) = ↑q_g := by rw [(valR_sigmaR H), hq_g]
    have hA' : ∀ idx, algebraMap (RingR F U_idx) (FieldK F U_idx) ((sigmaR H) π g) * (sigmaK H) π (c idx) =
        algebraMap (RingR F U_idx) (FieldK F U_idx) ((sigmaR H) π (A idx)) := by
      intro idx
      have h1 := congrArg ((sigmaK H) π) (hA idx)
      rwa [map_mul, (sigmaK_algebraMap H), (sigmaK_algebraMap H)] at h1
    rw [pK_eq_of_denom H (hiff.mpr hc) hval' (fun idx => (sigmaR H) π (A idx)) hA',
      pK_eq_of_denom H hc hq_g A hA, pRing_sigmaR H π A]
  · simp [pK, hc]

private lemma pK_equiv {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → FieldK F U_idx} {c₂ : (∀ s, Fin (n₂ s)) → FieldK F U_idx}
    (h : EquivCoord c₁ c₂) : pK H n₁ c₁ = pK H n₂ c₂ := by
  obtain ⟨e, he⟩ := h
  have hiff : (∃ idx, c₁ idx ≠ 0) ↔ ∃ idx, c₂ idx ≠ 0 := by
    constructor
    · rintro ⟨idx, hidx⟩; exact ⟨fun s => e s (idx s), by rwa [← he]⟩
    · rintro ⟨idx, hidx⟩; refine ⟨fun s => (e s).symm (idx s), ?_⟩; rw [he]; simpa using hidx
  by_cases hc₁ : ∃ idx, c₁ idx ≠ 0
  · have hc₂ := hiff.mp hc₁
    obtain ⟨g, hg_ne, A₂, hA₂⟩ := exists_common_denom_R c₂
    obtain ⟨q_g, hq_g⟩ := valR_eq_coe_of_ne_zero hg_ne
    let A₁ : (∀ s, Fin (n₁ s)) → RingR F U_idx := fun idx => A₂ (fun s => e s (idx s))
    have hA₁ : ∀ idx, algebraMap (RingR F U_idx) (FieldK F U_idx) g * c₁ idx =
        algebraMap (RingR F U_idx) (FieldK F U_idx) (A₁ idx) := fun idx => by
      rw [he idx]; exact hA₂ _
    rw [pK_eq_of_denom H hc₁ hq_g A₁ hA₁, pK_eq_of_denom H hc₂ hq_g A₂ hA₂,
      pRing_equiv H ⟨e, fun _ => rfl⟩]
  · have hc₂ : ¬ ∃ idx, c₂ idx ≠ 0 := fun h2 => hc₁ (hiff.mpr h2)
    simp [pK, hc₁, hc₂]

private lemma pK_kron {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → FieldK F U_idx} {c₂ : (∀ s, Fin (n₂ s)) → FieldK F U_idx}
    (h₁ : ∃ idx, c₁ idx ≠ 0) (h₂ : ∃ idx, c₂ idx ≠ 0) :
    pK H (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) = pK H n₁ c₁ + pK H n₂ c₂ := by
  obtain ⟨g₁, hg₁_ne, A₁, hA₁⟩ := exists_common_denom_R c₁
  obtain ⟨g₂, hg₂_ne, A₂, hA₂⟩ := exists_common_denom_R c₂
  obtain ⟨q₁, hq₁⟩ := valR_eq_coe_of_ne_zero hg₁_ne
  obtain ⟨q₂, hq₂⟩ := valR_eq_coe_of_ne_zero hg₂_ne
  have hA₁_ne : ∃ idx, A₁ idx ≠ 0 := by
    obtain ⟨idx, hidx⟩ := h₁
    refine ⟨idx, fun h0 => ?_⟩
    have h := hA₁ idx; rw [h0, map_zero] at h
    exact mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg₁_ne) hidx h
  have hA₂_ne : ∃ idx, A₂ idx ≠ 0 := by
    obtain ⟨idx, hidx⟩ := h₂
    refine ⟨idx, fun h0 => ?_⟩
    have h := hA₂ idx; rw [h0, map_zero] at h
    exact mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg₂_ne) hidx h
  have hval12 : valR (g₁ * g₂) = ↑(q₁ + q₂) := by rw [(valR_mul H), hq₁, hq₂, ← WithTop.coe_add]
  have hA12 : ∀ idx, algebraMap (RingR F U_idx) (FieldK F U_idx) (g₁ * g₂) * kronCoord c₁ c₂ idx =
      algebraMap (RingR F U_idx) (FieldK F U_idx) (kronCoord A₁ A₂ idx) := by
    intro idx
    simp only [kronCoord, map_mul, ← hA₁, ← hA₂]; ring
  rw [pK_eq_of_denom H (kronCoord_ne_zero h₁ h₂) hval12 (kronCoord A₁ A₂) hA12,
    pK_eq_of_denom H h₁ hq₁ A₁ hA₁, pK_eq_of_denom H h₂ hq₂ A₂ hA₂,
    pRing_kron_eq H hA₁_ne hA₂_ne, Rat.cast_add]
  ring

private lemma pK_kronPow {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → FieldK F U_idx}
    (hc : ∃ idx, c idx ≠ 0) :
    ∀ m : ℕ, pK H (fun s => n s ^ m) (kronPowCoord c m) = (m : ℝ) * pK H n c
  | 0 => by
    have h1 : kronPowCoord c 0 = fun _ => (1 : FieldK F U_idx) := rfl
    have heq : EquivCoord (kronPowCoord c 0) (diagCoord (FieldK F U_idx) d 1) := by
      refine ⟨fun s => finCongr (pow_zero _), fun idx => ?_⟩
      simp only [h1, diagCoord]
      rw [if_pos (fun s t => Subsingleton.elim _ _)]
    rw [pK_equiv H heq, pK_diag H 1 Nat.zero_lt_one]; simp
  | m + 1 => by
    change pK H (fun s => n s ^ m * n s) (kronCoord (kronPowCoord c m) c) = _
    rw [pK_kron H (kronPowCoord_ne_zero hc m) hc, pK_kronPow hc m]
    push_cast; ring

omit [Infinite F] in
/-- Helper: lift any finite family of elements in `R` with all exponents `≥ 0` to `Polynomial E`
via `polyToRingR k` for a common denominator `k > 0`. -/
private lemma lift_nonneg_ringR_to_poly {ι : Type} [Fintype ι] (f : ι → RingR F U_idx)
    (hnn : ∀ i, ∀ q ∈ (f i).coeff.support, (0 : ℚ) ≤ q) :
    ∃ (k : ℕ) (_ : 0 < k) (P : ι → Polynomial (FieldE F U_idx)),
      ∀ i, polyToRingR k (P i) = f i := by
  let S : Finset ℚ := Finset.univ.biUnion fun i => (f i).coeff.support
  let k : ℕ := ∏ q ∈ S, q.den
  have hk_pos : 0 < k := Finset.prod_pos fun q _ => q.pos
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
  have hex_nat : ∀ q ∈ S, ∃ t : ℕ, (t : ℚ) / (k : ℚ) = q := fun q hq => by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hq
    have hge : 0 ≤ q := hnn i q hi
    have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hge
    obtain ⟨m_div, hm_div⟩ := Finset.dvd_prod_of_mem (fun y : ℚ => y.den) hq
    refine ⟨q.num.toNat * m_div, ?_⟩
    have hnum_eq : (q.num.toNat : ℚ) = (q.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnum_nn
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hm_ne : (m_div : ℚ) ≠ 0 := by
      intro h0; apply hk_ne; dsimp only [k]; rw [hm_div]; push_cast; rw [h0, mul_zero]
    dsimp only [k]; rw [hm_div]; push_cast; rw [hnum_eq]
    have hrat : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    conv_rhs => rw [hrat]
    field_simp [hden_ne, hm_ne]
  have hpow : ∀ t : ℕ, (AddMonoidAlgebra.single (1 / (k : ℚ)) (1 : FieldE F U_idx) : RingR F U_idx) ^ t =
      AddMonoidAlgebra.single ((t : ℚ) / (k : ℚ)) 1 := fun t => by
    induction t with
    | zero => simp; rfl
    | succ t ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1; push_cast; ring
  refine ⟨k, hk_pos, fun i => ∑ q ∈ S.attach,
      Polynomial.C ((f i).coeff q.1) * Polynomial.X ^ (Classical.choose (hex_nat q.1 q.2)),
    fun i => ?_⟩
  rw [map_sum]
  conv_lhs =>
    arg 2; ext q
    rw [map_mul, map_pow, polyToRingR, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X, algebraMap_fieldE_ringR, hpow,
      Classical.choose_spec (hex_nat q.1 q.2), AddMonoidAlgebra.single_mul_single,
      zero_add, mul_one]
  rw [Finset.sum_attach S (fun q => AddMonoidAlgebra.single q ((f i).coeff q))]
  apply AddMonoidAlgebra.coeff_injective; ext r
  have hsum_c : ∀ (T : Finset ℚ) (g : ℚ → RingR F U_idx),
      (∑ q ∈ T, g q).coeff r = ∑ q ∈ T, (g q).coeff r := fun T g => by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  rw [hsum_c]
  by_cases hr : r ∈ S
  · rw [Finset.sum_eq_single r]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro q _ hqr; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hqr.symm]
    · intro h; exact absurd hr h
  · have hzero : (f i).coeff r = 0 := by
      by_contra hne
      exact hr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hne⟩)
    rw [hzero]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (fun (h : r = q) => hr (h ▸ hq))]

/-- `O`-restriction monotonicity of `pK`. -/
private lemma pK_mono {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → FieldK F U_idx} {c₂ : (∀ s, Fin (n₂ s)) → FieldK F U_idx}
    (hc₁ : ∃ idx, c₁ idx ≠ 0) (hres : CoordRestrictOver (valRingO H) c₁ c₂) :
    pK H n₁ c₁ ≤ pK H n₂ c₂ := by
  obtain ⟨M, hMO, hM⟩ := hres
  have hc₂ : ∃ idx, c₂ idx ≠ 0 := by
    obtain ⟨idx₁, hidx₁⟩ := hc₁
    by_contra hall; push Not at hall
    apply hidx₁; rw [hM idx₁]; exact Finset.sum_eq_zero fun idx₂ _ => by rw [hall idx₂, zero_mul]
  obtain ⟨g, hg_ne, A₂, hA₂⟩ := exists_common_denom_R c₂
  obtain ⟨q_g, hq_g⟩ := valR_eq_coe_of_ne_zero hg_ne
  obtain ⟨h, hh_ne, N_flat, hN_flat⟩ := exists_common_denom_R
    (fun p : Σ s : Fin d, Fin (n₁ s) × Fin (n₂ s) => M p.1 p.2.1 p.2.2)
  obtain ⟨q_h, hq_h⟩ := valR_eq_coe_of_ne_zero hh_ne
  let h_norm : RingR F U_idx := AddMonoidAlgebra.single (-q_h) (1 : FieldE F U_idx) * h
  let N_norm (s : Fin d) (i : Fin (n₁ s)) (j : Fin (n₂ s)) : RingR F U_idx :=
    AddMonoidAlgebra.single (-q_h) (1 : FieldE F U_idx) * N_flat ⟨s, (i, j)⟩
  have hval_hnorm : valR h_norm = 0 := by
    dsimp only [h_norm]
    rw [(valR_mul H), valR_single (-q_h) one_ne_zero, hq_h, ← WithTop.coe_add, neg_add_cancel]; rfl
  have hN_nn : ∀ s i j, ∀ q ∈ (N_norm s i j).coeff.support, (0 : ℚ) ≤ q := by
    intro s i j q hq
    have hval_le : valR (N_norm s i j) ≤ ↑q := Finset.min_le hq
    have hN_eq : algebraMap (RingR F U_idx) (FieldK F U_idx) (N_norm s i j) =
        algebraMap (RingR F U_idx) (FieldK F U_idx) h_norm * M s i j := by
      dsimp only [N_norm, h_norm]
      rw [map_mul, map_mul, mul_assoc, hN_flat ⟨s, (i, j)⟩]
    have hval_N : (0 : WithTop ℚ) ≤ valR (N_norm s i j) := by
      rw [← (valK_algebraMap H), hN_eq, (valK_mul H), (valK_algebraMap H), hval_hnorm, zero_add]
      exact hMO s i j
    exact WithTop.coe_le_coe.mp (le_trans hval_N hval_le)
  let A₁ : (∀ s, Fin (n₁ s)) → RingR F U_idx :=
    fun idx₁ => ∑ idx₂, A₂ idx₂ * ∏ s : Fin d, N_norm s (idx₁ s) (idx₂ s)
  have hval_denom1 : valR (g * h_norm ^ d) = ↑q_g := by
    have hpow0 : ∀ k : ℕ, valR (h_norm ^ k) = 0 := fun k => by
      induction k with
      | zero =>
        have h1 : (1 : RingR F U_idx) = AddMonoidAlgebra.single 0 (1 : FieldE F U_idx) := rfl
        rw [pow_zero, h1, valR_single 0 one_ne_zero]; rfl
      | succ k ih => rw [pow_succ, (valR_mul H), ih, hval_hnorm, add_zero]
    rw [(valR_mul H), hq_g, hpow0 d, add_zero]
  have hA₁ : ∀ idx₁, algebraMap (RingR F U_idx) (FieldK F U_idx) (g * h_norm ^ d) * c₁ idx₁ =
      algebraMap (RingR F U_idx) (FieldK F U_idx) (A₁ idx₁) := by
    intro idx₁
    dsimp only [A₁]
    rw [hM idx₁, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    rw [map_mul, map_mul, map_pow, map_prod, ← hA₂ idx₂]
    have hprod_eq : algebraMap (RingR F U_idx) (FieldK F U_idx) h_norm ^ d *
        ∏ s : Fin d, M s (idx₁ s) (idx₂ s) =
        ∏ s : Fin d, algebraMap (RingR F U_idx) (FieldK F U_idx) (N_norm s (idx₁ s) (idx₂ s)) := by
      have hcard : algebraMap (RingR F U_idx) (FieldK F U_idx) h_norm ^ d =
          ∏ _s : Fin d, algebraMap (RingR F U_idx) (FieldK F U_idx) h_norm := by
        simp
      rw [hcard, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      dsimp only [N_norm, h_norm]
      rw [map_mul, map_mul, mul_assoc, hN_flat ⟨s, (idx₁ s, idx₂ s)⟩]
    rw [← hprod_eq]; ring
  rw [pK_eq_of_denom H hc₁ hval_denom1 A₁ hA₁, pK_eq_of_denom H hc₂ hq_g A₂ hA₂]
  suffices hpR : pRing H n₁ A₁ ≤ pRing H n₂ A₂ by linarith
  have hA₁_ne : ∃ idx, A₁ idx ≠ 0 := by
    obtain ⟨idx, hidx⟩ := hc₁
    refine ⟨idx, fun h0 => ?_⟩
    have h1 := hA₁ idx; rw [h0, map_zero] at h1
    have hd_ne : g * h_norm ^ d ≠ 0 := fun hz =>
      WithTop.top_ne_coe (by rw [← hval_denom1, hz, valR_zero])
    exact mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hd_ne) hidx h1
  have hA₂_ne : ∃ idx, A₂ idx ≠ 0 := by
    obtain ⟨idx, hidx⟩ := hc₂
    refine ⟨idx, fun h0 => ?_⟩
    have h1 := hA₂ idx; rw [h0, map_zero] at h1
    exact mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg_ne) hidx h1
  -- Shift `A₂` by `-q₂` so all exponents of `A₂'` and `N_norm` are `≥ 0`!
  have hS₂_ne : (suppR A₂).Nonempty := by
    obtain ⟨idx, hidx⟩ := hA₂_ne
    have hne : (A₂ idx).coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h => hidx (AddMonoidAlgebra.coeff_injective (by simp [h]))
    obtain ⟨q, hq⟩ := hne
    exact ⟨q, Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, hq⟩⟩
  let q₂ : ℚ := (suppR A₂).min' hS₂_ne
  let A₂' : (∀ s, Fin (n₂ s)) → RingR F U_idx :=
    fun idx => AddMonoidAlgebra.single (-q₂) (1 : FieldE F U_idx) * A₂ idx
  let A₁' : (∀ s, Fin (n₁ s)) → RingR F U_idx :=
    fun idx => AddMonoidAlgebra.single (-q₂) (1 : FieldE F U_idx) * A₁ idx
  have hA₂'_nn : ∀ idx, ∀ q ∈ (A₂' idx).coeff.support, (0 : ℚ) ≤ q := by
    intro idx q hq
    have hne := Finsupp.mem_support_iff.mp hq
    dsimp only [A₂'] at hne
    have hcoeff : (AddMonoidAlgebra.single (-q₂) (1 : FieldE F U_idx) * A₂ idx).coeff q =
        (A₂ idx).coeff (q + q₂) := by
      rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by simp)]
      rw [Finsupp.sum]
      by_cases hm : q + q₂ ∈ (A₂ idx).coeff.support
      · rw [Finset.sum_eq_single (q + q₂)]
        · rw [if_pos (by ring), one_mul]
        · intro b _ hne'; rw [if_neg (by intro heq; apply hne'; linarith)]
        · intro h; exact absurd hm h
      · rw [Finsupp.notMem_support_iff.mp hm]
        exact Finset.sum_eq_zero fun b hb => by
          rw [if_neg (by intro heq; apply hm; convert hb using 1; linarith)]
    rw [hcoeff] at hne
    have hmem : q + q₂ ∈ suppR A₂ :=
      Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hne⟩
    have hle : q₂ ≤ q + q₂ := Finset.min'_le _ _ hmem
    linarith
  let fam : Sum (∀ s, Fin (n₂ s)) (Σ s : Fin d, Fin (n₁ s) × Fin (n₂ s)) → RingR F U_idx
    | Sum.inl idx => A₂' idx
    | Sum.inr p => N_norm p.1 p.2.1 p.2.2
  have hfam_nn : ∀ x, ∀ q ∈ (fam x).coeff.support, (0 : ℚ) ≤ q := by
    rintro (idx | p) q hq
    · exact hA₂'_nn idx q hq
    · exact hN_nn p.1 p.2.1 p.2.2 q hq
  obtain ⟨k, hk_pos, P_fam, hP_fam⟩ := lift_nonneg_ringR_to_poly fam hfam_nn
  let P₂ : (∀ s, Fin (n₂ s)) → Polynomial (FieldE F U_idx) := fun idx => P_fam (Sum.inl idx)
  let Q (s : Fin d) (i : Fin (n₁ s)) (j : Fin (n₂ s)) : Polynomial (FieldE F U_idx) :=
    P_fam (Sum.inr ⟨s, (i, j)⟩)
  let P₁ : (∀ s, Fin (n₁ s)) → Polynomial (FieldE F U_idx) :=
    fun idx₁ => ∑ idx₂, P₂ idx₂ * ∏ s : Fin d, Q s (idx₁ s) (idx₂ s)
  have hP₂_eq : (fun idx => polyToRingR k (P₂ idx)) = A₂' := funext fun idx => hP_fam (Sum.inl idx)
  have hP₁_eq : (fun idx => polyToRingR k (P₁ idx)) = A₁' := by
    funext idx₁
    dsimp only [P₁, A₁', A₁]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    rw [map_mul, map_prod, hP_fam (Sum.inl idx₂)]
    have hprod : ∏ s : Fin d, polyToRingR k (Q s (idx₁ s) (idx₂ s)) =
        ∏ s : Fin d, N_norm s (idx₁ s) (idx₂ s) :=
      Finset.prod_congr rfl fun s _ => hP_fam (Sum.inr ⟨s, (idx₁ s, idx₂ s)⟩)
    rw [hprod]; ring
  have hP₁_ne : ∃ idx, P₁ idx ≠ 0 := by
    obtain ⟨idx, hidx⟩ := hA₁_ne
    refine ⟨idx, fun h0 => ?_⟩
    have h1 := congrFun hP₁_eq idx
    rw [h0, map_zero] at h1
    have hsing : (AddMonoidAlgebra.single (-q₂) (1 : FieldE F U_idx) : RingR F U_idx) ≠ 0 := by
      intro hz; have := congrArg (fun x : RingR F U_idx => x.coeff (-q₂)) hz
      simp [AddMonoidAlgebra.coeff_single] at this
    exact mul_ne_zero hsing hidx h1.symm
  have hP₂_ne : ∃ idx, P₂ idx ≠ 0 := by
    obtain ⟨idx, hidx⟩ := hA₂_ne
    refine ⟨idx, fun h0 => ?_⟩
    have h1 := congrFun hP₂_eq idx
    rw [h0, map_zero] at h1
    have hsing : (AddMonoidAlgebra.single (-q₂) (1 : FieldE F U_idx) : RingR F U_idx) ≠ 0 := by
      intro hz; have := congrArg (fun x : RingR F U_idx => x.coeff (-q₂)) hz
      simp [AddMonoidAlgebra.coeff_single] at this
    exact mul_ne_zero hsing hidx h1.symm
  have hmono_poly := pPoly_mono H (b := 1 / (k : ℝ)) (by positivity) hP₁_ne
    ⟨Q, fun _ _ _ => trivial, fun _ => rfl⟩
  rw [← pRing_polyToRingR H hk_pos P₁ hP₁_ne, ← pRing_polyToRingR H hk_pos P₂ hP₂_ne,
    hP₁_eq, hP₂_eq] at hmono_poly
  rw [pRing_smul_single H (-q₂) hA₁_ne, pRing_smul_single H (-q₂) hA₂_ne] at hmono_poly
  linarith

/-! ### Direct-sum identity for `pK` -/

/-- Upper bound for `pK (addCoord c₁ c₂)`: count masks `Fin m → Bool` of Hamming weight `r`. -/
private lemma card_masks_weight (m r : ℕ) :
    (Finset.univ.filter (fun mask : Fin m → Bool =>
      (Finset.univ.filter (fun q : Fin m => mask q = true)).card = r)).card = m.choose r := by
  have hbij : (Finset.univ.filter (fun mask : Fin m → Bool =>
      (Finset.univ.filter (fun q : Fin m => mask q = true)).card = r)).card =
      ((Finset.univ : Finset (Fin m)).powersetCard r).card := by
    refine Finset.card_bij (fun mask _ => Finset.univ.filter (fun q : Fin m => mask q = true))
      ?_ ?_ ?_
    · intro mask hmask
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hmask).2⟩
    · intro m₁ _ m₂ _ heq
      funext q
      have hiff : m₁ q = true ↔ m₂ q = true := by
        have h1 := Finset.ext_iff.mp heq q
        simpa [Finset.mem_filter] using h1
      cases hm1 : m₁ q <;> cases hm2 : m₂ q <;> simp_all
    · intro S hS
      have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
      refine ⟨fun q => decide (q ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hfilt : Finset.univ.filter (fun q : Fin m => decide (q ∈ S) = true) = S := by
          ext q; simp
        rw [hfilt, hScard]
      · ext q; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Helper: norm bound on a single mask block inside `(A ⊕ B)^{⊗ m}`. -/
private lemma normR_maskBlock_le {n₁ n₂ : Fin d → ℕ}
    (A : (∀ s, Fin (n₁ s)) → RingR F U_idx) (B : (∀ s, Fin (n₂ s)) → RingR F U_idx)
    (m : ℕ) (mask : Fin m → Bool) :
    let r := (Finset.univ.filter (fun q : Fin m => mask q = true)).card
    normR H (fun s => (n₁ s + n₂ s) ^ m) (maskBlock A B mask) ≤
      normR H (fun s => n₁ s ^ (m - r)) (kronPowCoord A (m - r)) *
      normR H (fun s => n₂ s ^ r) (kronPowCoord B r) := by
  intro r
  let s₀ : Fin d := ⟨0, Nat.zero_lt_of_lt hd⟩
  have hcardT : Fintype.card {q : Fin m // mask q = true} = r := by
    rw [Fintype.card_subtype]
  have hcardF : Fintype.card {q : Fin m // mask q = false} = m - r := by
    rw [Fintype.card_subtype]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun q => mask q = true)
    have hfalse : Finset.univ.filter (fun q : Fin m => ¬ mask q = true) =
        Finset.univ.filter (fun q : Fin m => mask q = false) := by ext q; simp
    rw [hfalse, Finset.card_univ, Fintype.card_fin] at hsum
    dsimp only [r]; omega
  let eT : Fin r ≃ {q : Fin m // mask q = true} := (Fintype.equivFinOfCardEq hcardT).symm
  let eF : Fin (m - r) ≃ {q : Fin m // mask q = false} := (Fintype.equivFinOfCardEq hcardF).symm
  let Ψ (s : Fin d) (i : Fin ((n₁ s + n₂ s) ^ m)) (hi : maskOk (n₁ := n₁) (n₂ := n₂) mask s i) :
      Fin (n₁ s ^ (m - r) * n₂ s ^ r) :=
    finProdFinEquiv
      ((unrollEquiv (n₁ s) (m - r)).symm fun k =>
          ⟨(unrollEquiv (n₁ s + n₂ s) m i (eF k).1).1, by
            have := hi (eF k).1; rw [(eF k).2] at this; exact this⟩,
       (unrollEquiv (n₂ s) r).symm fun k =>
          ⟨(unrollEquiv (n₁ s + n₂ s) m i (eT k).1).1 - n₁ s, by
            have h1 := hi (eT k).1; rw [(eT k).2] at h1; simp only [↓reduceIte] at h1
            have h2 := (unrollEquiv (n₁ s + n₂ s) m i (eT k).1).2; omega⟩)
  let K_t := kronCoord (kronPowCoord A (m - r)) (kronPowCoord B r)
  have hmatch : ∀ idx (hok : ∀ s, maskOk (n₁ := n₁) (n₂ := n₂) mask s (idx s)),
      maskBlock A B mask idx = K_t (fun s => Ψ s (idx s) (hok s)) := by
    intro idx hok
    simp only [maskBlock, if_pos hok, K_t, kronCoord, kronPowCoord_eq_prod]
    have h1 : ∏ k : Fin (m - r), A (fun s => unrollEquiv (n₁ s) (m - r)
          (finProdFinEquiv.symm (Ψ s (idx s) (hok s))).1 k) =
        ∏ q ∈ Finset.univ.filter (fun q : Fin m => mask q = false),
          addCoordA A B (fun s => unrollEquiv (n₁ s + n₂ s) m (idx s) q) := by
      refine Finset.prod_bij (fun k _ => (eF k).1)
        (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eF k).2⟩)
        (fun k₁ _ k₂ _ heq => eF.injective (Subtype.ext heq))
        (fun q hq => ⟨eF.symm ⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, by simp⟩)
        (fun k _ => ?_)
      have hall : ∀ s, (unrollEquiv (n₁ s + n₂ s) m (idx s) (eF k).1).1 < n₁ s := fun s => by
        have := hok s (eF k).1; rw [(eF k).2] at this; exact this
      dsimp only [addCoordA]; rw [dif_pos hall]
      congr 1; funext s; simp [Ψ]
    have h2 : ∏ k : Fin r, B (fun s => unrollEquiv (n₂ s) r
          (finProdFinEquiv.symm (Ψ s (idx s) (hok s))).2 k) =
        ∏ q ∈ Finset.univ.filter (fun q : Fin m => mask q = true),
          addCoordA A B (fun s => unrollEquiv (n₁ s + n₂ s) m (idx s) q) := by
      refine Finset.prod_bij (fun k _ => (eT k).1)
        (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eT k).2⟩)
        (fun k₁ _ k₂ _ heq => eT.injective (Subtype.ext heq))
        (fun q hq => ⟨eT.symm ⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, by simp⟩)
        (fun k _ => ?_)
      have hall : ∀ s, n₁ s ≤ (unrollEquiv (n₁ s + n₂ s) m (idx s) (eT k).1).1 := fun s => by
        have := hok s (eT k).1; rw [(eT k).2] at this; exact this
      have hnot1 : ¬ ∀ s, (unrollEquiv (n₁ s + n₂ s) m (idx s) (eT k).1).1 < n₁ s :=
        fun h => absurd (h s₀) (not_lt.mpr (hall s₀))
      dsimp only [addCoordA]; rw [dif_neg hnot1, dif_pos hall]
      congr 1; funext s; simp [Ψ]
    rw [h1, h2]
    have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin m))
      (fun q => mask q = true) (fun q => addCoordA A B (fun s => unrollEquiv (n₁ s + n₂ s) m (idx s) q))).symm
    have hfalse : Finset.univ.filter (fun q : Fin m => ¬ mask q = true) =
        Finset.univ.filter (fun q : Fin m => mask q = false) := by ext q; simp
    rw [hfalse] at hsplit; rw [mul_comm, ← hsplit]
  have hcoeff_res : ∀ j : ℚ,
      CoordRestrictOver Set.univ (fun idx => (maskBlock A B mask idx).coeff j)
        (fun idx₂ => (K_t idx₂).coeff j) := fun j => by
    refine ⟨fun s i i₂ => if hi : maskOk (n₁ := n₁) (n₂ := n₂) mask s i then (if i₂ = Ψ s i hi then 1 else 0) else 0,
      fun _ _ _ => trivial, fun idx₁ => ?_⟩
    dsimp only
    by_cases hok : ∀ s, maskOk (n₁ := n₁) (n₂ := n₂) mask s (idx₁ s)
    · rw [hmatch idx₁ hok, Finset.sum_eq_single (fun s => Ψ s (idx₁ s) (hok s))]
      · simp [hok]
      · intro idx₂ _ hne
        have hex : ∃ s, idx₂ s ≠ Ψ s (idx₁ s) (hok s) := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨s, hs⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hok s, hs]), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [maskBlock, if_neg hok, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      push Not at hok; obtain ⟨s, hs⟩ := hok
      refine (Finset.sum_eq_zero fun idx₂ _ => ?_).symm
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]), mul_zero]
  have hsub_supp : suppR (maskBlock A B mask) ⊆ suppR K_t := by
    intro j hj
    obtain ⟨idx₁, _, hidx₁⟩ := Finset.mem_biUnion.mp hj
    have hne := Finsupp.mem_support_iff.mp hidx₁
    by_cases hok : ∀ s, maskOk (n₁ := n₁) (n₂ := n₂) mask s (idx₁ s)
    · rw [hmatch idx₁ hok] at hne
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hne⟩
    · simp [maskBlock, hok] at hne
  refine le_trans ?_ (normR_kron H (kronPowCoord A (m - r)) (kronPowCoord B r))
  rw [normR_eq_sum_of_subset H _ (suppR K_t) hsub_supp, normR]
  refine Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (phiE_mono H (hcoeff_res j)) (le_of_lt (Real.exp_pos _))

/-- Norm bound on Kronecker powers of `addCoordA A B` over `RingR`. -/
private lemma normR_kronPow_addCoordA_le {n₁ n₂ : Fin d → ℕ}
    (A : (∀ s, Fin (n₁ s)) → RingR F U_idx) (B : (∀ s, Fin (n₂ s)) → RingR F U_idx) (m : ℕ) :
    normR H (fun s => (n₁ s + n₂ s) ^ m) (kronPowCoord (addCoordA A B) m) ≤
      ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) *
        normR H (fun s => n₁ s ^ (m - r)) (kronPowCoord A (m - r)) *
        normR H (fun s => n₂ s ^ r) (kronPowCoord B r) := by
  let s₀ : Fin d := ⟨0, Nat.zero_lt_of_lt hd⟩
  have hdecomp : ∀ idx, kronPowCoord (addCoordA A B) m idx =
      ∑ mask : Fin m → Bool, maskBlock A B mask idx := by
    intro idx
    by_cases hgood : ∀ q : Fin m, (∀ s, (unrollEquiv (n₁ s + n₂ s) m (idx s) q).1 < n₁ s) ∨
        (∀ s, n₁ s ≤ (unrollEquiv (n₁ s + n₂ s) m (idx s) q).1)
    · let mask₀ : Fin m → Bool := fun q => decide (∀ s, n₁ s ≤ (unrollEquiv (n₁ s + n₂ s) m (idx s) q).1)
      have hok₀ : ∀ s, maskOk (n₁ := n₁) (n₂ := n₂) mask₀ s (idx s) := fun s q => by
        dsimp only [mask₀]
        by_cases h2 : ∀ s', n₁ s' ≤ (unrollEquiv (n₁ s' + n₂ s') m (idx s') q).1
        · simp [h2]
        · have h1 := (hgood q).resolve_right h2
          simp [h2, h1 s]
      rw [Finset.sum_eq_single mask₀]
      · simp [maskBlock, hok₀]
      · intro mask _ hne
        have hnot : ¬ ∀ s, maskOk (n₁ := n₁) (n₂ := n₂) mask s (idx s) := by
          intro hok; apply hne; funext q
          have h1 := hok s₀ q; have h2 := hok₀ s₀ q
          cases hm : mask q <;> cases hm0 : mask₀ q
          · rfl
          · rw [hm] at h1; rw [hm0] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2; omega
          · rw [hm] at h1; rw [hm0] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2; omega
          · rfl
        simp [maskBlock, hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hgood
      obtain ⟨q₀, ⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ := hgood
      have hlhs0 : kronPowCoord (addCoordA A B) m idx = 0 := by
        rw [kronPowCoord_eq_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ q₀) ?_
        dsimp only [addCoordA]
        rw [dif_neg (fun h => absurd (h s₁) (not_lt.mpr hs₁)),
          dif_neg (fun h => absurd (h s₂) (not_le.mpr hs₂))]
      rw [hlhs0]
      refine (Finset.sum_eq_zero fun mask _ => ?_).symm
      have hnot : ¬ ∀ s, maskOk (n₁ := n₁) (n₂ := n₂) mask s (idx s) := by
        intro hok
        cases hm : mask q₀
        · have := hok s₁ q₀; rw [hm] at this; simp only [Bool.false_eq_true, ↓reduceIte] at this; omega
        · have := hok s₂ q₀; rw [hm] at this; simp only [↓reduceIte] at this; omega
      simp [maskBlock, hnot]
  let S_all : Finset ℚ := suppR (kronPowCoord (addCoordA A B) m) ∪
    Finset.univ.biUnion fun mask : Fin m → Bool => suppR (maskBlock A B mask)
  have hsum_masks : normR H (fun s => (n₁ s + n₂ s) ^ m) (kronPowCoord (addCoordA A B) m) ≤
      ∑ mask : Fin m → Bool, normR H (fun s => (n₁ s + n₂ s) ^ m) (maskBlock A B mask) := by
    rw [normR_eq_sum_of_subset H _ S_all Finset.subset_union_left]
    have hcoeff_sum : ∀ j : ℚ, (fun idx => (kronPowCoord (addCoordA A B) m idx).coeff j) =
        fun idx => ∑ mask : Fin m → Bool, (maskBlock A B mask idx).coeff j := fun j => by
      funext idx; rw [hdecomp idx]
      have hsc : ∀ (T : Finset (Fin m → Bool)) (f : (Fin m → Bool) → RingR F U_idx),
          (∑ x ∈ T, f x).coeff j = ∑ x ∈ T, (f x).coeff j := fun T f => by
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, ih]
      exact hsc _ _
    have hstep1 : ∑ j ∈ S_all, Real.exp (-(j : ℝ) / H.scale) *
          phiE H _ (fun idx => (kronPowCoord (addCoordA A B) m idx).coeff j) ≤
        ∑ j ∈ S_all, Real.exp (-(j : ℝ) / H.scale) *
          ∑ mask : Fin m → Bool, phiE H _ (fun idx => (maskBlock A B mask idx).coeff j) := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
      rw [hcoeff_sum j]; exact phiE_sum_le H _ _
    have hstep2 : ∑ j ∈ S_all, Real.exp (-(j : ℝ) / H.scale) *
          ∑ mask : Fin m → Bool, phiE H _ (fun idx => (maskBlock A B mask idx).coeff j) =
        ∑ mask : Fin m → Bool, ∑ j ∈ S_all,
          Real.exp (-(j : ℝ) / H.scale) * phiE H _ (fun idx => (maskBlock A B mask idx).coeff j) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    have hsub_mask : ∀ mask : Fin m → Bool, suppR (maskBlock A B mask) ⊆ S_all := by
      intro mask j hj
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨mask, Finset.mem_univ _, hj⟩)
    have hstep3 : ∑ mask : Fin m → Bool, ∑ j ∈ S_all,
          Real.exp (-(j : ℝ) / H.scale) * phiE H _ (fun idx => (maskBlock A B mask idx).coeff j) =
        ∑ mask : Fin m → Bool, normR H (fun s => (n₁ s + n₂ s) ^ m) (maskBlock A B mask) :=
      Finset.sum_congr rfl fun mask _ =>
        (normR_eq_sum_of_subset H (maskBlock A B mask) S_all (hsub_mask mask)).symm
    linarith
  refine le_trans hsum_masks ?_
  calc ∑ mask : Fin m → Bool, normR H (fun s => (n₁ s + n₂ s) ^ m) (maskBlock A B mask)
      ≤ ∑ mask : Fin m → Bool,
          normR H (fun s => n₁ s ^ (m - (Finset.univ.filter (fun q => mask q = true)).card))
            (kronPowCoord A (m - (Finset.univ.filter (fun q => mask q = true)).card)) *
          normR H (fun s => n₂ s ^ (Finset.univ.filter (fun q => mask q = true)).card)
            (kronPowCoord B (Finset.univ.filter (fun q => mask q = true)).card) :=
        Finset.sum_le_sum fun mask _ => normR_maskBlock_le H A B m mask
    _ = ∑ r ∈ Finset.range (m + 1),
          ∑ _mask ∈ Finset.univ.filter (fun mask : Fin m → Bool =>
            (Finset.univ.filter (fun q => mask q = true)).card = r),
          normR H (fun s => n₁ s ^ (m - r)) (kronPowCoord A (m - r)) *
          normR H (fun s => n₂ s ^ r) (kronPowCoord B r) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun mask : Fin m → Bool =>
            (Finset.univ.filter (fun q => mask q = true)).card)
          (fun mask _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
            simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun q => mask q = true))))]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun mask hmask => ?_
        rw [(Finset.mem_filter.mp hmask).2]
    _ = ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) *
          normR H (fun s => n₁ s ^ (m - r)) (kronPowCoord A (m - r)) *
          normR H (fun s => n₂ s ^ r) (kronPowCoord B r) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_const, card_masks_weight m r, nsmul_eq_mul, mul_assoc]

/-- Lower-bound `{0,1}`-restriction for `pK (addCoord c₁ c₂)`:
`diagCoord (m.choose r) ⊗ c₁^{⊗(m - r)} ⊗ c₂^{⊗ r} ≤_O (c₁ ⊕ c₂)^{⊗ m}`. -/
private lemma diag_kronPow_restrict_addCoord (h0d : 0 < d) {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → FieldK F U_idx) (c₂ : (∀ s, Fin (n₂ s)) → FieldK F U_idx)
    (m r : ℕ) (hr : r ≤ m) :
    CoordRestrictOver (valRingO H)
      (kronCoord (diagCoord (FieldK F U_idx) d (m.choose r))
        (kronCoord (kronPowCoord c₁ (m - r)) (kronPowCoord c₂ r)))
      (kronPowCoord (addCoordA c₁ c₂) m) := by
  let s₀ : Fin d := ⟨0, h0d⟩
  let Masks_r := Finset.univ.filter (fun mask : Fin m → Bool =>
    (Finset.univ.filter (fun q : Fin m => mask q = true)).card = r)
  have hcardM : Fintype.card Masks_r = m.choose r := by
    rw [Fintype.card_coe]; exact card_masks_weight m r
  let eM : Fin (m.choose r) ≃ Masks_r := (Fintype.equivFinOfCardEq hcardM).symm
  have hcardT : ∀ k : Fin (m.choose r), Fintype.card {q : Fin m // (eM k).1 q = true} = r := fun k => by
    rw [Fintype.card_subtype]; exact (Finset.mem_filter.mp (eM k).2).2
  have hcardF : ∀ k : Fin (m.choose r), Fintype.card {q : Fin m // (eM k).1 q = false} = m - r := fun k => by
    rw [Fintype.card_subtype]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun q => (eM k).1 q = true)
    have hfalse : Finset.univ.filter (fun q : Fin m => ¬ (eM k).1 q = true) =
        Finset.univ.filter (fun q : Fin m => (eM k).1 q = false) := by ext q; simp
    rw [hfalse, Finset.card_univ, Fintype.card_fin, (Finset.mem_filter.mp (eM k).2).2] at hsum
    omega
  let eT (k : Fin (m.choose r)) : Fin r ≃ {q : Fin m // (eM k).1 q = true} :=
    (Fintype.equivFinOfCardEq (hcardT k)).symm
  let eF (k : Fin (m.choose r)) : Fin (m - r) ≃ {q : Fin m // (eM k).1 q = false} :=
    (Fintype.equivFinOfCardEq (hcardF k)).symm
  let Φ (s : Fin d) (i : Fin (m.choose r * (n₁ s ^ (m - r) * n₂ s ^ r))) :
      Fin ((n₁ s + n₂ s) ^ m) :=
    let k := (finProdFinEquiv.symm i).1
    let ab := finProdFinEquiv.symm (finProdFinEquiv.symm i).2
    (unrollEquiv (n₁ s + n₂ s) m).symm fun q =>
      if hq : (eM k).1 q = true then
        Fin.natAdd (n₁ s) (unrollEquiv (n₂ s) r ab.2 ((eT k).symm ⟨q, hq⟩))
      else
        Fin.castAdd (n₂ s) (unrollEquiv (n₁ s) (m - r) ab.1
          ((eF k).symm ⟨q, Bool.eq_false_iff.mpr hq⟩))
  refine ⟨fun s i j => if j = Φ s i then 1 else 0,
    fun s i j => by dsimp only; split_ifs; exact (valRingO_one H); exact (valRingO_zero H),
    fun idx₁ => ?_⟩
  rw [Finset.sum_eq_single (fun s => Φ s (idx₁ s))]
  · simp only [↓reduceIte, Finset.prod_const_one, mul_one]
    let kFn : Fin d → Fin (m.choose r) := fun s => (finProdFinEquiv.symm (idx₁ s)).1
    let aFn : ∀ s, Fin (n₁ s ^ (m - r)) := fun s => (finProdFinEquiv.symm (finProdFinEquiv.symm (idx₁ s)).2).1
    let bFn : ∀ s, Fin (n₂ s ^ r) := fun s => (finProdFinEquiv.symm (finProdFinEquiv.symm (idx₁ s)).2).2
    by_cases hdiag : ∀ s t : Fin d, kFn s = kFn t
    · have hdiag_val : diagCoord (FieldK F U_idx) d (m.choose r) kFn = 1 := by
        simp only [diagCoord]; rw [if_pos hdiag]
      show diagCoord (FieldK F U_idx) d (m.choose r) kFn *
          (kronPowCoord c₁ (m - r) aFn * kronPowCoord c₂ r bFn) =
        kronPowCoord (addCoordA c₁ c₂) m (fun s => Φ s (idx₁ s))
      rw [hdiag_val, one_mul, kronPowCoord_eq_prod, kronPowCoord_eq_prod, kronPowCoord_eq_prod]
      let k₀ := kFn s₀
      have h1 : ∏ j : Fin (m - r), c₁ (fun s => unrollEquiv (n₁ s) (m - r) (aFn s) j) =
          ∏ q ∈ Finset.univ.filter (fun q : Fin m => (eM k₀).1 q = false),
            addCoordA c₁ c₂ (fun s => unrollEquiv (n₁ s + n₂ s) m (Φ s (idx₁ s)) q) := by
        refine Finset.prod_bij (fun j _ => (eF k₀ j).1)
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eF k₀ j).2⟩)
          (fun j₁ _ j₂ _ heq => (eF k₀).injective (Subtype.ext heq))
          (fun q hq => ⟨(eF k₀).symm ⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, by simp⟩)
          (fun j _ => ?_)
        have hqF : (eM k₀).1 (eF k₀ j).1 = false := (eF k₀ j).2
        have hall : ∀ s, (unrollEquiv (n₁ s + n₂ s) m (Φ s (idx₁ s)) (eF k₀ j).1).1 < n₁ s := fun s => by
          have hk : kFn s = k₀ := hdiag s s₀
          dsimp only [Φ]
          rw [Equiv.apply_symm_apply]
          have hnt : ¬ (eM (kFn s)).1 (eF k₀ j).1 = true := by rw [hk, hqF]; simp
          rw [dif_neg hnt]; exact (unrollEquiv (n₁ s) (m - r) (aFn s) _).2
        dsimp only [addCoordA]; rw [dif_pos hall]
        congr 1; funext s
        have hk : kFn s = k₀ := hdiag s s₀
        have hnt : ¬ (eM (kFn s)).1 (eF k₀ j).1 = true := by rw [hk, hqF]; simp
        have hsub_gen : ∀ {k₁ k₂ : Fin (m.choose r)} (_ : k₁ = k₂) (h : (eM k₁).1 (eF k₂ j).1 = false),
            (eF k₁).symm ⟨(eF k₂ j).1, h⟩ = j := by rintro k₁ k₂ rfl _; simp
        have hsub := hsub_gen hk (Bool.eq_false_iff.mpr hnt)
        apply Fin.ext; dsimp only [Φ]; rw [Equiv.apply_symm_apply, dif_neg hnt]
        change (unrollEquiv (n₁ s) (m - r) (aFn s) j).1 =
          (unrollEquiv (n₁ s) (m - r) (aFn s) ((eF (kFn s)).symm ⟨(eF k₀ j).1, Bool.eq_false_iff.mpr hnt⟩)).1
        rw [hsub]
      have h2 : ∏ j : Fin r, c₂ (fun s => unrollEquiv (n₂ s) r (bFn s) j) =
          ∏ q ∈ Finset.univ.filter (fun q : Fin m => (eM k₀).1 q = true),
            addCoordA c₁ c₂ (fun s => unrollEquiv (n₁ s + n₂ s) m (Φ s (idx₁ s)) q) := by
        refine Finset.prod_bij (fun j _ => (eT k₀ j).1)
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eT k₀ j).2⟩)
          (fun j₁ _ j₂ _ heq => (eT k₀).injective (Subtype.ext heq))
          (fun q hq => ⟨(eT k₀).symm ⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, by simp⟩)
          (fun j _ => ?_)
        have hqT : (eM k₀).1 (eT k₀ j).1 = true := (eT k₀ j).2
        have hall : ∀ s, n₁ s ≤ (unrollEquiv (n₁ s + n₂ s) m (Φ s (idx₁ s)) (eT k₀ j).1).1 := fun s => by
          have hk : kFn s = k₀ := hdiag s s₀
          dsimp only [Φ]; rw [Equiv.apply_symm_apply]
          have ht : (eM (kFn s)).1 (eT k₀ j).1 = true := by rw [hk]; exact hqT
          rw [dif_pos ht]; exact Nat.le_add_right _ _
        have hnot1 : ¬ ∀ s, (unrollEquiv (n₁ s + n₂ s) m (Φ s (idx₁ s)) (eT k₀ j).1).1 < n₁ s :=
          fun h => absurd (h s₀) (not_lt.mpr (hall s₀))
        dsimp only [addCoordA]; rw [dif_neg hnot1, dif_pos hall]
        congr 1; funext s
        have hk : kFn s = k₀ := hdiag s s₀
        have ht : (eM (kFn s)).1 (eT k₀ j).1 = true := by rw [hk]; exact hqT
        have hsub_gen : ∀ {k₁ k₂ : Fin (m.choose r)} (_ : k₁ = k₂) (h : (eM k₁).1 (eT k₂ j).1 = true),
            (eT k₁).symm ⟨(eT k₂ j).1, h⟩ = j := by rintro k₁ k₂ rfl _; simp
        have hsub := hsub_gen hk ht
        apply Fin.ext; dsimp only [Φ]; rw [Equiv.apply_symm_apply, dif_pos ht]
        change (unrollEquiv (n₂ s) r (bFn s) j).1 =
          (n₁ s + (unrollEquiv (n₂ s) r (bFn s) ((eT (kFn s)).symm ⟨(eT k₀ j).1, ht⟩)).1) - n₁ s
        rw [hsub, Nat.add_sub_cancel_left]
      rw [h1, h2]
      have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin m))
        (fun q => (eM k₀).1 q = true)
        (fun q => addCoordA c₁ c₂ (fun s => unrollEquiv (n₁ s + n₂ s) m (Φ s (idx₁ s)) q))).symm
      have hfalse : Finset.univ.filter (fun q : Fin m => ¬ (eM k₀).1 q = true) =
          Finset.univ.filter (fun q : Fin m => (eM k₀).1 q = false) := by ext q; simp
      rw [hfalse] at hsplit; rw [mul_comm, ← hsplit]
    · have hdiag_val : diagCoord (FieldK F U_idx) d (m.choose r) kFn = 0 := by
        simp only [diagCoord]; rw [if_neg hdiag]
      show diagCoord (FieldK F U_idx) d (m.choose r) kFn *
          (kronPowCoord c₁ (m - r) aFn * kronPowCoord c₂ r bFn) =
        kronPowCoord (addCoordA c₁ c₂) m (fun s => Φ s (idx₁ s))
      rw [hdiag_val, zero_mul, kronPowCoord_eq_prod]
      push Not at hdiag; obtain ⟨s₁, s₂, hne⟩ := hdiag
      have hm_ne : (eM (kFn s₁)).1 ≠ (eM (kFn s₂)).1 := fun heq =>
        hne (eM.injective (Subtype.ext heq))
      have hq_ex : ∃ q : Fin m, (eM (kFn s₁)).1 q ≠ (eM (kFn s₂)).1 q := by
        by_contra hall; push Not at hall; exact hm_ne (funext hall)
      obtain ⟨q₀, hq₀⟩ := hq_ex
      refine (Finset.prod_eq_zero (Finset.mem_univ q₀) ?_).symm
      dsimp only [addCoordA]
      cases hm1 : (eM (kFn s₁)).1 q₀ <;> cases hm2 : (eM (kFn s₂)).1 q₀
      · exact absurd (hm1.trans hm2.symm) hq₀
      · have hnt1 : ¬ (eM (kFn s₁)).1 q₀ = true := by rw [hm1]; simp
        have hlt : (unrollEquiv (n₁ s₁ + n₂ s₁) m (Φ s₁ (idx₁ s₁)) q₀).1 < n₁ s₁ := by
          dsimp only [Φ]; rw [Equiv.apply_symm_apply, dif_neg hnt1]
          exact (unrollEquiv (n₁ s₁) (m - r) (aFn s₁) _).2
        have hge : n₁ s₂ ≤ (unrollEquiv (n₁ s₂ + n₂ s₂) m (Φ s₂ (idx₁ s₂)) q₀).1 := by
          dsimp only [Φ]; rw [Equiv.apply_symm_apply, dif_pos hm2]
          exact Nat.le_add_right _ _
        rw [dif_neg (fun h => absurd (h s₂) (not_lt.mpr hge)),
          dif_neg (fun h => absurd (h s₁) (not_le.mpr hlt))]
      · have hnt2 : ¬ (eM (kFn s₂)).1 q₀ = true := by rw [hm2]; simp
        have hge : n₁ s₁ ≤ (unrollEquiv (n₁ s₁ + n₂ s₁) m (Φ s₁ (idx₁ s₁)) q₀).1 := by
          dsimp only [Φ]; rw [Equiv.apply_symm_apply, dif_pos hm1]
          exact Nat.le_add_right _ _
        have hlt : (unrollEquiv (n₁ s₂ + n₂ s₂) m (Φ s₂ (idx₁ s₂)) q₀).1 < n₁ s₂ := by
          dsimp only [Φ]; rw [Equiv.apply_symm_apply, dif_neg hnt2]
          exact (unrollEquiv (n₁ s₂) (m - r) (aFn s₂) _).2
        rw [dif_neg (fun h => absurd (h s₁) (not_lt.mpr hge)),
          dif_neg (fun h => absurd (h s₂) (not_le.mpr hlt))]
      · exact absurd (hm1.trans hm2.symm) hq₀
  · intro idx₂ _ hne
    have hex : ∃ s, idx₂ s ≠ Φ s (idx₁ s) := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨s, hs⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Direct-sum identity for `pK`: `pK (c₁ ⊕ c₂) = D * log (exp (pK c₁ / D) + exp (pK c₂ / D))`. -/
private lemma pK_add {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → FieldK F U_idx} {c₂ : (∀ s, Fin (n₂ s)) → FieldK F U_idx}
    (h₁ : ∃ idx, c₁ idx ≠ 0) (h₂ : ∃ idx, c₂ idx ≠ 0) :
    pK H (fun s => n₁ s + n₂ s) (addCoordA c₁ c₂) =
      H.scale * Real.log (Real.exp (pK H n₁ c₁ / H.scale) + Real.exp (pK H n₂ c₂ / H.scale)) := by
  have h12 : ∃ idx, addCoordA c₁ c₂ idx ≠ 0 := by
    obtain ⟨idx₁, hidx₁⟩ := h₁
    refine ⟨fun s => Fin.castAdd (n₂ s) (idx₁ s), ?_⟩
    dsimp only [addCoordA]
    have hlt : ∀ s, (Fin.castAdd (n₂ s) (idx₁ s)).1 < n₁ s := fun s => (idx₁ s).2
    rw [dif_pos hlt]; exact hidx₁
  have hlog_m_zero : Tendsto (fun m : ℕ => H.scale * Real.log (m + 1 : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun m : ℕ => Real.log (m + 1 : ℝ) / (m + 1 : ℝ)) atTop (𝓝 0) :=
      h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrat : Tendsto (fun m : ℕ => ((m + 1 : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at this
      exact this.congr' (eventually_atTop.mpr ⟨1, fun m hm => by
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
        field_simp [hm0]⟩)
    have h3 := (h2.mul hrat).const_mul H.scale
    rw [zero_mul, mul_zero] at h3
    exact h3.congr' (eventually_atTop.mpr ⟨1, fun m hm => by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      dsimp only; field_simp [hm0, hm1]⟩)
  apply le_antisymm
  · -- Upper bound via `normR_kronPow_addCoordA_le`!
    let fam : Sum (∀ s, Fin (n₁ s)) (∀ s, Fin (n₂ s)) → FieldK F U_idx
      | Sum.inl i => c₁ i
      | Sum.inr j => c₂ j
    obtain ⟨g, hg_ne, AB, hAB⟩ := exists_common_denom_R fam
    obtain ⟨q_g, hq_g⟩ := valR_eq_coe_of_ne_zero hg_ne
    let A : (∀ s, Fin (n₁ s)) → RingR F U_idx := fun i => AB (Sum.inl i)
    let B : (∀ s, Fin (n₂ s)) → RingR F U_idx := fun j => AB (Sum.inr j)
    have hA : ∀ i, algebraMap (RingR F U_idx) (FieldK F U_idx) g * c₁ i =
        algebraMap (RingR F U_idx) (FieldK F U_idx) (A i) := fun i => hAB (Sum.inl i)
    have hB : ∀ j, algebraMap (RingR F U_idx) (FieldK F U_idx) g * c₂ j =
        algebraMap (RingR F U_idx) (FieldK F U_idx) (B j) := fun j => hAB (Sum.inr j)
    have hAdd : ∀ idx, algebraMap (RingR F U_idx) (FieldK F U_idx) g * addCoordA c₁ c₂ idx =
        algebraMap (RingR F U_idx) (FieldK F U_idx) (addCoordA A B idx) := by
      intro idx; dsimp only [addCoordA]
      split_ifs <;> simp [hA, hB]
    have hA_ne : ∃ i, A i ≠ 0 := by
      obtain ⟨i, hi⟩ := h₁; refine ⟨i, fun h0 => ?_⟩
      have h := hA i; rw [h0, map_zero] at h
      exact mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg_ne) hi h
    have hB_ne : ∃ j, B j ≠ 0 := by
      obtain ⟨j, hj⟩ := h₂; refine ⟨j, fun h0 => ?_⟩
      have h := hB j; rw [h0, map_zero] at h
      exact mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg_ne) hj h
    have hAdd_ne : ∃ idx, addCoordA A B idx ≠ 0 := by
      obtain ⟨i, hi⟩ := hA_ne; refine ⟨fun s => Fin.castAdd (n₂ s) (i s), ?_⟩
      dsimp only [addCoordA]
      have hlt : ∀ s, (Fin.castAdd (n₂ s) (i s)).1 < n₁ s := fun s => (i s).2
      rw [dif_pos hlt]; exact hi
    rw [pK_eq_of_denom H h12 hq_g (addCoordA A B) hAdd,
      pK_eq_of_denom H h₁ hq_g A hA, pK_eq_of_denom H h₂ hq_g B hB]
    have hshift : H.scale * Real.log (Real.exp ((pRing H n₁ A + (q_g : ℝ)) / H.scale) +
          Real.exp ((pRing H n₂ B + (q_g : ℝ)) / H.scale)) =
        H.scale * Real.log (Real.exp (pRing H n₁ A / H.scale) + Real.exp (pRing H n₂ B / H.scale)) +
          (q_g : ℝ) := by
      have hfac : Real.exp ((pRing H n₁ A + (q_g : ℝ)) / H.scale) +
            Real.exp ((pRing H n₂ B + (q_g : ℝ)) / H.scale) =
          Real.exp ((q_g : ℝ) / H.scale) *
            (Real.exp (pRing H n₁ A / H.scale) + Real.exp (pRing H n₂ B / H.scale)) := by
        rw [add_div, add_div, Real.exp_add, Real.exp_add]; ring
      rw [hfac, Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp,
        mul_add, mul_div_cancel₀ _ (ne_of_gt H.scale_pos), add_comm]
    rw [hshift]
    suffices hR_ub : pRing H (fun s => n₁ s + n₂ s) (addCoordA A B) ≤
        H.scale * Real.log (Real.exp (pRing H n₁ A / H.scale) + Real.exp (pRing H n₂ B / H.scale)) by
      linarith
    have h_eps : ∀ ε > 0, pRing H (fun s => n₁ s + n₂ s) (addCoordA A B) ≤
        H.scale * Real.log (Real.exp ((pRing H n₁ A + ε) / H.scale) +
          Real.exp ((pRing H n₂ B + ε) / H.scale)) := by
      intro ε hε
      have hexC : ∀ {n : Fin d → ℕ} (X : (∀ s, Fin (n s)) → RingR F U_idx), (∃ i, X i ≠ 0) →
          ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
            normR H (fun s => n s ^ k) (kronPowCoord X k) ≤
              C * Real.exp ((k : ℝ) * (pRing H n X + ε) / H.scale) := by
        intro n X hX
        obtain ⟨M, hM⟩ := eventually_atTop.mp
          ((tendsto_pRing H hX).eventually (gt_mem_nhds (show pRing H n X < pRing H n X + ε by linarith)))
        let C : ℝ := max 1 (Finset.sup' (Finset.range (M + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
          fun k => normR H (fun s => n s ^ k) (kronPowCoord X k) /
            Real.exp ((k : ℝ) * (pRing H n X + ε) / H.scale))
        have hC1 : 1 ≤ C := le_max_left _ _
        refine ⟨C, lt_of_lt_of_le zero_lt_one hC1, fun k => ?_⟩
        by_cases hk : k ≤ M
        · have hle : normR H (fun s => n s ^ k) (kronPowCoord X k) /
              Real.exp ((k : ℝ) * (pRing H n X + ε) / H.scale) ≤ C :=
            le_trans (Finset.le_sup' (f := fun k => normR H (fun s => n s ^ k) (kronPowCoord X k) /
              Real.exp ((k : ℝ) * (pRing H n X + ε) / H.scale))
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) (le_max_right _ _)
          exact (div_le_iff₀ (Real.exp_pos _)).mp hle
        · have hk_pos : 0 < k := by omega
          have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
          have hlt := hM k (by omega)
          have h1 : H.scale * Real.log (normR H _ (kronPowCoord X k)) < (pRing H n X + ε) * (k : ℝ) :=
            (div_lt_iff₀ hk_r).mp hlt
          have h2 : Real.log (normR H _ (kronPowCoord X k)) < (k : ℝ) * (pRing H n X + ε) / H.scale :=
            (lt_div_iff₀ H.scale_pos).mpr (by linarith)
          have h3 : normR H _ (kronPowCoord X k) ≤ Real.exp ((k : ℝ) * (pRing H n X + ε) / H.scale) := by
            rw [← Real.exp_log (normR_kronPow_pos H hX k)]; exact le_of_lt (Real.exp_lt_exp.mpr h2)
          exact le_trans h3 (le_mul_of_one_le_left (le_of_lt (Real.exp_pos _)) hC1)
      obtain ⟨C₁, hC₁, hbdA⟩ := hexC A hA_ne
      obtain ⟨C₂, hC₂, hbdB⟩ := hexC B hB_ne
      have hC_lim : Tendsto (fun m : ℕ => H.scale * Real.log (C₁ * C₂) / (m : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat).const_mul (H.scale * Real.log (C₁ * C₂))
      have htR := (tendsto_const_nhds (x := H.scale * Real.log (Real.exp ((pRing H n₁ A + ε) / H.scale) +
          Real.exp ((pRing H n₂ B + ε) / H.scale)))).add hC_lim
      rw [add_zero] at htR
      refine le_of_tendsto_of_tendsto (tendsto_pRing H hAdd_ne) htR (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hnorm_m : normR H (fun s => (n₁ s + n₂ s) ^ m) (kronPowCoord (addCoordA A B) m) ≤
          (C₁ * C₂) * (Real.exp ((pRing H n₁ A + ε) / H.scale) + Real.exp ((pRing H n₂ B + ε) / H.scale)) ^ m := by
        refine le_trans (normR_kronPow_addCoordA_le H A B m) ?_
        have hsum_bd : ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) *
              normR H _ (kronPowCoord A (m - r)) * normR H _ (kronPowCoord B r) ≤
            (C₁ * C₂) * ∑ r ∈ Finset.range (m + 1),
              Real.exp ((pRing H n₂ B + ε) / H.scale) ^ r *
              Real.exp ((pRing H n₁ A + ε) / H.scale) ^ (m - r) * (m.choose r : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun r _ => ?_
          have h1 := hbdA (m - r)
          have h2 := hbdB r
          have hexp1 : Real.exp (((m - r : ℕ) : ℝ) * (pRing H n₁ A + ε) / H.scale) =
              Real.exp ((pRing H n₁ A + ε) / H.scale) ^ (m - r) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          have hexp2 : Real.exp ((r : ℝ) * (pRing H n₂ B + ε) / H.scale) =
              Real.exp ((pRing H n₂ B + ε) / H.scale) ^ r := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [hexp1] at h1; rw [hexp2] at h2
          have hprod := mul_le_mul h1 h2 (normR_nonneg H _ _) (by positivity)
          have hmul := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (α := ℝ) (m.choose r))
          linarith
        refine le_trans hsum_bd (le_of_eq ?_)
        rw [← add_pow, add_comm]
      have hlog := Real.log_le_log (normR_kronPow_pos H hAdd_ne m) hnorm_m
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt H.scale_pos)
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hm_pos)
      have hrhs_eq : H.scale * (Real.log (C₁ * C₂) + (m : ℝ) *
            Real.log (Real.exp ((pRing H n₁ A + ε) / H.scale) + Real.exp ((pRing H n₂ B + ε) / H.scale))) / (m : ℝ) =
          H.scale * Real.log (Real.exp ((pRing H n₁ A + ε) / H.scale) + Real.exp ((pRing H n₂ B + ε) / H.scale)) +
            H.scale * Real.log (C₁ * C₂) / (m : ℝ) := by
        have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        field_simp [hm_ne]; ring
      linarith
    -- Send `ε ↓ 0`!
    have hcont : ContinuousAt (fun ε : ℝ => H.scale * Real.log
        (Real.exp ((pRing H n₁ A + ε) / H.scale) + Real.exp ((pRing H n₂ B + ε) / H.scale))) 0 := by
      refine continuousAt_const.mul ((Real.continuousAt_log (by positivity)).comp ?_)
      refine (Real.continuous_exp.continuousAt.comp ?_).add (Real.continuous_exp.continuousAt.comp ?_)
      · exact ((continuousAt_const.add continuousAt_id).div_const _)
      · exact ((continuousAt_const.add continuousAt_id).div_const _)
    have ht0 : Tendsto (fun ε : ℝ => H.scale * Real.log
        (Real.exp ((pRing H n₁ A + ε) / H.scale) + Real.exp ((pRing H n₂ B + ε) / H.scale)))
        (𝓝[>] 0) (𝓝 (H.scale * Real.log (Real.exp (pRing H n₁ A / H.scale) + Real.exp (pRing H n₂ B / H.scale)))) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto ht0 (eventually_nhdsWithin_of_forall fun ε (hε : (0 : ℝ) < ε) => h_eps ε hε)
  · -- Lower bound via `diag_kronPow_restrict_addCoord`!
    have hterm_le : ∀ (m r : ℕ), 1 ≤ m → r ≤ m →
        (m.choose r : ℝ) * Real.exp (pK H n₁ c₁ / H.scale) ^ (m - r) *
          Real.exp (pK H n₂ c₂ / H.scale) ^ r ≤
        Real.exp ((m : ℝ) * pK H (fun s => n₁ s + n₂ s) (addCoordA c₁ c₂) / H.scale) := by
      intro m r hm hr
      have hch_pos : 0 < m.choose r := Nat.choose_pos hr
      have hdiag_ne : ∃ idx : ∀ _ : Fin d, Fin (m.choose r), diagCoord (FieldK F U_idx) d (m.choose r) idx ≠ 0 :=
        ⟨fun _ => ⟨0, hch_pos⟩, by simp [diagCoord]⟩
      have hres := diag_kronPow_restrict_addCoord H (Nat.zero_lt_of_lt hd) c₁ c₂ m r hr
      have hmono := pK_mono H (kronCoord_ne_zero hdiag_ne
        (kronCoord_ne_zero (kronPowCoord_ne_zero h₁ (m - r)) (kronPowCoord_ne_zero h₂ r))) hres
      rw [pK_kron H hdiag_ne (kronCoord_ne_zero (kronPowCoord_ne_zero h₁ (m - r)) (kronPowCoord_ne_zero h₂ r)),
        pK_kron H (kronPowCoord_ne_zero h₁ (m - r)) (kronPowCoord_ne_zero h₂ r),
        pK_diag H (m.choose r) hch_pos, pK_kronPow H h₁ (m - r), pK_kronPow H h₂ r,
        pK_kronPow H h12 m] at hmono
      have hdiv := div_le_div_of_nonneg_right hmono (le_of_lt H.scale_pos)
      have hexp := Real.exp_le_exp.mpr hdiv
      have hlhs : Real.exp ((H.scale * Real.log (m.choose r : ℝ) +
          (((m - r : ℕ) : ℝ) * pK H n₁ c₁ + (r : ℝ) * pK H n₂ c₂)) / H.scale) =
          (m.choose r : ℝ) * Real.exp (pK H n₁ c₁ / H.scale) ^ (m - r) *
            Real.exp (pK H n₂ c₂ / H.scale) ^ r := by
        rw [add_div, add_div, mul_div_cancel_left₀ _ (ne_of_gt H.scale_pos),
          Real.exp_add, Real.exp_add, Real.exp_log (by exact_mod_cast hch_pos),
          mul_div_assoc, mul_div_assoc, Real.exp_nat_mul, Real.exp_nat_mul, mul_assoc]
      rwa [hlhs] at hexp
    have ht_rhs : Tendsto (fun m : ℕ =>
        pK H (fun s => n₁ s + n₂ s) (addCoordA c₁ c₂) + H.scale * Real.log (m + 1 : ℝ) / (m : ℝ))
        atTop (𝓝 (pK H (fun s => n₁ s + n₂ s) (addCoordA c₁ c₂))) := by
      simpa using (tendsto_const_nhds (x := pK H (fun s => n₁ s + n₂ s) (addCoordA c₁ c₂))).add hlog_m_zero
    refine ge_of_tendsto ht_rhs (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hsum_pow : (Real.exp (pK H n₁ c₁ / H.scale) + Real.exp (pK H n₂ c₂ / H.scale)) ^ m ≤
        ((m + 1 : ℕ) : ℝ) * Real.exp ((m : ℝ) * pK H (fun s => n₁ s + n₂ s) (addCoordA c₁ c₂) / H.scale) := by
      rw [add_comm, add_pow]
      calc ∑ r ∈ Finset.range (m + 1),
            Real.exp (pK H n₂ c₂ / H.scale) ^ r * Real.exp (pK H n₁ c₁ / H.scale) ^ (m - r) * (m.choose r : ℝ)
          ≤ ∑ _r ∈ Finset.range (m + 1),
              Real.exp ((m : ℝ) * pK H (fun s => n₁ s + n₂ s) (addCoordA c₁ c₂) / H.scale) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hle := hterm_le m r hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
            linarith
        _ = ((m + 1 : ℕ) : ℝ) * Real.exp ((m : ℝ) * pK H (fun s => n₁ s + n₂ s) (addCoordA c₁ c₂) / H.scale) := by
            simp
    have hlog := Real.log_le_log (by positivity) hsum_pow
    rw [Real.log_pow, Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt H.scale_pos)
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt H.scale_pos)] at hmul
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hm_pos)
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hL : H.scale * ((m : ℝ) * Real.log (Real.exp (pK H n₁ c₁ / H.scale) + Real.exp (pK H n₂ c₂ / H.scale))) / (m : ℝ) =
        H.scale * Real.log (Real.exp (pK H n₁ c₁ / H.scale) + Real.exp (pK H n₂ c₂ / H.scale)) := by
      field_simp [hm_ne]
    have hR : (H.scale * Real.log ((m + 1 : ℕ) : ℝ) + (m : ℝ) * pK H (fun s => n₁ s + n₂ s) (addCoordA c₁ c₂)) / (m : ℝ) =
        pK H (fun s => n₁ s + n₂ s) (addCoordA c₁ c₂) + H.scale * Real.log (m + 1 : ℝ) / (m : ℝ) := by
      push_cast; field_simp [hm_ne]; ring
    linarith


end ValuedPriceDef

end ValuedPriceK


end SimpleOmega94.LaurentLift

/-! ## Section 4: Top-level `theorem solution` matching `SimpleOmega94.laurent_lift_and_star` -/

section FinalSolution

open SimpleOmega94 SimpleOmega94.LaurentLift

theorem solution :
    ∀ (F : Type) [Field F] [Infinite F] (U_idx : Type) [Infinite U_idx]
      {d : ℕ} (hd : 1 < d) (H : ScalePrice F d hd),
      let E := FractionRing (MvPolynomial U_idx F)
      let R := AddMonoidAlgebra E ℚ
      let K := FractionRing R
      let D : ℝ := H.scale
      let tPow (q : ℚ) : K := algebraMap R K (AddMonoidAlgebra.single q (1 : E))
      let varU (u : U_idx) : K :=
        algebraMap E K (algebraMap (MvPolynomial U_idx F) E (MvPolynomial.X u))
      let kronCoord {A : Type} [CommSemiring A] {k : ℕ} {n₁ n₂ : Fin k → ℕ}
          (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
          (∀ s, Fin (n₁ s * n₂ s)) → A :=
        fun idx =>
          c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
          c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)
      let kronPowCoord {A : Type} [CommSemiring A] {k : ℕ} {dims : Fin k → ℕ}
          (c : (∀ s, Fin (dims s)) → A) : ∀ m : ℕ, (∀ s, Fin (dims s ^ m)) → A :=
        Nat.rec (motive := fun m => (∀ s, Fin (dims s ^ m)) → A)
          (fun _ => 1) (fun _ ih => kronCoord ih c)
      let addCoord {n₁ n₂ : Fin d → ℕ}
          (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K) :
          (∀ s, Fin (n₁ s + n₂ s)) → K :=
        fun idx =>
          if h1 : ∀ s, (idx s).1 < n₁ s then
            c₁ (fun s => ⟨(idx s).1, h1 s⟩)
          else if h2 : ∀ s, n₁ s ≤ (idx s).1 then
            c₂ (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩)
          else 0
      let diagCoord (q : ℕ) : (∀ _ : Fin d, Fin q) → K :=
        fun idx => if ∀ s t : Fin d, idx s = idx t then 1 else 0
      let closeCoord {m : ℕ} {dims : Fin (d + m) → ℕ}
          (c : (∀ s : Fin (d + m), Fin (dims s)) → K)
          (ξ : ∀ r : Fin m, Fin (dims (Fin.natAdd d r)) → K) :
          (∀ i : Fin d, Fin (dims (Fin.castAdd m i))) → K :=
        fun idx_d =>
          ∑ idx_m : (∀ r : Fin m, Fin (dims (Fin.natAdd d r))),
            c (Fin.addCases (motive := fun s => Fin (dims s)) idx_d idx_m) *
            ∏ r : Fin m, ξ r (idx_m r)
      ∃ (H_E : ScalePrice E d hd)
        (ν : K → WithTop ℚ)
        (σ_K : Equiv.Perm U_idx → (K ≃+* K))
        (p : ∀ (n : Fin d → ℕ), ((∀ s : Fin d, Fin (n s)) → K) → ℝ),
        let O : Set K := { x : K | (0 : WithTop ℚ) ≤ ν x }
        let betaP {m : ℕ} (dims : Fin (d + m) → ℕ)
            (c : (∀ s : Fin (d + m), Fin (dims s)) → K) : ℝ :=
          sSup { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
            (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → K),
            (∀ j i, ξ j i ∈ O) ∧
            (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
            r = p (fun i => dims (Fin.castAdd m i) ^ n_pow)
                  (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }
        let betaPF {m : ℕ} (dims : Fin (d + m) → ℕ)
            (c : (∀ s : Fin (d + m), Fin (dims s)) → K) : ℝ :=
          sSup { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
            (ξ₀ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → F),
            let ξ := fun j i => algebraMap F K (ξ₀ j i)
            (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
            r = p (fun i => dims (Fin.castAdd m i) ^ n_pow)
                  (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }
        -- (1) Extended price `H_E` on `E`
        (H_E.scale = D ∧
          (∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → F),
            (∃ idx, c idx ≠ 0) →
            Price.eval (some H_E) (coordTensor E n (fun idx => algebraMap F E (c idx))) =
              Price.eval (some H) (coordTensor F n c)) ∧
          (∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → MvPolynomial U_idx F),
            (∃ idx, c idx ≠ 0) →
            Price.eval (some H_E)
              (coordTensor E n (fun idx => algebraMap (MvPolynomial U_idx F) E (c idx))) =
              sSup { r : ℝ | ∃ a : U_idx → F,
                (∃ idx, MvPolynomial.eval a (c idx) ≠ 0) ∧
                r = Price.eval (some H)
                      (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) })) ∧
        -- (2) Valuation `ν` on `K`
        (ν 0 = ⊤ ∧
          (∀ x : K, ν x = ⊤ ↔ x = 0) ∧
          (∀ a : R, ν (algebraMap R K a) = a.coeff.support.min) ∧
          (∀ x y : K, ν (x * y) = ν x + ν y) ∧
          (∀ x y : K, min (ν x) (ν y) ≤ ν (x + y)) ∧
          (∀ x : K, ν (-x) = ν x) ∧
          (∀ q : ℚ, ν (tPow q) = ↑q) ∧
          (∀ e : E, e ≠ 0 → ν (algebraMap E K e) = 0) ∧
          (∀ u : U_idx, ν (varU u) = 0)) ∧
        -- (3) `Sym(U_idx)` action `σ_K` on `K`
        ((∀ π : Equiv.Perm U_idx, ∀ a : F, σ_K π (algebraMap F K a) = algebraMap F K a) ∧
          (∀ π : Equiv.Perm U_idx, ∀ q : ℚ, σ_K π (tPow q) = tPow q) ∧
          (∀ π : Equiv.Perm U_idx, ∀ u : U_idx, σ_K π (varU u) = varU (π u)) ∧
          (∀ π : Equiv.Perm U_idx, ∀ x : K, ν (σ_K π x) = ν x) ∧
          (σ_K 1 = RingEquiv.refl K) ∧
          (∀ π₁ π₂ : Equiv.Perm U_idx, ∀ x : K, σ_K (π₁ * π₂) x = σ_K π₁ (σ_K π₂ x)) ∧
          (∀ π : Equiv.Perm U_idx, ∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → K),
            p n (fun idx => σ_K π (c idx)) = p n c) ∧
          (∀ x : K, ∃ S : Finset U_idx,
            ∀ π : Equiv.Perm U_idx, (∀ v ∈ S, π v = v) → σ_K π x = x)) ∧
        -- (4) Valued-price axioms for `p`
        ((∀ (n₁ n₂ : Fin d → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
            (∃ idx, c₁ idx ≠ 0) →
            (∃ M : ∀ s : Fin d, Fin (n₁ s) → Fin (n₂ s) → K,
              (∀ s i j, M s i j ∈ O) ∧
              ∀ idx₁, c₁ idx₁ = ∑ idx₂, c₂ idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)) →
            p n₁ c₁ ≤ p n₂ c₂) ∧
          (∀ (n₁ n₂ : Fin d → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
            (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
            p (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) = p n₁ c₁ + p n₂ c₂) ∧
          (∀ (n₁ n₂ : Fin d → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
            (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
            p (fun s => n₁ s + n₂ s) (addCoord c₁ c₂) =
              D * Real.log (Real.exp (p n₁ c₁ / D) + Real.exp (p n₂ c₂ / D))) ∧
          (∀ q : ℕ, 0 < q → p (fun _ => q) (diagCoord q) = D * Real.log (q : ℝ)) ∧
          (∀ (a : K) (q : ℚ), ν a = ↑q →
            ∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
            p n (fun idx => a * c idx) = p n c - (q : ℝ)) ∧
          (∀ (n : Fin d → ℕ) (c_E : (∀ s, Fin (n s)) → E), (∃ idx, c_E idx ≠ 0) →
            p n (fun idx => algebraMap E K (c_E idx)) =
              Price.eval (some H_E) (coordTensor E n c_E)) ∧
          (∀ (n : Fin d → ℕ) (c_R : (∀ s, Fin (n s)) → R), (∃ idx, c_R idx ≠ 0) →
            Tendsto
              (fun m : ℕ =>
                sSup { r : ℝ | ∃ j : ℚ,
                  (∃ idx, (kronPowCoord c_R m idx).coeff j ≠ 0) ∧
                  r = Price.eval (some H_E)
                        (coordTensor E (fun s => n s ^ m)
                          (fun idx => (kronPowCoord c_R m idx).coeff j)) - (j : ℝ) } / (m : ℝ))
              atTop (𝓝 (p n (fun idx => algebraMap R K (c_R idx)))) ∧
            ∀ M₀ : ℚ,
              (∀ idx, ∀ j ∈ (c_R idx).coeff.support, j ≤ M₀) →
              let c_eval1 : (∀ s, Fin (n s)) → E := fun idx => (c_R idx).coeff.sum (fun _ e => e)
              (∃ idx, c_eval1 idx ≠ 0) →
              Price.eval (some H_E) (coordTensor E n c_eval1) ≤
                p n (fun idx => algebraMap R K (c_R idx)) + (M₀ : ℝ))) ∧
        -- (5) `F`-closure reduction and bounds for `β_p`
        (∀ (m : ℕ) (dims : Fin (d + m) → ℕ) (c : (∀ s : Fin (d + m), Fin (dims s)) → K),
          (∃ idx, c idx ≠ 0) →
          betaP dims c = betaPF dims c ∧
          (∀ (n_pow : ℕ), 0 < n_pow →
            ∀ (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → K),
            (∀ j i, ξ j i ∈ O) →
            (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) →
            p (fun i => dims (Fin.castAdd m i) ^ n_pow)
              (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) ≤ betaP dims c) ∧
          (∀ idx (q : ℚ), ν (c idx) = ↑q → -(q : ℝ) ≤ betaP dims c) ∧
          ((∀ idx, c idx ∈ O) →
            betaP dims c ≤ D * ∑ i : Fin d, Real.log (dims (Fin.castAdd m i) : ℝ))) ∧
        -- (6) Star inequality (eq. (eq:star))
        (∀ (m : ℕ) (dims : Fin (d + m) → ℕ) (deg : ℕ)
            (T : Fin (deg + 1) → ((∀ s : Fin (d + m), Fin (dims s)) → K))
            (S_var : Finset U_idx),
          (∃ ℓ : Fin (deg + 1), ∃ idx, T ℓ idx ≠ 0) →
          (∀ ℓ idx (π : Equiv.Perm U_idx), (∀ v ∈ S_var, π v = v) → σ_K π (T ℓ idx) = T ℓ idx) →
          let Teval (c : K) : (∀ s : Fin (d + m), Fin (dims s)) → K :=
            fun idx => ∑ ℓ : Fin (deg + 1), c ^ ℓ.1 * T ℓ idx
          let P (c : K) : ℝ := betaP dims (Teval c)
          (∀ u₁ u₂ : U_idx, u₁ ∉ S_var → u₂ ∉ S_var → P (varU u₁) = P (varU u₂)) ∧
          (∀ u : U_idx, u ∉ S_var →
            (∃ idx, Teval (varU u) idx ≠ 0) ∧
            (∀ c : K, c ∈ O → (∃ idx, Teval c idx ≠ 0) → P c ≤ P (varU u)) ∧
            P (varU u) =
              sSup { r : ℝ | ∃ a : F,
                (∃ idx, Teval (algebraMap F K a) idx ≠ 0) ∧
                r = P (algebraMap F K a) }) ∧
          (∀ (u : U_idx) (r_inf : ℚ), u ∉ S_var → 0 < r_inf →
            (∃ idx, Teval (tPow (-r_inf) * varU u) idx ≠ 0) ∧
            P (varU u) ≤ P (tPow (-r_inf) * varU u) ∧
            P (tPow (-r_inf) * varU u) ≤ P (varU u) + (deg : ℝ) * (r_inf : ℝ)) ∧
          (∀ (k : ℕ) (c : Fin k → K) (r : Fin k → ℚ) (r_inf : ℚ) (u : U_idx),
            u ∉ S_var →
            (∀ j : Fin k, c j ∈ O) →
            (∀ j : Fin k, ∀ π : Equiv.Perm U_idx, (∀ v ∈ S_var, π v = v) → σ_K π (c j) = c j) →
            (∀ i j : Fin k, i ≠ j → ν (c i - c j) = 0) →
            (∀ j : Fin k, 0 < r j) →
            0 < r_inf →
            (∀ j : Fin k, ∃ idx, Teval (c j + tPow (r j) * varU u) idx ≠ 0) ∧
            ∑ j : Fin k, (P (varU u) - P (c j + tPow (r j) * varU u)) / (r j : ℝ) ≤
              (P (tPow (-r_inf) * varU u) - P (varU u)) / (r_inf : ℝ) ∧
            (P (tPow (-r_inf) * varU u) - P (varU u)) / (r_inf : ℝ) ≤ (deg : ℝ))) := by
  intro F _ _ U_idx _ d hd H
  let E := FractionRing (MvPolynomial U_idx F)
  let R := AddMonoidAlgebra E ℚ
  let K := FractionRing R
  let tPow (q : ℚ) : K := algebraMap R K (AddMonoidAlgebra.single q (1 : E))
  let varU (u : U_idx) : K :=
    algebraMap E K (algebraMap (MvPolynomial U_idx F) E (MvPolynomial.X u))
  have htPow_zero : tPow 0 = 1 := by
    change algebraMap R K (AddMonoidAlgebra.single (0 : ℚ) (1 : E)) = 1
    have : (AddMonoidAlgebra.single (0 : ℚ) (1 : E) : R) = 1 := rfl
    rw [this, map_one]
  have htPow_mul : ∀ q₁ q₂ : ℚ, tPow q₁ * tPow q₂ = tPow (q₁ + q₂) := fun q₁ q₂ => by
    dsimp only [tPow]
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]
  have hval_F : ∀ a : F, a ≠ 0 → valK H (algebraMap F K a) = 0 := fun a ha => by
    have hmap : algebraMap F K a = algebraMap E K (algebraMap F E a) :=
      IsScalarTower.algebraMap_apply F E K a
    rw [hmap]
    exact valK_fieldE H _ ((map_ne_zero_iff _ (RingHom.injective _)).mpr ha)
  have hval_varU_sub : ∀ u₁ u₂ : U_idx, u₁ ≠ u₂ → valK H (varU u₁ - varU u₂) = 0 := fun u₁ u₂ hne => by
    dsimp only [varU]
    rw [← map_sub, ← map_sub]
    apply valK_fieldE H
    rw [map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial U_idx F) E)]
    intro hsub
    have hX : (MvPolynomial.X u₁ : MvPolynomial U_idx F) = MvPolynomial.X u₂ := sub_eq_zero.mp hsub
    have hev := congrArg (MvPolynomial.eval (fun v : U_idx => if v = u₁ then (1 : F) else 0)) hX
    simp [MvPolynomial.eval_X, hne.symm] at hev
  have hstar := SimpleOmega94.valued_price_star F U_idx K (algebraMap F K) tPow varU hd
    H.scale H.scale_pos (valK H) (sigmaK H) (pK H)
    ⟨valK_zero H, valK_eq_top_iff H, valK_mul H, valK_add H, valK_neg H,
      valK_tPow H, htPow_zero, htPow_mul, hval_F, valK_varU H, hval_varU_sub⟩
    ⟨sigmaK_base H, sigmaK_tPow H, sigmaK_varU H, valK_sigmaK H,
      sigmaK_one H, sigmaK_mul H, fun π n c => pK_sigmaK H π c⟩
    ⟨fun n₁ n₂ c₁ c₂ hc₁ hres => pK_mono H hc₁ hres,
      fun n₁ n₂ c₁ c₂ h₁ h₂ => pK_kron H h₁ h₂,
      fun n₁ n₂ c₁ c₂ h₁ h₂ => pK_add H h₁ h₂,
      fun q hq => pK_diag H q hq,
      fun a q ha n c hc => pK_smul H ha hc⟩
  refine ⟨scalePriceE (U_idx := U_idx) H, valK H, sigmaK H, pK H, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Extended price `H_E` on `E`
    exact ⟨scalePriceE_scale H,
      fun n c hc => scalePriceE_eval_F H hc,
      fun n c hc => scalePriceE_eval_poly H hc⟩
  · -- (2) Valuation `ν` on `K`
    exact ⟨valK_zero H, valK_eq_top_iff H, valK_algebraMap H, valK_mul H, valK_add H,
      valK_neg H, valK_tPow H, valK_fieldE H, valK_varU H⟩
  · -- (3) `Sym(U_idx)` action `σ_K` on `K`
    exact ⟨sigmaK_base H, sigmaK_tPow H, sigmaK_varU H, valK_sigmaK H,
      sigmaK_one H, sigmaK_mul H, fun π n c => pK_sigmaK H π c, sigmaK_finite_support H⟩
  · -- (4) Valued-price axioms for `p`
    refine ⟨fun n₁ n₂ c₁ c₂ hc₁ hres => pK_mono H hc₁ hres,
      fun n₁ n₂ c₁ c₂ h₁ h₂ => pK_kron H h₁ h₂,
      fun n₁ n₂ c₁ c₂ h₁ h₂ => pK_add H h₁ h₂,
      fun q hq => pK_diag H q hq,
      fun a q ha n c hc => pK_smul H ha hc,
      fun n c_E hc => pK_fieldE H hc,
      fun n c_R hc => ⟨?_, ?_⟩⟩
    · rw [pK_ringR H c_R]
      exact tendsto_pRing_max H hc
    · intro M₀ hM₀ c_eval1 hc_eval1
      rw [pK_ringR H c_R]
      exact eval1_le_pRing_add H hc M₀ hM₀ hc_eval1
  · -- (5) `F`-closure reduction and bounds for `β_p`
    exact hstar.1
  · -- (6) Star inequality
    exact hstar.2

end FinalSolution
