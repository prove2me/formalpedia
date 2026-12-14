-- Prove2me | solution 1 for SimpleOmega94.price_basics
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T10:11:37.642739+00:00
-- url     : https://prove2.me/submissions/c1040453-58f7-497e-9283-c21955350f26

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Theorems.hex_b9.hex_95.Thm_SimpleOmega94_strict_comparison
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.FiniteType
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

open PiTensorProduct TensorProduct BigOperators Filter Topology
open scoped Classical

namespace SimpleOmega94.PriceBasics

/-! ## Section 0: Coordinate characterization of `coordTensor` and `Restrict` -/

private lemma tprod_basis_coord {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s : Fin d, Fin (n s)) → K) (idx : ∀ s : Fin d, Fin (n s)) :
    (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (coordTensor K n c).t) = c idx := by
  show (constantBaseRingEquiv (Fin d) K)
    (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
      (∑ j : ∀ s : Fin d, Fin (n s),
        c j • tprod K (s := finSpace K n) (fun s => Pi.single (j s) (1 : K)))) = c idx
  rw [map_sum, map_sum]
  rw [Finset.sum_eq_single idx]
  · simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
      LinearMap.proj_apply, Pi.single_eq_same, Finset.prod_const_one, smul_eq_mul, mul_one]
  · intro j _ hji
    have hex : ∃ s : Fin d, j s ≠ idx s := by
      by_contra hall
      push Not at hall
      exact hji (funext hall)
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
    have := LinearMap.congr_fun key t
    simpa [Module.Basis.coord_apply] using this
  rw [← hcoord t₁, ← hcoord t₂, h idx]

private lemma coordTensor_eq_t {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (t : PiTensorProduct K (finSpace K n)) :
    t = (coordTensor K n (fun idx =>
      (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t))).t := by
  apply coordTensor_ext_t
  intro idx
  rw [tprod_basis_coord]

private lemma coordTensor_t_ne_zero_iff {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s : Fin d, Fin (n s)) → K) :
    (coordTensor K n c).t ≠ 0 ↔ ∃ idx, c idx ≠ 0 := by
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    apply coordTensor_ext_t
    intro idx
    rw [tprod_basis_coord, hall idx]
    show (0 : K) = (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (0 : PiTensorProduct K (finSpace K n)))
    rw [map_zero, map_zero]
  · rintro ⟨idx, hidx⟩ h0
    have := tprod_basis_coord c idx
    have h0' : (coordTensor K n c).t = (0 : PiTensorProduct K (finSpace K n)) := h0
    rw [h0', map_zero, map_zero] at this
    exact hidx this.symm

/-- Coordinate characterization of `Restrict` between `coordTensor`s. -/
private lemma coordTensor_restrict_iff {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K) :
    MME.TensorObj.Restrict (coordTensor K n₁ c₁) (coordTensor K n₂ c₂) ↔
      ∃ M : ∀ s : Fin d, Fin (n₁ s) → Fin (n₂ s) → K,
        ∀ idx₁ : ∀ s : Fin d, Fin (n₁ s),
          c₁ idx₁ = ∑ idx₂ : ∀ s : Fin d, Fin (n₂ s),
            c₂ idx₂ * ∏ s : Fin d, M s (idx₁ s) (idx₂ s) := by
  constructor
  · rintro ⟨g, hg⟩
    let g' : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s := g
    refine ⟨fun s i j => g' s (Pi.single j (1 : K)) i, fun idx₁ => ?_⟩
    have hL := tprod_basis_coord c₁ idx₁
    rw [← hg] at hL
    have hL' : (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx₁ s))
          (PiTensorProduct.map g'
            (∑ idx₂ : ∀ s : Fin d, Fin (n₂ s),
              c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K))))) = c₁ idx₁ := hL
    rw [← hL']
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
      LinearMap.proj_apply, smul_eq_mul]
  · rintro ⟨M, hM⟩
    let g : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s := fun s =>
      { toFun := fun v i => ∑ j : Fin (n₂ s), M s i j * v j
        map_add' := fun u v => by ext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a v => by ext i; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring }
    refine ⟨g, ?_⟩
    apply coordTensor_ext_t
    intro idx₁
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

/-- Every finite-dimensional `TensorObj K d` is isomorphic to some `coordTensor K n c`. -/
private lemma exists_iso_coordTensor {K : Type} [Field K] {d : ℕ} (X : MME.TensorObj K d) :
    ∃ (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K),
      MME.TensorObj.Isomorphic X (coordTensor K n c) := by
  let _ := X.acg
  let _ := X.mod
  let _ := X.fin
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
        (fun s => (LinearMap.id : X.V s →ₗ[K] X.V s)) := by
      funext s; ext v; simp
    rw [hid, PiTensorProduct.map_id]; rfl
  · exact ht'

/-- Coordinate description of `kron` of two `coordTensor`s. -/
private lemma coordTensor_kron_iso {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K) :
    MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
      (coordTensor K (fun s => n₁ s * n₂ s) fun idx =>
        c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
        c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)) := by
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
    intro s a b
    ext r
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
    unfold MME.interchange
    rw [PiTensorProduct.lift.tprod]
    show (PiTensorProduct.lift (MME.interchangeInner v₁)) (tprod K v₂) = _
    rw [PiTensorProduct.lift.tprod]
    rfl
  let eIdx : (∀ s, Fin (n₁ s) × Fin (n₂ s)) ≃ (∀ s, Fin (n₁ s * n₂ s)) :=
    Equiv.piCongrRight fun _ => finProdFinEquiv
  let eSplit : (∀ s, Fin (n₁ s)) × (∀ s, Fin (n₂ s)) ≃ (∀ s, Fin (n₁ s) × Fin (n₂ s)) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm
  constructor
  · refine ⟨fwd, ?_⟩
    show PiTensorProduct.map fwd (coordTensor K (fun s => n₁ s * n₂ s) _).t =
      MME.interchange (coordTensor K n₁ c₁).t (coordTensor K n₂ c₂).t
    change PiTensorProduct.map fwd
      (∑ idx : ∀ s, Fin (n₁ s * n₂ s), _ • PiTensorProduct.tprod K _) =
      MME.interchange (∑ i₁, c₁ i₁ • PiTensorProduct.tprod K _) (∑ i₂, c₂ i₂ • PiTensorProduct.tprod K _)
    rw [map_sum, map_sum]
    simp only [LinearMap.sum_apply, map_sum, map_smul, LinearMap.smul_apply,
      PiTensorProduct.map_tprod, hfwd_single, hinter, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (f := fun i₂ i₁ => _), ← Fintype.sum_prod_type',
      ← Equiv.sum_comp (eSplit.trans eIdx)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [eSplit, eIdx, Equiv.arrowProdEquivProdArrow, mul_comm]
  · refine ⟨bwd, ?_⟩
    show PiTensorProduct.map bwd (MME.interchange (coordTensor K n₁ c₁).t (coordTensor K n₂ c₂).t) =
      (coordTensor K (fun s => n₁ s * n₂ s) _).t
    change PiTensorProduct.map bwd
      (MME.interchange (∑ i₁, c₁ i₁ • PiTensorProduct.tprod K _) (∑ i₂, c₂ i₂ • PiTensorProduct.tprod K _)) =
      ∑ idx : ∀ s, Fin (n₁ s * n₂ s), _ • PiTensorProduct.tprod K _
    rw [map_sum]
    simp only [LinearMap.sum_apply, map_sum, map_smul, LinearMap.smul_apply,
      hinter, PiTensorProduct.map_tprod, hbwd_single, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Equiv.sum_comp (eSplit.trans eIdx)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [eSplit, eIdx, Equiv.arrowProdEquivProdArrow, mul_comm]

/-- Coordinate description of `diagObj K d q` for `0 < d`. -/
private lemma diagObj_eq_coordTensor {K : Type} [Field K] {d : ℕ} (h0d : 0 < d) (q : ℕ) :
    MME.TensorObj.Isomorphic (MME.TensorObj.diagObj K d q)
      (coordTensor K (fun _ => q) fun idx =>
        if ∀ s t : Fin d, idx s = idx t then 1 else 0) := by
  let s₀ : Fin d := ⟨0, h0d⟩
  have ht_eq : (MME.TensorObj.diagObj K d q).t =
      (coordTensor K (fun _ => q) fun idx =>
        if ∀ s t : Fin d, idx s = idx t then 1 else 0).t := by
    apply coordTensor_ext_t
    intro idx
    rw [tprod_basis_coord]
    show (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (∑ k : Fin q, tprod K (s := fun _ : Fin d => Fin q → K) (fun _ => Pi.single k (1 : K)))) = _
    rw [map_sum, map_sum]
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
        by_contra h
        push Not at h
        exact hall fun s t => (h s).trans (h t).symm
      obtain ⟨s, hs⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [Pi.single_eq_of_ne hs])
  refine ⟨⟨fun _ => LinearMap.id, ?_⟩, ⟨fun _ => LinearMap.id, ?_⟩⟩
  · show PiTensorProduct.map (fun _ => LinearMap.id) _ = _; rw [PiTensorProduct.map_id]; exact ht_eq.symm
  · show PiTensorProduct.map (fun _ => LinearMap.id) _ = _; rw [PiTensorProduct.map_id]; exact ht_eq

/-! ## Section 1: Price algebra, sum bound, direct sum, and `Price.dist` pseudometric -/

private lemma toQ_ne_zero_of_t_ne_zero {K : Type} [Field K] {d : ℕ}
    {X : MME.TensorObj K d} (hX : X.t ≠ 0) : MME.TensorQ.toQ X ≠ 0 := by
  intro h0
  have hiso : MME.TensorObj.Isomorphic X MME.TensorObj.zeroObj := Quotient.exact h0
  obtain ⟨g, hg⟩ := hiso.1
  have hz : (MME.TensorObj.zeroObj : MME.TensorObj K d).t = 0 := rfl
  rw [hz, map_zero] at hg
  exact hX hg.symm

private lemma toQ_eq_zero_of_t_eq_zero {K : Type} [Field K] {d : ℕ} (_hd : 1 < d)
    {X : MME.TensorObj K d} (hX : X.t = 0) : MME.TensorQ.toQ X = 0 := by
  apply Quotient.sound
  refine ⟨⟨fun _ => 0, ?_⟩, ⟨fun _ => 0, ?_⟩⟩
  · have hz : (MME.TensorObj.zeroObj : MME.TensorObj K d).t = 0 := rfl
    rw [hz, map_zero, hX]
  · rw [hX, map_zero]; rfl

private lemma one_le_point_of_t_ne_zero {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (H : ScalePrice K d hd) {X : MME.TensorObj K d} (hX : X.t ≠ 0) :
    1 ≤ H.point (MME.TensorQ.toQ X) := by
  have hne : MME.TensorQ.toQ X ≠ 0 := toQ_ne_zero_of_t_ne_zero hX
  rcases (MME.TensorQ.tensorStrassen K d hd).lower_archimedean (MME.TensorQ.toQ X) with h0 | h1
  · exact absurd h0 hne
  · have := H.point.monotone' h1
    rwa [map_one] at this

private lemma kronPow_toQ {K : Type} [Field K] {d : ℕ} (X : MME.TensorObj K d) (n : ℕ) :
    MME.TensorQ.toQ (kronPow X n) = MME.TensorQ.toQ X ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show MME.TensorQ.toQ (MME.TensorObj.kron (kronPow X n) X) = _
    rw [← MME.TensorQ.toQ_mul, ih, pow_succ]

private lemma diagObj_toQ {K : Type} [Field K] {d : ℕ} (q : ℕ) :
    MME.TensorQ.toQ (MME.TensorObj.diagObj K d q) = (q : MME.TensorQ K d) := rfl

private lemma mkFinObj_add_restrict {K : Type} [Field K] {d : ℕ} (n : Fin d → ℕ)
    (t₁ t₂ : PiTensorProduct K (finSpace K n)) :
    MME.TensorObj.Restrict (mkFinObj K n (t₁ + t₂))
      (MME.TensorObj.add (mkFinObj K n t₁) (mkFinObj K n t₂)) := by
  let f : ∀ s : Fin d, (finSpace K n s × finSpace K n s) →ₗ[K] finSpace K n s :=
    fun s => LinearMap.fst K (finSpace K n s) (finSpace K n s) +
      LinearMap.snd K (finSpace K n s) (finSpace K n s)
  refine ⟨f, ?_⟩
  change PiTensorProduct.map f
    (PiTensorProduct.map (fun s => LinearMap.inl K (finSpace K n s) (finSpace K n s)) t₁ +
     PiTensorProduct.map (fun s => LinearMap.inr K (finSpace K n s) (finSpace K n s)) t₂) = t₁ + t₂
  rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  have h1 : (fun s => f s ∘ₗ LinearMap.inl K (finSpace K n s) (finSpace K n s)) =
      fun s => (LinearMap.id : finSpace K n s →ₗ[K] finSpace K n s) := by
    funext s; ext x; simp [f]
  have h2 : (fun s => f s ∘ₗ LinearMap.inr K (finSpace K n s) (finSpace K n s)) =
      fun s => (LinearMap.id : finSpace K n s →ₗ[K] finSpace K n s) := by
    funext s; ext x; simp [f]
  rw [h1, h2, PiTensorProduct.map_id]; rfl

private lemma mkFinObj_sum_le {K : Type} [Field K] {d : ℕ} (hd : 1 < d) (n : Fin d → ℕ)
    (m : ℕ) (f : Fin m → PiTensorProduct K (finSpace K n)) :
    (MME.TensorQ.tensorStrassen K d hd).le
      (MME.TensorQ.toQ (mkFinObj K n (∑ j : Fin m, f j)))
      (∑ j : Fin m, MME.TensorQ.toQ (mkFinObj K n (f j))) := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [toQ_eq_zero_of_t_eq_zero hd rfl]
    exact (MME.TensorQ.tensorStrassen K d hd).le_refl 0
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hstep : (MME.TensorQ.tensorStrassen K d hd).le
        (MME.TensorQ.toQ (mkFinObj K n ((∑ i : Fin m, f i.castSucc) + f (Fin.last m))))
        (MME.TensorQ.toQ (mkFinObj K n (∑ i : Fin m, f i.castSucc)) +
          MME.TensorQ.toQ (mkFinObj K n (f (Fin.last m)))) :=
      mkFinObj_add_restrict n _ _
    exact (MME.TensorQ.tensorStrassen K d hd).le_trans _ _ _ hstep
      ((MME.TensorQ.tensorStrassen K d hd).add_right _ _ (ih fun i => f i.castSucc) _)

/-- Part (1a): Price algebra and sum bound. -/
private lemma price_algebra (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd) :
    0 ≤ P.scale ∧
    (∀ X : MME.TensorObj K d, X.t ≠ 0 → 0 ≤ P.eval X) ∧
    (∀ X Y : MME.TensorObj K d, MME.TensorObj.Restrict X Y → X.t ≠ 0 → P.eval X ≤ P.eval Y) ∧
    (∀ X Y : MME.TensorObj K d, X.t ≠ 0 → Y.t ≠ 0 →
      P.eval (MME.TensorObj.kron X Y) = P.eval X + P.eval Y) ∧
    (∀ (X : MME.TensorObj K d) (n : ℕ), X.t ≠ 0 →
      P.eval (kronPow X n) = (n : ℝ) * P.eval X) ∧
    (∀ q : ℕ, 0 < q → P.eval (MME.TensorObj.diagObj K d q) = P.scale * Real.log (q : ℝ)) ∧
    (∀ (n : Fin d → ℕ) {m : ℕ}, 0 < m →
      ∀ (f : Fin m → PiTensorProduct K (finSpace K n)) (B : ℝ),
      (∑ j : Fin m, f j) ≠ 0 →
      (∀ j : Fin m, f j ≠ 0 → P.eval (mkFinObj K n (f j)) ≤ B) →
      P.eval (mkFinObj K n (∑ j : Fin m, f j)) ≤ B + P.scale * Real.log (m : ℝ)) := by
  cases P with
  | none =>
    refine ⟨le_refl 0, fun _ _ => le_refl 0, fun _ _ _ _ => le_refl 0,
      fun _ _ _ _ => by simp [Price.eval], fun _ _ _ => by simp [Price.eval],
      fun _ _ => by simp [Price.eval, Price.scale], ?_⟩
    intro n m _ f B hsum hB
    simp only [Price.eval, Price.scale, zero_mul, add_zero]
    have hex : ∃ j : Fin m, f j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hsum (Finset.sum_eq_zero fun j _ => hall j)
    obtain ⟨j₀, hj₀⟩ := hex
    simpa [Price.eval] using hB j₀ hj₀
  | some H =>
    refine ⟨le_of_lt H.scale_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro X hX
      exact mul_nonneg (le_of_lt H.scale_pos) (Real.log_nonneg (one_le_point_of_t_ne_zero H hX))
    · intro X Y hXY hX
      have hpos : 0 < H.point (MME.TensorQ.toQ X) :=
        lt_of_lt_of_le zero_lt_one (one_le_point_of_t_ne_zero H hX)
      have hle : H.point (MME.TensorQ.toQ X) ≤ H.point (MME.TensorQ.toQ Y) := H.point.monotone' hXY
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) (le_of_lt H.scale_pos)
    · intro X Y hX hY
      have hpx : H.point (MME.TensorQ.toQ X) ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_point_of_t_ne_zero H hX))
      have hpy : H.point (MME.TensorQ.toQ Y) ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_point_of_t_ne_zero H hY))
      simp only [Price.eval, ← MME.TensorQ.toQ_mul, map_mul, Real.log_mul hpx hpy, mul_add]
    · intro X n hX
      simp only [Price.eval, kronPow_toQ, map_pow, Real.log_pow]
      ring
    · intro q _
      simp only [Price.eval, Price.scale, diagObj_toQ, map_natCast]
    · intro n m hm f B hsum hB
      have hle := H.point.monotone' (mkFinObj_sum_le hd n m f)
      rw [map_sum] at hle
      have hterm : ∀ j : Fin m, H.point (MME.TensorQ.toQ (mkFinObj K n (f j))) ≤
          Real.exp (B / H.scale) := by
        intro j
        by_cases hj : f j = 0
        · rw [toQ_eq_zero_of_t_eq_zero hd hj, map_zero]
          exact le_of_lt (Real.exp_pos _)
        · have hBj := hB j hj
          have hpos : 0 < H.point (MME.TensorQ.toQ (mkFinObj K n (f j))) :=
            lt_of_lt_of_le zero_lt_one (one_le_point_of_t_ne_zero H hj)
          have hdiv : Real.log (H.point (MME.TensorQ.toQ (mkFinObj K n (f j)))) ≤ B / H.scale := by
            rw [le_div_iff₀ H.scale_pos, mul_comm]; exact hBj
          have hexp := Real.exp_le_exp.mpr hdiv
          rwa [Real.exp_log hpos] at hexp
      have hsum_le : H.point (MME.TensorQ.toQ (mkFinObj K n (∑ j : Fin m, f j))) ≤
          (m : ℝ) * Real.exp (B / H.scale) := by
        calc _ ≤ ∑ j : Fin m, H.point (MME.TensorQ.toQ (mkFinObj K n (f j))) := hle
          _ ≤ ∑ _j : Fin m, Real.exp (B / H.scale) := Finset.sum_le_sum fun j _ => hterm j
          _ = (m : ℝ) * Real.exp (B / H.scale) := by simp
      have hpos : 0 < H.point (MME.TensorQ.toQ (mkFinObj K n (∑ j : Fin m, f j))) :=
        lt_of_lt_of_le zero_lt_one (one_le_point_of_t_ne_zero H hsum)
      have hlog := Real.log_le_log hpos hsum_le
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      rw [Real.log_mul (ne_of_gt hm_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt H.scale_pos)
      have hrew : H.scale * (Real.log (m : ℝ) + B / H.scale) = B + H.scale * Real.log (m : ℝ) := by
        field_simp [ne_of_gt H.scale_pos]; ring
      simpa [Price.eval, Price.scale, hrew] using hmul

/-- Part (1b): Direct-sum identity for positive-scale prices. -/
private lemma price_add_eq (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (H : ScalePrice K d hd)
    (X Y : MME.TensorObj K d) (hX : X.t ≠ 0) (hY : Y.t ≠ 0) :
    Price.eval (some H) (MME.TensorObj.add X Y) =
      H.scale * Real.log (Real.exp (Price.eval (some H) X / H.scale) +
        Real.exp (Price.eval (some H) Y / H.scale)) := by
  have hpx : 0 < H.point (MME.TensorQ.toQ X) :=
    lt_of_lt_of_le zero_lt_one (one_le_point_of_t_ne_zero H hX)
  have hpy : 0 < H.point (MME.TensorQ.toQ Y) :=
    lt_of_lt_of_le zero_lt_one (one_le_point_of_t_ne_zero H hY)
  have hD : H.scale ≠ 0 := ne_of_gt H.scale_pos
  simp only [Price.eval, ← MME.TensorQ.toQ_add, map_add,
    mul_div_cancel_left₀ _ hD, Real.exp_log hpx, Real.exp_log hpy]

/-- Cauchy's multiplicative + monotone lemma on `ℕ_{≥ 1}` via `Nat.log 2 (q ^ n)`. -/
private lemma cauchy_mul_mono {F : ℕ → ℝ} (hF1 : F 1 = 0)
    (hFmul : ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → F (p * q) = F p + F q)
    (hFmono : ∀ p q : ℕ, 1 ≤ p → p ≤ q → F p ≤ F q) :
    ∀ q : ℕ, 1 ≤ q → F q = (F 2 / Real.log 2) * Real.log (q : ℝ) := by
  have hFpow : ∀ (a n : ℕ), 1 ≤ a → F (a ^ n) = (n : ℝ) * F a := by
    intro a n ha
    induction n with
    | zero => simp [hF1]
    | succ n ih =>
      rw [pow_succ, hFmul (a ^ n) a (Nat.one_le_pow n a ha) ha, ih, Nat.cast_succ]
      ring
  have hF2_nonneg : 0 ≤ F 2 := by rw [← hF1]; exact hFmono 1 2 le_rfl (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro q hq
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp [hF1]
  have hq_pos : 0 < q := by omega
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (F 2 / ε)
    let n : ℕ := max N 1
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    let k : ℕ := Nat.log 2 (q ^ n)
    have hpow_ne : q ^ n ≠ 0 := Nat.ne_of_gt (Nat.pow_pos hq_pos)
    have hlo : 2 ^ k ≤ q ^ n := Nat.pow_log_le_self 2 hpow_ne
    have hhi : q ^ n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) (q ^ n)
    have hF_hi : (n : ℝ) * F q ≤ ((k : ℝ) + 1) * F 2 := by
      have h1 := hFmono (q ^ n) (2 ^ (k + 1)) (Nat.one_le_pow n q hq) (le_of_lt hhi)
      rw [hFpow q n hq, hFpow 2 (k + 1) (by omega), Nat.cast_succ] at h1
      exact h1
    have hL_lo : (k : ℝ) * Real.log 2 ≤ (n : ℝ) * Real.log (q : ℝ) := by
      have h1 : ((2 ^ k : ℕ) : ℝ) ≤ ((q ^ n : ℕ) : ℝ) := by exact_mod_cast hlo
      have h2 := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ)) h1
      push_cast at h2
      rwa [Real.log_pow, Real.log_pow] at h2
    have hbound : (n : ℝ) * F q ≤ (n : ℝ) * ((F 2 / Real.log 2) * Real.log (q : ℝ)) + F 2 := by
      have h1 : (k : ℝ) ≤ (n : ℝ) * Real.log (q : ℝ) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr hL_lo
      have h2 := mul_le_mul_of_nonneg_right h1 hF2_nonneg
      have h3 : (n : ℝ) * Real.log (q : ℝ) / Real.log 2 * F 2 =
          (n : ℝ) * ((F 2 / Real.log 2) * Real.log (q : ℝ)) := by ring
      linarith
    have hdiv : F q ≤ (F 2 / Real.log 2) * Real.log (q : ℝ) + F 2 / (n : ℝ) := by
      rw [← mul_le_mul_iff_right₀ hn_r, mul_add, mul_div_cancel₀ _ (ne_of_gt hn_r)]
      exact hbound
    have hsmall : F 2 / (n : ℝ) ≤ ε := by
      rw [div_le_iff₀ hn_r]
      have h1 : F 2 / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (F 2 / ε)
    let n : ℕ := max N 1
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    let k : ℕ := Nat.log 2 (q ^ n)
    have hpow_ne : q ^ n ≠ 0 := Nat.ne_of_gt (Nat.pow_pos hq_pos)
    have hlo : 2 ^ k ≤ q ^ n := Nat.pow_log_le_self 2 hpow_ne
    have hhi : q ^ n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) (q ^ n)
    have hF_lo : (k : ℝ) * F 2 ≤ (n : ℝ) * F q := by
      have h1 := hFmono (2 ^ k) (q ^ n) (Nat.one_le_pow k 2 (by omega)) hlo
      rw [hFpow 2 k (by omega), hFpow q n hq] at h1
      exact h1
    have hL_hi : (n : ℝ) * Real.log (q : ℝ) ≤ ((k : ℝ) + 1) * Real.log 2 := by
      have h1 : ((q ^ n : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast (le_of_lt hhi)
      have h2 := Real.log_le_log (by positivity : (0 : ℝ) < ((q ^ n : ℕ) : ℝ)) h1
      push_cast at h2
      rw [Real.log_pow, Real.log_pow, Nat.cast_succ] at h2
      exact h2
    have hbound : (n : ℝ) * ((F 2 / Real.log 2) * Real.log (q : ℝ)) ≤ (n : ℝ) * F q + F 2 := by
      have h1 : (n : ℝ) * Real.log (q : ℝ) / Real.log 2 ≤ (k : ℝ) + 1 :=
        (div_le_iff₀ hlog2_pos).mpr hL_hi
      have h2 := mul_le_mul_of_nonneg_right h1 hF2_nonneg
      have h3 : (n : ℝ) * Real.log (q : ℝ) / Real.log 2 * F 2 =
          (n : ℝ) * ((F 2 / Real.log 2) * Real.log (q : ℝ)) := by ring
      linarith
    have hdiv : (F 2 / Real.log 2) * Real.log (q : ℝ) ≤ F q + F 2 / (n : ℝ) := by
      rw [← mul_le_mul_iff_right₀ hn_r, mul_add, mul_div_cancel₀ _ (ne_of_gt hn_r)]
      exact hbound
    have hsmall : F 2 / (n : ℝ) ≤ ε := by
      rw [div_le_iff₀ hn_r]
      have h1 : F 2 / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    linarith

private lemma edgeObj_t_ne_zero {K : Type} [Field K] {d : ℕ} (i j : Fin d) {q : ℕ} (hq : 0 < q) :
    (edgeObj K d i j q).t ≠ 0 := by
  by_cases hij : i = j
  · have hdef : edgeObj K d i j q = MME.TensorObj.oneObj := by unfold edgeObj; rw [dif_pos hij]
    rw [hdef]
    intro h0
    have h0' : (MME.TensorObj.oneObj : MME.TensorObj K d).t =
        (0 : PiTensorProduct K (fun _ : Fin d => K)) := h0
    have := congrArg (constantBaseRingEquiv (Fin d) K) h0'
    rw [map_zero] at this
    have h1 : (constantBaseRingEquiv (Fin d) K) (MME.TensorObj.oneObj : MME.TensorObj K d).t = 1 := by
      show (constantBaseRingEquiv (Fin d) K) (tprod K (fun _ : Fin d => (1 : K))) = 1
      rw [constantBaseRingEquiv_tprod]; simp
    exact one_ne_zero (h1.symm.trans this)
  · let dims : Fin d → ℕ := fun s => if s = i ∨ s = j then q else 1
    have hdef : edgeObj K d i j q = mkFinObj K dims (∑ k : Fin q,
        tprod K (s := finSpace K dims) fun s =>
          if hs : s = i ∨ s = j then
            Pi.single (⟨k.1, by simp only [dims, if_pos hs]; exact k.2⟩ : Fin (dims s)) (1 : K)
          else
            Pi.single (⟨0, by simp only [dims, if_neg hs]; omega⟩ : Fin (dims s)) (1 : K)) := by
      unfold edgeObj; rw [dif_neg hij]
    rw [hdef]
    intro h0
    let idx₀ : ∀ s : Fin d, Fin (dims s) := fun s =>
      if hs : s = i ∨ s = j then ⟨0, by simp only [dims, if_pos hs]; exact hq⟩
      else ⟨0, by simp only [dims, if_neg hs]; omega⟩
    have h0' : (∑ k : Fin q,
        tprod K (s := finSpace K dims) fun s =>
          if hs : s = i ∨ s = j then
            Pi.single (⟨k.1, by simp only [dims, if_pos hs]; exact k.2⟩ : Fin (dims s)) (1 : K)
          else
            Pi.single (⟨0, by simp only [dims, if_neg hs]; omega⟩ : Fin (dims s)) (1 : K)) = 0 := h0
    have hval := congrArg (fun t => (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx₀ s)) t)) h0'
    rw [map_zero, map_zero, map_sum, map_sum, Finset.sum_eq_single (⟨0, hq⟩ : Fin q)] at hval
    · simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply] at hval
      rw [Finset.prod_eq_one (fun s _ => by by_cases hs : s = i ∨ s = j <;> simp [idx₀, hs])] at hval
      exact one_ne_zero hval
    · intro k _ hk
      simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hne : (⟨k.1, by simp only [dims, if_pos (Or.inl rfl)]; exact k.2⟩ : Fin (dims i)) ≠ idx₀ i := by
        intro heq; apply hk; apply Fin.ext
        have := congrArg Fin.val heq
        simpa [idx₀] using this
      rw [dif_pos (Or.inl rfl), Pi.single_eq_of_ne (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma edgeObj_eq_coordTensor_iso {K : Type} [Field K] {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (q : ℕ) :
    let dims : Fin d → ℕ := fun s => if s = i ∨ s = j then q else 1
    MME.TensorObj.Isomorphic (edgeObj K d i j q)
      (coordTensor K dims fun idx => if (idx i).1 = (idx j).1 then 1 else 0) := by
  intro dims
  let tEdge : PiTensorProduct K (finSpace K dims) := ∑ k : Fin q,
      tprod K (s := finSpace K dims) fun s =>
        if hs : s = i ∨ s = j then
          Pi.single (⟨k.1, by simp only [dims, if_pos hs]; exact k.2⟩ : Fin (dims s)) (1 : K)
        else
          Pi.single (⟨0, by simp only [dims, if_neg hs]; omega⟩ : Fin (dims s)) (1 : K)
  have hdef : edgeObj K d i j q = mkFinObj K dims tEdge := by
    unfold edgeObj; rw [dif_neg hij]
  rw [hdef]
  have ht : tEdge = (coordTensor K dims fun idx =>
      if (idx i).1 = (idx j).1 then 1 else 0).t := by
    apply coordTensor_ext_t
    intro idx
    rw [tprod_basis_coord]
    dsimp only [tEdge]
    rw [map_sum, map_sum]
    by_cases heq : (idx i).1 = (idx j).1
    · rw [if_pos heq]
      have hi_lt : (idx i).1 < q := by
        have := (idx i).2; simpa [dims] using this
      rw [Finset.sum_eq_single (⟨(idx i).1, hi_lt⟩ : Fin q)]
      · simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
        refine Finset.prod_eq_one fun s _ => ?_
        by_cases hs : s = i ∨ s = j
        · rw [dif_pos hs]
          have hidx : (⟨(idx i).1, by simp only [dims, if_pos hs]; exact hi_lt⟩ : Fin (dims s)) = idx s := by
            apply Fin.ext
            change (idx i).1 = (idx s).1
            rcases hs with rfl | rfl
            · rfl
            · exact heq
          rw [hidx, Pi.single_eq_same]
        · rw [dif_neg hs]
          have h0 : idx s = ⟨0, by simp only [dims, if_neg hs]; omega⟩ := by
            apply Fin.ext; change (idx s).1 = 0
            have hds : dims s = 1 := by simp only [dims, if_neg hs]
            have hlt := (idx s).2; omega
          rw [h0, Pi.single_eq_same]
      · intro k _ hk
        simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [dif_pos (Or.inl rfl)]
        have hne : idx i ≠ ⟨k.1, by simp only [dims, if_pos (Or.inl rfl)]; exact k.2⟩ := by
          intro h; apply hk; apply Fin.ext; exact (congrArg Fin.val h).symm
        rw [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg heq]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
      by_cases hki : (idx i).1 = k.1
      · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [dif_pos (Or.inr rfl)]
        have hne : idx j ≠ ⟨k.1, by simp only [dims, if_pos (Or.inr rfl)]; exact k.2⟩ := by
          intro h; exact heq (hki.trans (congrArg Fin.val h).symm)
        rw [Pi.single_eq_of_ne hne]
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [dif_pos (Or.inl rfl)]
        have hne : idx i ≠ ⟨k.1, by simp only [dims, if_pos (Or.inl rfl)]; exact k.2⟩ := by
          intro h; exact hki (congrArg Fin.val h)
        rw [Pi.single_eq_of_ne hne]
  refine ⟨⟨fun _ => LinearMap.id, ?_⟩, ⟨fun _ => LinearMap.id, ?_⟩⟩
  · show PiTensorProduct.map (fun _ => LinearMap.id) _ = tEdge; rw [PiTensorProduct.map_id]; exact ht.symm
  · show PiTensorProduct.map (fun _ => LinearMap.id) tEdge = _; rw [PiTensorProduct.map_id]; exact ht

private lemma edgeObj_symm_iso {K : Type} [Field K] {d : ℕ} (i j : Fin d) (q : ℕ) :
    MME.TensorObj.Isomorphic (edgeObj K d i j q) (edgeObj K d j i q) := by
  by_cases hij : i = j
  · subst hij; exact MME.TensorObj.Isomorphic.refl _
  · have hji : j ≠ i := Ne.symm hij
    refine (edgeObj_eq_coordTensor_iso hij q).trans (MME.TensorObj.Isomorphic.trans ?_
      (edgeObj_eq_coordTensor_iso hji q).symm)
    constructor
    · rw [coordTensor_restrict_iff]
      refine ⟨fun s a b => if a.1 = b.1 then 1 else 0, fun idx₁ => ?_⟩
      let idx₂ : ∀ s : Fin d, Fin (if s = j ∨ s = i then q else 1) := fun s =>
        ⟨(idx₁ s).1, by have := (idx₁ s).2; by_cases hs : s = i ∨ s = j <;> simp_all [or_comm]⟩
      rw [Finset.sum_eq_single idx₂]
      · have hprod : (∏ s : Fin d, if (idx₁ s).1 = (idx₂ s).1 then (1 : K) else 0) = 1 :=
          Finset.prod_eq_one fun s _ => by simp [idx₂]
        rw [hprod, mul_one]
        simp [idx₂, eq_comm]
      · intro idx _ hne
        have hex : ∃ s, (idx₁ s).1 ≠ (idx s).1 := by
          by_contra hall; push Not at hall
          exact hne (funext fun s => Fin.ext (hall s).symm)
        obtain ⟨s, hs⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [coordTensor_restrict_iff]
      refine ⟨fun s a b => if a.1 = b.1 then 1 else 0, fun idx₁ => ?_⟩
      let idx₂ : ∀ s : Fin d, Fin (if s = i ∨ s = j then q else 1) := fun s =>
        ⟨(idx₁ s).1, by have := (idx₁ s).2; by_cases hs : s = i ∨ s = j <;> simp_all [or_comm]⟩
      rw [Finset.sum_eq_single idx₂]
      · have hprod : (∏ s : Fin d, if (idx₁ s).1 = (idx₂ s).1 then (1 : K) else 0) = 1 :=
          Finset.prod_eq_one fun s _ => by simp [idx₂]
        rw [hprod, mul_one]
        simp [idx₂, eq_comm]
      · intro idx _ hne
        have hex : ∃ s, (idx₁ s).1 ≠ (idx s).1 := by
          by_contra hall; push Not at hall
          exact hne (funext fun s => Fin.ext (hall s).symm)
        obtain ⟨s, hs⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h

private lemma edgeObj_tri_restrict {K : Type} [Field K] {d : ℕ} {i j k : Fin d}
    (hik : i ≠ k) (hij : i ≠ j) (hjk : j ≠ k) :
    MME.TensorObj.Restrict (edgeObj K d i k 2)
      (MME.TensorObj.kron (edgeObj K d i j 2) (edgeObj K d j k 2)) := by
  have h1 := edgeObj_eq_coordTensor_iso (K := K) hik 2
  have h2 := MME.TensorQ.mul_respects_iso
    (edgeObj_eq_coordTensor_iso (K := K) hij 2)
    (edgeObj_eq_coordTensor_iso (K := K) hjk 2)
  have h3 := coordTensor_kron_iso (K := K)
    (n₁ := fun s => if s = i ∨ s = j then 2 else 1)
    (n₂ := fun s => if s = j ∨ s = k then 2 else 1)
    (fun idx => if (idx i).1 = (idx j).1 then 1 else 0)
    (fun idx => if (idx j).1 = (idx k).1 then 1 else 0)
  refine MME.TensorObj.Restrict.trans h1.1
    (MME.TensorObj.Restrict.trans ?_ (MME.TensorObj.Restrict.trans h3.2 h2.2))
  rw [coordTensor_restrict_iff]
  refine ⟨fun s a b =>
    if s = j then (if (finProdFinEquiv.symm b).1.1 = (finProdFinEquiv.symm b).2.1 then 1 else 0)
    else if s = i then (if a.1 = (finProdFinEquiv.symm b).1.1 then 1 else 0)
    else if s = k then (if a.1 = (finProdFinEquiv.symm b).2.1 then 1 else 0)
    else 1, fun idx₁ => ?_⟩
  let mkB (r : Fin 2) : ∀ s : Fin d, Fin ((if s = i ∨ s = j then 2 else 1) *
      (if s = j ∨ s = k then 2 else 1)) := fun s =>
    if hsj : s = j then
      finProdFinEquiv (⟨r.1, by rw [if_pos (Or.inr hsj)]; exact r.2⟩,
        ⟨r.1, by rw [if_pos (Or.inl hsj)]; exact r.2⟩)
    else if hsi : s = i then
      finProdFinEquiv (⟨(idx₁ i).1, by have := (idx₁ i).2; simp [hsi] at this ⊢; exact this⟩,
        ⟨0, by simp [hsi, hij, hik]⟩)
    else if hsk : s = k then
      finProdFinEquiv (⟨0, by simp [hsk, Ne.symm hik, Ne.symm hjk]⟩,
        ⟨(idx₁ k).1, by have := (idx₁ k).2; simp [hsk] at this ⊢; exact this⟩)
    else
      finProdFinEquiv (⟨0, by simp [hsi, hsj]⟩, ⟨0, by simp [hsj, hsk]⟩)
  have hterm_zero : ∀ idx₂, (∀ r : Fin 2, idx₂ ≠ mkB r) →
      (if (finProdFinEquiv.symm (idx₂ i)).1.1 = (finProdFinEquiv.symm (idx₂ j)).1.1 then (1 : K) else 0) *
      (if (finProdFinEquiv.symm (idx₂ j)).2.1 = (finProdFinEquiv.symm (idx₂ k)).2.1 then (1 : K) else 0) *
      ∏ s : Fin d, (if s = j then (if (finProdFinEquiv.symm (idx₂ s)).1.1 = (finProdFinEquiv.symm (idx₂ s)).2.1 then 1 else 0)
        else if s = i then (if (idx₁ s).1 = (finProdFinEquiv.symm (idx₂ s)).1.1 then 1 else 0)
        else if s = k then (if (idx₁ s).1 = (finProdFinEquiv.symm (idx₂ s)).2.1 then 1 else 0)
        else 1) = 0 := by
    intro idx₂ hne
    by_cases hj_eq : (finProdFinEquiv.symm (idx₂ j)).1.1 = (finProdFinEquiv.symm (idx₂ j)).2.1
    · by_cases hi_eq : (idx₁ i).1 = (finProdFinEquiv.symm (idx₂ i)).1.1
      · by_cases hk_eq : (idx₁ k).1 = (finProdFinEquiv.symm (idx₂ k)).2.1
        · exfalso
          have hr_lt : (finProdFinEquiv.symm (idx₂ j)).1.1 < 2 := by
            have := (finProdFinEquiv.symm (idx₂ j)).1.2; simpa using this
          apply hne ⟨(finProdFinEquiv.symm (idx₂ j)).1.1, hr_lt⟩
          funext s
          apply finProdFinEquiv.symm.injective
          by_cases hsj : s = j
          · subst hsj; simp only [mkB, ↓reduceDIte, Equiv.symm_apply_apply]
            exact Prod.ext (Fin.ext rfl) (Fin.ext hj_eq.symm)
          · by_cases hsi : s = i
            · rcases hsi with rfl
              simp only [mkB, hsj, ↓reduceDIte, Equiv.symm_apply_apply]
              apply Prod.ext (Fin.ext hi_eq.symm)
              apply Fin.ext; change (finProdFinEquiv.symm (idx₂ s)).2.1 = 0
              have hd1 : (if s = j ∨ s = k then 2 else 1) = 1 :=
                if_neg (by rintro (h | h); exact hsj h; exact hik h)
              have hlt := (finProdFinEquiv.symm (idx₂ s)).2.2; omega
            · by_cases hsk : s = k
              · rcases hsk with rfl
                simp only [mkB, hsj, hsi, ↓reduceDIte, Equiv.symm_apply_apply]
                apply Prod.ext _ (Fin.ext hk_eq.symm)
                apply Fin.ext; change (finProdFinEquiv.symm (idx₂ s)).1.1 = 0
                have hd1 : (if s = i ∨ s = j then 2 else 1) = 1 :=
                  if_neg (by rintro (h | h); exact hsi h; exact hsj h)
                have hlt := (finProdFinEquiv.symm (idx₂ s)).1.2; omega
              · simp only [mkB, hsj, hsi, hsk, ↓reduceDIte, Equiv.symm_apply_apply]
                apply Prod.ext
                · apply Fin.ext; change (finProdFinEquiv.symm (idx₂ s)).1.1 = 0
                  have hd1 : (if s = i ∨ s = j then 2 else 1) = 1 :=
                    if_neg (by rintro (h | h); exact hsi h; exact hsj h)
                  have hlt := (finProdFinEquiv.symm (idx₂ s)).1.2; omega
                · apply Fin.ext; change (finProdFinEquiv.symm (idx₂ s)).2.1 = 0
                  have hd1 : (if s = j ∨ s = k then 2 else 1) = 1 :=
                    if_neg (by rintro (h | h); exact hsj h; exact hsk h)
                  have hlt := (finProdFinEquiv.symm (idx₂ s)).2.2; omega
        · rw [Finset.prod_eq_zero (Finset.mem_univ k)
            (by simp only [Ne.symm hjk, Ne.symm hik, ↓reduceIte, if_neg hk_eq]), mul_zero]
      · rw [Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp only [hij, ↓reduceIte, if_neg hi_eq]), mul_zero]
    · rw [Finset.prod_eq_zero (Finset.mem_univ j)
        (by simp only [↓reduceIte, if_neg hj_eq]), mul_zero]
  by_cases hik_eq : (idx₁ i).1 = (idx₁ k).1
  · rw [if_pos hik_eq]
    have hr_lt : (idx₁ i).1 < 2 := by have := (idx₁ i).2; simpa using this
    let r₀ : Fin 2 := ⟨(idx₁ i).1, hr_lt⟩
    rw [Finset.sum_eq_single (mkB r₀)]
    · rw [Finset.prod_eq_one (fun s _ => by
        by_cases hsj : s = j
        · subst hsj; simp [mkB]
        · by_cases hsi : s = i
          · subst hsi; simp [mkB, hsj]
          · by_cases hsk : s = k
            · subst hsk; simp [mkB, hsj, hsi]
            · simp [hsj, hsi, hsk]), mul_one]
      simp [mkB, r₀, hij, Ne.symm hjk, Ne.symm hik, hik_eq]
    · intro idx₂ _ hne
      by_cases hex : ∃ r : Fin 2, idx₂ = mkB r
      · obtain ⟨r, rfl⟩ := hex
        have hrne : r ≠ r₀ := fun h => hne (congrArg mkB h)
        have hne1 : (idx₁ i).1 ≠ r.1 := fun h => hrne (Fin.ext h.symm)
        simp [mkB, hij, Ne.symm hjk, Ne.symm hik, hne1]
      · push Not at hex; exact hterm_zero idx₂ hex
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hik_eq]
    refine (Finset.sum_eq_zero fun idx₂ _ => ?_).symm
    by_cases hex : ∃ r : Fin 2, idx₂ = mkB r
    · obtain ⟨r, rfl⟩ := hex
      by_cases hri : (idx₁ i).1 = r.1
      · have hrk : r.1 ≠ (idx₁ k).1 := fun h => hik_eq (hri.trans h)
        simp [mkB, hij, Ne.symm hjk, Ne.symm hik, hrk]
      · simp [mkB, hij, Ne.symm hjk, Ne.symm hik, hri]
    · push Not at hex; exact hterm_zero idx₂ hex

private lemma edgeObj_diag_restrict {K : Type} [Field K] {d : ℕ} (hd : 1 < d) {i j : Fin d}
    (hij : i ≠ j) :
    MME.TensorObj.Restrict (edgeObj K d i j 2) (MME.TensorObj.diagObj K d 2) := by
  refine MME.TensorObj.Restrict.trans (edgeObj_eq_coordTensor_iso hij 2).1
    (MME.TensorObj.Restrict.trans ?_ (diagObj_eq_coordTensor (K := K) (by omega) 2).2)
  rw [coordTensor_restrict_iff]
  refine ⟨fun s a b => if s = i ∨ s = j then (if a.1 = b.1 then 1 else 0) else 1, fun idx₁ => ?_⟩
  by_cases hij_eq : (idx₁ i).1 = (idx₁ j).1
  · rw [if_pos hij_eq]
    have hi_lt : (idx₁ i).1 < 2 := by have := (idx₁ i).2; simpa using this
    let idx₂ : ∀ _ : Fin d, Fin 2 := fun _ => ⟨(idx₁ i).1, hi_lt⟩
    rw [Finset.sum_eq_single idx₂]
    · rw [if_pos (fun _ _ => rfl), one_mul]
      refine (Finset.prod_eq_one fun s _ => ?_).symm
      by_cases hs : s = i ∨ s = j
      · dsimp only; rw [if_pos hs]
        rcases hs with rfl | rfl <;> simp [idx₂, hij_eq]
      · dsimp only; rw [if_neg hs]
    · intro idx _ hne
      by_cases hall : ∀ s t : Fin d, idx s = idx t
      · rw [if_pos hall, one_mul]
        have hne_i : idx i ≠ idx₂ i := fun h => hne (funext fun s => (hall s i).trans h)
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        dsimp only; rw [if_pos (Or.inl rfl), if_neg]
        intro heq; apply hne_i; apply Fin.ext; exact heq.symm
      · rw [if_neg hall, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hij_eq]
    refine (Finset.sum_eq_zero fun idx _ => ?_).symm
    by_cases hall : ∀ s t : Fin d, idx s = idx t
    · rw [if_pos hall, one_mul]
      by_cases h1 : (idx₁ i).1 = (idx i).1
      · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        dsimp only; rw [if_pos (Or.inr rfl), if_neg]
        intro h2; exact hij_eq (h1.trans ((congrArg Fin.val (hall i j)).trans h2.symm))
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        dsimp only; rw [if_pos (Or.inl rfl), if_neg h1]
    · rw [if_neg hall, zero_mul]

private lemma edgeObj_one_iso {K : Type} [Field K] {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    MME.TensorObj.Isomorphic (edgeObj K d i j 1) MME.TensorObj.oneObj := by
  refine (edgeObj_eq_coordTensor_iso hij 1).trans ?_
  constructor
  · refine ⟨fun _ => { toFun := fun c _ => c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, ?_⟩
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord]
    have h0i : (idx i).1 = 0 := by
      have hd1 : (if i = i ∨ i = j then 1 else 1) = 1 := if_pos (Or.inl rfl)
      have hlt := (idx i).2; omega
    have h0j : (idx j).1 = 0 := by
      have hd1 : (if j = i ∨ j = j then 1 else 1) = 1 := if_pos (Or.inr rfl)
      have hlt := (idx j).2; omega
    rw [if_pos (h0i.trans h0j.symm)]
    let φ : ∀ s : Fin d, K →ₗ[K] finSpace K (fun s => if s = i ∨ s = j then 1 else 1) s :=
      fun _ => { toFun := fun c _ => c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    change (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (PiTensorProduct.map φ (tprod K fun _ : Fin d => (1 : K)))) = 1
    rw [PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod]
    simp [φ]
  · refine ⟨fun s => LinearMap.proj (⟨0, by split_ifs <;> omega⟩ : Fin (if s = i ∨ s = j then 1 else 1)), ?_⟩
    apply (constantBaseRingEquiv (Fin d) K).injective
    have h1' := tprod_basis_coord (K := K) (n := fun s => if s = i ∨ s = j then 1 else 1)
      (fun idx => if (idx i).1 = (idx j).1 then 1 else 0)
      (fun s => ⟨0, by split_ifs <;> omega⟩)
    simp only [↓reduceIte] at h1'
    refine h1'.trans ?_
    show (1 : K) = (constantBaseRingEquiv (Fin d) K) (tprod K (fun _ : Fin d => (1 : K)))
    rw [constantBaseRingEquiv_tprod]; simp

private lemma edgeObj_mul_iso {K : Type} [Field K] {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (a b : ℕ) :
    MME.TensorObj.Isomorphic (edgeObj K d i j (a * b))
      (MME.TensorObj.kron (edgeObj K d i j a) (edgeObj K d i j b)) := by
  refine (edgeObj_eq_coordTensor_iso hij (a * b)).trans
    (MME.TensorObj.Isomorphic.trans ?_
      ((coordTensor_kron_iso _ _).symm.trans
        (MME.TensorQ.mul_respects_iso
          (edgeObj_eq_coordTensor_iso hij a).symm
          (edgeObj_eq_coordTensor_iso hij b).symm)))
  have hdims : (fun s : Fin d => (if s = i ∨ s = j then a else 1) * (if s = i ∨ s = j then b else 1)) =
      (fun s : Fin d => if s = i ∨ s = j then a * b else 1) := by
    funext s; split_ifs <;> simp
  have e1 : ∀ (x : Fin (a * b)), (finProdFinEquiv.symm x).1.1 = x.1 / b := fun x => by
    simp [finProdFinEquiv, Fin.divNat]
  have e2 : ∀ (x : Fin (a * b)), (finProdFinEquiv.symm x).2.1 = x.1 % b := fun x => by
    simp [finProdFinEquiv, Fin.modNat]
  constructor
  · rw [coordTensor_restrict_iff]
    refine ⟨fun s x y => if x.1 = y.1 then 1 else 0, fun idx₁ => ?_⟩
    let idx₂ : ∀ s : Fin d, Fin ((if s = i ∨ s = j then a else 1) * (if s = i ∨ s = j then b else 1)) :=
      fun s => ⟨(idx₁ s).1, by rw [congrFun hdims s]; exact (idx₁ s).2⟩
    rw [Finset.sum_eq_single idx₂]
    · have hprod1 : (∏ s : Fin d, if (idx₁ s).1 = (idx₂ s).1 then (1 : K) else 0) = 1 :=
        Finset.prod_eq_one fun s _ => by simp [idx₂]
      rw [hprod1, mul_one]
      have hi2 : (idx₂ i).1 = (idx₁ i).1 := rfl
      have hj2 : (idx₂ j).1 = (idx₁ j).1 := rfl
      by_cases h1 : (idx₁ i).1 = (idx₁ j).1
      · rw [if_pos h1]
        have hdiv : (idx₂ i).1 / b = (idx₂ j).1 / b := by rw [hi2, hj2, h1]
        have hmod : (idx₂ i).1 % b = (idx₂ j).1 % b := by rw [hi2, hj2, h1]
        have he1 : (finProdFinEquiv.symm (idx₂ i)).1.1 = (finProdFinEquiv.symm (idx₂ j)).1.1 := by
          simpa [idx₂, e1] using hdiv
        have he2 : (finProdFinEquiv.symm (idx₂ i)).2.1 = (finProdFinEquiv.symm (idx₂ j)).2.1 := by
          simpa [idx₂, e2] using hmod
        rw [if_pos he1, if_pos he2, mul_one]
      · rw [if_neg h1]
        by_contra hne0
        have hpair : (finProdFinEquiv.symm (idx₂ i)).1.1 = (finProdFinEquiv.symm (idx₂ j)).1.1 ∧
            (finProdFinEquiv.symm (idx₂ i)).2.1 = (finProdFinEquiv.symm (idx₂ j)).2.1 := by
          by_contra hnot; push Not at hnot
          by_cases h1' : (finProdFinEquiv.symm (idx₂ i)).1.1 = (finProdFinEquiv.symm (idx₂ j)).1.1
          · exact hne0 (by rw [if_neg (hnot h1'), mul_zero])
          · exact hne0 (by rw [if_neg h1', zero_mul])
        have hd' : (idx₁ i).1 / b = (idx₁ j).1 / b := by simpa [idx₂, e1] using hpair.1
        have hm' : (idx₁ i).1 % b = (idx₁ j).1 % b := by simpa [idx₂, e2] using hpair.2
        exact h1 (by rw [← Nat.div_add_mod (idx₁ i).1 b, ← Nat.div_add_mod (idx₁ j).1 b, hd', hm'])
    · intro idx _ hne
      have hex : ∃ s, (idx₁ s).1 ≠ (idx s).1 := by
        by_contra hall; push Not at hall
        exact hne (funext fun s => Fin.ext (hall s).symm)
      obtain ⟨s, hs⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [coordTensor_restrict_iff]
    refine ⟨fun s x y => if x.1 = y.1 then 1 else 0, fun idx₁ => ?_⟩
    let idx₂ : ∀ s : Fin d, Fin (if s = i ∨ s = j then a * b else 1) :=
      fun s => ⟨(idx₁ s).1, by rw [← congrFun hdims s]; exact (idx₁ s).2⟩
    rw [Finset.sum_eq_single idx₂]
    · have hprod1 : (∏ s : Fin d, if (idx₁ s).1 = (idx₂ s).1 then (1 : K) else 0) = 1 :=
        Finset.prod_eq_one fun s _ => by simp [idx₂]
      rw [hprod1, mul_one]
      by_cases h1 : (idx₁ i).1 = (idx₁ j).1
      · rw [show (idx₂ i).1 = (idx₂ j).1 from h1, if_pos rfl]
        have hd' : (finProdFinEquiv.symm (idx₁ i)).1.1 = (finProdFinEquiv.symm (idx₁ j)).1.1 := by
          have : (idx₁ i).1 / b = (idx₁ j).1 / b := congrArg (· / b) h1
          simpa [e1] using this
        have hm' : (finProdFinEquiv.symm (idx₁ i)).2.1 = (finProdFinEquiv.symm (idx₁ j)).2.1 := by
          have : (idx₁ i).1 % b = (idx₁ j).1 % b := congrArg (· % b) h1
          simpa [e2] using this
        rw [if_pos hd', if_pos hm', mul_one]
      · rw [if_neg (show (idx₂ i).1 ≠ (idx₂ j).1 from h1)]
        by_contra hne0
        have hpair : (finProdFinEquiv.symm (idx₁ i)).1.1 = (finProdFinEquiv.symm (idx₁ j)).1.1 ∧
            (finProdFinEquiv.symm (idx₁ i)).2.1 = (finProdFinEquiv.symm (idx₁ j)).2.1 := by
          by_contra hnot; push Not at hnot
          by_cases h1' : (finProdFinEquiv.symm (idx₁ i)).1.1 = (finProdFinEquiv.symm (idx₁ j)).1.1
          · exact hne0 (by rw [if_neg (hnot h1'), mul_zero])
          · exact hne0 (by rw [if_neg h1', zero_mul])
        have hd' : (idx₁ i).1 / b = (idx₁ j).1 / b := by simpa [e1] using hpair.1
        have hm' : (idx₁ i).1 % b = (idx₁ j).1 % b := by simpa [e2] using hpair.2
        exact h1 (by rw [← Nat.div_add_mod (idx₁ i).1 b, ← Nat.div_add_mod (idx₁ j).1 b, hd', hm'])
    · intro idx _ hne
      have hex : ∃ s, (idx₁ s).1 ≠ (idx s).1 := by
        by_contra hall; push Not at hall
        exact hne (funext fun s => Fin.ext (hall s).symm)
      obtain ⟨s, hs⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma edgeObj_mono_restrict {K : Type} [Field K] {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {a b : ℕ} (hab : a ≤ b) :
    MME.TensorObj.Restrict (edgeObj K d i j a) (edgeObj K d i j b) := by
  refine MME.TensorObj.Restrict.trans (edgeObj_eq_coordTensor_iso hij a).1
    (MME.TensorObj.Restrict.trans ?_ (edgeObj_eq_coordTensor_iso hij b).2)
  rw [coordTensor_restrict_iff]
  refine ⟨fun s x y => if x.1 = y.1 then 1 else 0, fun idx₁ => ?_⟩
  let idx₂ : ∀ s : Fin d, Fin (if s = i ∨ s = j then b else 1) := fun s =>
    ⟨(idx₁ s).1, by have := (idx₁ s).2; split_ifs at this ⊢ <;> omega⟩
  rw [Finset.sum_eq_single idx₂]
  · have hprod1 : (∏ s : Fin d, if (idx₁ s).1 = (idx₂ s).1 then (1 : K) else 0) = 1 :=
      Finset.prod_eq_one fun s _ => by simp [idx₂]
    rw [hprod1, mul_one]
  · intro idx _ hne
    have hex : ∃ s, (idx₁ s).1 ≠ (idx s).1 := by
      by_contra hall; push Not at hall
      exact hne (funext fun s => Fin.ext (hall s).symm)
    obtain ⟨s, hs⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Part (1c): Edge pseudometric `Price.dist`. -/
private lemma price_dist_props (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd) :
    (∀ i : Fin d, P.dist i i = 0) ∧
    (∀ i j : Fin d, 0 ≤ P.dist i j) ∧
    (∀ i j : Fin d, P.dist i j = P.dist j i) ∧
    (∀ i j k : Fin d, P.dist i k ≤ P.dist i j + P.dist j k) ∧
    (∀ i j : Fin d, P.dist i j ≤ P.scale) ∧
    (∀ (i j : Fin d) (q : ℕ), 0 < q →
      P.eval (edgeObj K d i j q) = P.dist i j * Real.log (q : ℝ)) := by
  have ⟨hscale0, heval0, hmono, hkron, _, hdiag, _⟩ := price_algebra K hd P
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hone : P.eval (MME.TensorObj.oneObj : MME.TensorObj K d) = 0 := by
    have := hdiag 1 zero_lt_one
    have hiso : MME.TensorObj.Isomorphic (MME.TensorObj.oneObj : MME.TensorObj K d)
        (MME.TensorObj.diagObj K d 1) := Quotient.exact (by
      show (1 : MME.TensorQ K d) = (1 : ℕ); simp)
    have h1 := hmono _ _ hiso.1 (by
      intro h0
      have h0' : (MME.TensorObj.oneObj : MME.TensorObj K d).t =
          (0 : PiTensorProduct K (fun _ : Fin d => K)) := h0
      have := congrArg (constantBaseRingEquiv (Fin d) K) h0'
      rw [map_zero] at this
      have ho : (constantBaseRingEquiv (Fin d) K) (MME.TensorObj.oneObj : MME.TensorObj K d).t = 1 := by
        show (constantBaseRingEquiv (Fin d) K) (tprod K (fun _ : Fin d => (1 : K))) = 1
        rw [constantBaseRingEquiv_tprod]; simp
      exact one_ne_zero (ho.symm.trans this))
    have h2 := hmono _ _ hiso.2 (by
      intro h0
      have h10 : (MME.TensorObj.oneObj : MME.TensorObj K d).t =
          (0 : PiTensorProduct K (fun _ : Fin d => K)) := by
        obtain ⟨g, hg⟩ := hiso.1; rw [h0, map_zero] at hg; exact hg.symm
      have h1' := congrArg (constantBaseRingEquiv (Fin d) K) h10
      rw [map_zero] at h1'
      have ho : (constantBaseRingEquiv (Fin d) K) (MME.TensorObj.oneObj : MME.TensorObj K d).t = 1 := by
        show (constantBaseRingEquiv (Fin d) K) (tprod K (fun _ : Fin d => (1 : K))) = 1
        rw [constantBaseRingEquiv_tprod]; simp
      exact one_ne_zero (ho.symm.trans h1'))
    simp only [Nat.cast_one, Real.log_one, mul_zero] at this
    linarith
  have hdist_refl : ∀ i : Fin d, P.dist i i = 0 := by
    intro i; unfold Price.dist edgeObj; rw [dif_pos rfl, hone, zero_div]
  have hdist_nonneg : ∀ i j : Fin d, 0 ≤ P.dist i j := fun i j =>
    div_nonneg (heval0 _ (edgeObj_t_ne_zero i j (by omega))) (le_of_lt hlog2_pos)
  have hiso_eval : ∀ {X Y : MME.TensorObj K d}, MME.TensorObj.Isomorphic X Y → X.t ≠ 0 →
      P.eval X = P.eval Y := by
    intro X Y hiso hX
    have hY : Y.t ≠ 0 := by
      intro h0; obtain ⟨g, hg⟩ := hiso.1; rw [h0, map_zero] at hg; exact hX hg.symm
    exact le_antisymm (hmono _ _ hiso.1 hX) (hmono _ _ hiso.2 hY)
  have hdist_symm : ∀ i j : Fin d, P.dist i j = P.dist j i := fun i j => by
    unfold Price.dist
    rw [hiso_eval (edgeObj_symm_iso i j 2) (edgeObj_t_ne_zero i j (by omega))]
  have hdist_tri : ∀ i j k : Fin d, P.dist i k ≤ P.dist i j + P.dist j k := by
    intro i j k
    by_cases hik : i = k
    · subst hik; rw [hdist_refl]; linarith [hdist_nonneg i j, hdist_nonneg j i]
    by_cases hij : i = j
    · subst hij; rw [hdist_refl, zero_add]
    by_cases hjk : j = k
    · subst hjk; rw [hdist_refl, add_zero]
    have hle := hmono _ _ (edgeObj_tri_restrict hik hij hjk) (edgeObj_t_ne_zero i k (by omega))
    rw [hkron _ _ (edgeObj_t_ne_zero i j (by omega)) (edgeObj_t_ne_zero j k (by omega))] at hle
    unfold Price.dist
    rw [← add_div]
    exact div_le_div_of_nonneg_right hle (le_of_lt hlog2_pos)
  have hdist_le_scale : ∀ i j : Fin d, P.dist i j ≤ P.scale := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [hdist_refl]; exact hscale0
    have hle := hmono _ _ (edgeObj_diag_restrict hd hij) (edgeObj_t_ne_zero i j (by omega))
    rw [hdiag 2 (by omega), Nat.cast_ofNat] at hle
    unfold Price.dist
    rw [div_le_iff₀ hlog2_pos]; linarith
  have hedge_eval : ∀ (i j : Fin d) (q : ℕ), 0 < q →
      P.eval (edgeObj K d i j q) = P.dist i j * Real.log (q : ℝ) := by
    intro i j q hq
    by_cases hij : i = j
    · subst hij
      rw [hdist_refl, zero_mul]
      unfold edgeObj; rw [dif_pos rfl, hone]
    let F : ℕ → ℝ := fun m => P.eval (edgeObj K d i j m)
    have hF1 : F 1 = 0 := by
      dsimp only [F]
      rw [hiso_eval (edgeObj_one_iso hij) (edgeObj_t_ne_zero i j zero_lt_one), hone]
    have hFmul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → F (a * b) = F a + F b := by
      intro a b ha hb
      dsimp only [F]
      rw [hiso_eval (edgeObj_mul_iso hij a b) (edgeObj_t_ne_zero i j (Nat.mul_pos ha hb)),
        hkron _ _ (edgeObj_t_ne_zero i j ha) (edgeObj_t_ne_zero i j hb)]
    have hFmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → F a ≤ F b := fun a b ha hab =>
      hmono _ _ (edgeObj_mono_restrict hij hab) (edgeObj_t_ne_zero i j ha)
    exact cauchy_mul_mono hF1 hFmul hFmono q hq
  exact ⟨hdist_refl, hdist_nonneg, hdist_symm, hdist_tri, hdist_le_scale, hedge_eval⟩

/-! ## Section 2: Relabeling / subset restriction (Lemma 1.3(1)) -/

private lemma relabel_restrict {K : Type} [Field K] {d d' : ℕ} (f : Fin d' → Fin d)
    {X Y : MME.TensorObj K d'} (h : MME.TensorObj.Restrict X Y) :
    MME.TensorObj.Restrict (relabelObj K f X) (relabelObj K f Y) := by
  let _ := X.acg; let _ := X.mod; let _ := Y.acg; let _ := Y.mod
  obtain ⟨g, hg⟩ := h
  refine ⟨fun j => PiTensorProduct.map (fun i : { i : Fin d' // f i = j } => g i.1), ?_⟩
  show PiTensorProduct.map (fun j => PiTensorProduct.map (fun i : { i : Fin d' // f i = j } => g i.1))
    (PiTensorProduct.lift (relabelMultilinear K f Y) Y.t) =
    PiTensorProduct.lift (relabelMultilinear K f X) X.t
  rw [← hg]
  have hcomp : PiTensorProduct.map (fun j => PiTensorProduct.map (fun i : { i : Fin d' // f i = j } => g i.1)) ∘ₗ
      PiTensorProduct.lift (relabelMultilinear K f Y) =
      PiTensorProduct.lift (relabelMultilinear K f X) ∘ₗ PiTensorProduct.map g := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext; intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
      PiTensorProduct.lift.tprod, PiTensorProduct.map_tprod, relabelMultilinear,
      MultilinearMap.coe_mk]
  exact LinearMap.congr_fun hcomp Y.t

private lemma relabel_oneObj_iso {K : Type} [Field K] {d d' : ℕ} (f : Fin d' → Fin d) :
    MME.TensorObj.Isomorphic (relabelObj K f MME.TensorObj.oneObj) MME.TensorObj.oneObj := by
  refine ⟨⟨fun j => (constantBaseRingEquiv { i : Fin d' // f i = j } K).symm.toLinearMap, ?_⟩,
    ⟨fun j => (constantBaseRingEquiv { i : Fin d' // f i = j } K).toLinearMap, ?_⟩⟩
  · change PiTensorProduct.map (fun j => (constantBaseRingEquiv _ K).symm.toLinearMap)
      (tprod K fun _ : Fin d => (1 : K)) =
      PiTensorProduct.lift (relabelMultilinear K f MME.TensorObj.oneObj)
        (tprod K (s := MME.TensorObj.oneObj.V) fun _ : Fin d' => (1 : K))
    erw [PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod]
    simp only [relabelMultilinear, MultilinearMap.coe_mk]
    congr 1; funext j
    apply (constantBaseRingEquiv { i : Fin d' // f i = j } K).injective
    simp only [AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply]
    symm
    change (constantBaseRingEquiv { i : Fin d' // f i = j } K) (tprod K fun _ => (1 : K)) = 1
    rw [constantBaseRingEquiv_tprod]; simp
  · change PiTensorProduct.map (fun j => (constantBaseRingEquiv _ K).toLinearMap)
      (PiTensorProduct.lift (relabelMultilinear K f MME.TensorObj.oneObj)
        (tprod K (s := MME.TensorObj.oneObj.V) fun _ : Fin d' => (1 : K))) =
      tprod K (fun _ : Fin d => (1 : K))
    erw [PiTensorProduct.lift.tprod, PiTensorProduct.map_tprod]
    congr 1; funext j
    change (constantBaseRingEquiv { i : Fin d' // f i = j } K) (tprod K fun _ => (1 : K)) = 1
    rw [constantBaseRingEquiv_tprod]; simp

private lemma relabel_add_restrict {K : Type} [Field K] {d d' : ℕ} (f : Fin d' → Fin d)
    (X Y : MME.TensorObj K d') :
    MME.TensorObj.Restrict (relabelObj K f (MME.TensorObj.add X Y))
      (MME.TensorObj.add (relabelObj K f X) (relabelObj K f Y)) := by
  let _ := X.acg; let _ := X.mod; let _ := Y.acg; let _ := Y.mod
  let φ : ∀ j : Fin d,
      ((PiTensorProduct K fun i : { i : Fin d' // f i = j } => X.V i.1) ×
       (PiTensorProduct K fun i : { i : Fin d' // f i = j } => Y.V i.1)) →ₗ[K]
      (PiTensorProduct K fun i : { i : Fin d' // f i = j } => X.V i.1 × Y.V i.1) :=
    fun j =>
      (PiTensorProduct.map (fun i : { i : Fin d' // f i = j } => LinearMap.inl K (X.V i.1) (Y.V i.1))).comp
        (LinearMap.fst K _ _) +
      (PiTensorProduct.map (fun i : { i : Fin d' // f i = j } => LinearMap.inr K (X.V i.1) (Y.V i.1))).comp
        (LinearMap.snd K _ _)
  let L_X := PiTensorProduct.lift (relabelMultilinear K f X)
  let L_Y := PiTensorProduct.lift (relabelMultilinear K f Y)
  let L_XY : PiTensorProduct K (fun i : Fin d' => X.V i × Y.V i) →ₗ[K]
      PiTensorProduct K (fun j : Fin d => PiTensorProduct K fun i : { i : Fin d' // f i = j } => X.V i.1 × Y.V i.1) :=
    PiTensorProduct.lift (relabelMultilinear K f (MME.TensorObj.add X Y))
  have hL_XY_tprod : ∀ v : ∀ i : Fin d', X.V i × Y.V i,
      L_XY (tprod K v) =
        tprod K (fun j : Fin d => tprod K (fun i : { i : Fin d' // f i = j } => v i.1)) := fun v => by
    dsimp only [L_XY]
    erw [PiTensorProduct.lift.tprod]
    rfl
  have h1 : ∀ tx : PiTensorProduct K X.V,
      PiTensorProduct.map φ (PiTensorProduct.map (fun j => LinearMap.inl K _ _) (L_X tx)) =
        L_XY (PiTensorProduct.map (fun i => LinearMap.inl K (X.V i) (Y.V i)) tx) := by
    intro tx
    induction tx using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      rw [map_smul, map_smul, map_smul, map_smul, map_smul]
      congr 1
      dsimp only [L_X]
      rw [PiTensorProduct.lift.tprod]
      simp only [relabelMultilinear, MultilinearMap.coe_mk]
      rw [PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, hL_XY_tprod]
      congr 1; funext j
      simp [φ, PiTensorProduct.map_tprod]
    | add t₁ t₂ ih1 ih2 =>
      rw [map_add, map_add, map_add, map_add, map_add, ih1, ih2]
  have h2 : ∀ ty : PiTensorProduct K Y.V,
      PiTensorProduct.map φ (PiTensorProduct.map (fun j => LinearMap.inr K _ _) (L_Y ty)) =
        L_XY (PiTensorProduct.map (fun i => LinearMap.inr K (X.V i) (Y.V i)) ty) := by
    intro ty
    induction ty using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      rw [map_smul, map_smul, map_smul, map_smul, map_smul]
      congr 1
      dsimp only [L_Y]
      rw [PiTensorProduct.lift.tprod]
      simp only [relabelMultilinear, MultilinearMap.coe_mk]
      rw [PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, hL_XY_tprod]
      congr 1; funext j
      simp [φ, PiTensorProduct.map_tprod]
    | add t₁ t₂ ih1 ih2 =>
      rw [map_add, map_add, map_add, map_add, map_add, ih1, ih2]
  refine ⟨φ, ?_⟩
  change PiTensorProduct.map φ
    (PiTensorProduct.map
      (fun j : Fin d => LinearMap.inl K
        (PiTensorProduct K (fun i : { i : Fin d' // f i = j } => X.V i.1))
        (PiTensorProduct K (fun i : { i : Fin d' // f i = j } => Y.V i.1))) (L_X X.t) +
     PiTensorProduct.map
      (fun j : Fin d => LinearMap.inr K
        (PiTensorProduct K (fun i : { i : Fin d' // f i = j } => X.V i.1))
        (PiTensorProduct K (fun i : { i : Fin d' // f i = j } => Y.V i.1))) (L_Y Y.t)) =
    L_XY (PiTensorProduct.map (fun i => LinearMap.inl K (X.V i) (Y.V i)) X.t +
          PiTensorProduct.map (fun i => LinearMap.inr K (X.V i) (Y.V i)) Y.t)
  rw [map_add, map_add, h1 X.t, h2 Y.t]

private noncomputable def fiberKronLeftInv {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (V W : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] [∀ i, Module.Finite K (W i)] :
    (PiTensorProduct K fun i => V i ⊗[K] W i) →ₗ[K]
      (PiTensorProduct K V ⊗[K] PiTensorProduct K W) :=
  let bV := fun i => Module.Free.chooseBasis K (V i)
  let bW := fun i => Module.Free.chooseBasis K (W i)
  let bVW := Basis.piTensorProduct fun i => (bV i).tensorProduct (bW i)
  bVW.constr K fun p =>
    tprod K (fun i => bV i (p i).1) ⊗ₜ[K] tprod K (fun i => bW i (p i).2)

private lemma fiberKronLeftInv_comp_interchange {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (V W : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] [∀ i, Module.Finite K (W i)] :
    fiberKronLeftInv V W ∘ₗ TensorProduct.lift (MME.interchange (K := K) (V := V) (W := W)) =
      LinearMap.id := by
  let bV := fun i => Module.Free.chooseBasis K (V i)
  let bW := fun i => Module.Free.chooseBasis K (W i)
  let bVf := Basis.piTensorProduct bV
  let bWf := Basis.piTensorProduct bW
  let bVW := Basis.piTensorProduct fun i => (bV i).tensorProduct (bW i)
  apply (bVf.tensorProduct bWf).ext
  rintro ⟨p₁, p₂⟩
  rw [LinearMap.comp_apply, LinearMap.id_apply, Module.Basis.tensorProduct_apply]
  rw [show bVf p₁ = tprod K (fun i => bV i (p₁ i)) from Basis.piTensorProduct_apply bV p₁]
  rw [show bWf p₂ = tprod K (fun i => bW i (p₂ i)) from Basis.piTensorProduct_apply bW p₂]
  rw [TensorProduct.lift.tmul]
  have hinter : MME.interchange (tprod K fun i => bV i (p₁ i)) (tprod K fun i => bW i (p₂ i)) =
      tprod K (fun i => bV i (p₁ i) ⊗ₜ[K] bW i (p₂ i)) := by
    show (MME.interchange (tprod K _)) (tprod K _) = _
    unfold MME.interchange
    rw [PiTensorProduct.lift.tprod]
    show (PiTensorProduct.lift (MME.interchangeInner _)) (tprod K _) = _
    rw [PiTensorProduct.lift.tprod]; rfl
  rw [hinter]
  have hmem : tprod K (fun i => bV i (p₁ i) ⊗ₜ[K] bW i (p₂ i)) = bVW (fun i => (p₁ i, p₂ i)) := by
    rw [show bVW (fun i => (p₁ i, p₂ i)) = tprod K (fun i => ((bV i).tensorProduct (bW i)) (p₁ i, p₂ i)) from
      Basis.piTensorProduct_apply _ _]
    congr 1; funext i; exact (Module.Basis.tensorProduct_apply (bV i) (bW i) (p₁ i) (p₂ i)).symm
  rw [hmem]
  exact bVW.constr_basis K _ _

private lemma relabel_kron_iso {K : Type} [Field K] {d d' : ℕ} (f : Fin d' → Fin d)
    (X Y : MME.TensorObj K d') :
    MME.TensorObj.Isomorphic (relabelObj K f (MME.TensorObj.kron X Y))
      (MME.TensorObj.kron (relabelObj K f X) (relabelObj K f Y)) := by
  let _ := X.acg; let _ := X.mod; let _ := X.fin
  let _ := Y.acg; let _ := Y.mod; let _ := Y.fin
  let bwd : ∀ j : Fin d,
      ((PiTensorProduct K fun i : { i : Fin d' // f i = j } => X.V i.1) ⊗[K]
       (PiTensorProduct K fun i : { i : Fin d' // f i = j } => Y.V i.1)) →ₗ[K]
      (PiTensorProduct K fun i : { i : Fin d' // f i = j } => X.V i.1 ⊗[K] Y.V i.1) := fun j =>
    TensorProduct.lift (MME.interchange (K := K)
      (V := fun i : { i : Fin d' // f i = j } => X.V i.1)
      (W := fun i : { i : Fin d' // f i = j } => Y.V i.1))
  let fwd : ∀ j : Fin d,
      (PiTensorProduct K fun i : { i : Fin d' // f i = j } => X.V i.1 ⊗[K] Y.V i.1) →ₗ[K]
      ((PiTensorProduct K fun i : { i : Fin d' // f i = j } => X.V i.1) ⊗[K]
       (PiTensorProduct K fun i : { i : Fin d' // f i = j } => Y.V i.1)) := fun j =>
    fiberKronLeftInv (fun i : { i : Fin d' // f i = j } => X.V i.1)
      (fun i : { i : Fin d' // f i = j } => Y.V i.1)
  have hinter : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      {V W : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
      [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
      (v : ∀ i, V i) (w : ∀ i, W i),
      MME.interchange (tprod K v) (tprod K w) = tprod K (fun i => v i ⊗ₜ[K] w i) := by
    intro ι _ _ V W _ _ _ _ v w
    show (MME.interchange (tprod K v)) (tprod K w) = _
    unfold MME.interchange
    rw [PiTensorProduct.lift.tprod]
    show (PiTensorProduct.lift (MME.interchangeInner v)) (tprod K w) = _
    rw [PiTensorProduct.lift.tprod]
    rfl
  have hfwd_bwd : ∀ j : Fin d, fwd j ∘ₗ bwd j = LinearMap.id := fun j =>
    fiberKronLeftInv_comp_interchange (fun i : { i : Fin d' // f i = j } => X.V i.1)
      (fun i : { i : Fin d' // f i = j } => Y.V i.1)
  let L_X := PiTensorProduct.lift (relabelMultilinear K f X)
  let L_Y := PiTensorProduct.lift (relabelMultilinear K f Y)
  let L_XY : PiTensorProduct K (fun i : Fin d' => X.V i ⊗[K] Y.V i) →ₗ[K]
      PiTensorProduct K (fun j : Fin d => PiTensorProduct K fun i : { i : Fin d' // f i = j } => X.V i.1 ⊗[K] Y.V i.1) :=
    PiTensorProduct.lift (relabelMultilinear K f (MME.TensorObj.kron X Y))
  have hL_XY_tprod : ∀ v : ∀ i : Fin d', X.V i ⊗[K] Y.V i,
      L_XY (tprod K v) =
        tprod K (fun j : Fin d => tprod K (fun i : { i : Fin d' // f i = j } => v i.1)) := fun v => by
    dsimp only [L_XY]
    erw [PiTensorProduct.lift.tprod]
    rfl
  have hgen : ∀ (tx : PiTensorProduct K X.V) (ty : PiTensorProduct K Y.V),
      PiTensorProduct.map bwd (MME.interchange (L_X tx) (L_Y ty)) =
        L_XY (MME.interchange tx ty) := by
    intro tx ty
    induction tx using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      induction ty using PiTensorProduct.induction_on with
      | smul_tprod c' w =>
        simp only [map_smul, LinearMap.smul_apply]
        congr 2
        dsimp only [L_X, L_Y]
        rw [PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
        simp only [relabelMultilinear, MultilinearMap.coe_mk]
        rw [hinter, PiTensorProduct.map_tprod, hinter, hL_XY_tprod]
        simp only [bwd, TensorProduct.lift.tmul, hinter]
      | add y₁ y₂ ih1 ih2 =>
        rw [map_add, map_add, map_add, map_add, map_add, ih1, ih2]
    | add x₁ x₂ ih1 ih2 =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, map_add,
        ih1, ih2]
  have hbwd_t : PiTensorProduct.map bwd (MME.interchange (L_X X.t) (L_Y Y.t)) =
      L_XY (MME.interchange X.t Y.t) := hgen X.t Y.t
  refine ⟨⟨bwd, hbwd_t⟩, ⟨fwd, ?_⟩⟩
  change PiTensorProduct.map fwd (L_XY (MME.interchange X.t Y.t)) =
    MME.interchange (L_X X.t) (L_Y Y.t)
  rw [← hbwd_t, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hid : (fun j : Fin d => fwd j ∘ₗ bwd j) = fun j => LinearMap.id := funext hfwd_bwd
  rw [hid, PiTensorProduct.map_id]; rfl

private lemma relabel_t_ne_zero {K : Type} [Field K] {d d' : ℕ} (hd' : 1 < d') (f : Fin d' → Fin d)
    {X : MME.TensorObj K d'} (hX : X.t ≠ 0) : (relabelObj K f X).t ≠ 0 := by
  have h1X : MME.TensorObj.Restrict MME.TensorObj.oneObj X := by
    have hne : MME.TensorQ.toQ X ≠ 0 := toQ_ne_zero_of_t_ne_zero hX
    rcases (MME.TensorQ.tensorStrassen K d' hd').lower_archimedean (MME.TensorQ.toQ X) with h0 | h1
    · exact absurd h0 hne
    · exact h1
  have hrel := relabel_restrict f h1X
  have hone := (relabel_oneObj_iso (K := K) f).2
  have h1 := MME.TensorObj.Restrict.trans hone hrel
  intro h0
  obtain ⟨g, hg⟩ := h1
  rw [h0, map_zero] at hg
  have hg' : (0 : PiTensorProduct K (fun _ : Fin d => K)) =
      (MME.TensorObj.oneObj : MME.TensorObj K d).t := hg
  have hc := congrArg (constantBaseRingEquiv (Fin d) K) hg'
  rw [map_zero] at hc
  have ho : (constantBaseRingEquiv (Fin d) K) (MME.TensorObj.oneObj : MME.TensorObj K d).t = 1 := by
    show (constantBaseRingEquiv (Fin d) K) (tprod K (fun _ : Fin d => (1 : K))) = 1
    rw [constantBaseRingEquiv_tprod]; simp
  exact one_ne_zero (ho.symm.trans hc.symm)

private lemma relabel_sum_le {K : Type} [Field K] {d d' : ℕ} (hd : 1 < d) (f : Fin d' → Fin d)
    (m : ℕ) (X : Fin m → MME.TensorObj K d') :
    ∃ (Z : MME.TensorObj K d'),
      MME.TensorQ.toQ Z = ∑ j : Fin m, MME.TensorQ.toQ (X j) ∧
      (MME.TensorQ.tensorStrassen K d hd).le
        (MME.TensorQ.toQ (relabelObj K f Z))
        (∑ j : Fin m, MME.TensorQ.toQ (relabelObj K f (X j))) := by
  induction m with
  | zero =>
    refine ⟨MME.TensorObj.zeroObj, by simp, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hz : (relabelObj K f (MME.TensorObj.zeroObj : MME.TensorObj K d')).t = 0 := by
      show PiTensorProduct.lift (relabelMultilinear K f MME.TensorObj.zeroObj) (0 : _) = 0
      exact map_zero _
    rw [toQ_eq_zero_of_t_eq_zero hd hz]
    exact (MME.TensorQ.tensorStrassen K d hd).le_refl 0
  | succ m ih =>
    obtain ⟨Z, hZq, hZle⟩ := ih (fun j => X j.castSucc)
    refine ⟨MME.TensorObj.add Z (X (Fin.last m)), ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc, ← hZq]; rfl
    · rw [Fin.sum_univ_castSucc]
      have h1 : (MME.TensorQ.tensorStrassen K d hd).le
          (MME.TensorQ.toQ (relabelObj K f (MME.TensorObj.add Z (X (Fin.last m)))))
          (MME.TensorQ.toQ (relabelObj K f Z) + MME.TensorQ.toQ (relabelObj K f (X (Fin.last m)))) :=
        relabel_add_restrict f Z (X (Fin.last m))
      exact (MME.TensorQ.tensorStrassen K d hd).le_trans _ _ _ h1
        ((MME.TensorQ.tensorStrassen K d hd).add_right _ _ hZle _)

/-- Part (2): Relabeling / subset restriction (Lemma 1.3(1)). -/
private lemma price_relabel (K : Type) [Field K] {d d' : ℕ} (hd : 1 < d) (hd' : 1 < d')
    (f : Fin d' → Fin d) (P : Price K d hd) :
    ∃ P' : Price K d' hd', P'.scale ≤ P.scale ∧
      ∀ X : MME.TensorObj K d', X.t ≠ 0 → P'.eval X = P.eval (relabelObj K f X) := by
  have ⟨hscale0, heval0, hmono, hkron, _, hdiag, _⟩ := price_algebra K hd P
  have hiso_eval : ∀ {A B : MME.TensorObj K d}, MME.TensorObj.Isomorphic A B → A.t ≠ 0 →
      P.eval A = P.eval B := by
    intro A B hiso hA
    have hB : B.t ≠ 0 := by
      intro h0; obtain ⟨g, hg⟩ := hiso.1; rw [h0, map_zero] at hg; exact hA hg.symm
    exact le_antisymm (hmono _ _ hiso.1 hA) (hmono _ _ hiso.2 hB)
  -- `F q := P.eval (relabelObj K f (diagObj K d' q))` is multiplicative and monotone on `q ≥ 1`.
  let F : ℕ → ℝ := fun q => P.eval (relabelObj K f (MME.TensorObj.diagObj K d' q))
  have hdiag_ne : ∀ q : ℕ, 0 < q → (MME.TensorObj.diagObj K d' q).t ≠ 0 := by
    intro q hq h0
    have hq0 : (q : MME.TensorQ K d') = 0 := toQ_eq_zero_of_t_eq_zero hd' h0
    have hle : (MME.TensorQ.tensorStrassen K d' hd').le (q : MME.TensorQ K d') (0 : ℕ) := by
      rw [hq0, Nat.cast_zero]; exact (MME.TensorQ.tensorStrassen K d' hd').le_refl 0
    have := ((MME.TensorQ.tensorStrassen K d' hd').nat_order_embedding q 0).mp hle
    omega
  have hF1 : F 1 = 0 := by
    have h1 : MME.TensorObj.Isomorphic (MME.TensorObj.diagObj K d' 1) MME.TensorObj.oneObj :=
      Quotient.exact (by show ((1 : ℕ) : MME.TensorQ K d') = 1; simp)
    have hr := MME.TensorObj.Isomorphic.trans ⟨relabel_restrict f h1.1, relabel_restrict f h1.2⟩
      (relabel_oneObj_iso (K := K) f)
    have h1d : MME.TensorObj.Isomorphic (MME.TensorObj.oneObj : MME.TensorObj K d)
        (MME.TensorObj.diagObj K d 1) :=
      Quotient.exact (by show (1 : MME.TensorQ K d) = (1 : ℕ); simp)
    have hr2 := hr.trans h1d
    rw [show F 1 = P.eval (relabelObj K f (MME.TensorObj.diagObj K d' 1)) from rfl,
      hiso_eval hr2 (relabel_t_ne_zero hd' f (hdiag_ne 1 zero_lt_one)), hdiag 1 zero_lt_one]
    simp
  have hFmul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → F (a * b) = F a + F b := by
    intro a b ha hb
    have hmul : MME.TensorObj.Isomorphic (MME.TensorObj.diagObj K d' (a * b))
        (MME.TensorObj.kron (MME.TensorObj.diagObj K d' a) (MME.TensorObj.diagObj K d' b)) :=
      Quotient.exact (by
        show ((a * b : ℕ) : MME.TensorQ K d') = (a : MME.TensorQ K d') * (b : MME.TensorQ K d')
        push_cast; rfl)
    have hr := MME.TensorObj.Isomorphic.trans ⟨relabel_restrict f hmul.1, relabel_restrict f hmul.2⟩
      (relabel_kron_iso f _ _)
    rw [show F (a * b) = P.eval (relabelObj K f (MME.TensorObj.diagObj K d' (a * b))) from rfl,
      hiso_eval hr (relabel_t_ne_zero hd' f (hdiag_ne (a * b) (Nat.mul_pos ha hb))),
      hkron _ _ (relabel_t_ne_zero hd' f (hdiag_ne a ha)) (relabel_t_ne_zero hd' f (hdiag_ne b hb))]
  have hFmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → F a ≤ F b := by
    intro a b ha hab
    have hle : MME.TensorObj.Restrict (MME.TensorObj.diagObj K d' a) (MME.TensorObj.diagObj K d' b) :=
      ((MME.TensorQ.tensorStrassen K d' hd').nat_order_embedding a b).mpr hab
    exact hmono _ _ (relabel_restrict f hle) (relabel_t_ne_zero hd' f (hdiag_ne a ha))
  let δ : ℝ := F 2 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hFq : ∀ q : ℕ, 1 ≤ q → F q = δ * Real.log (q : ℝ) :=
    cauchy_mul_mono hF1 hFmul hFmono
  have hδ_nonneg : 0 ≤ δ :=
    div_nonneg (heval0 _ (relabel_t_ne_zero hd' f (hdiag_ne 2 (by omega)))) (le_of_lt hlog2_pos)
  -- Show `δ ≤ P.scale` via `relabelObj f (diagObj d' 2) ≤ diagObj d 2`!
  have hδ_le : δ ≤ P.scale := by
    -- `diagObj d' 2 = oneObj ⊕ oneObj`, so `relabel f (diagObj d' 2) ≤ relabel f oneObj ⊕ relabel f oneObj ≅ diagObj d 2`!
    have h1 : MME.TensorObj.Isomorphic (MME.TensorObj.diagObj K d' 2)
        (MME.TensorObj.add MME.TensorObj.oneObj MME.TensorObj.oneObj) :=
      Quotient.exact (by show ((2 : ℕ) : MME.TensorQ K d') = 1 + 1; norm_num)
    have h2 := MME.TensorObj.Restrict.trans (relabel_restrict f h1.1) (relabel_add_restrict f _ _)
    have h3 : MME.TensorObj.Isomorphic
        (MME.TensorObj.add (relabelObj K f MME.TensorObj.oneObj) (relabelObj K f MME.TensorObj.oneObj))
        (MME.TensorObj.diagObj K d 2) :=
      (MME.TensorQ.add_respects_iso (relabel_oneObj_iso f) (relabel_oneObj_iso f)).trans
        (Quotient.exact (by show (1 : MME.TensorQ K d) + 1 = ((2 : ℕ) : MME.TensorQ K d); norm_num))
    have hle := hmono _ _ (MME.TensorObj.Restrict.trans h2 h3.1)
      (relabel_t_ne_zero hd' f (hdiag_ne 2 (by omega)))
    rw [hdiag 2 (by omega), Nat.cast_ofNat] at hle
    exact (div_le_iff₀ hlog2_pos).mpr (by change F 2 ≤ P.scale * Real.log 2; linarith)
  -- Case 1: `δ = 0` → `P' = none`!
  by_cases hδ0 : δ = 0
  · refine ⟨none, hscale0, fun X hX => ?_⟩
    simp only [Price.eval]
    obtain ⟨N, hNX⟩ := (MME.TensorQ.tensorStrassen K d' hd').upper_archimedean (MME.TensorQ.toQ X)
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0] at hNX
      have : MME.TensorObj.Restrict X (MME.TensorObj.diagObj K d' 0) := hNX
      have hz : (MME.TensorObj.diagObj K d' 0).t = 0 := by
        show (∑ j : Fin 0, tprod K (fun _ => (Pi.single j 1 : Fin 0 → K))) = 0; simp
      obtain ⟨g, hg⟩ := this; rw [hz, map_zero] at hg; exact hX hg.symm
    have hhi := hmono _ _ (relabel_restrict f hNX) (relabel_t_ne_zero hd' f hX)
    have hFN : F N = 0 := by rw [hFq N hN_pos, hδ0, zero_mul]
    have hlo := heval0 _ (relabel_t_ne_zero hd' f hX)
    change (0 : ℝ) = P.eval (relabelObj K f X)
    linarith
  -- Case 2: `δ > 0`, so `P = some H` with `H.scale ≥ δ > 0`!
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nonneg (Ne.symm hδ0)
  cases P with
  | none =>
    simp only [Price.scale] at hδ_le
    linarith
  | some H =>
    have hD_pos : 0 < H.scale := H.scale_pos
    -- Well-defined `fval : TensorQ K d' → ℝ` via `Quotient.lift`: `0` at `0`, `exp (P.eval (relabel X) / δ)` at `X ≠ 0`!
    let fvalObj (X : MME.TensorObj K d') : ℝ :=
      if X.t = 0 then 0 else Real.exp (Price.eval (some H) (relabelObj K f X) / δ)
    have hfval_iso : ∀ {X Y : MME.TensorObj K d'}, MME.TensorObj.Isomorphic X Y →
        fvalObj X = fvalObj Y := by
      intro X Y hiso
      have hiff : X.t = 0 ↔ Y.t = 0 := by
        constructor
        · intro hx; obtain ⟨g, hg⟩ := hiso.2; rw [hx, map_zero] at hg; exact hg.symm
        · intro hy; obtain ⟨g, hg⟩ := hiso.1; rw [hy, map_zero] at hg; exact hg.symm
      by_cases hx : X.t = 0
      · simp [fvalObj, hx, hiff.mp hx]
      · have hy : Y.t ≠ 0 := fun h => hx (hiff.mpr h)
        simp only [fvalObj, if_neg hx, if_neg hy]
        congr 2
        exact hiso_eval ⟨relabel_restrict f hiso.1, relabel_restrict f hiso.2⟩
          (relabel_t_ne_zero hd' f hx)
    let φ : MME.TensorQ K d' → ℝ := Quotient.lift fvalObj (fun _ _ h => hfval_iso h)
    have hφ_toQ : ∀ X : MME.TensorObj K d', φ (MME.TensorQ.toQ X) = fvalObj X := fun _ => rfl
    have hφ_zero : φ 0 = 0 := by simp [hφ_toQ, fvalObj, MME.TensorObj.zeroObj]
    have hφ_one : φ 1 = 1 := by
      have h1ne : (MME.TensorObj.oneObj : MME.TensorObj K d').t ≠ 0 := by
        intro h0
        have h0' : (MME.TensorObj.oneObj : MME.TensorObj K d').t =
            (0 : PiTensorProduct K (fun _ : Fin d' => K)) := h0
        have := congrArg (constantBaseRingEquiv (Fin d') K) h0'
        rw [map_zero] at this
        have ho : (constantBaseRingEquiv (Fin d') K) (MME.TensorObj.oneObj : MME.TensorObj K d').t = 1 := by
          show (constantBaseRingEquiv (Fin d') K) (tprod K (fun _ : Fin d' => (1 : K))) = 1
          rw [constantBaseRingEquiv_tprod]; simp
        exact one_ne_zero (ho.symm.trans this)
      have h1eval : Price.eval (some H) (relabelObj K f MME.TensorObj.oneObj) = 0 := by
        have hiso := (relabel_oneObj_iso (K := K) f).trans
          (Quotient.exact (by show (1 : MME.TensorQ K d) = (1 : ℕ); simp) :
            MME.TensorObj.Isomorphic MME.TensorObj.oneObj (MME.TensorObj.diagObj K d 1))
        rw [hiso_eval hiso (relabel_t_ne_zero hd' f h1ne), hdiag 1 zero_lt_one]
        simp
      simp [hφ_toQ, fvalObj, h1ne, h1eval]
    have hφ_nat : ∀ q : ℕ, φ (q : MME.TensorQ K d') = (q : ℝ) := by
      intro q
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simpa using hφ_zero
      · have hne := hdiag_ne q hq
        rw [show (q : MME.TensorQ K d') = MME.TensorQ.toQ (MME.TensorObj.diagObj K d' q) from rfl,
          hφ_toQ]
        dsimp only [fvalObj]
        rw [if_neg hne]
        have h1 : Price.eval (some H) (relabelObj K f (MME.TensorObj.diagObj K d' q)) =
            δ * Real.log (q : ℝ) := hFq q hq
        rw [h1, mul_div_cancel_left₀ _ (ne_of_gt hδ_pos), Real.exp_log (by exact_mod_cast hq)]
    have hφ_mono : ∀ {x y : MME.TensorQ K d'}, (MME.TensorQ.tensorStrassen K d' hd').le x y →
        φ x ≤ φ y := by
      intro x y hxy
      induction x using Quotient.inductionOn with | _ X =>
      induction y using Quotient.inductionOn with | _ Y =>
      change fvalObj X ≤ fvalObj Y
      by_cases hx : X.t = 0
      · simp only [fvalObj, if_pos hx]
        by_cases hy : Y.t = 0
        · simp [hy]
        · rw [if_neg hy]; exact le_of_lt (Real.exp_pos _)
      · have hy : Y.t ≠ 0 := by
          intro h0; obtain ⟨g, hg⟩ := hxy; rw [h0, map_zero] at hg; exact hx hg.symm
        simp only [fvalObj, if_neg hx, if_neg hy]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (hmono _ _ (relabel_restrict f hxy) (relabel_t_ne_zero hd' f hx)) (le_of_lt hδ_pos))
    have hφ_mul : ∀ x y : MME.TensorQ K d', φ (x * y) = φ x * φ y := by
      intro x y
      induction x using Quotient.inductionOn with | _ X =>
      induction y using Quotient.inductionOn with | _ Y =>
      change φ (MME.TensorQ.toQ X * MME.TensorQ.toQ Y) = φ (MME.TensorQ.toQ X) * φ (MME.TensorQ.toQ Y)
      by_cases hx : X.t = 0
      · have hxq : MME.TensorQ.toQ X = 0 := toQ_eq_zero_of_t_eq_zero hd' hx
        rw [hxq, zero_mul, hφ_zero, zero_mul]
      · by_cases hy : Y.t = 0
        · have hyq : MME.TensorQ.toQ Y = 0 := toQ_eq_zero_of_t_eq_zero hd' hy
          rw [hyq, mul_zero, hφ_zero, mul_zero]
        · have hxy_q : MME.TensorQ.toQ (MME.TensorObj.kron X Y) ≠ 0 := by
            let _ := (MME.TensorQ.tensorStrassen K d' hd').toNoZeroDivisors
            rw [← MME.TensorQ.toQ_mul]
            exact mul_ne_zero (toQ_ne_zero_of_t_ne_zero hx) (toQ_ne_zero_of_t_ne_zero hy)
          have hxy : (MME.TensorObj.kron X Y).t ≠ 0 := fun h0 =>
            hxy_q (toQ_eq_zero_of_t_eq_zero hd' h0)
          change fvalObj (MME.TensorObj.kron X Y) = fvalObj X * fvalObj Y
          simp only [fvalObj, if_neg hxy, if_neg hx, if_neg hy, ← Real.exp_add, ← add_div]
          congr 2
          rw [hiso_eval (relabel_kron_iso f X Y) (relabel_t_ne_zero hd' f hxy),
            hkron _ _ (relabel_t_ne_zero hd' f hx) (relabel_t_ne_zero hd' f hy)]
    have hφ_pow : ∀ (x : MME.TensorQ K d') (n : ℕ), φ (x ^ n) = (φ x) ^ n := by
      intro x n
      induction n with
      | zero => exact hφ_one
      | succ n ih => rw [pow_succ, hφ_mul, ih, pow_succ]
    -- `φ (x + y) = φ x + φ y` via `add_pow` squeezing!
    have hφ_add : ∀ x y : MME.TensorQ K d', φ (x + y) = φ x + φ y := by
      intro x y
      by_cases hx0 : x = 0
      · rw [hx0, zero_add, hφ_zero, zero_add]
      by_cases hy0 : y = 0
      · rw [hy0, add_zero, hφ_zero, add_zero]
      have hφx_pos : 0 < φ x := by
        have h1x : (MME.TensorQ.tensorStrassen K d' hd').le 1 x :=
          ((MME.TensorQ.tensorStrassen K d' hd').lower_archimedean x).resolve_left hx0
        have := hφ_mono h1x; rw [hφ_one] at this; linarith
      have hφy_pos : 0 < φ y := by
        have h1y : (MME.TensorQ.tensorStrassen K d' hd').le 1 y :=
          ((MME.TensorQ.tensorStrassen K d' hd').lower_archimedean y).resolve_left hy0
        have := hφ_mono h1y; rw [hφ_one] at this; linarith
      have hφxy_pos : 0 < φ (x + y) := by
        have hle : (MME.TensorQ.tensorStrassen K d' hd').le x (x + y) := by
          have := (MME.TensorQ.tensorStrassen K d' hd').add_right 0 y
            ((MME.TensorQ.tensorStrassen K d' hd').zero_le y) x
          rwa [zero_add, add_comm y x] at this
        exact lt_of_lt_of_le hφx_pos (hφ_mono hle)
      -- For every `m ≥ 1`, `(φ x + φ y)^m ≤ (m + 1) * (φ (x + y))^m` AND
      -- `(φ (x + y))^m ≤ (m + 1)^(H.scale / δ) * (φ x + φ y)^m`!
      have hlo_m : ∀ m : ℕ, 1 ≤ m → (φ x + φ y) ^ m ≤ ((m + 1 : ℕ) : ℝ) * (φ (x + y)) ^ m := by
        intro m _
        rw [add_pow]
        have hterm : ∀ k ∈ Finset.range (m + 1),
            (φ x) ^ k * (φ y) ^ (m - k) * ((m.choose k : ℕ) : ℝ) ≤ (φ (x + y)) ^ m := by
          intro k hk
          have hterm_le : (MME.TensorQ.tensorStrassen K d' hd').le
              (x ^ k * y ^ (m - k) * (m.choose k : MME.TensorQ K d')) ((x + y) ^ m) := by
            rw [add_pow]
            have hsplit : ∑ i ∈ Finset.range (m + 1), x ^ i * y ^ (m - i) * (m.choose i : MME.TensorQ K d') =
                x ^ k * y ^ (m - k) * (m.choose k : MME.TensorQ K d') +
                ∑ i ∈ (Finset.range (m + 1)).erase k, x ^ i * y ^ (m - i) * (m.choose i : MME.TensorQ K d') :=
              (Finset.add_sum_erase _ _ hk).symm
            rw [hsplit]
            have h0 := (MME.TensorQ.tensorStrassen K d' hd').zero_le
              (∑ i ∈ (Finset.range (m + 1)).erase k, x ^ i * y ^ (m - i) * (m.choose i : MME.TensorQ K d'))
            have := (MME.TensorQ.tensorStrassen K d' hd').add_right 0 _ h0
              (x ^ k * y ^ (m - k) * (m.choose k : MME.TensorQ K d'))
            rwa [zero_add, add_comm] at this
          have h1 := hφ_mono hterm_le
          rwa [hφ_mul, hφ_mul, hφ_pow, hφ_pow, hφ_nat, hφ_pow] at h1
        calc ∑ k ∈ Finset.range (m + 1), (φ x) ^ k * (φ y) ^ (m - k) * ((m.choose k : ℕ) : ℝ)
            ≤ ∑ _k ∈ Finset.range (m + 1), (φ (x + y)) ^ m := Finset.sum_le_sum hterm
          _ = ((m + 1 : ℕ) : ℝ) * (φ (x + y)) ^ m := by simp
      have hhi_m : ∀ m : ℕ, 1 ≤ m →
          (φ (x + y)) ^ m ≤ (((m + 1 : ℕ) : ℝ) ^ (H.scale / δ)) * (φ x + φ y) ^ m := by
        intro m _
        -- Represent each binomial term `T_k := x^k * y^(m - k) * C(m, k)` by an object `Obj_k`!
        let termQ (k : Fin (m + 1)) : MME.TensorQ K d' :=
          x ^ k.1 * y ^ (m - k.1) * (m.choose k.1 : MME.TensorQ K d')
        let Obj (k : Fin (m + 1)) : MME.TensorObj K d' := Quotient.out (termQ k)
        have hObj_eq : ∀ k : Fin (m + 1), MME.TensorQ.toQ (Obj k) = termQ k := fun k =>
          Quotient.out_eq (termQ k)
        obtain ⟨Z, hZq, hZle⟩ := relabel_sum_le hd f (m + 1) Obj
        have hZ_eq : MME.TensorQ.toQ Z = (x + y) ^ m := by
          rw [hZq]
          simp_rw [hObj_eq, termQ]
          rw [Fin.sum_univ_eq_sum_range
            (fun k => x ^ k * y ^ (m - k) * (m.choose k : MME.TensorQ K d')), ← add_pow]
        have hxy_ne : (x + y) ^ m ≠ 0 := by
          let _ := (MME.TensorQ.tensorStrassen K d' hd').toNoZeroDivisors
          have hxy0 : x + y ≠ 0 := fun h0 => by rw [h0, hφ_zero] at hφxy_pos; linarith
          exact pow_ne_zero m hxy0
        have hZ_ne : Z.t ≠ 0 := fun h0 => hxy_ne (hZ_eq.symm.trans (toQ_eq_zero_of_t_eq_zero hd' h0))
        have hpt_rel : ∀ W : MME.TensorObj K d',
            H.point (MME.TensorQ.toQ (relabelObj K f W)) = (φ (MME.TensorQ.toQ W)) ^ (δ / H.scale) := by
          intro W
          by_cases hW : W.t = 0
          · have hr0 : (relabelObj K f W).t = 0 := by
              show PiTensorProduct.lift (relabelMultilinear K f W) W.t = 0
              rw [hW, map_zero]
            rw [toQ_eq_zero_of_t_eq_zero hd hr0, map_zero, hφ_toQ]
            dsimp only [fvalObj]
            rw [if_pos hW, Real.zero_rpow (ne_of_gt (div_pos hδ_pos hD_pos))]
          · rw [hφ_toQ]
            dsimp only [fvalObj]
            rw [if_neg hW]
            have hp_pos : 0 < H.point (MME.TensorQ.toQ (relabelObj K f W)) :=
              lt_of_lt_of_le zero_lt_one (one_le_point_of_t_ne_zero H (relabel_t_ne_zero hd' f hW))
            rw [← Real.exp_mul]
            simp only [Price.eval]
            have hsimp : H.scale * Real.log (H.point (MME.TensorQ.toQ (relabelObj K f W))) / δ * (δ / H.scale) =
                Real.log (H.point (MME.TensorQ.toQ (relabelObj K f W))) := by
              field_simp [ne_of_gt hδ_pos, ne_of_gt hD_pos]
            rw [hsimp, Real.exp_log hp_pos]
        have hsum_pt : H.point (MME.TensorQ.toQ (relabelObj K f Z)) ≤
            ∑ k : Fin (m + 1), H.point (MME.TensorQ.toQ (relabelObj K f (Obj k))) := by
          have h0 := H.point.monotone' hZle
          rw [map_sum] at h0
          exact h0
        rw [hpt_rel Z, hZ_eq, hφ_pow] at hsum_pt
        have hterm_le : ∀ k : Fin (m + 1),
            H.point (MME.TensorQ.toQ (relabelObj K f (Obj k))) ≤
              ((φ x + φ y) ^ m) ^ (δ / H.scale) := by
          intro k
          rw [hpt_rel (Obj k), hObj_eq k]
          refine Real.rpow_le_rpow ?_ ?_ (le_of_lt (div_pos hδ_pos hD_pos))
          · simp only [termQ, hφ_mul, hφ_pow, hφ_nat]; positivity
          · simp only [termQ, hφ_mul, hφ_pow, hφ_nat]
            rw [add_pow]
            exact Finset.single_le_sum (f := fun j => (φ x) ^ j * (φ y) ^ (m - j) * (m.choose j : ℝ))
              (fun j _ => by positivity) (Finset.mem_range.mpr k.2)
        have hbound : ((φ (x + y)) ^ m) ^ (δ / H.scale) ≤
            ((m + 1 : ℕ) : ℝ) * ((φ x + φ y) ^ m) ^ (δ / H.scale) := by
          calc _ ≤ ∑ k : Fin (m + 1), H.point (MME.TensorQ.toQ (relabelObj K f (Obj k))) := hsum_pt
            _ ≤ ∑ _k : Fin (m + 1), ((φ x + φ y) ^ m) ^ (δ / H.scale) :=
                  Finset.sum_le_sum fun k _ => hterm_le k
            _ = ((m + 1 : ℕ) : ℝ) * ((φ x + φ y) ^ m) ^ (δ / H.scale) := by simp
        have hpow_back := Real.rpow_le_rpow (by positivity) hbound (le_of_lt (div_pos hD_pos hδ_pos))
        rw [← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity)] at hpow_back
        have hcan : (δ / H.scale) * (H.scale / δ) = 1 := by field_simp [ne_of_gt hδ_pos, ne_of_gt hD_pos]
        rw [hcan, Real.rpow_one, Real.rpow_one] at hpow_back
        exact hpow_back
      -- Elementary limit `(m + 1)^(c / m) → 1` as `m → ∞`!
      have hroot_lim : ∀ c : ℝ, 0 < c →
          Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (c / (m : ℝ)))) atTop (𝓝 1) := by
        intro c hc
        have hlog_tend : Tendsto (fun m : ℕ => c * Real.log ((m + 1 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt ((4 * c / ε) ^ 2 + 2)
          refine ⟨max N 1, fun m hm => ?_⟩
          have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
          have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have hlog_nonneg : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + 1))
          have hlog_sqrt : Real.log ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
            have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hm1_pos)
            rw [Real.log_sqrt (le_of_lt hm1_pos)] at h1
            linarith
          have hsqrt_le : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
            rw [Real.sqrt_le_iff]
            exact ⟨by positivity, by
              rw [mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]; push_cast; linarith⟩
          have hfrac : c * Real.log ((m + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 4 * c / Real.sqrt (m : ℝ) := by
            have hnum : c * Real.log ((m + 1 : ℕ) : ℝ) ≤ 4 * c * Real.sqrt (m : ℝ) := by
              nlinarith [hlog_sqrt, hsqrt_le, hc]
            have hm_sq : (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
              (Real.mul_self_sqrt (le_of_lt hm_pos)).symm
            rw [div_le_div_iff₀ hm_pos (Real.sqrt_pos.mpr hm_pos)]
            calc c * Real.log ((m + 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)
                ≤ (4 * c * Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) :=
                  mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg _)
              _ = 4 * c * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
              _ = 4 * c * (m : ℝ) := by rw [← hm_sq]
          have hlt_eps : 4 * c / Real.sqrt (m : ℝ) < ε := by
            rw [div_lt_iff₀ (Real.sqrt_pos.mpr hm_pos)]
            have hm_ge_N : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hm
            have hm_gt : (4 * c / ε) ^ 2 < (m : ℝ) := by linarith
            have hsq : 4 * c / ε < Real.sqrt (m : ℝ) := by
              rw [Real.lt_sqrt (by positivity)]; exact hm_gt
            have := (div_lt_iff₀ hε).mp hsq
            linarith
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
          exact lt_of_le_of_lt hfrac hlt_eps
        have hexp := (Real.continuous_exp.tendsto 0).comp hlog_tend
        rw [Real.exp_zero] at hexp
        refine hexp.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        dsimp only [Function.comp_apply]
        rw [Real.rpow_def_of_pos hm1_pos]
        congr 1; ring
      apply le_antisymm
      · -- `φ (x + y) ≤ φ x + φ y`
        have hlim : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ ((H.scale / δ) / (m : ℝ))) * (φ x + φ y))
            atTop (𝓝 (1 * (φ x + φ y))) :=
          (hroot_lim (H.scale / δ) (div_pos hD_pos hδ_pos)).mul_const (φ x + φ y)
        rw [one_mul] at hlim
        refine ge_of_tendsto hlim ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        have h1 := hhi_m m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hpow := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ (1 : ℝ) / (m : ℝ))
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hφxy_pos),
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ φ x + φ y),
          mul_one_div_cancel (ne_of_gt hm_pos), Real.rpow_one, Real.rpow_one,
          ← div_eq_mul_one_div (H.scale / δ)] at hpow
        exact hpow
      · -- `φ x + φ y ≤ φ (x + y)`
        have hlim : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (m : ℝ))) * φ (x + y))
            atTop (𝓝 (1 * φ (x + y))) :=
          (hroot_lim 1 zero_lt_one).mul_const (φ (x + y))
        rw [one_mul] at hlim
        refine ge_of_tendsto hlim ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        have h1 := hlo_m m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hpow := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ (1 : ℝ) / (m : ℝ))
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ φ x + φ y),
          ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hφxy_pos),
          mul_one_div_cancel (ne_of_gt hm_pos), Real.rpow_one, Real.rpow_one] at hpow
        exact hpow
    refine ⟨some ⟨δ, hδ_pos,
        { toRingHom :=
            { toFun := φ
              map_one' := hφ_one
              map_mul' := hφ_mul
              map_zero' := hφ_zero
              map_add' := hφ_add }
          monotone' := fun {a b} hab => hφ_mono hab }⟩,
      hδ_le, fun X hX => ?_⟩
    show δ * Real.log (φ (MME.TensorQ.toQ X)) = Price.eval (some H) (relabelObj K f X)
    rw [hφ_toQ]; dsimp only [fvalObj]; rw [if_neg hX, Real.log_exp]
    field_simp [ne_of_gt hδ_pos]

/-! ## Section 3: Field extension (Lemma 1.3(2)) -/

/-- Base change of `coordTensor` along any field hom `σ : K →+* L` preserves `Restrict`. -/
private lemma coordTensor_baseChange_restrict {K L : Type} [Field K] [Field L] (σ : K →+* L)
    {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s : Fin d, Fin (n₁ s)) → K} {c₂ : (∀ s : Fin d, Fin (n₂ s)) → K}
    (h : MME.TensorObj.Restrict (coordTensor K n₁ c₁) (coordTensor K n₂ c₂)) :
    MME.TensorObj.Restrict (coordTensor L n₁ (σ ∘ c₁)) (coordTensor L n₂ (σ ∘ c₂)) := by
  rw [coordTensor_restrict_iff] at h ⊢
  obtain ⟨M, hM⟩ := h
  refine ⟨fun s i j => σ (M s i j), fun idx₁ => ?_⟩
  simp only [Function.comp_apply]
  rw [hM idx₁, map_sum]
  refine Finset.sum_congr rfl fun idx₂ _ => ?_
  rw [map_mul, map_prod]

/-- Coordinate description of `add` of two `coordTensor`s. -/
private lemma coordTensor_add_iso {K : Type} [Field K] {d : ℕ} (h0d : 0 < d)
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K) :
    let cSum (idx : ∀ s : Fin d, Fin (n₁ s + n₂ s)) : K :=
      if h1 : ∀ s : Fin d, (idx s).1 < n₁ s then
        c₁ (fun s => ⟨(idx s).1, h1 s⟩)
      else if h2 : ∀ s : Fin d, n₁ s ≤ (idx s).1 then
        c₂ (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩)
      else 0
    MME.TensorObj.Isomorphic
      (MME.TensorObj.add (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
      (coordTensor K (fun s => n₁ s + n₂ s) cSum) := by
  intro cSum
  let fwd : ∀ s : Fin d, finSpace K (fun s => n₁ s + n₂ s) s →ₗ[K]
      (finSpace K n₁ s × finSpace K n₂ s) := fun s =>
    { toFun := fun v =>
        (fun i => v ⟨i.1, by dsimp only; omega⟩, fun j => v ⟨n₁ s + j.1, by dsimp only; omega⟩)
      map_add' := fun u v => rfl
      map_smul' := fun a v => rfl }
  let bwd : ∀ s : Fin d, (finSpace K n₁ s × finSpace K n₂ s) →ₗ[K]
      finSpace K (fun s => n₁ s + n₂ s) s := fun s =>
    { toFun := fun uv k =>
        if hk : k.1 < n₁ s then uv.1 ⟨k.1, hk⟩
        else uv.2 ⟨k.1 - n₁ s, by have := k.2; dsimp only at this; omega⟩
      map_add' := fun u v => by ext k; dsimp only; by_cases hk : k.1 < n₁ s <;> simp [hk]
      map_smul' := fun a u => by ext k; dsimp only; by_cases hk : k.1 < n₁ s <;> simp [hk] }
  have hfb : ∀ s : Fin d, fwd s ∘ₗ bwd s = LinearMap.id := by
    intro s; apply LinearMap.ext; rintro ⟨u, v⟩; ext <;> simp [fwd, bwd]
  have hbf : ∀ s : Fin d, bwd s ∘ₗ fwd s = LinearMap.id := by
    intro s; apply LinearMap.ext; intro v; ext k
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, fwd, bwd,
      LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hk
    · rfl
    · congr 1; apply Fin.ext; dsimp; omega
  have hbwd_t : PiTensorProduct.map bwd
      (MME.TensorObj.add (coordTensor K n₁ c₁) (coordTensor K n₂ c₂)).t =
      (coordTensor K (fun s => n₁ s + n₂ s) cSum).t := by
    apply coordTensor_ext_t
    intro idx
    rw [tprod_basis_coord]
    change (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (PiTensorProduct.map bwd
          (PiTensorProduct.map (fun s => LinearMap.inl K (finSpace K n₁ s) (finSpace K n₂ s)) (coordTensor K n₁ c₁).t +
           PiTensorProduct.map (fun s => LinearMap.inr K (finSpace K n₁ s) (finSpace K n₂ s)) (coordTensor K n₂ c₂).t))) = cSum idx
    rw [map_add, map_add, map_add]
    have hL1 : (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
          (PiTensorProduct.map bwd
            (PiTensorProduct.map (fun s => LinearMap.inl K (finSpace K n₁ s) (finSpace K n₂ s)) (coordTensor K n₁ c₁).t))) =
        if h1 : ∀ s : Fin d, (idx s).1 < n₁ s then c₁ (fun s => ⟨(idx s).1, h1 s⟩) else 0 := by
      by_cases h1 : ∀ s : Fin d, (idx s).1 < n₁ s
      · rw [dif_pos h1, ← tprod_basis_coord c₁ (fun s => ⟨(idx s).1, h1 s⟩)]
        congr 1
        erw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
          ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
        congr 2; funext s; apply LinearMap.ext; intro v
        simp [bwd, h1 s]
      · rw [dif_neg h1]
        push Not at h1
        obtain ⟨s₀, hs₀⟩ := h1
        erw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
          ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
        have hzero_s : LinearMap.proj (idx s₀) ∘ₗ bwd s₀ ∘ₗ LinearMap.inl K (finSpace K n₁ s₀) (finSpace K n₂ s₀) = 0 := by
          apply LinearMap.ext; intro v; simp [bwd, Nat.not_lt.mpr hs₀]
        have hmap0 : PiTensorProduct.map (fun s => LinearMap.proj (idx s) ∘ₗ bwd s ∘ₗ LinearMap.inl K (finSpace K n₁ s) (finSpace K n₂ s)) = 0 := by
          apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
          simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.zero_apply]
          refine MultilinearMap.map_coord_zero (tprod K) s₀ ?_
          rw [hzero_s]; rfl
        erw [hmap0]; exact congrArg (constantBaseRingEquiv (Fin d) K) (LinearMap.zero_apply _)
    have hL2 : (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
          (PiTensorProduct.map bwd
            (PiTensorProduct.map (fun s => LinearMap.inr K (finSpace K n₁ s) (finSpace K n₂ s)) (coordTensor K n₂ c₂).t))) =
        if h2 : ∀ s : Fin d, n₁ s ≤ (idx s).1 then
          c₂ (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩) else 0 := by
      by_cases h2 : ∀ s : Fin d, n₁ s ≤ (idx s).1
      · rw [dif_pos h2, ← tprod_basis_coord c₂ (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩)]
        congr 1
        erw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
          ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
        congr 2; funext s; apply LinearMap.ext; intro v
        simp [bwd, Nat.not_lt.mpr (h2 s)]
      · rw [dif_neg h2]
        push Not at h2
        obtain ⟨s₀, hs₀⟩ := h2
        erw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
          ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
        have hzero_s : LinearMap.proj (idx s₀) ∘ₗ bwd s₀ ∘ₗ LinearMap.inr K (finSpace K n₁ s₀) (finSpace K n₂ s₀) = 0 := by
          apply LinearMap.ext; intro v; simp [bwd, hs₀]
        have hmap0 : PiTensorProduct.map (fun s => LinearMap.proj (idx s) ∘ₗ bwd s ∘ₗ LinearMap.inr K (finSpace K n₁ s) (finSpace K n₂ s)) = 0 := by
          apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
          simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.zero_apply]
          refine MultilinearMap.map_coord_zero (tprod K) s₀ ?_
          rw [hzero_s]; rfl
        erw [hmap0]; exact congrArg (constantBaseRingEquiv (Fin d) K) (LinearMap.zero_apply _)
    rw [hL1, hL2]
    dsimp only [cSum]
    by_cases h1 : ∀ s : Fin d, (idx s).1 < n₁ s
    · have hnot2 : ¬ ∀ s : Fin d, n₁ s ≤ (idx s).1 := fun h2 => by
        have := h1 ⟨0, h0d⟩; have := h2 ⟨0, h0d⟩; omega
      simp only [h1, hnot2, ↓reduceDIte, add_zero]
    · by_cases h2 : ∀ s : Fin d, n₁ s ≤ (idx s).1
      · simp only [h1, h2, ↓reduceDIte, zero_add]
      · simp only [h1, h2, ↓reduceDIte, add_zero]
  refine ⟨⟨fwd, ?_⟩, ⟨bwd, hbwd_t⟩⟩
  erw [← hbwd_t, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hid : (fun s : Fin d => fwd s ∘ₗ bwd s) = fun s => LinearMap.id := funext hfb
  erw [hid, PiTensorProduct.map_id]; rfl

/-- Kronecker power of a `coordTensor` is isomorphic to a `coordTensor` of dimensions `n s ^ k`. -/
private lemma coordTensor_kronPow_iso {K : Type} [Field K] {d : ℕ} (h0d : 0 < d)
    (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K) (k : ℕ) :
    let ek (s : Fin d) : (Fin k → Fin (n s)) ≃ Fin (n s ^ k) :=
      Fintype.equivFinOfCardEq (by simp)
    MME.TensorObj.Isomorphic (kronPow (coordTensor K n c) k)
      (coordTensor K (fun s => n s ^ k) fun idx =>
        ∏ r : Fin k, c (fun s => (ek s).symm (idx s) r)) := by
  induction k with
  | zero =>
    intro ek
    -- `kronPow X 0 = oneObj ≅ diagObj 1 ≅ coordTensor (fun _ => 1) (fun _ => 1)`!
    have h1 : MME.TensorObj.Isomorphic (MME.TensorObj.oneObj : MME.TensorObj K d)
        (MME.TensorObj.diagObj K d 1) :=
      Quotient.exact (by show (1 : MME.TensorQ K d) = (1 : ℕ); simp)
    refine h1.trans ((diagObj_eq_coordTensor h0d 1).trans ?_)
    have hfun : (fun idx : ∀ _ : Fin d, Fin 1 => if ∀ s t : Fin d, idx s = idx t then (1 : K) else 0) =
        fun _ => 1 := by
      funext idx; rw [if_pos fun s t => Subsingleton.elim _ _]
    have hpow0 : (fun s : Fin d => n s ^ 0) = fun _ => 1 := by funext s; simp
    have hprod0 : (fun idx : ∀ s : Fin d, Fin (n s ^ 0) =>
        ∏ r : Fin 0, c (fun s => (ek s).symm (idx s) r)) = fun _ => 1 := by
      funext idx; simp
    rw [hfun, hprod0]
    constructor
    · rw [coordTensor_restrict_iff]
      refine ⟨fun _ _ _ => 1, fun idx₁ => ?_⟩
      let idx₀ : ∀ s : Fin d, Fin (n s ^ 0) := fun s => ⟨0, by simp⟩
      rw [Finset.sum_eq_single idx₀]
      · simp
      · intro idx _ hne
        exfalso; apply hne; funext s; apply Fin.ext
        have h1 := (idx s).2; have hp : n s ^ 0 = 1 := pow_zero (n s); change (idx s).1 = 0; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [coordTensor_restrict_iff]
      refine ⟨fun _ _ _ => 1, fun idx₁ => ?_⟩
      let idx₀ : ∀ _ : Fin d, Fin 1 := fun _ => ⟨0, by omega⟩
      rw [Finset.sum_eq_single idx₀]
      · simp
      · intro idx _ hne
        exfalso; apply hne; funext s; exact Subsingleton.elim _ _
      · intro h; exact absurd (Finset.mem_univ _) h
  | succ k ih =>
    intro ek
    let ek' (s : Fin d) : (Fin k → Fin (n s)) ≃ Fin (n s ^ k) := Fintype.equivFinOfCardEq (by simp)
    have hstep : MME.TensorObj.Isomorphic (kronPow (coordTensor K n c) (k + 1))
        (MME.TensorObj.kron (coordTensor K (fun s => n s ^ k) fun idx =>
          ∏ r : Fin k, c (fun s => (ek' s).symm (idx s) r)) (coordTensor K n c)) :=
      MME.TensorQ.mul_respects_iso ih (MME.TensorObj.Isomorphic.refl _)
    refine hstep.trans ((coordTensor_kron_iso _ _).trans ?_)
    -- Bijection between `Fin (n s ^ k * n s)` and `Fin (n s ^ (k + 1))` preserving `Fin (k + 1)` tuples!
    let φ (s : Fin d) : Fin (n s ^ k * n s) ≃ Fin (n s ^ (k + 1)) :=
      finProdFinEquiv.symm.trans
        ((Equiv.prodCongr (ek' s).symm (Equiv.refl _)).trans
          ((Equiv.prodComm _ _).trans
            ((Fin.snocEquiv (fun _ : Fin (k + 1) => Fin (n s))).trans (ek s))))
    have hφ_prop : ∀ (s : Fin d) (a : Fin (n s ^ k * n s)),
        (∀ r : Fin k, (ek s).symm (φ s a) r.castSucc = (ek' s).symm (finProdFinEquiv.symm a).1 r) ∧
        (ek s).symm (φ s a) (Fin.last k) = (finProdFinEquiv.symm a).2 := by
      intro s a
      simp only [φ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
        Equiv.prodComm_apply, Fin.snocEquiv_apply]
      exact ⟨fun r => Fin.snoc_castSucc _ _ r, Fin.snoc_last _ _⟩
    constructor
    · rw [coordTensor_restrict_iff]
      refine ⟨fun s a b => if b = φ s a then 1 else 0, fun idx₁ => ?_⟩
      let idx₂ : ∀ s : Fin d, Fin (n s ^ (k + 1)) := fun s => φ s (idx₁ s)
      rw [Finset.sum_eq_single idx₂]
      · have hprod1 : (∏ s : Fin d, if idx₂ s = φ s (idx₁ s) then (1 : K) else 0) = 1 :=
          Finset.prod_eq_one fun s _ => by simp [idx₂]
        rw [hprod1, mul_one, Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun r _ => congrArg c (funext fun s => ((hφ_prop s (idx₁ s)).1 r).symm)
        · exact congrArg c (funext fun s => (hφ_prop s (idx₁ s)).2.symm)
      · intro idx _ hne
        have hex : ∃ s, idx s ≠ φ s (idx₁ s) := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨s, hs⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [coordTensor_restrict_iff]
      refine ⟨fun s a b => if a = φ s b then 1 else 0, fun idx₁ => ?_⟩
      let idx₂ : ∀ s : Fin d, Fin (n s ^ k * n s) := fun s => (φ s).symm (idx₁ s)
      rw [Finset.sum_eq_single idx₂]
      · have hprod1 : (∏ s : Fin d, if idx₁ s = φ s (idx₂ s) then (1 : K) else 0) = 1 :=
          Finset.prod_eq_one fun s _ => by simp [idx₂]
        rw [hprod1, mul_one, Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun r _ => by
            refine congrArg c (funext fun s => ?_)
            have := (hφ_prop s (idx₂ s)).1 r
            simpa [idx₂] using this
        · refine congrArg c (funext fun s => ?_)
          have := (hφ_prop s (idx₂ s)).2
          simpa [idx₂] using this
      · intro idx _ hne
        have hex : ∃ s, idx₁ s ≠ φ s (idx s) := by
          by_contra hall; push Not at hall
          exact hne (funext fun s => by simp [idx₂, hall s])
        obtain ⟨s, hs⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Zariski's lemma step: descend a coordinate matrix restriction over an arbitrary extension `L/K`
to a finite field extension `L'/K`. -/
private lemma field_ext_zariski_step {K L : Type} [Field K] [Field L] (σ : K →+* L)
    {d : ℕ} (h0d : 0 < d) {C : ℕ}
    (nX nY : Fin d → ℕ)
    (cX : (∀ s : Fin d, Fin (nX s)) → K) (cY : (∀ s : Fin d, Fin (nY s)) → K)
    (hrest : MME.TensorObj.Restrict (coordTensor L nX (σ ∘ cX))
      (MME.TensorObj.kron (MME.TensorObj.diagObj L d C) (coordTensor L nY (σ ∘ cY)))) :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra K L') (_ : Module.Finite K L')
      (M' : ∀ s : Fin d, Fin (nX s) → Fin C → Fin (nY s) → L'),
      ∀ idxX : ∀ s : Fin d, Fin (nX s),
        algebraMap K L' (cX idxX) = ∑ q : Fin C, ∑ idxY : ∀ s : Fin d, Fin (nY s),
          algebraMap K L' (cY idxY) * ∏ s : Fin d, M' s (idxX s) q (idxY s) := by
  have hdiag_kron := MME.TensorObj.Isomorphic.trans
    (MME.TensorQ.mul_respects_iso (diagObj_eq_coordTensor (K := L) h0d C) (MME.TensorObj.Isomorphic.refl _))
    (coordTensor_kron_iso (K := L)
      (fun idx : ∀ _ : Fin d, Fin C => if ∀ s t : Fin d, idx s = idx t then 1 else 0) (σ ∘ cY))
  have hrest' := MME.TensorObj.Restrict.trans hrest hdiag_kron.1
  rw [coordTensor_restrict_iff] at hrest'
  obtain ⟨Mraw, hMraw⟩ := hrest'
  let M : ∀ s : Fin d, Fin (nX s) → Fin C → Fin (nY s) → L := fun s i q j =>
    Mraw s i (finProdFinEquiv (q, j))
  have hcoordL : ∀ idxX : ∀ s : Fin d, Fin (nX s),
      σ (cX idxX) = ∑ q : Fin C, ∑ idxY : ∀ s : Fin d, Fin (nY s),
        σ (cY idxY) * ∏ s : Fin d, M s (idxX s) q (idxY s) := by
    intro idxX
    have h1 := hMraw idxX
    simp only [Function.comp_apply] at h1
    rw [h1]
    let ePair : (∀ s : Fin d, Fin C) × (∀ s : Fin d, Fin (nY s)) ≃
        (∀ s : Fin d, Fin (C * nY s)) :=
      (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => finProdFinEquiv)
    rw [← Equiv.sum_comp ePair, Fintype.sum_prod_type]
    have hdiag_sum : ∀ f : (∀ _ : Fin d, Fin C) → L,
        (∑ qv : ∀ _ : Fin d, Fin C,
          (if ∀ s t : Fin d, qv s = qv t then (1 : L) else 0) * f qv) =
        ∑ q : Fin C, f (fun _ => q) := by
      intro f
      let constEmb : Fin C ↪ (∀ _ : Fin d, Fin C) :=
        ⟨fun q _ => q, fun q₁ q₂ h => by exact congrFun h ⟨0, h0d⟩⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map constEmb))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun q _ => ?_
        change (if ∀ s t : Fin d, q = q then (1 : L) else 0) * f (fun _ => q) = f (fun _ => q)
        rw [if_pos (fun _ _ => rfl), one_mul]
      · intro qv _ hnot
        have hnotall : ¬ ∀ s t : Fin d, qv s = qv t := by
          intro hall; apply hnot
          rw [Finset.mem_map]
          exact ⟨qv ⟨0, h0d⟩, Finset.mem_univ _, funext fun s => (hall ⟨0, h0d⟩ s)⟩
        rw [if_neg hnotall, zero_mul]
    have hrew : (∑ x : ∀ _ : Fin d, Fin C, ∑ y : ∀ s : Fin d, Fin (nY s),
        (if ∀ s t : Fin d, (finProdFinEquiv.symm (ePair (x, y) s)).1 =
            (finProdFinEquiv.symm (ePair (x, y) t)).1 then (1 : L) else 0) *
          σ (cY fun s => (finProdFinEquiv.symm (ePair (x, y) s)).2) *
          ∏ s : Fin d, Mraw s (idxX s) (ePair (x, y) s)) =
        ∑ x : ∀ _ : Fin d, Fin C,
          (if ∀ s t : Fin d, x s = x t then (1 : L) else 0) *
          ∑ y : ∀ s : Fin d, Fin (nY s),
            σ (cY y) * ∏ s : Fin d, M s (idxX s) (x s) (y s) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have he : ∀ s : Fin d, ePair (x, y) s = finProdFinEquiv (x s, y s) := fun _ => rfl
      simp only [he, Equiv.symm_apply_apply, M, mul_assoc]
    rw [hrew, hdiag_sum]
  let _ : Algebra K L := σ.toAlgebra
  have hσ_alg : ∀ a : K, algebraMap K L a = σ a := fun _ => rfl
  let entries : Finset L :=
    Finset.univ.image (fun t : Σ s : Fin d, Fin (nX s) × Fin C × Fin (nY s) =>
      M t.1 t.2.1 t.2.2.1 t.2.2.2)
  let A : Subalgebra K L := Algebra.adjoin K (entries : Set L)
  have hA_ft : Algebra.FiniteType K A :=
    Algebra.FiniteType.adjoin_of_finite (Finset.finite_toSet entries)
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal A
  let _ : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let L' : Type := A ⧸ 𝔪
  have hL'_ft : Algebra.FiniteType K L' := by
    have : Algebra.FiniteType K A := hA_ft
    exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K 𝔪)
      (by exact Ideal.Quotient.mk_surjective)
  have hL'_fin : Module.Finite K L' := finite_of_finite_type_of_isJacobsonRing K L'
  let ρ : A →ₐ[K] L' := Ideal.Quotient.mkₐ K 𝔪
  let M' : ∀ s : Fin d, Fin (nX s) → Fin C → Fin (nY s) → L' := fun s i q j =>
    ρ ⟨M s i q j, Algebra.subset_adjoin (Finset.mem_image.mpr ⟨⟨s, i, q, j⟩, Finset.mem_univ _, rfl⟩)⟩
  refine ⟨L', inferInstance, inferInstance, hL'_fin, M', fun idxX => ?_⟩
  have hA_eq : (algebraMap K A (cX idxX)) =
      ∑ q : Fin C, ∑ idxY : ∀ s : Fin d, Fin (nY s),
        algebraMap K A (cY idxY) *
        ∏ s : Fin d, (⟨M s (idxX s) q (idxY s),
          Algebra.subset_adjoin (Finset.mem_image.mpr
            ⟨⟨s, idxX s, q, idxY s⟩, Finset.mem_univ _, rfl⟩)⟩ : A) := by
    apply Subtype.ext
    change (algebraMap K A (cX idxX) : L) =
      A.val (∑ q : Fin C, ∑ idxY : ∀ s : Fin d, Fin (nY s),
        algebraMap K A (cY idxY) *
        ∏ s : Fin d, (⟨M s (idxX s) q (idxY s),
          Algebra.subset_adjoin (Finset.mem_image.mpr
            ⟨⟨s, idxX s, q, idxY s⟩, Finset.mem_univ _, rfl⟩)⟩ : A))
    simpa [map_sum, map_mul, map_prod, hσ_alg] using hcoordL idxX
  have hmap := congrArg ρ hA_eq
  simpa [map_sum, map_mul, map_prod, M', ρ] using hmap

/-- Helper: finite-basis expansion of a `d`-fold product over a finite extension `L'/K`. -/
private lemma prod_finBasis_expand {K L' : Type} [Field K] [Field L'] [Algebra K L']
    {d e : ℕ} (b : Module.Basis (Fin e) K L') (v : Fin d → L') :
    (∏ s : Fin d, v s) =
      ∑ α : Fin d → Fin e, (∏ s : Fin d, b.repr (v s) (α s)) • (∏ s : Fin d, b (α s)) := by
  have hprod_smul : ∀ (S : Finset (Fin d)) (a : Fin d → K) (w : Fin d → L'),
      (∏ i ∈ S, a i • w i) = (∏ i ∈ S, a i) • (∏ i ∈ S, w i) := fun S a w => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert x S hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.prod_insert hx, ih, smul_mul_smul_comm]
  have h1 : (∏ s : Fin d, v s) = ∏ s : Fin d, ∑ α : Fin e, b.repr (v s) α • b α :=
    Finset.prod_congr rfl fun s _ => (b.sum_repr (v s)).symm
  rw [h1, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun α _ => hprod_smul Finset.univ _ _

/-- Finite-extension descent via Zariski's lemma: if `coordTensor L nX (σ ∘ cX) ≤_L C · coordTensor L nY (σ ∘ cY)`
for a field hom `σ : K →+* L`, then there exists `e ≥ 1` such that for every `k ≥ 1`,
`kronPow X k ≤_K (e^d * C^k) · kronPow Y k` over `K`. -/
private lemma field_ext_descent {K L : Type} [Field K] [Field L] (σ : K →+* L)
    {d : ℕ} (h0d : 0 < d) {C : ℕ} (_hC : 0 < C)
    (nX nY : Fin d → ℕ)
    (cX : (∀ s : Fin d, Fin (nX s)) → K) (cY : (∀ s : Fin d, Fin (nY s)) → K)
    (hrest : MME.TensorObj.Restrict (coordTensor L nX (σ ∘ cX))
      (MME.TensorObj.kron (MME.TensorObj.diagObj L d C) (coordTensor L nY (σ ∘ cY)))) :
    ∃ e : ℕ, 0 < e ∧ ∀ k : ℕ, 1 ≤ k →
      MME.TensorObj.Restrict (kronPow (coordTensor K nX cX) k)
        (MME.TensorObj.kron (MME.TensorObj.diagObj K d (e ^ d * C ^ k))
          (kronPow (coordTensor K nY cY) k)) := by
  obtain ⟨L', _, _, _, M', hcoordL'⟩ := field_ext_zariski_step σ h0d nX nY cX cY hrest
  let e : ℕ := Module.finrank K L'
  have he_pos : 0 < e := Module.finrank_pos
  let b : Module.Basis (Fin e) K L' := Module.finBasis K L'
  have h1_ne : (1 : L') ≠ 0 := one_ne_zero
  have hrepr_ne : b.repr 1 ≠ 0 := fun h => h1_ne (by
    have := b.sum_repr 1; rw [h] at this; simpa using this.symm)
  obtain ⟨α₀, hα₀⟩ := Finsupp.ne_iff.mp hrepr_ne
  rw [Finsupp.coe_zero, Pi.zero_apply] at hα₀
  let π : L' →ₗ[K] K := (b.repr 1 α₀)⁻¹ • b.coord α₀
  have hπ1 : π 1 = 1 := by
    simp only [π, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, inv_mul_cancel₀ hα₀]
  refine ⟨e, he_pos, fun k _ => ?_⟩
  let ekX (s : Fin d) : (Fin k → Fin (nX s)) ≃ Fin (nX s ^ k) := Fintype.equivFinOfCardEq (by simp)
  let ekY (s : Fin d) : (Fin k → Fin (nY s)) ≃ Fin (nY s ^ k) := Fintype.equivFinOfCardEq (by simp)
  let ekC : (Fin k → Fin C) ≃ Fin (C ^ k) := Fintype.equivFinOfCardEq (by simp)
  let cXk (idxX : ∀ s : Fin d, Fin (nX s ^ k)) : K :=
    ∏ r : Fin k, cX (fun s => (ekX s).symm (idxX s) r)
  let cYk (idxY : ∀ s : Fin d, Fin (nY s ^ k)) : K :=
    ∏ r : Fin k, cY (fun s => (ekY s).symm (idxY s) r)
  let Mk (s : Fin d) (i : Fin (nX s ^ k)) (q : Fin (C ^ k)) (j : Fin (nY s ^ k)) : L' :=
    ∏ r : Fin k, M' s ((ekX s).symm i r) (ekC.symm q r) ((ekY s).symm j r)
  have hcoordL'_k : ∀ idxX : ∀ s : Fin d, Fin (nX s ^ k),
      algebraMap K L' (cXk idxX) = ∑ q : Fin (C ^ k), ∑ idxY : ∀ s : Fin d, Fin (nY s ^ k),
        algebraMap K L' (cYk idxY) * ∏ s : Fin d, Mk s (idxX s) q (idxY s) := by
    intro idxX
    simp only [cXk, map_prod]
    have hprod_eq : (∏ r : Fin k, algebraMap K L' (cX fun s => (ekX s).symm (idxX s) r)) =
        ∏ r : Fin k, ∑ pq : Fin C × (∀ s : Fin d, Fin (nY s)),
          algebraMap K L' (cY pq.2) * ∏ s : Fin d, M' s ((ekX s).symm (idxX s) r) pq.1 (pq.2 s) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [hcoordL' (fun s => (ekX s).symm (idxX s) r), Fintype.sum_prod_type]
    rw [hprod_eq, Fintype.prod_sum]
    let eAll : (Fin k → Fin C × (∀ s : Fin d, Fin (nY s))) ≃
        Fin (C ^ k) × (∀ s : Fin d, Fin (nY s ^ k)) :=
      { toFun := fun f => (ekC (fun r => (f r).1), fun s => ekY s (fun r => (f r).2 s))
        invFun := fun p r => (ekC.symm p.1 r, fun s => (ekY s).symm (p.2 s) r)
        left_inv := fun f => funext fun r => Prod.ext (by simp) (funext fun s => by simp)
        right_inv := fun p => Prod.ext (by simp) (funext fun s => by simp) }
    rw [← Equiv.sum_comp eAll.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun idxY _ => ?_
    simp only [eAll, Equiv.coe_fn_symm_mk, cYk, Mk, map_prod, Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_comm
  let s₀ : Fin d := ⟨0, h0d⟩
  let eDiag : (Fin d → Fin e) × Fin (C ^ k) ≃ Fin (e ^ d * C ^ k) :=
    Fintype.equivFinOfCardEq (by simp)
  let mK (s : Fin d) (i : Fin (nX s ^ k)) (p : Fin (e ^ d * C ^ k)) (j : Fin (nY s ^ k)) : K :=
    let α := (eDiag.symm p).1
    let q := (eDiag.symm p).2
    if s = s₀ then
      π (∏ t : Fin d, b (α t)) * b.repr (Mk s i q j) (α s)
    else
      b.repr (Mk s i q j) (α s)
  have hcoordK : ∀ idxX : ∀ s : Fin d, Fin (nX s ^ k),
      cXk idxX = ∑ p : Fin (e ^ d * C ^ k), ∑ idxY : ∀ s : Fin d, Fin (nY s ^ k),
        cYk idxY * ∏ s : Fin d, mK s (idxX s) p (idxY s) := by
    intro idxX
    have hL : cXk idxX = π (algebraMap K L' (cXk idxX)) := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hπ1, smul_eq_mul, mul_one]
    rw [hL, hcoordL'_k idxX, map_sum, ← Equiv.sum_comp eDiag, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun idxY _ => ?_
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, smul_eq_mul,
      ← Finset.mul_sum]
    congr 1
    rw [prod_finBasis_expand b (fun s => Mk s (idxX s) q (idxY s)), map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, smul_eq_mul]
    simp only [mK, Equiv.symm_apply_apply]
    symm
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀), if_pos rfl]
    have hrest_s : (∏ s ∈ Finset.univ.erase s₀,
        if s = s₀ then π (∏ t : Fin d, b (α t)) * b.repr (Mk s (idxX s) q (idxY s)) (α s)
        else b.repr (Mk s (idxX s) q (idxY s)) (α s)) =
        ∏ s ∈ Finset.univ.erase s₀, b.repr (Mk s (idxX s) q (idxY s)) (α s) :=
      Finset.prod_congr rfl fun s hs => if_neg (Finset.ne_of_mem_erase hs)
    rw [hrest_s, ← Finset.mul_prod_erase Finset.univ
      (fun s => b.repr (Mk s (idxX s) q (idxY s)) (α s)) (Finset.mem_univ s₀)]
    ring
  -- Package `hcoordK` back into `MME.TensorObj.Restrict`!
  have hXiso := coordTensor_kronPow_iso (K := K) h0d nX cX k
  have hYiso := coordTensor_kronPow_iso (K := K) h0d nY cY k
  have hD_iso := diagObj_eq_coordTensor (K := K) h0d (e ^ d * C ^ k)
  have hDK_iso := (MME.TensorQ.mul_respects_iso hD_iso hYiso).trans
    (coordTensor_kron_iso (K := K) _ _)
  refine MME.TensorObj.Restrict.trans hXiso.1
    (MME.TensorObj.Restrict.trans ?_ hDK_iso.2)
  rw [coordTensor_restrict_iff]
  refine ⟨fun s i r => mK s i (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2, fun idxX => ?_⟩
  change cXk idxX = ∑ idx₂ : ∀ s : Fin d, Fin (e ^ d * C ^ k * nY s ^ k),
    ((if ∀ s t : Fin d, (finProdFinEquiv.symm (idx₂ s)).1 = (finProdFinEquiv.symm (idx₂ t)).1
        then (1 : K) else 0) *
      cYk (fun s => (finProdFinEquiv.symm (idx₂ s)).2)) *
    ∏ s : Fin d, mK s (idxX s) (finProdFinEquiv.symm (idx₂ s)).1 (finProdFinEquiv.symm (idx₂ s)).2
  rw [hcoordK idxX]
  let ePair : (∀ _ : Fin d, Fin (e ^ d * C ^ k)) × (∀ s : Fin d, Fin (nY s ^ k)) ≃
      (∀ s : Fin d, Fin (e ^ d * C ^ k * nY s ^ k)) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => finProdFinEquiv)
  rw [← Equiv.sum_comp ePair, Fintype.sum_prod_type]
  have hdiag_sum : ∀ f : (∀ _ : Fin d, Fin (e ^ d * C ^ k)) → K,
      (∑ pv : ∀ _ : Fin d, Fin (e ^ d * C ^ k),
        (if ∀ s t : Fin d, pv s = pv t then (1 : K) else 0) * f pv) =
      ∑ p : Fin (e ^ d * C ^ k), f (fun _ => p) := by
    intro f
    let constEmb : Fin (e ^ d * C ^ k) ↪ (∀ _ : Fin d, Fin (e ^ d * C ^ k)) :=
      ⟨fun p _ => p, fun p₁ p₂ h => congrFun h s₀⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map constEmb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun p _ => ?_
      change (if ∀ s t : Fin d, p = p then (1 : K) else 0) * f (fun _ => p) = f (fun _ => p)
      rw [if_pos (fun _ _ => rfl), one_mul]
    · intro pv _ hnot
      have hnotall : ¬ ∀ s t : Fin d, pv s = pv t := by
        intro hall; apply hnot; rw [Finset.mem_map]
        exact ⟨pv s₀, Finset.mem_univ _, funext fun s => hall s₀ s⟩
      rw [if_neg hnotall, zero_mul]
  symm
  have hrew : (∑ x : ∀ _ : Fin d, Fin (e ^ d * C ^ k), ∑ y : ∀ s : Fin d, Fin (nY s ^ k),
      (if ∀ s t : Fin d, (finProdFinEquiv.symm (ePair (x, y) s)).1 =
          (finProdFinEquiv.symm (ePair (x, y) t)).1 then (1 : K) else 0) *
        cYk (fun s => (finProdFinEquiv.symm (ePair (x, y) s)).2) *
        ∏ s : Fin d, mK s (idxX s) (finProdFinEquiv.symm (ePair (x, y) s)).1
          (finProdFinEquiv.symm (ePair (x, y) s)).2) =
      ∑ x : ∀ _ : Fin d, Fin (e ^ d * C ^ k),
        (if ∀ s t : Fin d, x s = x t then (1 : K) else 0) *
        ∑ y : ∀ s : Fin d, Fin (nY s ^ k),
          cYk y * ∏ s : Fin d, mK s (idxX s) (x s) (y s) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have he : ∀ s : Fin d, ePair (x, y) s = finProdFinEquiv (x s, y s) := fun _ => rfl
    simp only [he, Equiv.symm_apply_apply, mul_assoc]
  rw [hrew, hdiag_sum]

/-- Part (3): Field extension preservation (Lemma 1.3(2)). -/
private lemma price_field_extension (K L : Type) [Field K] [Field L] (σ : K →+* L)
    {d : ℕ} (hd : 1 < d) (P : Price K d hd) :
    ∃ P_L : Price L d hd, P_L.scale = P.scale ∧
      ∀ (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K),
        (coordTensor K n c).t ≠ 0 →
        P_L.eval (coordTensor L n (σ ∘ c)) = P.eval (coordTensor K n c) := by
  have h0d : 0 < d := by omega
  cases P with
  | none =>
    exact ⟨none, rfl, fun _ _ _ => rfl⟩
  | some H =>
    let φ₀ := H.point
    -- Build the base-change monotone ring hom `extQ : TensorQ K d →+* TensorQ L d` via `coordTensor`!
    let extObj (X : MME.TensorObj K d) : MME.TensorObj L d :=
      let n := Classical.choose (exists_iso_coordTensor X)
      let c := Classical.choose (Classical.choose_spec (exists_iso_coordTensor X))
      coordTensor L n (σ ∘ c)
    have hext_restrict : ∀ {X Y : MME.TensorObj K d}, MME.TensorObj.Restrict X Y →
        MME.TensorObj.Restrict (extObj X) (extObj Y) := by
      intro X Y hXY
      have hX := Classical.choose_spec (Classical.choose_spec (exists_iso_coordTensor X))
      have hY := Classical.choose_spec (Classical.choose_spec (exists_iso_coordTensor Y))
      exact coordTensor_baseChange_restrict σ
        (MME.TensorObj.Restrict.trans hX.2 (MME.TensorObj.Restrict.trans hXY hY.1))
    have hext_iso : ∀ {X Y : MME.TensorObj K d}, MME.TensorObj.Isomorphic X Y →
        MME.TensorObj.Isomorphic (extObj X) (extObj Y) :=
      fun h => ⟨hext_restrict h.1, hext_restrict h.2⟩
    have hext_coord : ∀ (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K),
        MME.TensorObj.Isomorphic (extObj (coordTensor K n c)) (coordTensor L n (σ ∘ c)) := by
      intro n c
      have hX := Classical.choose_spec (Classical.choose_spec (exists_iso_coordTensor (coordTensor K n c)))
      exact ⟨coordTensor_baseChange_restrict σ hX.2, coordTensor_baseChange_restrict σ hX.1⟩
    let extQFun : MME.TensorQ K d → MME.TensorQ L d :=
      Quotient.lift (fun X => MME.TensorQ.toQ (extObj X)) (fun _ _ h => Quotient.sound (hext_iso h))
    have hextQ_mono : ∀ {x y : MME.TensorQ K d}, (MME.TensorQ.tensorStrassen K d hd).le x y →
        (MME.TensorQ.tensorStrassen L d hd).le (extQFun x) (extQFun y) := by
      intro x y hxy
      induction x using Quotient.inductionOn with | _ X =>
      induction y using Quotient.inductionOn with | _ Y =>
      exact hext_restrict hxy
    have hextQ_coord : ∀ (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K),
        extQFun (MME.TensorQ.toQ (coordTensor K n c)) = MME.TensorQ.toQ (coordTensor L n (σ ∘ c)) :=
      fun n c => Quotient.sound (hext_coord n c)
    have hextQ_zero : extQFun 0 = 0 := by
      have h0 : MME.TensorObj.Isomorphic (MME.TensorObj.zeroObj : MME.TensorObj K d)
          (coordTensor K (fun _ : Fin d => 1) (fun _ => (0 : K))) := by
        have ht : (coordTensor K (fun _ : Fin d => 1) (fun _ => (0 : K))).t = 0 := by
          apply coordTensor_ext_t; intro idx; rw [tprod_basis_coord]
          show (0 : K) = (constantBaseRingEquiv (Fin d) K)
            (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (0 : PiTensorProduct K (finSpace K fun _ => 1)))
          rw [map_zero, map_zero]
        exact Quotient.exact (toQ_eq_zero_of_t_eq_zero hd ht).symm
      have h0L : (coordTensor L (fun _ : Fin d => 1) (σ ∘ fun _ => (0 : K))).t = 0 := by
        apply coordTensor_ext_t; intro idx; rw [tprod_basis_coord]
        show σ 0 = (constantBaseRingEquiv (Fin d) L)
          (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (0 : PiTensorProduct L (finSpace L fun _ => 1)))
        rw [map_zero, map_zero, map_zero]
      calc extQFun 0 = extQFun (MME.TensorQ.toQ (coordTensor K (fun _ : Fin d => 1) (fun _ => 0))) :=
              congrArg extQFun (Quotient.sound h0)
        _ = MME.TensorQ.toQ (coordTensor L (fun _ : Fin d => 1) (σ ∘ fun _ => 0)) := hextQ_coord _ _
        _ = 0 := toQ_eq_zero_of_t_eq_zero hd h0L
    have hextQ_one : extQFun 1 = 1 := by
      have h1K := (Quotient.exact (by show (1 : MME.TensorQ K d) = (1 : ℕ); simp) :
        MME.TensorObj.Isomorphic MME.TensorObj.oneObj (MME.TensorObj.diagObj K d 1)).trans
        (diagObj_eq_coordTensor h0d 1)
      have h1L := (Quotient.exact (by show (1 : MME.TensorQ L d) = (1 : ℕ); simp) :
        MME.TensorObj.Isomorphic MME.TensorObj.oneObj (MME.TensorObj.diagObj L d 1)).trans
        (diagObj_eq_coordTensor h0d 1)
      have hσ1 : (σ ∘ fun idx : ∀ _ : Fin d, Fin 1 => if ∀ s t : Fin d, idx s = idx t then (1 : K) else 0) =
          fun idx : ∀ _ : Fin d, Fin 1 => if ∀ s t : Fin d, idx s = idx t then (1 : L) else 0 := by
        funext idx; simp only [Function.comp_apply]; split_ifs <;> simp
      calc extQFun 1 = extQFun (MME.TensorQ.toQ (coordTensor K _ _)) := congrArg extQFun (Quotient.sound h1K)
        _ = MME.TensorQ.toQ (coordTensor L _ (σ ∘ _)) := hextQ_coord _ _
        _ = MME.TensorQ.toQ (coordTensor L _ _) := by rw [hσ1]
        _ = 1 := Quotient.sound h1L.symm
    have hextQ_mul : ∀ x y : MME.TensorQ K d, extQFun (x * y) = extQFun x * extQFun y := by
      intro x y
      induction x using Quotient.inductionOn with | _ X =>
      induction y using Quotient.inductionOn with | _ Y =>
      obtain ⟨n₁, c₁, hX⟩ := exists_iso_coordTensor X
      obtain ⟨n₂, c₂, hY⟩ := exists_iso_coordTensor Y
      have hx : MME.TensorQ.toQ X = MME.TensorQ.toQ (coordTensor K n₁ c₁) := Quotient.sound hX
      have hy : MME.TensorQ.toQ Y = MME.TensorQ.toQ (coordTensor K n₂ c₂) := Quotient.sound hY
      change extQFun (MME.TensorQ.toQ X * MME.TensorQ.toQ Y) =
        extQFun (MME.TensorQ.toQ X) * extQFun (MME.TensorQ.toQ Y)
      have hkm : MME.TensorQ.toQ (MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂)) =
          MME.TensorQ.toQ (coordTensor K (fun s => n₁ s * n₂ s) fun idx =>
            c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
            c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)) :=
        Quotient.sound (coordTensor_kron_iso c₁ c₂)
      have hlm : MME.TensorQ.toQ (MME.TensorObj.kron (coordTensor L n₁ (σ ∘ c₁)) (coordTensor L n₂ (σ ∘ c₂))) =
          MME.TensorQ.toQ (coordTensor L (fun s => n₁ s * n₂ s) fun idx =>
            (σ ∘ c₁) (fun s => (finProdFinEquiv.symm (idx s)).1) *
            (σ ∘ c₂) (fun s => (finProdFinEquiv.symm (idx s)).2)) :=
        Quotient.sound (coordTensor_kron_iso (σ ∘ c₁) (σ ∘ c₂))
      rw [hx, hy, MME.TensorQ.toQ_mul, hextQ_coord, hextQ_coord, hkm, hextQ_coord,
        MME.TensorQ.toQ_mul, hlm]
      congr 2; funext idx; simp [Function.comp_apply, map_mul]
    have hextQ_add : ∀ x y : MME.TensorQ K d, extQFun (x + y) = extQFun x + extQFun y := by
      intro x y
      induction x using Quotient.inductionOn with | _ X =>
      induction y using Quotient.inductionOn with | _ Y =>
      obtain ⟨n₁, c₁, hX⟩ := exists_iso_coordTensor X
      obtain ⟨n₂, c₂, hY⟩ := exists_iso_coordTensor Y
      have hx : MME.TensorQ.toQ X = MME.TensorQ.toQ (coordTensor K n₁ c₁) := Quotient.sound hX
      have hy : MME.TensorQ.toQ Y = MME.TensorQ.toQ (coordTensor K n₂ c₂) := Quotient.sound hY
      change extQFun (MME.TensorQ.toQ X + MME.TensorQ.toQ Y) =
        extQFun (MME.TensorQ.toQ X) + extQFun (MME.TensorQ.toQ Y)
      have hka : MME.TensorQ.toQ (MME.TensorObj.add (coordTensor K n₁ c₁) (coordTensor K n₂ c₂)) =
          MME.TensorQ.toQ (coordTensor K (fun s => n₁ s + n₂ s) fun idx =>
            if h1 : ∀ s : Fin d, (idx s).1 < n₁ s then c₁ (fun s => ⟨(idx s).1, h1 s⟩)
            else if h2 : ∀ s : Fin d, n₁ s ≤ (idx s).1 then
              c₂ (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩)
            else 0) :=
        Quotient.sound (coordTensor_add_iso h0d c₁ c₂)
      have hla : MME.TensorQ.toQ (MME.TensorObj.add (coordTensor L n₁ (σ ∘ c₁)) (coordTensor L n₂ (σ ∘ c₂))) =
          MME.TensorQ.toQ (coordTensor L (fun s => n₁ s + n₂ s) fun idx =>
            if h1 : ∀ s : Fin d, (idx s).1 < n₁ s then (σ ∘ c₁) (fun s => ⟨(idx s).1, h1 s⟩)
            else if h2 : ∀ s : Fin d, n₁ s ≤ (idx s).1 then
              (σ ∘ c₂) (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩)
            else 0) :=
        Quotient.sound (coordTensor_add_iso h0d (σ ∘ c₁) (σ ∘ c₂))
      rw [hx, hy, MME.TensorQ.toQ_add, hextQ_coord, hextQ_coord, hka, hextQ_coord,
        MME.TensorQ.toQ_add, hla]
      congr 2; funext idx; simp only [Function.comp_apply]
      split_ifs <;> simp
    let extQ : MME.TensorQ K d →+* MME.TensorQ L d :=
      { toFun := extQFun, map_one' := hextQ_one, map_mul' := hextQ_mul,
        map_zero' := hextQ_zero, map_add' := hextQ_add }
    -- Continuous restriction map on spectra: `res ψ := ψ ∘ extQ`.
    let res : MME.AsymptoticSpectrumPoint (MME.TensorQ L d) (MME.TensorQ.tensorStrassen L d hd) →
        MME.AsymptoticSpectrumPoint (MME.TensorQ K d) (MME.TensorQ.tensorStrassen K d hd) :=
      fun ψ =>
        { toRingHom := ψ.toRingHom.comp extQ
          monotone' := fun h => ψ.monotone' (hextQ_mono h) }
    have hres_cont : Continuous res := by
      rw [continuous_induced_rng]
      apply continuous_pi; intro x
      exact MME.AsymptoticSpectrumPoint.continuous_eval (extQ x)
    -- Show `φ₀ ∈ Set.range res`!
    have hmem : φ₀ ∈ Set.range res := by
      by_contra hnot
      -- Compact image `K_img := Set.range res` is nonempty and misses `φ₀`.
      have hK_compact : IsCompact (Set.range res) := isCompact_range hres_cont
      have hK_nonempty : (Set.range res).Nonempty := by
        obtain ⟨ψ⟩ := MME.mme_spectrum_nonempty (MME.TensorQ.tensorStrassen L d hd)
        exact ⟨res ψ, ψ, rfl⟩
      -- For every `ψ ∈ Set.range res`, find nonzero `A, B : TensorQ K d` with `ψ A < ψ B` and `φ₀ B < φ₀ A`.
      have hsep : ∀ ψ ∈ Set.range res, ∃ A B : MME.TensorQ K d,
          A ≠ 0 ∧ B ≠ 0 ∧ ψ A < ψ B ∧ φ₀ B < φ₀ A := by
        intro ψ hψ
        have hne : ψ ≠ φ₀ := fun h => hnot (h ▸ hψ)
        have hex : ∃ z : MME.TensorQ K d, ψ z ≠ φ₀ z := by
          by_contra hall; push Not at hall; exact hne (MME.AsymptoticSpectrumPoint.ext _ _ hall)
        obtain ⟨z, hz⟩ := hex
        have hz0 : z ≠ 0 := fun h => hz (by rw [h, map_zero, map_zero])
        have hψz_pos : 0 < ψ z := by
          have h1 := ((MME.TensorQ.tensorStrassen K d hd).lower_archimedean z).resolve_left hz0
          have hge : (1 : ℝ) ≤ ψ z := (map_one ψ.toRingHom) ▸ ψ.monotone' h1
          linarith
        have hφz_pos : 0 < φ₀ z := by
          have h1 := ((MME.TensorQ.tensorStrassen K d hd).lower_archimedean z).resolve_left hz0
          have hge : (1 : ℝ) ≤ φ₀ z := (map_one φ₀.toRingHom) ▸ φ₀.monotone' h1
          linarith
        rcases lt_or_gt_of_ne hz with hlt | hgt
        · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
          have hq_pos : 0 < (q : ℝ) := lt_trans hψz_pos hq1
          have hnum_pos : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hq_pos)
          let pN : ℕ := q.den
          let qN : ℕ := q.num.toNat
          have hpN : 0 < pN := q.pos
          have hpN_r : (0 : ℝ) < (pN : ℝ) := by exact_mod_cast hpN
          have hqN : 0 < qN := by omega
          have hq_eq : (q : ℝ) = (qN : ℝ) / (pN : ℝ) := by
            rw [Rat.cast_def]; congr 1; exact_mod_cast (Int.toNat_of_nonneg (le_of_lt hnum_pos)).symm
          rw [hq_eq, lt_div_iff₀ hpN_r] at hq1
          rw [hq_eq, div_lt_iff₀ hpN_r] at hq2
          refine ⟨(pN : MME.TensorQ K d) * z, (qN : MME.TensorQ K d), ?_, ?_, ?_, ?_⟩
          · intro h0; have := congrArg φ₀ h0; simp only [map_zero, map_mul, map_natCast] at this
            nlinarith
          · intro h0; have := congrArg φ₀ h0; simp only [map_zero, map_natCast] at this
            have hq_r : (0 : ℝ) < (qN : ℝ) := by exact_mod_cast hqN
            linarith
          · simp only [map_mul, map_natCast]; linarith
          · simp only [map_mul, map_natCast]; linarith
        · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
          have hq_pos : 0 < (q : ℝ) := lt_trans hφz_pos hq1
          have hnum_pos : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hq_pos)
          let pN : ℕ := q.den
          let qN : ℕ := q.num.toNat
          have hpN : 0 < pN := q.pos
          have hpN_r : (0 : ℝ) < (pN : ℝ) := by exact_mod_cast hpN
          have hqN : 0 < qN := by omega
          have hq_eq : (q : ℝ) = (qN : ℝ) / (pN : ℝ) := by
            rw [Rat.cast_def]; congr 1; exact_mod_cast (Int.toNat_of_nonneg (le_of_lt hnum_pos)).symm
          rw [hq_eq, lt_div_iff₀ hpN_r] at hq1
          rw [hq_eq, div_lt_iff₀ hpN_r] at hq2
          refine ⟨(qN : MME.TensorQ K d), (pN : MME.TensorQ K d) * z, ?_, ?_, ?_, ?_⟩
          · intro h0; have := congrArg φ₀ h0; simp only [map_zero, map_natCast] at this
            have hq_r : (0 : ℝ) < (qN : ℝ) := by exact_mod_cast hqN
            linarith
          · intro h0; have := congrArg φ₀ h0; simp only [map_zero, map_mul, map_natCast] at this
            nlinarith
          · simp only [map_mul, map_natCast]; linarith
          · simp only [map_mul, map_natCast]; linarith
      -- Extract finite open cover of compact `Set.range res`!
      let U : (MME.TensorQ K d × MME.TensorQ K d) →
          Set (MME.AsymptoticSpectrumPoint (MME.TensorQ K d) (MME.TensorQ.tensorStrassen K d hd)) :=
        fun ab => { ψ | ψ ab.1 < ψ ab.2 }
      let GoodPairs := { ab : MME.TensorQ K d × MME.TensorQ K d |
        ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ φ₀ ab.2 < φ₀ ab.1 }
      have hopen : ∀ ab ∈ GoodPairs, IsOpen (U ab) := fun ab _ =>
        isOpen_lt (MME.AsymptoticSpectrumPoint.continuous_eval ab.1)
          (MME.AsymptoticSpectrumPoint.continuous_eval ab.2)
      have hcov : Set.range res ⊆ ⋃ ab ∈ GoodPairs, U ab := by
        intro ψ hψ
        obtain ⟨A, B, hA, hB, hψAB, hφBA⟩ := hsep ψ hψ
        exact Set.mem_biUnion (x := (A, B)) ⟨hA, hB, hφBA⟩ hψAB
      obtain ⟨Fset, hFset_sub, hFset_fin, hFset_cov⟩ := hK_compact.elim_finite_subcover_image hopen hcov
      let Fpairs : Finset (MME.TensorQ K d × MME.TensorQ K d) := hFset_fin.toFinset
      have hFsub : ∀ ab ∈ Fpairs, ab ∈ GoodPairs := fun ab hab =>
        hFset_sub (hFset_fin.mem_toFinset.mp hab)
      have hFcov : Set.range res ⊆ ⋃ ab ∈ Fpairs, U ab := by
        intro ψ hψ
        have := hFset_cov hψ
        rw [Set.mem_iUnion₂] at this ⊢
        obtain ⟨ab, hab, hU⟩ := this
        exact ⟨ab, hFset_fin.mem_toFinset.mpr hab, hU⟩
      have hFne : Fpairs.Nonempty := by
        obtain ⟨ψ₀, hψ₀⟩ := hK_nonempty
        have := hFcov hψ₀
        rw [Set.mem_iUnion₂] at this
        obtain ⟨ab, hab, _⟩ := this
        exact ⟨ab, hab⟩
      -- Choose `M ≥ 1` so that `∑_{ab ∈ Fpairs} (φ₀ ab.2 / φ₀ ab.1)^M < 1`!
      have hratio_lt1 : ∀ ab ∈ Fpairs, φ₀ ab.2 / φ₀ ab.1 < 1 := by
        intro ab hab
        have hg := hFsub ab hab
        have h1 : 0 < φ₀ ab.1 := by
          have hge1 := ((MME.TensorQ.tensorStrassen K d hd).lower_archimedean ab.1).resolve_left hg.1
          have hge : (1 : ℝ) ≤ φ₀ ab.1 := (map_one φ₀.toRingHom) ▸ φ₀.monotone' hge1
          linarith
        exact (div_lt_one h1).mpr hg.2.2
      let ρ_max : ℝ := Fpairs.sup' hFne (fun ab => φ₀ ab.2 / φ₀ ab.1)
      have hρ_lt1 : ρ_max < 1 := (Finset.sup'_lt_iff hFne).mpr hratio_lt1
      have hρ_nonneg : 0 ≤ ρ_max := by
        obtain ⟨ab, hab⟩ := hFne
        exact le_trans (div_nonneg (MME.AsymptoticSpectrumPoint.nonneg φ₀ _)
          (MME.AsymptoticSpectrumPoint.nonneg φ₀ _)) (Finset.le_sup' (fun p => φ₀ p.2 / φ₀ p.1) hab)
      have htend_ρ := tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt1
      have hev_M : ∀ᶠ M : ℕ in atTop, (Fpairs.card : ℝ) * ρ_max ^ M < 1 := by
        have h1 := htend_ρ.const_mul (Fpairs.card : ℝ)
        rw [mul_zero] at h1
        exact h1.eventually (gt_mem_nhds zero_lt_one)
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev_M
      let M : ℕ := max M₀ 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hM_lt : (Fpairs.card : ℝ) * ρ_max ^ M < 1 := hM₀ M (le_max_left _ _)
      -- Form `X := ∏_{ab ∈ Fpairs} ab.1 ^ M` and `Y := ∑_{ab ∈ Fpairs} ab.2 ^ M * ∏_{p ∈ Fpairs.erase ab} p.1 ^ M`!
      let X : MME.TensorQ K d := ∏ ab ∈ Fpairs, ab.1 ^ M
      let Y : MME.TensorQ K d :=
        ∑ ab ∈ Fpairs, ab.2 ^ M * ∏ p ∈ Fpairs.erase ab, p.1 ^ M
      have hφX_pos : 0 < φ₀ X := by
        simp only [X, map_prod, map_pow]
        refine Finset.prod_pos fun ab hab => pow_pos ?_ M
        have h1 := ((MME.TensorQ.tensorStrassen K d hd).lower_archimedean ab.1).resolve_left (hFsub ab hab).1
        have hge : (1 : ℝ) ≤ φ₀ ab.1 := (map_one φ₀.toRingHom) ▸ φ₀.monotone' h1
        linarith
      have hφY_lt_X : φ₀ Y < φ₀ X := by
        have hY_eq : φ₀ Y = ∑ ab ∈ Fpairs, (φ₀ ab.2 / φ₀ ab.1) ^ M * φ₀ X := by
          simp only [Y, X, map_sum, map_mul, map_prod, map_pow]
          refine Finset.sum_congr rfl fun ab hab => ?_
          have hpos : 0 < φ₀ ab.1 := by
            have h1 := ((MME.TensorQ.tensorStrassen K d hd).lower_archimedean ab.1).resolve_left (hFsub ab hab).1
            have hge : (1 : ℝ) ≤ φ₀ ab.1 := (map_one φ₀.toRingHom) ▸ φ₀.monotone' h1
            linarith
          rw [← Finset.mul_prod_erase Fpairs (fun p => φ₀ p.1 ^ M) hab, div_pow]
          field_simp [ne_of_gt (pow_pos hpos M)]
        rw [hY_eq, ← Finset.sum_mul]
        have hsum_le : (∑ ab ∈ Fpairs, (φ₀ ab.2 / φ₀ ab.1) ^ M) ≤ (Fpairs.card : ℝ) * ρ_max ^ M := by
          calc _ ≤ ∑ _ab ∈ Fpairs, ρ_max ^ M := Finset.sum_le_sum fun ab hab =>
                pow_le_pow_left₀ (div_nonneg (MME.AsymptoticSpectrumPoint.nonneg φ₀ _)
                  (MME.AsymptoticSpectrumPoint.nonneg φ₀ _))
                  (Finset.le_sup' (fun p => φ₀ p.2 / φ₀ p.1) hab) M
            _ = (Fpairs.card : ℝ) * ρ_max ^ M := by simp
        nlinarith [hsum_le, hM_lt, hφX_pos]
      have hψ_lt : ∀ ψ : MME.AsymptoticSpectrumPoint (MME.TensorQ L d) (MME.TensorQ.tensorStrassen L d hd),
          ψ (extQ X) < ψ (extQ Y) := by
        intro ψ
        have hcovψ := hFcov ⟨ψ, rfl⟩
        rw [Set.mem_iUnion₂] at hcovψ
        obtain ⟨ab₀, hab₀, hlt₀⟩ := hcovψ
        change res ψ X < res ψ Y
        simp only [X, Y, map_sum, map_mul, map_prod, map_pow]
        have hterm₀ : (res ψ ab₀.1) ^ M * ∏ p ∈ Fpairs.erase ab₀, (res ψ p.1) ^ M <
            (res ψ ab₀.2) ^ M * ∏ p ∈ Fpairs.erase ab₀, (res ψ p.1) ^ M := by
          have hprod_pos : 0 < ∏ p ∈ Fpairs.erase ab₀, (res ψ p.1) ^ M := by
            refine Finset.prod_pos fun p hp => pow_pos ?_ M
            have h1 := ((MME.TensorQ.tensorStrassen K d hd).lower_archimedean p.1).resolve_left
              (hFsub p (Finset.mem_of_mem_erase hp)).1
            have hge : (1 : ℝ) ≤ res ψ p.1 := (map_one (res ψ).toRingHom) ▸ (res ψ).monotone' h1
            linarith
          have hpow_lt : (res ψ ab₀.1) ^ M < (res ψ ab₀.2) ^ M :=
            pow_lt_pow_left₀ hlt₀ (MME.AsymptoticSpectrumPoint.nonneg (res ψ) _) (Nat.ne_of_gt hM_pos)
          exact mul_lt_mul_of_pos_right hpow_lt hprod_pos
        rw [← Finset.mul_prod_erase Fpairs (fun p => (res ψ p.1) ^ M) hab₀]
        calc _ < (res ψ ab₀.2) ^ M * ∏ p ∈ Fpairs.erase ab₀, (res ψ p.1) ^ M := hterm₀
          _ ≤ ∑ ab ∈ Fpairs, (res ψ ab.2) ^ M * ∏ p ∈ Fpairs.erase ab, (res ψ p.1) ^ M :=
              Finset.single_le_sum (f := fun ab => (res ψ ab.2) ^ M * ∏ p ∈ Fpairs.erase ab, (res ψ p.1) ^ M)
                (fun ab _ => mul_nonneg (pow_nonneg (MME.AsymptoticSpectrumPoint.nonneg (res ψ) _) _)
                  (Finset.prod_nonneg fun p _ => pow_nonneg (MME.AsymptoticSpectrumPoint.nonneg (res ψ) _) _)) hab₀
      -- Invoke `SimpleOmega94.strict_comparison` over `L`!
      have hextX_ne : extQ X ≠ 0 := by
        intro h0
        obtain ⟨ψ⟩ := MME.mme_spectrum_nonempty (MME.TensorQ.tensorStrassen L d hd)
        have hpos : 0 < res ψ X := by
          simp only [X, map_prod, map_pow]
          refine Finset.prod_pos fun ab hab => pow_pos ?_ M
          have h1 := ((MME.TensorQ.tensorStrassen K d hd).lower_archimedean ab.1).resolve_left (hFsub ab hab).1
          have hge : (1 : ℝ) ≤ res ψ ab.1 := (map_one (res ψ).toRingHom) ▸ (res ψ).monotone' h1
          linarith
        have hzero : res ψ X = 0 := by change ψ (extQ X) = 0; rw [h0, map_zero]
        linarith
      have hextY_ne : extQ Y ≠ 0 := by
        intro h0
        obtain ⟨ψ⟩ := MME.mme_spectrum_nonempty (MME.TensorQ.tensorStrassen L d hd)
        have hlt := hψ_lt ψ
        rw [h0, map_zero] at hlt
        linarith [MME.AsymptoticSpectrumPoint.nonneg ψ (extQ X)]
      obtain ⟨C, hC_pos, hC_le⟩ := SimpleOmega94.strict_comparison
        (MME.TensorQ.tensorStrassen L d hd) (extQ X) (extQ Y) hextX_ne hextY_ne hψ_lt
      -- Pick `m ≥ 1` with `C * (φ₀ Y)^m < (φ₀ X)^m`!
      have hφY_nonneg : 0 ≤ φ₀ Y := MME.AsymptoticSpectrumPoint.nonneg φ₀ Y
      have hrat_tend := tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg hφY_nonneg (le_of_lt hφX_pos)) ((div_lt_one hφX_pos).mpr hφY_lt_X)
      have hev_m : ∀ᶠ m : ℕ in atTop, (C : ℝ) * (φ₀ Y / φ₀ X) ^ m < 1 := by
        have h1 := hrat_tend.const_mul (C : ℝ); rw [mul_zero] at h1
        exact h1.eventually (gt_mem_nhds zero_lt_one)
      obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev_m
      let m : ℕ := max m₀ 1
      have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hm_lt : (C : ℝ) * (φ₀ Y) ^ m < (φ₀ X) ^ m := by
        have h1 := hm₀ m (le_max_left _ _)
        rw [div_pow] at h1
        have hpx : 0 < (φ₀ X) ^ m := pow_pos hφX_pos m
        have := mul_lt_mul_of_pos_right h1 hpx
        rwa [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hpx), one_mul] at this
      -- Represent `X^m` and `Y^m` as `coordTensor`s, apply `field_ext_descent`!
      obtain ⟨nX, cX, hX_iso⟩ := exists_iso_coordTensor (Quotient.out (X ^ m))
      obtain ⟨nY, cY, hY_iso⟩ := exists_iso_coordTensor (Quotient.out (Y ^ m))
      have hXm_eq : X ^ m = MME.TensorQ.toQ (coordTensor K nX cX) :=
        (Quotient.out_eq (X ^ m)).symm.trans (Quotient.sound hX_iso)
      have hYm_eq : Y ^ m = MME.TensorQ.toQ (coordTensor K nY cY) :=
        (Quotient.out_eq (Y ^ m)).symm.trans (Quotient.sound hY_iso)
      have hCm : MME.TensorObj.Restrict (coordTensor L nX (σ ∘ cX))
          (MME.TensorObj.kron (MME.TensorObj.diagObj L d C) (coordTensor L nY (σ ∘ cY))) := by
        have h1 := hC_le m hm_pos
        rw [← map_pow, ← map_pow, hXm_eq, hYm_eq,
          show extQ (MME.TensorQ.toQ (coordTensor K nX cX)) = MME.TensorQ.toQ (coordTensor L nX (σ ∘ cX)) from hextQ_coord nX cX,
          show extQ (MME.TensorQ.toQ (coordTensor K nY cY)) = MME.TensorQ.toQ (coordTensor L nY (σ ∘ cY)) from hextQ_coord nY cY,
          ← diagObj_toQ (K := L) (d := d) C, MME.TensorQ.toQ_mul] at h1
        exact h1
      obtain ⟨e, he_pos, hdesc⟩ := field_ext_descent σ h0d hC_pos nX nY cX cY hCm
      -- For every `k ≥ 1`, `(φ₀ X)^(m*k) ≤ e^d * (C * (φ₀ Y)^m)^k`, contradicting `C * (φ₀ Y)^m < (φ₀ X)^m`!
      have hrat2_tend := tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (mul_nonneg (Nat.cast_nonneg C) (pow_nonneg hφY_nonneg m)) (le_of_lt (pow_pos hφX_pos m)))
        ((div_lt_one (pow_pos hφX_pos m)).mpr hm_lt)
      have hev_k : ∀ᶠ k : ℕ in atTop, ((e ^ d : ℕ) : ℝ) * (((C : ℝ) * (φ₀ Y) ^ m) / (φ₀ X) ^ m) ^ k < 1 := by
        have h1 := hrat2_tend.const_mul ((e ^ d : ℕ) : ℝ); rw [mul_zero] at h1
        exact h1.eventually (gt_mem_nhds zero_lt_one)
      obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev_k
      let k : ℕ := max k₀ 1
      have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hdesc_le : (MME.TensorQ.tensorStrassen K d hd).le
          (MME.TensorQ.toQ (kronPow (coordTensor K nX cX) k))
          (MME.TensorQ.toQ (MME.TensorObj.kron (MME.TensorObj.diagObj K d (e ^ d * C ^ k))
            (kronPow (coordTensor K nY cY) k))) := hdesc k hk_pos
      have hle_k := φ₀.monotone' hdesc_le
      rw [kronPow_toQ, ← MME.TensorQ.toQ_mul, diagObj_toQ, kronPow_toQ, ← hXm_eq, ← hYm_eq,
        map_pow, map_mul, map_natCast, map_pow, map_pow, map_pow] at hle_k
      push_cast at hle_k
      change ((φ₀ X) ^ m) ^ k ≤ ((e : ℝ) ^ d * (C : ℝ) ^ k) * ((φ₀ Y) ^ m) ^ k at hle_k
      have hlt_k := hk₀ k (le_max_left _ _)
      rw [div_pow, mul_pow] at hlt_k
      have hpxk : 0 < ((φ₀ X) ^ m) ^ k := pow_pos (pow_pos hφX_pos m) k
      have hlt_k2 := mul_lt_mul_of_pos_right hlt_k hpxk
      rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hpxk), one_mul] at hlt_k2
      push_cast at hlt_k2
      linarith
    obtain ⟨ψ, hψ⟩ := hmem
    refine ⟨some ⟨H.scale, H.scale_pos, ψ⟩, rfl, fun n c hc => ?_⟩
    simp only [Price.eval]
    have hval : ψ (MME.TensorQ.toQ (coordTensor L n (σ ∘ c))) =
        φ₀ (MME.TensorQ.toQ (coordTensor K n c)) := by
      rw [← hextQ_coord n c]
      exact congrArg (fun f : MME.AsymptoticSpectrumPoint (MME.TensorQ K d) _ =>
        f (MME.TensorQ.toQ (coordTensor K n c))) hψ
    rw [hval]

/-! ## Section 4: Zariski closure & 1-var degeneration (Lemma 1.3(3)) -/

/-- Scaling a `mkFinObj` tensor by a nonzero scalar preserves `Price.eval`. -/
private lemma price_eval_smul {K : Type} [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd)
    (n : Fin d → ℕ) {c : K} (hc : c ≠ 0) (t : PiTensorProduct K (finSpace K n)) (ht : t ≠ 0) :
    P.eval (mkFinObj K n (c • t)) = P.eval (mkFinObj K n t) := by
  have h0d : 0 < d := by omega
  let s₀ : Fin d := ⟨0, h0d⟩
  have hmap_smul : ∀ (a : K) (u : PiTensorProduct K (finSpace K n)),
      PiTensorProduct.map (fun s : Fin d => if s = s₀ then a • LinearMap.id else LinearMap.id) u =
        a • u := by
    intro a u
    have hupd : (fun s : Fin d => if s = s₀ then a • (LinearMap.id : finSpace K n s →ₗ[K] _) else LinearMap.id) =
        Function.update (fun s => (LinearMap.id : finSpace K n s →ₗ[K] _)) s₀ (a • LinearMap.id) := by
      funext s; by_cases hs : s = s₀
      · subst hs; simp
      · simp [hs]
    rw [hupd, PiTensorProduct.map_update_smul, Function.update_eq_self, PiTensorProduct.map_id]
    rfl
  have hiso : MME.TensorObj.Isomorphic (mkFinObj K n (c • t)) (mkFinObj K n t) :=
    ⟨⟨fun s => if s = s₀ then c • LinearMap.id else LinearMap.id, hmap_smul c t⟩,
     ⟨fun s => if s = s₀ then c⁻¹ • LinearMap.id else LinearMap.id, by
       rw [hmap_smul c⁻¹ (c • t), smul_smul, inv_mul_cancel₀ hc, one_smul]⟩⟩
  have ⟨_, _, hmono, _, _, _, _⟩ := price_algebra K hd P
  have hct : c • t ≠ 0 := smul_ne_zero hc ht
  exact le_antisymm (hmono _ _ hiso.1 hct) (hmono _ _ hiso.2 ht)

/-- Linear-algebraic dual spanning lemma in finite dimension: if `W` is spanned by a set `S`
inside a finite-dimensional space `V*`, then any `f ∈ W` is a linear combination of at most
`finrank K V` elements of `S`. -/
private lemma mem_span_finset_card_le {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    [Module.Finite K E] (S : Set E) {v : E} (hv : v ∈ Submodule.span K S) :
    ∃ (M : ℕ) (w : Fin M → E) (coeff : Fin M → K),
      M ≤ Module.finrank K E ∧ (∀ j, w j ∈ S) ∧ v = ∑ j : Fin M, coeff j • w j := by
  -- Pick a subset `B ⊆ S` that is linearly independent and spans `Submodule.span K S`!
  obtain ⟨B, hBS, hW_span, hB_indep⟩ := exists_linearIndependent K S
  have h1 := hB_indep.cardinal_lift_le_rank
  simp only [Cardinal.lift_id] at h1
  have hlt : Cardinal.mk B < Cardinal.aleph0 := lt_of_le_of_lt h1 (Module.rank_lt_aleph0 K E)
  have : Finite B := Cardinal.lt_aleph0_iff_finite.mp hlt
  have hB_fin : B.Finite := Set.toFinite B
  let Bf : Finset E := hB_fin.toFinset
  have hB_card : Bf.card ≤ Module.finrank K E := by
    have hmk : (Bf.card : Cardinal) = Cardinal.mk B := by
      rw [← Cardinal.mk_coe_finset (s := Bf)]
      exact congrArg (fun S : Set E => Cardinal.mk S) hB_fin.coe_toFinset
    rw [← hmk, ← Module.finrank_eq_rank] at h1
    exact_mod_cast h1
  have hvB : v ∈ Submodule.span K (Bf : Set E) := by
    have hBeq : (Bf : Set E) = B := hB_fin.coe_toFinset
    rw [hBeq, hW_span]
    exact hv
  rw [Submodule.mem_span_finset] at hvB
  obtain ⟨f, hf_supp, hfv⟩ := hvB
  let e : Fin Bf.card ≃ Bf := (Fintype.equivFinOfCardEq (Fintype.card_coe Bf)).symm
  refine ⟨Bf.card, fun j => (e j).1, fun j => f (e j).1, hB_card, fun j => ?_, ?_⟩
  · have hmem : (e j).1 ∈ Bf := (e j).2
    rw [Set.Finite.mem_toFinset] at hmem
    exact hBS hmem
  · rw [← hfv, ← Finset.sum_attach Bf (fun x => f x • x)]
    exact (Equiv.sum_comp e (fun x : Bf => f x.1 • x.1)).symm

/-- Part (4a): Zariski closure of sublevel sets (Lemma 1.3(3)). -/
private lemma price_zariski_closed (K : Type) [Field K] {d m : ℕ} (hd : 1 < d) (P : Price K d hd)
    (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → MvPolynomial (Fin m) K)
    (r : ℝ) (a₀ : Fin m → K)
    (hT0 : (coordTensor K n (fun idx => MvPolynomial.eval a₀ (c idx))).t ≠ 0)
    (hzar : ∀ g : MvPolynomial (Fin m) K,
      (∀ a : Fin m → K,
        ((coordTensor K n (fun idx => MvPolynomial.eval a (c idx))).t = 0 ∨
          P.eval (coordTensor K n (fun idx => MvPolynomial.eval a (c idx))) ≤ r) →
        MvPolynomial.eval a g = 0) →
      MvPolynomial.eval a₀ g = 0) :
    P.eval (coordTensor K n (fun idx => MvPolynomial.eval a₀ (c idx))) ≤ r := by
  have h0d : 0 < d := by omega
  let T (a : Fin m → K) : MME.TensorObj K d :=
    coordTensor K n (fun idx => MvPolynomial.eval a (c idx))
  let Z : Set (Fin m → K) := { a | (T a).t = 0 ∨ P.eval (T a) ≤ r }
  have ⟨hscale0, _, hmono, _, hpow, _, hsum_bd⟩ := price_algebra K hd P
  let degMax : ℕ := Finset.univ.sup (fun idx => (c idx).totalDegree) + 1
  -- For every `k ≥ 1`, prove `k * P.eval (T a₀) ≤ k * r + P.scale * m * log (k * degMax + 1)`!
  have hbound_k : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) * P.eval (T a₀) ≤ (k : ℝ) * r + P.scale * (m : ℝ) * Real.log ((k * degMax + 1 : ℕ) : ℝ) := by
    intro k hk
    let B : ℕ := k * degMax
    let ek (s : Fin d) : (Fin k → Fin (n s)) ≃ Fin (n s ^ k) := Fintype.equivFinOfCardEq (by simp)
    let cPoly (idx : ∀ s : Fin d, Fin (n s ^ k)) : MvPolynomial (Fin m) K :=
      ∏ j : Fin k, c (fun s => (ek s).symm (idx s) j)
    have hcPoly_deg : ∀ idx, (cPoly idx).totalDegree ≤ B := by
      intro idx
      calc (cPoly idx).totalDegree
          ≤ ∑ j : Fin k, (c (fun s => (ek s).symm (idx s) j)).totalDegree :=
            MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _j : Fin k, degMax := Finset.sum_le_sum fun j _ =>
            Nat.le_succ_of_le (Finset.le_sup (f := fun id => (c id).totalDegree) (Finset.mem_univ _))
        _ = k * degMax := by simp
    -- Finite-dimensional subspace `V_B ⊆ MvPolynomial (Fin m) K` spanned by monomials with exponents `≤ B`!
    let monomSet : Finset (MvPolynomial (Fin m) K) :=
      Finset.univ.image (fun e : Fin m → Fin (B + 1) =>
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (e i).1) (1 : K))
    let VB : Submodule K (MvPolynomial (Fin m) K) := Submodule.span K (monomSet : Set (MvPolynomial (Fin m) K))
    have hVB_fin : Module.Finite K VB :=
      Module.Finite.span_of_finite K (Finset.finite_toSet monomSet)
    have hVB_rank : Module.finrank K VB ≤ (B + 1) ^ m := by
      let f : monomSet → VB := fun x => ⟨x.1, Submodule.subset_span x.2⟩
      have htop : Submodule.span K (Set.range f) = ⊤ := by
        rw [eq_top_iff]; rintro ⟨p, hp⟩ _
        exact Submodule.span_induction (p := fun x hx => (⟨x, hx⟩ : VB) ∈ Submodule.span K (Set.range f))
          (fun x hx => Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
          (Submodule.zero_mem _)
          (fun x y _ _ hx hy => Submodule.add_mem _ hx hy)
          (fun a x _ hx => Submodule.smul_mem _ a hx) hp
      have hcard_le : Module.finrank K VB ≤ monomSet.card := by
        have h := finrank_span_le_card (R := K) (Set.range f)
        rw [htop, finrank_top] at h
        have h0 : (Set.range f).toFinset.card = Fintype.card (Set.range f) := Set.toFinset_card _
        have h1 : Fintype.card (Set.range f) ≤ Fintype.card monomSet := Fintype.card_range_le f
        have h2 : Fintype.card monomSet = monomSet.card := Fintype.card_coe monomSet
        omega
      calc Module.finrank K VB ≤ monomSet.card := hcard_le
        _ ≤ Fintype.card (Fin m → Fin (B + 1)) := Finset.card_image_le
        _ = (B + 1) ^ m := by simp
    have hcPoly_mem : ∀ idx, cPoly idx ∈ VB := by
      intro idx
      rw [MvPolynomial.as_sum (cPoly idx)]
      refine Submodule.sum_mem _ fun e he => ?_
      rw [show (cPoly idx).coeff e = (cPoly idx).coeff e • (1 : K) by simp, ← MvPolynomial.smul_monomial]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rw [Finset.mem_coe, Finset.mem_image]
      have he_le : ∀ i : Fin m, e i < B + 1 := by
        intro i
        have h1 : e i ≤ e.sum fun _ k => k := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.single_le_sum (f := fun j => e j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have h2 : (e.sum fun _ k => k) ≤ (cPoly idx).totalDegree :=
          Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ k => k) he
        have h3 := hcPoly_deg idx
        omega
      refine ⟨fun i => ⟨e i, he_le i⟩, Finset.mem_univ _, ?_⟩
      congr 1; ext i; simp
    -- Evaluation functionals on `VB`: `ev a ∈ Module.Dual K VB`.
    let ev (a : Fin m → K) : Module.Dual K VB :=
      { toFun := fun p => MvPolynomial.eval a p.1
        map_add' := fun p q => map_add (MvPolynomial.eval a) p.1 q.1
        map_smul' := fun c p => by
          show MvPolynomial.eval a (c • p.1) = c * MvPolynomial.eval a p.1
          rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C] }
    -- Show `ev a₀ ∈ Submodule.span K (ev '' Z)`!
    have hev_mem : ev a₀ ∈ Submodule.span K (ev '' Z) := by
      by_contra hnot
      -- Extend a linear functional separating `ev a₀` from `Submodule.span K (ev '' Z)` in `Dual K VB`!
      let W : Submodule K (Module.Dual K VB) := Submodule.span K (ev '' Z)
      let qMap : Module.Dual K VB →ₗ[K] (Module.Dual K VB ⧸ W) := W.mkQ
      have hq_ne : qMap (ev a₀) ≠ 0 := by
        intro h0; exact hnot ((Submodule.Quotient.mk_eq_zero W).mp h0)
      let bQ := Module.Free.chooseBasis K (Module.Dual K VB ⧸ W)
      have hrepr_ne : bQ.repr (qMap (ev a₀)) ≠ 0 := fun h0 => hq_ne (by
        have := bQ.sum_repr (qMap (ev a₀)); rw [h0] at this; simpa using this.symm)
      obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp hrepr_ne
      let ψ : Module.Dual K (Module.Dual K VB ⧸ W) := bQ.coord i₀
      have hψ : ψ (qMap (ev a₀)) ≠ 0 := by simpa [ψ] using hi₀
      let Φ : Module.Dual K (Module.Dual K VB) := ψ.comp qMap
      -- In finite-dimensional `VB`, `Module.evalEquiv K VB : VB ≃ₗ[K] Dual (Dual VB)` gives `g ∈ VB`!
      let g : VB := (Module.evalEquiv K VB).symm Φ
      have hg_eval : ∀ f : Module.Dual K VB, f g = Φ f := fun f => by
        have := LinearEquiv.apply_symm_apply (Module.evalEquiv K VB) Φ
        exact congrArg (fun F : Module.Dual K (Module.Dual K VB) => F f) this
      have hg_zero : ∀ a ∈ Z, MvPolynomial.eval a g.1 = 0 := by
        intro a ha
        change ev a g = 0
        rw [hg_eval (ev a)]
        simp only [Φ, LinearMap.coe_comp, Function.comp_apply, qMap, Submodule.mkQ_apply]
        rw [(Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨a, ha, rfl⟩), map_zero]
      have hg_a0 : MvPolynomial.eval a₀ g.1 ≠ 0 := by
        change ev a₀ g ≠ 0
        rw [hg_eval (ev a₀)]
        exact hψ
      exact hg_a0 (hzar g.1 hg_zero)
    -- Express `ev a₀` as a linear combination of `M ≤ finrank K (Dual K VB) ≤ (B + 1)^m` elements of `Z`!
    obtain ⟨M, ws, coeffs, hM_le, hw_mem, hev_eq⟩ := mem_span_finset_card_le (ev '' Z) hev_mem
    have hM_bound : M ≤ (B + 1) ^ m := by
      have hdual : Module.finrank K (Module.Dual K VB) = Module.finrank K VB :=
        Subspace.dual_finrank_eq
      omega
    have has_a : ∀ j : Fin M, ∃ a : Fin m → K, a ∈ Z ∧ ev a = ws j := fun j => hw_mem j
    let aList (j : Fin M) : Fin m → K := Classical.choose (has_a j)
    have haList_mem : ∀ j : Fin M, aList j ∈ Z := fun j => (Classical.choose_spec (has_a j)).1
    have haList_ev : ∀ j : Fin M, ev (aList j) = ws j := fun j => (Classical.choose_spec (has_a j)).2
    -- Coordinate equality: `(coordTensor K (fun s => n s ^ k) (eval a₀ ∘ cPoly)).t = ∑ j, coeffs j • (coordTensor ... (eval (aList j) ∘ cPoly)).t`!
    let Tk (a : Fin m → K) : MME.TensorObj K d :=
      coordTensor K (fun s => n s ^ k) (fun idx => MvPolynomial.eval a (cPoly idx))
    let tkVec (a : Fin m → K) : PiTensorProduct K (finSpace K fun s => n s ^ k) := (Tk a).t
    have hTk_iso : ∀ a : Fin m → K, MME.TensorObj.Isomorphic (kronPow (T a) k) (Tk a) := by
      intro a
      have h1 := coordTensor_kronPow_iso (K := K) h0d n (fun idx => MvPolynomial.eval a (c idx)) k
      have heq : (fun idx : ∀ s : Fin d, Fin (n s ^ k) =>
          ∏ j : Fin k, MvPolynomial.eval a (c fun s => (ek s).symm (idx s) j)) =
          fun idx => MvPolynomial.eval a (cPoly idx) := by
        funext idx; simp [cPoly, map_prod]
      change MME.TensorObj.Isomorphic (kronPow (T a) k)
        (coordTensor K (fun s => n s ^ k) fun idx =>
          ∏ j : Fin k, MvPolynomial.eval a (c fun s => (ek s).symm (idx s) j)) at h1
      rw [heq] at h1
      exact h1
    have hTk_sum : tkVec a₀ = ∑ j : Fin M, coeffs j • tkVec (aList j) := by
      apply coordTensor_ext_t
      intro idx
      change (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (Tk a₀).t) = _
      rw [tprod_basis_coord, map_sum, map_sum]
      have h1 : ∀ j : Fin M, (constantBaseRingEquiv (Fin d) K)
          (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (coeffs j • tkVec (aList j))) =
          coeffs j * MvPolynomial.eval (aList j) (cPoly idx) := by
        intro j
        rw [map_smul, map_smul]
        change coeffs j • (constantBaseRingEquiv (Fin d) K)
          (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (Tk (aList j)).t) = _
        rw [tprod_basis_coord, smul_eq_mul]
      simp_rw [h1]
      have h2 := congrArg (fun f : Module.Dual K VB => f ⟨cPoly idx, hcPoly_mem idx⟩) hev_eq
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, ← haList_ev] at h2
      exact h2
    -- Show `(Tk a₀).t ≠ 0` (hence `0 < M`) and bound each nonzero summand by `k * r`!
    have hTk0_ne : tkVec a₀ ≠ 0 := by
      intro h0
      have h1 := (hTk_iso a₀).1
      obtain ⟨g, hg⟩ := h1
      have h0' : (Tk a₀).t = 0 := h0
      rw [h0', map_zero] at hg
      have hpk_ne : (kronPow (T a₀) k).t ≠ 0 := by
        intro hpk0
        have hq0 : MME.TensorQ.toQ (T a₀) ^ k = 0 := by
          rw [← kronPow_toQ]; exact toQ_eq_zero_of_t_eq_zero hd hpk0
        let _ := (MME.TensorQ.tensorStrassen K d hd).toNoZeroDivisors
        exact toQ_ne_zero_of_t_ne_zero hT0 (eq_zero_of_pow_eq_zero hq0)
      exact hpk_ne hg.symm
    have hM_pos : 0 < M := by
      by_contra h0
      have hM0 : M = 0 := by omega
      subst hM0
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hTk_sum
      exact hTk0_ne hTk_sum
    have hterm_bd : ∀ j : Fin M, coeffs j • tkVec (aList j) ≠ 0 →
        P.eval (mkFinObj K (fun s => n s ^ k) (coeffs j • tkVec (aList j))) ≤ (k : ℝ) * r := by
      intro j hj
      have hc_ne : coeffs j ≠ 0 := fun h0 => hj (by rw [h0, zero_smul])
      have ht_ne : tkVec (aList j) ≠ 0 := fun h0 => hj (by rw [h0, smul_zero])
      rw [price_eval_smul hd P _ hc_ne _ ht_ne]
      have hTj_ne : (T (aList j)).t ≠ 0 := by
        intro h0
        have hpk0 : (kronPow (T (aList j)) k).t = 0 := by
          have hq0 : MME.TensorQ.toQ (kronPow (T (aList j)) k) = 0 := by
            rw [kronPow_toQ, toQ_eq_zero_of_t_eq_zero hd h0, zero_pow (Nat.ne_of_gt hk)]
          have hiso : MME.TensorObj.Isomorphic (kronPow (T (aList j)) k) MME.TensorObj.zeroObj :=
            Quotient.exact hq0
          obtain ⟨g, hg⟩ := hiso.1; rw [show (MME.TensorObj.zeroObj : MME.TensorObj K d).t = 0 from rfl, map_zero] at hg
          exact hg.symm
        obtain ⟨g, hg⟩ := (hTk_iso (aList j)).2
        rw [hpk0, map_zero] at hg
        exact ht_ne hg.symm
      have hle_r : P.eval (T (aList j)) ≤ r := (haList_mem j).resolve_left hTj_ne
      have hiso_j : P.eval (Tk (aList j)) = P.eval (kronPow (T (aList j)) k) :=
        le_antisymm (hmono _ _ (hTk_iso (aList j)).2 ht_ne) (hmono _ _ (hTk_iso (aList j)).1 (by
          intro h0; obtain ⟨g, hg⟩ := (hTk_iso (aList j)).2; rw [h0, map_zero] at hg; exact ht_ne hg.symm))
      change P.eval (Tk (aList j)) ≤ (k : ℝ) * r
      rw [hiso_j, hpow _ k hTj_ne]
      exact mul_le_mul_of_nonneg_left hle_r (Nat.cast_nonneg k)
    have hsum_ineq := hsum_bd (fun s => n s ^ k) hM_pos (fun j => coeffs j • tkVec (aList j)) ((k : ℝ) * r)
      (by rwa [← hTk_sum]) hterm_bd
    rw [← hTk_sum] at hsum_ineq
    have hTk0_eval : P.eval (Tk a₀) = (k : ℝ) * P.eval (T a₀) := by
      have hiso0 := hTk_iso a₀
      have hpk_ne : (kronPow (T a₀) k).t ≠ 0 := by
        intro h0; obtain ⟨g, hg⟩ := hiso0.2; rw [h0, map_zero] at hg; exact hTk0_ne hg.symm
      rw [le_antisymm (hmono _ _ hiso0.2 hTk0_ne) (hmono _ _ hiso0.1 hpk_ne), hpow _ k hT0]
    have hlogM : Real.log (M : ℝ) ≤ (m : ℝ) * Real.log ((B + 1 : ℕ) : ℝ) := by
      have h1 : (M : ℝ) ≤ (((B + 1) ^ m : ℕ) : ℝ) := by exact_mod_cast hM_bound
      have h2 := Real.log_le_log (by exact_mod_cast hM_pos) h1
      push_cast at h2
      rw [Real.log_pow] at h2
      rw [Nat.cast_add, Nat.cast_one]
      exact h2
    have hmul_log := mul_le_mul_of_nonneg_left hlogM hscale0
    change P.eval (Tk a₀) ≤ _ at hsum_ineq
    rw [hTk0_eval] at hsum_ineq
    linarith
  -- Divide by `k → ∞`!
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hterm_tend : Tendsto (fun k : ℕ => P.scale * (m : ℝ) * Real.log ((k * degMax + 1 : ℕ) : ℝ) / (k : ℝ))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let C0 : ℝ := P.scale * (m : ℝ) * (2 * Real.sqrt (degMax + 1 : ℝ)) + 1
    have hC0_pos : 0 < C0 := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt ((C0 / δ) ^ 2 + 1)
    refine ⟨max N 1, fun k hk => ?_⟩
    have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
    have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have harg_pos : (0 : ℝ) < ((k * degMax + 1 : ℕ) : ℝ) := by positivity
    have hlog_nonneg : 0 ≤ Real.log ((k * degMax + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k * degMax + 1))
    have hlog_sq : Real.log ((k * degMax + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((k * degMax + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr harg_pos)
      rw [Real.log_sqrt (le_of_lt harg_pos)] at h1; linarith
    have hsq_le : Real.sqrt ((k * degMax + 1 : ℕ) : ℝ) ≤ Real.sqrt (degMax + 1 : ℝ) * Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by push_cast; nlinarith [hk1_r])
    have hnum : P.scale * (m : ℝ) * Real.log ((k * degMax + 1 : ℕ) : ℝ) ≤ C0 * Real.sqrt (k : ℝ) := by
      have h1 : Real.log ((k * degMax + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (degMax + 1 : ℝ) * Real.sqrt (k : ℝ) := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hscale0 (Nat.cast_nonneg m))
      have h3 : P.scale * (m : ℝ) * (2 * Real.sqrt (degMax + 1 : ℝ) * Real.sqrt (k : ℝ)) =
          (P.scale * (m : ℝ) * (2 * Real.sqrt (degMax + 1 : ℝ))) * Real.sqrt (k : ℝ) := by ring
      nlinarith [h2, h3, Real.sqrt_nonneg (k : ℝ)]
    have hdiv : P.scale * (m : ℝ) * Real.log ((k * degMax + 1 : ℕ) : ℝ) / (k : ℝ) ≤ C0 / Real.sqrt (k : ℝ) := by
      have hksq : (k : ℝ) = Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) := (Real.mul_self_sqrt (le_of_lt hk_pos)).symm
      rw [div_le_div_iff₀ hk_pos (Real.sqrt_pos.mpr hk_pos)]
      calc _ ≤ (C0 * Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) :=
            mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg _)
        _ = C0 * (k : ℝ) := by rw [mul_assoc, ← hksq]
    have hlt : C0 / Real.sqrt (k : ℝ) < δ := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr hk_pos)]
      have hk_ge_N : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hk
      have hk_gt : (C0 / δ) ^ 2 < (k : ℝ) := by linarith
      have hsq : C0 / δ < Real.sqrt (k : ℝ) := by rw [Real.lt_sqrt (by positivity)]; exact hk_gt
      have := (div_lt_iff₀ hδ).mp hsq
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact lt_of_le_of_lt hdiv hlt
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hterm_tend.eventually (gt_mem_nhds hε))
  let k : ℕ := max N 1
  have hk1 : 1 ≤ k := le_max_right _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have h1 := hbound_k k hk1
  have h2 := hN k (le_max_left _ _)
  have h3 : P.eval (T a₀) ≤ r + P.scale * (m : ℝ) * Real.log ((k * degMax + 1 : ℕ) : ℝ) / (k : ℝ) := by
    rw [← mul_le_mul_iff_right₀ hk_pos, mul_add, mul_div_cancel₀ _ (ne_of_gt hk_pos)]
    exact h1
  linarith

/-- Part (4b): 1-variable polynomial degeneration over infinite fields (Lemma 1.3(3)). -/
private lemma price_poly_degeneration (K : Type) [Field K] [Infinite K] {d : ℕ} (hd : 1 < d)
    (P : Price K d hd) (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → Polynomial K)
    (X : MME.TensorObj K d) (_hX : X.t ≠ 0)
    (h0 : (coordTensor K n (fun idx => (c idx).eval 0)).t ≠ 0)
    (hrest : ∀ ε : K, ε ≠ 0 →
      MME.TensorObj.Restrict (coordTensor K n (fun idx => (c idx).eval ε)) X) :
    P.eval (coordTensor K n (fun idx => (c idx).eval 0)) ≤ P.eval X := by
  have ⟨_, _, hmono, _, _, _, _⟩ := price_algebra K hd P
  let cMv : (∀ s : Fin d, Fin (n s)) → MvPolynomial (Fin 1) K := fun idx =>
    Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) (c idx)
  have heval_eq : ∀ (a : Fin 1 → K) (idx : ∀ s : Fin d, Fin (n s)),
      MvPolynomial.eval a (cMv idx) = (c idx).eval (a 0) := by
    intro a idx
    dsimp only [cMv]
    induction (c idx) using Polynomial.induction_on' with
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | monomial k b => simp [Polynomial.aeval_monomial, MvPolynomial.eval_C, MvPolynomial.eval_X, Polynomial.eval_monomial]
  have hT_eq : ∀ a : Fin 1 → K,
      coordTensor K n (fun idx => MvPolynomial.eval a (cMv idx)) =
      coordTensor K n (fun idx => (c idx).eval (a 0)) := fun a => by
    congr 1; funext idx; exact heval_eq a idx
  have hp_eval_all : ∀ (g : MvPolynomial (Fin 1) K) (ε : K),
      (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial K)) g).eval ε =
      MvPolynomial.eval (fun _ : Fin 1 => ε) g := by
    intro g ε
    induction g using MvPolynomial.induction_on with
    | C b => simp
    | add f₁ f₂ ih1 ih2 => simp [map_add, ih1, ih2]
    | mul_X f i ih =>
      fin_cases i
      simp [map_mul, Polynomial.eval_mul, ih]
  have hres := price_zariski_closed K hd P n cMv (P.eval X) (fun _ => 0)
    (by rw [hT_eq (fun _ => 0)]; exact h0) (by
      intro g hg
      let p : Polynomial K := MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X) g
      have hp_zero_ne : ∀ ε : K, ε ≠ 0 → p.eval ε = 0 := by
        intro ε hε
        rw [hp_eval_all g ε]
        apply hg (fun _ => ε)
        rw [hT_eq (fun _ => ε)]
        by_cases ht0 : (coordTensor K n (fun idx => (c idx).eval ε)).t = 0
        · exact Or.inl ht0
        · exact Or.inr (hmono _ _ (hrest ε hε) ht0)
      have hp0 : p = 0 := by
        by_contra hne
        -- Nonzero polynomial has finitely many roots, contradicting infinite `K \ {0}`!
        have hfin : Set.Finite { ε : K | p.eval ε = 0 } := by
          refine (p.roots.toFinset.finite_toSet).subset fun ε hε => ?_
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
          exact hε
        have hinf : Set.Infinite { ε : K | ε ≠ 0 } :=
          (Set.finite_singleton (0 : K)).infinite_compl
        exact hinf (hfin.subset fun ε hε => hp_zero_ne ε hε)
      have h0_eq := hp_eval_all g 0
      change p.eval 0 = _ at h0_eq
      rw [hp0, Polynomial.eval_zero] at h0_eq
      exact h0_eq.symm)
  rw [hT_eq (fun _ => 0)] at hres
  exact hres

/-! ## Section 5: Rescaling & Ultrafilter compactness (Lemma 1.3(4)) -/

private lemma price_rescale_props (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd)
    (c : ℝ) (hc : 0 < c) (X : MME.TensorObj K d) :
    (P.rescale c hc).scale = c * P.scale ∧ (P.rescale c hc).eval X = c * P.eval X := by
  cases P with
  | none => simp [Price.rescale, Price.scale, Price.eval]
  | some H => simp [Price.rescale, Price.scale, Price.eval, mul_assoc]

private lemma price_ultrafilter_compact (K : Type) [Field K] {d : ℕ} (hd : 1 < d)
    {ι : Type} (u : Ultrafilter ι) (P : ι → Price K d hd) (M : ℝ) (hM : 0 ≤ M)
    (hbd : ∀ i, (P i).scale ≤ M) :
    ∃ P_lim : Price K d hd,
      P_lim.scale ≤ M ∧
      Tendsto (fun i => (P i).scale) u (𝓝 P_lim.scale) ∧
      ∀ X : MME.TensorObj K d, X.t ≠ 0 →
        Tendsto (fun i => (P i).eval X) u (𝓝 (P_lim.eval X)) := by
  -- Extract limit scale `D ∈ [0, M]` via compactness of `Set.Icc 0 M`.
  have hscale_mem : ∀ i, (P i).scale ∈ Set.Icc (0 : ℝ) M := fun i =>
    ⟨(price_algebra K hd (P i)).1, hbd i⟩
  obtain ⟨D, hD_mem, hD_lim⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map fun i => (P i).scale)
    (by
      rw [Filter.le_principal_iff]
      exact Filter.mem_map.mpr (Filter.Eventually.of_forall hscale_mem))
  have hD_tend : Tendsto (fun i => (P i).scale) u (𝓝 D) := hD_lim
  rcases eq_or_lt_of_le hD_mem.1 with hD0 | hD_pos
  · -- `D = 0`: limit price is `none`!
    refine ⟨none, hM, by simpa [Price.scale, hD0] using hD_tend, fun X hX => ?_⟩
    simp only [Price.eval]
    obtain ⟨N, hNX⟩ := (MME.TensorQ.tensorStrassen K d hd).upper_archimedean (MME.TensorQ.toQ X)
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0] at hNX
      have hz : (MME.TensorObj.diagObj K d 0).t = 0 := by
        show (∑ j : Fin 0, tprod K (fun _ => (Pi.single j 1 : Fin 0 → K))) = 0; simp
      obtain ⟨g, hg⟩ := hNX; rw [hz, map_zero] at hg; exact hX hg.symm
    have hhi_tend : Tendsto (fun i => (P i).scale * Real.log (N : ℝ)) u (𝓝 0) := by
      have := hD_tend.mul_const (Real.log (N : ℝ))
      rwa [← hD0, zero_mul] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi_tend
      (fun i => (price_algebra K hd (P i)).2.1 X hX) (fun i => ?_)
    have h1 := (price_algebra K hd (P i)).2.2.1 X (MME.TensorObj.diagObj K d N) hNX hX
    rwa [(price_algebra K hd (P i)).2.2.2.2.2.1 N hN_pos] at h1
  · -- `D > 0`: eventually `P i = some (H i)`, and spectrum compactness gives `φ_lim`!
    obtain ⟨φ_def⟩ := MME.mme_spectrum_nonempty (MME.TensorQ.tensorStrassen K d hd)
    let φ_seq : ι → MME.AsymptoticSpectrumPoint (MME.TensorQ K d) (MME.TensorQ.tensorStrassen K d hd) :=
      fun i => match P i with
        | none => φ_def
        | some H => H.point
    obtain ⟨φ_lim, _, hφ_lim⟩ := isCompact_univ.ultrafilter_le_nhds (u.map φ_seq) (by simp)
    have hφ_tend : Tendsto φ_seq u (𝓝 φ_lim) := hφ_lim
    refine ⟨some ⟨D, hD_pos, φ_lim⟩, hD_mem.2, hD_tend, fun X hX => ?_⟩
    have hev_pos : ∀ᶠ i in u, 0 < (P i).scale :=
      hD_tend.eventually (lt_mem_nhds hD_pos)
    have hpt_tend : Tendsto (fun i => φ_seq i (MME.TensorQ.toQ X)) u (𝓝 (φ_lim (MME.TensorQ.toQ X))) :=
      ((MME.AsymptoticSpectrumPoint.continuous_eval (MME.TensorQ.toQ X)).tendsto φ_lim).comp hφ_tend
    have hφ_ge1 : (1 : ℝ) ≤ φ_lim (MME.TensorQ.toQ X) := by
      have h1X := ((MME.TensorQ.tensorStrassen K d hd).lower_archimedean (MME.TensorQ.toQ X)).resolve_left
        (toQ_ne_zero_of_t_ne_zero hX)
      have := φ_lim.monotone' h1X; rwa [map_one] at this
    have hlog_tend : Tendsto (fun i => Real.log (φ_seq i (MME.TensorQ.toQ X))) u
        (𝓝 (Real.log (φ_lim (MME.TensorQ.toQ X)))) :=
      (Real.continuousAt_log (ne_of_gt (lt_of_lt_of_le zero_lt_one hφ_ge1))).tendsto.comp hpt_tend
    have hmul_tend : Tendsto (fun i => (P i).scale * Real.log (φ_seq i (MME.TensorQ.toQ X))) u
        (𝓝 (D * Real.log (φ_lim (MME.TensorQ.toQ X)))) :=
      hD_tend.mul hlog_tend
    refine hmul_tend.congr' ?_
    filter_upwards [hev_pos] with i hi
    cases hPi : P i with
    | none => simp [hPi, Price.scale] at hi
    | some H => simp [Price.scale, Price.eval, φ_seq, hPi]

end SimpleOmega94.PriceBasics

open SimpleOmega94 SimpleOmega94.PriceBasics in
theorem solution :
    (∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd),
      0 ≤ P.scale ∧
      (∀ X : MME.TensorObj K d, X.t ≠ 0 → 0 ≤ P.eval X) ∧
      (∀ X Y : MME.TensorObj K d, MME.TensorObj.Restrict X Y → X.t ≠ 0 → P.eval X ≤ P.eval Y) ∧
      (∀ X Y : MME.TensorObj K d, X.t ≠ 0 → Y.t ≠ 0 →
        P.eval (MME.TensorObj.kron X Y) = P.eval X + P.eval Y) ∧
      (∀ (X : MME.TensorObj K d) (n : ℕ), X.t ≠ 0 →
        P.eval (kronPow X n) = (n : ℝ) * P.eval X) ∧
      (∀ q : ℕ, 0 < q → P.eval (MME.TensorObj.diagObj K d q) = P.scale * Real.log (q : ℝ)) ∧
      (∀ (n : Fin d → ℕ) {m : ℕ}, 0 < m →
        ∀ (f : Fin m → PiTensorProduct K (finSpace K n)) (B : ℝ),
        (∑ j : Fin m, f j) ≠ 0 →
        (∀ j : Fin m, f j ≠ 0 → P.eval (mkFinObj K n (f j)) ≤ B) →
        P.eval (mkFinObj K n (∑ j : Fin m, f j)) ≤ B + P.scale * Real.log (m : ℝ))) ∧
    (∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (H : ScalePrice K d hd)
        (X Y : MME.TensorObj K d), X.t ≠ 0 → Y.t ≠ 0 →
      Price.eval (some H) (MME.TensorObj.add X Y) =
        H.scale * Real.log (Real.exp (Price.eval (some H) X / H.scale) +
          Real.exp (Price.eval (some H) Y / H.scale))) ∧
    (∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd),
      (∀ i : Fin d, P.dist i i = 0) ∧
      (∀ i j : Fin d, 0 ≤ P.dist i j) ∧
      (∀ i j : Fin d, P.dist i j = P.dist j i) ∧
      (∀ i j k : Fin d, P.dist i k ≤ P.dist i j + P.dist j k) ∧
      (∀ i j : Fin d, P.dist i j ≤ P.scale) ∧
      (∀ (i j : Fin d) (q : ℕ), 0 < q →
        P.eval (edgeObj K d i j q) = P.dist i j * Real.log (q : ℝ))) ∧
    (∀ (K : Type) [Field K] {d d' : ℕ} (hd : 1 < d) (hd' : 1 < d')
        (f : Fin d' → Fin d) (P : Price K d hd),
      ∃ P' : Price K d' hd', P'.scale ≤ P.scale ∧
        ∀ X : MME.TensorObj K d', X.t ≠ 0 → P'.eval X = P.eval (relabelObj K f X)) ∧
    (∀ (K L : Type) [Field K] [Field L] (σ : K →+* L) {d : ℕ} (hd : 1 < d)
        (P : Price K d hd),
      ∃ P_L : Price L d hd, P_L.scale = P.scale ∧
        ∀ (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K),
          (coordTensor K n c).t ≠ 0 →
          P_L.eval (coordTensor L n (σ ∘ c)) = P.eval (coordTensor K n c)) ∧
    (∀ (K : Type) [Field K] {d m : ℕ} (hd : 1 < d) (P : Price K d hd)
        (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → MvPolynomial (Fin m) K)
        (r : ℝ) (a₀ : Fin m → K),
      let T (a : Fin m → K) : MME.TensorObj K d :=
        coordTensor K n (fun idx => MvPolynomial.eval a (c idx))
      let Z : Set (Fin m → K) := { a | (T a).t = 0 ∨ P.eval (T a) ≤ r }
      (T a₀).t ≠ 0 →
      (∀ g : MvPolynomial (Fin m) K,
        (∀ a ∈ Z, MvPolynomial.eval a g = 0) → MvPolynomial.eval a₀ g = 0) →
      P.eval (T a₀) ≤ r) ∧
    (∀ (K : Type) [Field K] [Infinite K] {d : ℕ} (hd : 1 < d) (P : Price K d hd)
        (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → Polynomial K)
        (X : MME.TensorObj K d),
      X.t ≠ 0 →
      (coordTensor K n (fun idx => (c idx).eval 0)).t ≠ 0 →
      (∀ ε : K, ε ≠ 0 →
        MME.TensorObj.Restrict (coordTensor K n (fun idx => (c idx).eval ε)) X) →
      P.eval (coordTensor K n (fun idx => (c idx).eval 0)) ≤ P.eval X) ∧
    (∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd)
        (c : ℝ) (hc : 0 < c) (X : MME.TensorObj K d),
      (P.rescale c hc).scale = c * P.scale ∧ (P.rescale c hc).eval X = c * P.eval X) ∧
    (∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) {ι : Type} (u : Ultrafilter ι)
        (P : ι → Price K d hd) (M : ℝ), 0 ≤ M → (∀ i, (P i).scale ≤ M) →
      ∃ P_lim : Price K d hd,
        P_lim.scale ≤ M ∧
        Tendsto (fun i => (P i).scale) u (𝓝 P_lim.scale) ∧
        ∀ X : MME.TensorObj K d, X.t ≠ 0 →
          Tendsto (fun i => (P i).eval X) u (𝓝 (P_lim.eval X))) :=
  ⟨fun K _ _ hd P => price_algebra K hd P,
   fun K _ _ hd H X Y hX hY => price_add_eq K hd H X Y hX hY,
   fun K _ _ hd P => price_dist_props K hd P,
   fun K _ _ _ hd hd' f P => price_relabel K hd hd' f P,
   fun K L _ _ σ _ hd P => price_field_extension K L σ hd P,
   fun K _ _ _ hd P n c r a₀ hT0 hzar => price_zariski_closed K hd P n c r a₀ hT0 hzar,
   fun K _ _ _ hd P n c X hX h0 hrest => price_poly_degeneration K hd P n c X hX h0 hrest,
   fun K _ _ hd P c hc X => price_rescale_props K hd P c hc X,
   fun K _ _ hd _ u P M hM hbd => price_ultrafilter_compact K hd u P M hM hbd⟩

