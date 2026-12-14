-- Prove2me | solution 1 for SimpleOmega94.frozen_pinning_core
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T18:56:54.657852+00:00
-- url     : https://prove2.me/submissions/0659c1e2-5c1f-45dc-b0cc-37a8b8139d9c

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Theorems.hex_72.hex_84.Thm_SimpleOmega94_price_basics
import Theorems.hex_78.hex_39.Thm_SimpleOmega94_spectral_space_squared_midpoint
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Defs
import Mathlib.Order.WithBot
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

open PiTensorProduct TensorProduct BigOperators Filter Topology
open scoped Classical

namespace SimpleOmega94.FrozenPinningCore


/-! ## Section 1: Tensor / coordinate bridges -/

private lemma toQ_eq_zero_iff {K : Type} [Field K] {d : ℕ} (hd : 1 < d)
    (X : MME.TensorObj K d) : MME.TensorQ.toQ X = 0 ↔ X.t = 0 := by
  constructor
  · intro h
    have hiso : MME.TensorObj.Isomorphic X MME.TensorObj.zeroObj := Quotient.exact h
    obtain ⟨f, hf⟩ := hiso.1
    rw [show (MME.TensorObj.zeroObj : MME.TensorObj K d).t = 0 from rfl, map_zero] at hf
    exact hf.symm
  · intro hX
    apply Quotient.sound
    refine ⟨⟨fun _ => 0, ?_⟩, (MME.TensorQ.tensorStrassen K d hd).zero_le (MME.TensorQ.toQ X)⟩
    show PiTensorProduct.map _ (0 : PiTensorProduct K (fun _ : Fin d => PUnit)) = X.t
    rw [map_zero, hX]

private lemma toQ_ne_zero_iff {K : Type} [Field K] {d : ℕ} (hd : 1 < d)
    (X : MME.TensorObj K d) : MME.TensorQ.toQ X ≠ 0 ↔ X.t ≠ 0 :=
  not_congr (toQ_eq_zero_iff hd X)

private lemma oneObj_t_ne_zero {K : Type} [Field K] {d : ℕ} (hd : 1 < d) :
    (MME.TensorObj.oneObj : MME.TensorObj K d).t ≠ 0 := by
  rw [← toQ_ne_zero_iff hd]
  intro h
  have h10 : (MME.TensorQ.tensorStrassen K d hd).le 1 0 := by
    rw [show (1 : MME.TensorQ K d) = MME.TensorQ.toQ MME.TensorObj.oneObj from rfl, h]
    exact (MME.TensorQ.tensorStrassen K d hd).le_refl 0
  exact MME.StrassenPreorder.not_le_one_zero (MME.TensorQ.tensorStrassen K d hd) h10


private lemma kronPow_toQ {K : Type} [Field K] {d : ℕ} (X : MME.TensorObj K d) (n : ℕ) :
    MME.TensorQ.toQ (kronPow X n) = (MME.TensorQ.toQ X) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [kronPow, ← MME.TensorQ.toQ_mul, ih, pow_succ]

private lemma kronPow_t_ne_zero {K : Type} [Field K] {d : ℕ} (hd : 1 < d)
    {X : MME.TensorObj K d} (hX : X.t ≠ 0) (n : ℕ) :
    (kronPow X n).t ≠ 0 := by
  rw [← toQ_ne_zero_iff hd, kronPow_toQ]
  exact MME.StrassenPreorder.pow_ne_zero (MME.TensorQ.tensorStrassen K d hd) n
    ((toQ_ne_zero_iff hd X).mpr hX)

private lemma add_t_ne_zero_left {K : Type} [Field K] {d : ℕ} (hd : 1 < d)
    {X Y : MME.TensorObj K d} (hX : X.t ≠ 0) : (MME.TensorObj.add X Y).t ≠ 0 := by
  rw [← toQ_ne_zero_iff hd, ← MME.TensorQ.toQ_add]
  intro h0
  let SP := MME.TensorQ.tensorStrassen K d hd
  have h1X : SP.le 1 (MME.TensorQ.toQ X) :=
    (SP.lower_archimedean _).resolve_left ((toQ_ne_zero_iff hd X).mpr hX)
  have hXle : SP.le (MME.TensorQ.toQ X) (MME.TensorQ.toQ X + MME.TensorQ.toQ Y) := by
    have h := SP.add_right 0 (MME.TensorQ.toQ Y) (SP.zero_le _) (MME.TensorQ.toQ X)
    rw [zero_add, add_comm (MME.TensorQ.toQ Y)] at h
    exact h
  exact SP.not_le_one_zero (h0 ▸ SP.le_trans _ _ _ h1X hXle)

private lemma iso_of_maps {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K d}
    (fwd : ∀ i : Fin d, X.V i →ₗ[K] Y.V i)
    (bwd : ∀ i : Fin d, Y.V i →ₗ[K] X.V i)
    (hinv : ∀ i : Fin d, bwd i ∘ₗ fwd i = LinearMap.id)
    (ht : PiTensorProduct.map fwd X.t = Y.t) :
    MME.TensorObj.Isomorphic X Y := by
  refine ⟨⟨bwd, ?_⟩, ⟨fwd, ht⟩⟩
  rw [← ht, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
    show (fun i => bwd i ∘ₗ fwd i) = fun _ => LinearMap.id from funext hinv,
    PiTensorProduct.map_id]
  rfl

private lemma iso_of_equivs {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K d}
    (e : ∀ i : Fin d, X.V i ≃ₗ[K] Y.V i)
    (ht : PiTensorProduct.map (fun i => (e i).toLinearMap) X.t = Y.t) :
    MME.TensorObj.Isomorphic X Y :=
  iso_of_maps (fun i => (e i).toLinearMap) (fun i => (e i).symm.toLinearMap)
    (fun i => by ext x; simp) ht

private lemma price_eval_congr_iso {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) {X Y : MME.TensorObj K d}
    (h : MME.TensorObj.Isomorphic X Y) : P.eval X = P.eval Y := by
  have hQ : MME.TensorQ.toQ X = MME.TensorQ.toQ Y := Quotient.sound h
  cases P with
  | none => rfl
  | some H => simp only [Price.eval, hQ]

private lemma coordTensor_ne_zero_iff {K : Type} [Field K] {d : ℕ}
    (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K) :
    (coordTensor K n c).t ≠ 0 ↔ ∃ idx, c idx ≠ 0 := by
  let b : ∀ s : Fin d, Module.Basis (Fin (n s)) K (finSpace K n s) :=
    fun s => Pi.basisFun K (Fin (n s))
  let B := Basis.piTensorProduct b
  let t : PiTensorProduct K (finSpace K n) := (coordTensor K n c).t
  have ht : t = ∑ idx, c idx • B idx := by
    show (∑ idx, c idx • tprod K (s := finSpace K n) (fun s => Pi.single (idx s) (1 : K))) = _
    refine Finset.sum_congr rfl fun idx _ => ?_
    simp only [B, Basis.piTensorProduct_apply, b, Pi.basisFun_apply]
  have hrepr : ∀ idx, B.repr t idx = c idx := fun idx => by
    rw [ht, map_sum, Finset.sum_apply']
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, B.repr_self,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  change t ≠ 0 ↔ _
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    rw [ht]
    exact Finset.sum_eq_zero fun idx _ => by simp [hall idx]
  · rintro ⟨idx, hidx⟩ h0
    apply hidx
    rw [← hrepr idx, h0, map_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- Every `TensorObj K d` is isomorphic to a `coordTensor K n c` (via `Module.finBasis`). -/
private lemma exists_coordTensor_iso {K : Type} [Field K] {d : ℕ}
    (X : MME.TensorObj K d) :
    ∃ (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K),
      (∀ s : Fin d, n s = Module.finrank K (X.V s)) ∧
      MME.TensorObj.Isomorphic X (coordTensor K n c) := by
  let := X.acg
  let := X.mod
  let := X.fin
  let n : Fin d → ℕ := fun s => Module.finrank K (X.V s)
  let b : ∀ s : Fin d, Module.Basis (Fin (n s)) K (X.V s) := fun s => Module.finBasis K (X.V s)
  let B := Basis.piTensorProduct b
  let c : (∀ s : Fin d, Fin (n s)) → K := fun idx => B.repr X.t idx
  refine ⟨n, c, fun _ => rfl, ?_⟩
  let e : ∀ s : Fin d, X.V s ≃ₗ[K] finSpace K n s := fun s => (b s).equivFun
  refine iso_of_equivs e ?_
  have hXt : X.t = ∑ idx, c idx • B idx := (B.sum_repr X.t).symm
  rw [hXt, map_sum]
  show ∑ idx, PiTensorProduct.map (fun s => (e s).toLinearMap) (c idx • B idx) =
    ∑ idx, c idx • tprod K (s := finSpace K n) (fun s => Pi.single (idx s) (1 : K))
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [map_smul]
  congr 1
  simp only [B, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
  congr 1; funext s
  ext j
  simp only [e, LinearEquiv.coe_toLinearMap, Module.Basis.equivFun_self, Pi.single_apply, eq_comm]

/-- Linear-map restriction between coordinate tensors corresponds to matrix restriction. -/
private lemma coordTensor_restrict_iff {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K) :
    MME.TensorObj.Restrict (coordTensor K n₁ c₁) (coordTensor K n₂ c₂) ↔
      ∃ M : ∀ s : Fin d, Fin (n₁ s) → Fin (n₂ s) → K,
        ∀ idx₁, c₁ idx₁ = ∑ idx₂, c₂ idx₂ * ∏ s : Fin d, M s (idx₁ s) (idx₂ s) := by
  let b₁ : ∀ s : Fin d, Module.Basis (Fin (n₁ s)) K (finSpace K n₁ s) :=
    fun s => Pi.basisFun K (Fin (n₁ s))
  let B₁ := Basis.piTensorProduct b₁
  let t₁ : PiTensorProduct K (finSpace K n₁) := (coordTensor K n₁ c₁).t
  let t₂ : PiTensorProduct K (finSpace K n₂) := (coordTensor K n₂ c₂).t
  have hcoord : ∀ (f : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s)
      (idx₁ : ∀ s, Fin (n₁ s)),
      B₁.repr (PiTensorProduct.map f t₂) idx₁ =
        ∑ idx₂, c₂ idx₂ * ∏ s : Fin d, f s (Pi.single (idx₂ s) (1 : K)) (idx₁ s) := by
    intro f idx₁
    simp only [t₂, coordTensor, mkFinObj, map_sum, map_smul, PiTensorProduct.map_tprod,
      Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    congr 1
    rw [Basis.piTensorProduct_repr_tprod_apply]
    refine Finset.prod_congr rfl fun s _ => ?_
    simp [b₁]
  have hrepr₁ : ∀ idx₁, B₁.repr t₁ idx₁ = c₁ idx₁ := fun idx₁ => by
    have ht : t₁ = ∑ idx, c₁ idx • B₁ idx := by
      show (∑ idx, c₁ idx • tprod K (s := finSpace K n₁) (fun s => Pi.single (idx s) (1 : K))) = _
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp only [B₁, Basis.piTensorProduct_apply, b₁, Pi.basisFun_apply]
    rw [ht, map_sum, Finset.sum_apply']
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, B₁.repr_self,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  constructor
  · rintro ⟨f, hf⟩
    let f' : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s := f
    have hf' : PiTensorProduct.map f' t₂ = t₁ := hf
    refine ⟨fun s i j => f' s (Pi.single j (1 : K)) i, fun idx₁ => ?_⟩
    rw [← hrepr₁ idx₁, ← hf', hcoord f' idx₁]
  · rintro ⟨M, hM⟩
    let f : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s := fun s =>
      { toFun := fun v i => ∑ j : Fin (n₂ s), M s i j * v j
        map_add' := fun u v => by
          funext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r v => by
          funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    refine ⟨f, ?_⟩
    show PiTensorProduct.map f t₂ = t₁
    apply B₁.repr.injective
    ext idx₁
    rw [hrepr₁ idx₁, hcoord f idx₁, hM idx₁]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ## Section 2: Coordinate tensors `CoordObj`, `O`-restrictions, and `ValuedPrice` -/


/-- A concrete coordinate tensor on `d` sites over a ring/field `K`. -/
private structure CoordObj (K : Type) (d : ℕ) where
  dims : Fin d → ℕ
  entry : (∀ s : Fin d, Fin (dims s)) → K

namespace CoordObj

variable {K : Type} {d : ℕ}

/-- Nonvanishing predicate on `CoordObj`. -/
@[reducible] private def NeZero [Zero K] (X : CoordObj K d) : Prop := ∃ idx, X.entry idx ≠ 0

/-- `O`-matrix restriction `X ≤_O Y` on coordinate tensors over `K` with valuation ring `O`. -/
private def ORestrict [CommSemiring K] (O : Set K) (X Y : CoordObj K d) : Prop :=
  ∃ M : ∀ s : Fin d, Fin (X.dims s) → Fin (Y.dims s) → K,
    (∀ s i j, M s i j ∈ O) ∧
    ∀ idx₁, X.entry idx₁ = ∑ idx₂, Y.entry idx₂ * ∏ s : Fin d, M s (idx₁ s) (idx₂ s)

/-- `O`-isomorphism: mutual `O`-restriction. -/
private def OIso [CommSemiring K] (O : Set K) (X Y : CoordObj K d) : Prop :=
  ORestrict O X Y ∧ ORestrict O Y X

/-- Kronecker product of two coordinate arrays. -/
@[reducible] private def kronCoord {A : Type} [CommSemiring A] {k : ℕ} {n₁ n₂ : Fin k → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (∀ s, Fin (n₁ s * n₂ s)) → A :=
  fun idx =>
    c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
    c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)

/-- Kronecker product of two `CoordObj`s. -/
@[reducible] private def kron [CommSemiring K] (X Y : CoordObj K d) : CoordObj K d where
  dims := fun s => X.dims s * Y.dims s
  entry := kronCoord X.entry Y.entry

/-- Unit tensor `⟨1⟩` as a `CoordObj`. -/
@[reducible] private def one [CommSemiring K] : CoordObj K d where
  dims := fun _ => 1
  entry := fun _ => 1

/-- Iterated Kronecker power of a coordinate array (matching `laurent_lift_and_star`). -/
@[reducible] private def kronPowCoord {A : Type} [CommSemiring A] {k : ℕ} {dims : Fin k → ℕ}
    (c : (∀ s, Fin (dims s)) → A) : ∀ m : ℕ, (∀ s, Fin (dims s ^ m)) → A :=
  Nat.rec (motive := fun m => (∀ s, Fin (dims s ^ m)) → A)
    (fun _ => 1) (fun _ ih => kronCoord ih c)

/-- Iterated Kronecker power of a `CoordObj`. -/
@[reducible] private def kronPow [CommSemiring K] (X : CoordObj K d) (m : ℕ) : CoordObj K d where
  dims := fun s => X.dims s ^ m
  entry := kronPowCoord X.entry m

/-- Direct sum of two coordinate arrays (matching `laurent_lift_and_star`). -/
@[reducible] private def addCoord {A : Type} [Zero A] {k : ℕ} {n₁ n₂ : Fin k → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (∀ s, Fin (n₁ s + n₂ s)) → A :=
  fun idx =>
    if h1 : ∀ s, (idx s).1 < n₁ s then
      c₁ (fun s => ⟨(idx s).1, h1 s⟩)
    else if h2 : ∀ s, n₁ s ≤ (idx s).1 then
      c₂ (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩)
    else 0

/-- Direct sum of two `CoordObj`s. -/
@[reducible] private def add [Zero K] (X Y : CoordObj K d) : CoordObj K d where
  dims := fun s => X.dims s + Y.dims s
  entry := addCoord X.entry Y.entry

/-- Diagonal tensor `⟨q⟩` coordinate array (matching `laurent_lift_and_star`). -/
@[reducible] private def diagCoord {A : Type} [Zero A] [One A] {k : ℕ} (q : ℕ) :
    (∀ _ : Fin k, Fin q) → A :=
  fun idx => if ∀ s t : Fin k, idx s = idx t then 1 else 0

/-- Diagonal tensor `⟨q⟩` as a `CoordObj`. -/
@[reducible] private def diag [Zero K] [One K] (q : ℕ) : CoordObj K d where
  dims := fun _ => q
  entry := diagCoord q

/-- Edge tensor `E_{ij}(q)` as a `CoordObj`. -/
@[reducible] private def edge [Zero K] [One K] (i j : Fin d) (q : ℕ) : CoordObj K d :=
  if i = j then
    { dims := fun _ => 1, entry := fun _ => 1 }
  else
    let dims : Fin d → ℕ := fun s => if s = i ∨ s = j then q else 1
    { dims := dims
      entry := fun idx =>
        if (idx i).1 = (idx j).1 then 1 else 0 }

/-- Scalar multiple `a • X` of a `CoordObj`. -/
@[reducible] private def smul [Mul K] (a : K) (X : CoordObj K d) : CoordObj K d where
  dims := X.dims
  entry := fun idx => a * X.entry idx

/-- Entrywise sum `X + Y` of two `CoordObj`s of identical dimensions. -/
@[reducible] private def entryAdd [Add K] {n : Fin d → ℕ}
    (c₁ c₂ : (∀ s, Fin (n s)) → K) : CoordObj K d where
  dims := n
  entry := fun idx => c₁ idx + c₂ idx

/-- Closure of a `(d + m)`-site coordinate array on the last `m` sites (matching `laurent_lift_and_star`). -/
@[reducible] private def closeCoord [CommSemiring K] {m : ℕ} {dims : Fin (d + m) → ℕ}
    (c : (∀ s : Fin (d + m), Fin (dims s)) → K)
    (ξ : ∀ r : Fin m, Fin (dims (Fin.natAdd d r)) → K) :
    (∀ i : Fin d, Fin (dims (Fin.castAdd m i))) → K :=
  fun idx_d =>
    ∑ idx_m : (∀ r : Fin m, Fin (dims (Fin.natAdd d r))),
      c (Fin.addCases (motive := fun s => Fin (dims s)) idx_d idx_m) *
      ∏ r : Fin m, ξ r (idx_m r)

/-- Closure of a `CoordObj K (d + m)` on the last `m` sites. -/
@[reducible] private def close [CommSemiring K] {m : ℕ} (X : CoordObj K (d + m))
    (ξ : ∀ r : Fin m, Fin (X.dims (Fin.natAdd d r)) → K) : CoordObj K d where
  dims := fun i => X.dims (Fin.castAdd m i)
  entry := closeCoord X.entry ξ

/-- Fiber dimension equivalence for `relabel` along any `f : Fin d₁ → Fin d₂`. -/
private noncomputable def fiberEquiv {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂)
    (n : Fin d₁ → ℕ) (j : Fin d₂) :
    (∀ i : { i : Fin d₁ // f i = j }, Fin (n i.1)) ≃
      Fin (∏ i : { i : Fin d₁ // f i = j }, n i.1) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])

/-- Index equivalence for `relabel` along any `f : Fin d₁ → Fin d₂`. -/
private noncomputable def relabelIdxEquiv {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂) (n : Fin d₁ → ℕ) :
    (∀ i : Fin d₁, Fin (n i)) ≃
      (∀ j : Fin d₂, Fin (∏ i : { i : Fin d₁ // f i = j }, n i.1)) where
  toFun idx j := fiberEquiv f n j (fun i => idx i.1)
  invFun idx₂ i := ((fiberEquiv f n (f i)).symm (idx₂ (f i))) ⟨i, rfl⟩
  left_inv idx := by
    funext i
    simp only [Equiv.symm_apply_apply]
  right_inv idx₂ := by
    funext j
    change fiberEquiv f n j (fun i => ((fiberEquiv f n (f i.1)).symm (idx₂ (f i.1))) ⟨i.1, rfl⟩) =
      idx₂ j
    have : (fun i : { i : Fin d₁ // f i = j } =>
        ((fiberEquiv f n (f i.1)).symm (idx₂ (f i.1))) ⟨i.1, rfl⟩) =
        (fiberEquiv f n j).symm (idx₂ j) := by
      funext ⟨i, hi⟩
      subst hi; rfl
    rw [this, Equiv.apply_symm_apply]

/-- Relabel and group modes of a `CoordObj` along any `f : Fin d₁ → Fin d₂`. -/
@[reducible] private noncomputable def relabel {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂)
    (X : CoordObj K d₁) : CoordObj K d₂ where
  dims := fun j => ∏ i : { i : Fin d₁ // f i = j }, X.dims i.1
  entry := fun idx₂ => X.entry ((relabelIdxEquiv f X.dims).symm idx₂)

/-- `relabel` preserves nonvanishing. -/
private lemma relabel_neZero [Zero K] {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂) {X : CoordObj K d₁}
    (hX : X.NeZero) : (relabel f X).NeZero := by
  obtain ⟨idx, hidx⟩ := hX
  exact ⟨relabelIdxEquiv f X.dims idx, by simpa [relabel] using hidx⟩

/-- Reflexivity of `ORestrict` whenever `0, 1 ∈ O`. -/
private lemma oRestrict_refl [CommSemiring K] {O : Set K} (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O)
    (X : CoordObj K d) : ORestrict O X X := by
  refine ⟨fun s i j => if i = j then 1 else 0,
    fun s i j => by dsimp only []; split_ifs <;> assumption, ?_⟩
  intro idx₁
  rw [Finset.sum_eq_single idx₁]
  · simp
  · intro idx₂ _ hne
    have hnot : ∃ s, idx₁ s ≠ idx₂ s := by
      by_contra h; push Not at h; exact hne (funext h).symm
    obtain ⟨s₀, hs₀⟩ := hnot
    have hprod0 : (∏ s : Fin d, if idx₁ s = idx₂ s then (1 : K) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀])
    rw [hprod0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ idx₁) h

/-- Transitivity of `ORestrict` whenever `O` is closed under `+` and `*` with `0 ∈ O`. -/
private lemma oRestrict_trans [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (hadd : ∀ a ∈ O, ∀ b ∈ O, a + b ∈ O) (hmul : ∀ a ∈ O, ∀ b ∈ O, a * b ∈ O)
    {X Y Z : CoordObj K d} (hXY : ORestrict O X Y) (hYZ : ORestrict O Y Z) :
    ORestrict O X Z := by
  obtain ⟨M₁, hM₁O, hM₁⟩ := hXY
  obtain ⟨M₂, hM₂O, hM₂⟩ := hYZ
  have hsumO : ∀ {ι : Type} (t : Finset ι) (g : ι → K), (∀ i ∈ t, g i ∈ O) → (∑ i ∈ t, g i) ∈ O := by
    intro ι t g hg
    induction t using Finset.induction_on with
    | empty => simpa using h0
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact hadd _ (hg a (Finset.mem_insert_self _ _)) _
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
  refine ⟨fun s i k => ∑ j : Fin (Y.dims s), M₁ s i j * M₂ s j k, ?_, ?_⟩
  · intro s i k
    exact hsumO _ _ fun j _ => hmul _ (hM₁O s i j) _ (hM₂O s j k)
  · intro idx₁
    rw [hM₁ idx₁]
    simp_rw [hM₂, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx₃ _ => ?_
    calc ∑ idx₂ : ∀ s, Fin (Y.dims s),
            (Z.entry idx₃ * ∏ s, M₂ s (idx₂ s) (idx₃ s)) * ∏ s, M₁ s (idx₁ s) (idx₂ s)
        = Z.entry idx₃ * ∑ idx₂ : ∀ s, Fin (Y.dims s),
            ∏ s, (M₁ s (idx₁ s) (idx₂ s) * M₂ s (idx₂ s) (idx₃ s)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx₂ _ => ?_
          rw [mul_assoc, ← Finset.prod_mul_distrib]
          congr 1; refine Finset.prod_congr rfl fun s _ => mul_comm _ _
      _ = Z.entry idx₃ * ∏ s : Fin d, ∑ j : Fin (Y.dims s), M₁ s (idx₁ s) j * M₂ s j (idx₃ s) := by
          congr 1
          exact (Fintype.prod_sum fun s j => M₁ s (idx₁ s) j * M₂ s j (idx₃ s)).symm

/-- Permutation-of-indices `O`-isomorphism when each mode has a bijection `e s : Fin (X.dims s) ≃ Fin (Y.dims s)`. -/
private lemma oIso_of_modeEquivs [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O)
    {X Y : CoordObj K d}
    (e : ∀ s : Fin d, Fin (X.dims s) ≃ Fin (Y.dims s))
    (hent : ∀ idx, X.entry idx = Y.entry (fun s => e s (idx s))) :
    OIso O X Y := by
  constructor
  · refine ⟨fun s i j => if e s i = j then 1 else 0,
      fun s i j => by dsimp only []; split_ifs <;> assumption, ?_⟩
    intro idx₁
    rw [Finset.sum_eq_single (fun s => e s (idx₁ s))]
    · simp [hent idx₁]
    · intro idx₂ _ hne
      have hnot : ∃ s, e s (idx₁ s) ≠ idx₂ s := by
        by_contra h; push Not at h; exact hne (funext h).symm
      obtain ⟨s₀, hs₀⟩ := hnot
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine ⟨fun s j i => if (e s).symm j = i then 1 else 0,
      fun s j i => by dsimp only []; split_ifs <;> assumption, ?_⟩
    intro idx₂
    rw [Finset.sum_eq_single (fun s => (e s).symm (idx₂ s))]
    · simp [hent (fun s => (e s).symm (idx₂ s))]
    · intro idx₁ _ hne
      have hnot : ∃ s, (e s).symm (idx₂ s) ≠ idx₁ s := by
        by_contra h; push Not at h; exact hne (funext h).symm
      obtain ⟨s₀, hs₀⟩ := hnot
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `OIso` via an injection on each mode preserving nonzero entries. -/
private lemma oIso_of_subblock [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O)
    {X Y : CoordObj K d}
    (e : ∀ s : Fin d, Fin (X.dims s) → Fin (Y.dims s))
    (he_inj : ∀ s, Function.Injective (e s))
    (hent : ∀ idx, X.entry idx = Y.entry (fun s => e s (idx s)))
    (hzero : ∀ idx₂, (¬ ∃ idx₁ : ∀ s : Fin d, Fin (X.dims s), (fun s => e s (idx₁ s)) = idx₂) →
      Y.entry idx₂ = 0) :
    OIso O X Y := by
  constructor
  · refine ⟨fun s i j => if e s i = j then 1 else 0,
      fun s i j => by dsimp only []; split_ifs <;> assumption, ?_⟩
    intro idx₁
    rw [Finset.sum_eq_single (fun s => e s (idx₁ s))]
    · simp [hent idx₁]
    · intro idx₂ _ hne
      have hnot : ∃ s, e s (idx₁ s) ≠ idx₂ s := by
        by_contra h; push Not at h; exact hne (funext h).symm
      obtain ⟨s₀, hs₀⟩ := hnot
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine ⟨fun s j i => if e s i = j then 1 else 0,
      fun s j i => by dsimp only []; split_ifs <;> assumption, ?_⟩
    intro idx₂
    by_cases hex : ∃ idx₁ : ∀ s : Fin d, Fin (X.dims s), (fun s => e s (idx₁ s)) = idx₂
    · obtain ⟨idx₁, rfl⟩ := hex
      rw [Finset.sum_eq_single idx₁]
      · simp [hent idx₁]
      · intro idx' _ hne
        have hnot : ∃ s, idx' s ≠ idx₁ s := by
          by_contra h; push Not at h; exact hne (funext h)
        obtain ⟨s₀, hs₀⟩ := hnot
        have hne_e : e s₀ (idx' s₀) ≠ e s₀ (idx₁ s₀) := fun h => hs₀ (he_inj s₀ h)
        rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hne_e]), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hzero idx₂ hex]
      symm
      refine Finset.sum_eq_zero fun idx₁ _ => ?_
      have hnot : ∃ s, e s (idx₁ s) ≠ idx₂ s := by
        by_contra h; push Not at h; exact hex ⟨idx₁, funext h⟩
      obtain ⟨s₀, hs₀⟩ := hnot
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]

/-- Functoriality of `kron` under `ORestrict`. -/
private lemma oRestrict_kron [CommSemiring K] {O : Set K}
    (hmul : ∀ a ∈ O, ∀ b ∈ O, a * b ∈ O)
    {X₁ Y₁ X₂ Y₂ : CoordObj K d}
    (h₁ : ORestrict O X₁ Y₁) (h₂ : ORestrict O X₂ Y₂) :
    ORestrict O (kron X₁ X₂) (kron Y₁ Y₂) := by
  obtain ⟨M₁, hM₁O, hM₁⟩ := h₁
  obtain ⟨M₂, hM₂O, hM₂⟩ := h₂
  refine ⟨fun s i j =>
      M₁ s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      M₂ s (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2,
    fun s i j => hmul _ (hM₁O s _ _) _ (hM₂O s _ _), ?_⟩
  intro idx₁
  change X₁.entry (fun s => (finProdFinEquiv.symm (idx₁ s)).1) *
      X₂.entry (fun s => (finProdFinEquiv.symm (idx₁ s)).2) = _
  rw [hM₁, hM₂, Finset.sum_mul_sum]
  let e : (∀ s, Fin (Y₁.dims s)) × (∀ s, Fin (Y₂.dims s)) ≃
      (∀ s, Fin (Y₁.dims s * Y₂.dims s)) :=
    { toFun := fun p s => finProdFinEquiv (p.1 s, p.2 s)
      invFun := fun idx => (fun s => (finProdFinEquiv.symm (idx s)).1,
        fun s => (finProdFinEquiv.symm (idx s)).2)
      left_inv := fun ⟨a, b⟩ => Prod.ext (by funext s; simp) (by funext s; simp)
      right_inv := fun idx => by funext s; exact Equiv.apply_symm_apply finProdFinEquiv (idx s) }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun ⟨a, b⟩ => ?_
  simp only [e, Equiv.coe_fn_mk, kronCoord, Equiv.symm_apply_apply]
  rw [Finset.prod_mul_distrib]
  ring

/-- Functoriality of `add` under `ORestrict`. -/
private lemma oRestrict_add [CommSemiring K] {O : Set K} (h0 : (0 : K) ∈ O)
    {X₁ Y₁ X₂ Y₂ : CoordObj K d}
    (h₁ : ORestrict O X₁ Y₁) (h₂ : ORestrict O X₂ Y₂) :
    ORestrict O (add X₁ X₂) (add Y₁ Y₂) := by
  obtain ⟨M₁, hM₁O, hM₁⟩ := h₁
  obtain ⟨M₂, hM₂O, hM₂⟩ := h₂
  let M : ∀ s : Fin d, Fin (X₁.dims s + X₂.dims s) → Fin (Y₁.dims s + Y₂.dims s) → K :=
    fun s i j =>
      if hi : i.1 < X₁.dims s then
        if hj : j.1 < Y₁.dims s then M₁ s ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else
        if hj : Y₁.dims s ≤ j.1 then
          M₂ s ⟨i.1 - X₁.dims s, by omega⟩ ⟨j.1 - Y₁.dims s, by omega⟩
        else 0
  have hMO : ∀ s i j, M s i j ∈ O := fun s i j => by
    dsimp only [M]; split_ifs
    · exact hM₁O s _ _
    · exact h0
    · exact hM₂O s _ _
    · exact h0
  refine ⟨M, hMO, ?_⟩
  intro idx₁
  dsimp only [add, addCoord]
  split_ifs with h1 h2
  · rw [hM₁]
    let emb : (∀ s, Fin (Y₁.dims s)) → (∀ s, Fin (Y₁.dims s + Y₂.dims s)) :=
      fun a s => ⟨(a s).1, by have := (a s).2; omega⟩
    have hemb_inj : Function.Injective emb := fun a b h => funext fun s =>
      Fin.ext (by have := congrArg (fun f => (f s).1) h; exact this)
    symm
    rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun a _ b _ hab => hemb_inj hab)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hY1 : ∀ s, (emb a s).1 < Y₁.dims s := fun s => (a s).2
      simp only [dif_pos hY1, emb]
      congr 1
      refine Finset.prod_congr rfl fun s _ => ?_
      simp [M, h1 s, (a s).2]
    · intro idx₂ _ hnot
      by_cases hj1 : ∀ s, (idx₂ s).1 < Y₁.dims s
      · exfalso; apply hnot
        exact Finset.mem_image.mpr ⟨fun s => ⟨(idx₂ s).1, hj1 s⟩, Finset.mem_univ _,
          funext fun s => Fin.ext rfl⟩
      · push Not at hj1
        obtain ⟨s₀, hs₀⟩ := hj1
        have hM0 : M s₀ (idx₁ s₀) (idx₂ s₀) = 0 := by
          simp [M, h1 s₀, not_lt.mpr hs₀]
        rw [Finset.prod_eq_zero (Finset.mem_univ s₀) hM0, mul_zero]
  · rw [hM₂]
    let emb : (∀ s, Fin (Y₂.dims s)) → (∀ s, Fin (Y₁.dims s + Y₂.dims s)) :=
      fun a s => ⟨Y₁.dims s + (a s).1, by have := (a s).2; omega⟩
    have hemb_inj : Function.Injective emb := fun a b h => funext fun s =>
      Fin.ext (by have := congrArg (fun f => (f s).1) h; dsimp only [emb] at this; omega)
    symm
    rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun a _ b _ hab => hemb_inj hab)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hnot1 : ¬ ∀ s, (emb a s).1 < Y₁.dims s := fun hall => by
        by_cases hd0 : d = 0
        · subst hd0; exact h1 (fun s => Fin.elim0 s)
        · have := hall ⟨0, Nat.pos_of_ne_zero hd0⟩; simp [emb] at this
      have hge1 : ∀ s, Y₁.dims s ≤ (emb a s).1 := fun s => Nat.le_add_right _ _
      simp only [dif_neg hnot1, dif_pos hge1, emb]
      congr 1
      · congr 1; funext s; apply Fin.ext; simp
      · refine Finset.prod_congr rfl fun s _ => ?_
        have hni : ¬ (idx₁ s).1 < X₁.dims s := not_lt.mpr (h2 s)
        have hge : Y₁.dims s ≤ Y₁.dims s + (a s).1 := Nat.le_add_right _ _
        simp only [M, dif_neg hni, dif_pos hge]
        congr 1; apply Fin.ext; simp
    · intro idx₂ _ hnot
      by_cases hj2 : ∀ s, Y₁.dims s ≤ (idx₂ s).1
      · exfalso; apply hnot
        exact Finset.mem_image.mpr
          ⟨fun s => ⟨(idx₂ s).1 - Y₁.dims s, by have := (idx₂ s).2; have := hj2 s; omega⟩,
           Finset.mem_univ _, funext fun s => Fin.ext (by dsimp only [emb]; have := hj2 s; omega)⟩
      · push Not at hj2
        obtain ⟨s₀, hs₀⟩ := hj2
        have hM0 : M s₀ (idx₁ s₀) (idx₂ s₀) = 0 := by
          simp [M, not_lt.mpr (h2 s₀), not_le.mpr hs₀]
        rw [Finset.prod_eq_zero (Finset.mem_univ s₀) hM0, mul_zero]
  · symm
    push Not at h1 h2
    obtain ⟨s₁, hs₁⟩ := h1
    obtain ⟨s₂, hs₂⟩ := h2
    refine Finset.sum_eq_zero fun idx₂ _ => ?_
    split_ifs with hj1 hj2
    · have hM0 : M s₁ (idx₁ s₁) (idx₂ s₁) = 0 := by
        simp [M, not_lt.mpr hs₁, not_le.mpr (hj1 s₁)]
      rw [Finset.prod_eq_zero (Finset.mem_univ s₁) hM0, mul_zero]
    · have hM0 : M s₂ (idx₁ s₂) (idx₂ s₂) = 0 := by
        simp [M, hs₂, not_lt.mpr (hj2 s₂)]
      rw [Finset.prod_eq_zero (Finset.mem_univ s₂) hM0, mul_zero]
    · rw [zero_mul]

/-- Entrywise sum `c₁ + c₂` restricts to direct sum `add c₁ c₂` via `[I, I]`. -/
private lemma oRestrict_entryAdd_add [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) (hd : 0 < d)
    {n : Fin d → ℕ} (c₁ c₂ : (∀ s, Fin (n s)) → K) :
    ORestrict O (entryAdd c₁ c₂) (add ⟨n, c₁⟩ ⟨n, c₂⟩) := by
  let M : ∀ s : Fin d, Fin (n s) → Fin (n s + n s) → K :=
    fun s i j => if j.1 = i.1 ∨ j.1 = n s + i.1 then 1 else 0
  refine ⟨M, fun s i j => by dsimp only [M]; split_ifs <;> assumption, ?_⟩
  intro idx₁
  have hlt_all : ∀ s, (idx₁ s).1 < n s := fun s => (idx₁ s).2
  let p₁ : ∀ s, Fin (n s + n s) := fun s => ⟨(idx₁ s).1, by have := hlt_all s; omega⟩
  let p₂ : ∀ s, Fin (n s + n s) := fun s => ⟨n s + (idx₁ s).1, by have := hlt_all s; omega⟩
  have hp_ne : p₁ ≠ p₂ := by
    intro h
    have h0' := congrArg (fun f => (f ⟨0, hd⟩).1) h
    have hlt := hlt_all ⟨0, hd⟩
    dsimp only [p₁, p₂] at h0'
    omega
  change c₁ idx₁ + c₂ idx₁ = ∑ idx₂ : ∀ s, Fin (n s + n s), addCoord c₁ c₂ idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)
  symm
  rw [← Finset.sum_subset (s₁ := ({p₁, p₂} : Finset _)) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hp_ne]
    have h1a : ∀ s, (p₁ s).1 < n s := fun s => hlt_all s
    have h2a : ¬ ∀ s, (p₂ s).1 < n s := fun hall => by
      have := hall ⟨0, hd⟩; dsimp only [p₂] at this; omega
    have h2b : ∀ s, n s ≤ (p₂ s).1 := fun s => Nat.le_add_right _ _
    have hp1M : (∏ s : Fin d, M s (idx₁ s) (p₁ s)) = 1 :=
      Finset.prod_eq_one fun s _ => by simp [M, p₁]
    have hp2M : (∏ s : Fin d, M s (idx₁ s) (p₂ s)) = 1 :=
      Finset.prod_eq_one fun s _ => by simp [M, p₂]
    rw [hp1M, hp2M, mul_one, mul_one]
    dsimp only [addCoord]
    rw [dif_pos h1a, dif_neg h2a, dif_pos h2b]
    congr 1
    · congr 1; funext s; apply Fin.ext; simp [p₂]
  · intro idx₂ _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    dsimp only [addCoord]
    split_ifs with h1' h2'
    · have hex : ∃ s, (idx₂ s).1 ≠ (idx₁ s).1 := by
        by_contra hall; push Not at hall
        exact hnot.1 (funext fun s => Fin.ext (hall s))
      obtain ⟨s₀, hs₀⟩ := hex
      have hM0 : M s₀ (idx₁ s₀) (idx₂ s₀) = 0 := by
        dsimp only [M]; rw [if_neg]; push Not
        exact ⟨hs₀, by have := h1' s₀; omega⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) hM0, mul_zero]
    · have hex : ∃ s, (idx₂ s).1 ≠ n s + (idx₁ s).1 := by
        by_contra hall; push Not at hall
        exact hnot.2 (funext fun s => Fin.ext (hall s))
      obtain ⟨s₀, hs₀⟩ := hex
      have hM0 : M s₀ (idx₁ s₀) (idx₂ s₀) = 0 := by
        dsimp only [M]; rw [if_neg]; push Not
        exact ⟨by have := h2' s₀; have := hlt_all s₀; omega, hs₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) hM0, mul_zero]
    · rw [zero_mul]


private lemma oRestrict_one_of_unit [CommRing K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) (hd : 0 < d)
    {X : CoordObj K d} {idx₀ : ∀ s, Fin (X.dims s)} {inv : K}
    (hinvO : inv ∈ O) (hinv : X.entry idx₀ * inv = 1) :
    ORestrict O one X := by
  let s₀ : Fin d := ⟨0, hd⟩
  let M : ∀ s : Fin d, Fin 1 → Fin (X.dims s) → K :=
    fun s _ j => if j = idx₀ s then (if s = s₀ then inv else 1) else 0
  refine ⟨M, fun s i j => by dsimp only [M]; split_ifs <;> assumption, ?_⟩
  intro idx₁
  change (1 : K) = ∑ idx₂, X.entry idx₂ * ∏ s : Fin d, M s (idx₁ s) (idx₂ s)
  symm
  rw [Finset.sum_eq_single idx₀]
  · have hprod : (∏ s : Fin d, M s (idx₁ s) (idx₀ s)) = inv := by
      rw [Finset.prod_eq_single s₀]
      · simp [M]
      · intro s _ hs; simp [M, hs]
      · intro h; exact absurd (Finset.mem_univ s₀) h
    rw [hprod, hinv]
  · intro idx₂ _ hne
    have hex : ∃ s, idx₂ s ≠ idx₀ s := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨s₁, hs₁⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ s₁) (by simp [M, hs₁]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ idx₀) h

/-- Every `O`-entry coordinate tensor restricts to `diag (∏ s, X.dims s)`. -/
private lemma oRestrict_le_diag_of_O [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) (hd : 0 < d)
    {X : CoordObj K d} (hXO : ∀ idx, X.entry idx ∈ O) :
    ORestrict O X (diag (∏ s : Fin d, X.dims s)) := by
  let N : ℕ := ∏ s : Fin d, X.dims s
  let e : (∀ s : Fin d, Fin (X.dims s)) ≃ Fin N :=
    Fintype.equivFinOfCardEq (by simp [N, Fintype.card_pi, Fintype.card_fin])
  let s₀ : Fin d := ⟨0, hd⟩
  let M : ∀ s : Fin d, Fin (X.dims s) → Fin N → K :=
    fun s i j => if (e.symm j) s = i then (if s = s₀ then X.entry (e.symm j) else 1) else 0
  refine ⟨M, fun s i j => by
    dsimp only [M]; split_ifs <;> first | exact h0 | exact h1 | exact hXO _, ?_⟩
  intro idx₁
  symm
  let p : ∀ _ : Fin d, Fin N := fun _ => e idx₁
  change ∑ idx₂ : ∀ _ : Fin d, Fin N, diagCoord N idx₂ * ∏ s, M s (idx₁ s) (idx₂ s) = X.entry idx₁
  rw [Finset.sum_eq_single p]
  · have hdiag : diagCoord (A := K) N p = 1 := by simp [diagCoord, p]
    rw [hdiag, one_mul, Finset.prod_eq_single s₀]
    · simp [M, p]
    · intro s _ hs; simp [M, p, hs]
    · intro h; exact absurd (Finset.mem_univ s₀) h
  · intro idx₂ _ hne
    by_cases hconst : ∀ s t : Fin d, idx₂ s = idx₂ t
    · let j : Fin N := idx₂ s₀
      have hj_eq : ∀ s, idx₂ s = j := fun s => hconst s s₀
      have hj_ne : j ≠ e idx₁ := fun h => hne (funext fun s => (hj_eq s).trans h)
      have hex : ∃ s, (e.symm j) s ≠ idx₁ s := by
        by_contra hall; push Not at hall
        exact hj_ne (e.symm.injective (by rw [e.symm_apply_apply]; exact funext hall))
      obtain ⟨s₁, hs₁⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s₁) (by simp [M, hj_eq s₁, hs₁]), mul_zero]
    · simp [diagCoord, hconst]
  · intro h; exact absurd (Finset.mem_univ p) h


private lemma oRestrict_relabel [CommSemiring K] {O : Set K}
    (h1 : (1 : K) ∈ O) (hmul : ∀ a ∈ O, ∀ b ∈ O, a * b ∈ O)
    {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂) {X Y : CoordObj K d₁} (hXY : ORestrict O X Y) :
    ORestrict O (relabel f X) (relabel f Y) := by
  obtain ⟨M, hMO, hM⟩ := hXY
  have hprodO : ∀ {ι : Type} (t : Finset ι) (g : ι → K), (∀ i ∈ t, g i ∈ O) → (∏ i ∈ t, g i) ∈ O := by
    intro ι t g hg
    induction t using Finset.induction_on with
    | empty => simpa using h1
    | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      exact hmul _ (hg a (Finset.mem_insert_self _ _)) _
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
  let M' : ∀ j : Fin d₂, Fin ((relabel f X).dims j) → Fin ((relabel f Y).dims j) → K :=
    fun j a b =>
      ∏ i : { i : Fin d₁ // f i = j },
        M i.1 ((fiberEquiv f X.dims j).symm a i) ((fiberEquiv f Y.dims j).symm b i)
  refine ⟨M', fun j a b => hprodO _ _ fun i _ => hMO i.1 _ _, ?_⟩
  intro idx₁
  change X.entry ((relabelIdxEquiv f X.dims).symm idx₁) =
    ∑ idx₂, Y.entry ((relabelIdxEquiv f Y.dims).symm idx₂) * ∏ j, M' j (idx₁ j) (idx₂ j)
  rw [hM]
  refine Fintype.sum_equiv (relabelIdxEquiv f Y.dims) _ _ fun idx₂ => ?_
  simp only [Equiv.symm_apply_apply]
  congr 1
  have hfib : (∏ j : Fin d₂, ∏ i : { i : Fin d₁ // f i = j },
      M i.1 ((relabelIdxEquiv f X.dims).symm idx₁ i.1) (idx₂ i.1)) =
      ∏ i : Fin d₁, M i ((relabelIdxEquiv f X.dims).symm idx₁ i) (idx₂ i) := by
    rw [← Fintype.prod_sigma']
    let eSig : (Σ j : Fin d₂, { i : Fin d₁ // f i = j }) ≃ Fin d₁ :=
      { toFun := fun p => p.2.1
        invFun := fun i => ⟨f i, ⟨i, rfl⟩⟩
        left_inv := fun ⟨j, ⟨i, hi⟩⟩ => by subst hi; rfl
        right_inv := fun _ => rfl }
    exact Fintype.prod_equiv eSig _ _ (fun _ => rfl)
  rw [← hfib]
  refine Finset.prod_congr rfl fun j _ => ?_
  dsimp only [M', relabelIdxEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
  subst hi
  simp only [Equiv.symm_apply_apply]

/-- `relabel` commutes with `kron` up to `O`-isomorphism. -/
private lemma oIso_relabel_kron [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O)
    {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂) (X Y : CoordObj K d₁) :
    OIso O (relabel f (kron X Y)) (kron (relabel f X) (relabel f Y)) := by
  let e : ∀ j : Fin d₂, Fin ((relabel f (kron X Y)).dims j) ≃
      Fin ((kron (relabel f X) (relabel f Y)).dims j) := fun j =>
    (fiberEquiv f (kron X Y).dims j).symm.trans
      (((Equiv.piCongrRight fun _ : { i : Fin d₁ // f i = j } => finProdFinEquiv.symm).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)).trans
        ((Equiv.prodCongr (fiberEquiv f X.dims j) (fiberEquiv f Y.dims j)).trans finProdFinEquiv))
  refine oIso_of_modeEquivs h0 h1 e ?_
  intro idx
  change X.entry _ * Y.entry _ = X.entry _ * Y.entry _
  congr 1
  · congr 1; funext i
    simp [relabelIdxEquiv, e]
  · congr 1; funext i
    simp [relabelIdxEquiv, e]

/-- For surjective `f`, `diag q ≅_O relabel f (diag q)`. -/
private lemma oIso_relabel_diag_of_surj [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O)
    {d₁ d₂ : ℕ} {f : Fin d₁ → Fin d₂} (hf : Function.Surjective f) (q : ℕ) :
    OIso O (diag (K := K) (d := d₂) q) (relabel f (diag (K := K) (d := d₁) q)) := by
  let emb : ∀ j : Fin d₂, Fin q → Fin ((relabel f (diag (K := K) q)).dims j) :=
    fun j a => fiberEquiv f (fun _ => q) j (fun _ => a)
  have hemb_inj : ∀ j : Fin d₂, Function.Injective (emb j) := fun j a b hab => by
    have hfun := (fiberEquiv f (fun _ => q) j).injective hab
    obtain ⟨i₀, hi₀⟩ := hf j
    exact congrFun hfun ⟨i₀, hi₀⟩
  refine oIso_of_subblock h0 h1 emb hemb_inj ?_ ?_
  · intro idx
    change diagCoord q idx = diagCoord q ((relabelIdxEquiv f (fun _ => q)).symm (fun j => emb j (idx j)))
    have hsimp : ∀ i : Fin d₁, (relabelIdxEquiv f (fun _ => q)).symm (fun j => emb j (idx j)) i = idx (f i) := by
      intro i; simp [relabelIdxEquiv, emb]
    simp only [diagCoord, hsimp]
    by_cases h1' : ∀ s t : Fin d₂, idx s = idx t
    · rw [if_pos h1', if_pos (fun s t => h1' (f s) (f t))]
    · rw [if_neg h1', if_neg]
      intro h2'; apply h1'; intro j₁ j₂
      obtain ⟨i₁, rfl⟩ := hf j₁
      obtain ⟨i₂, rfl⟩ := hf j₂
      exact h2' i₁ i₂
  · intro idx₂ hnot
    change diagCoord q ((relabelIdxEquiv f (fun _ => q)).symm idx₂) = 0
    dsimp only [diagCoord]
    rw [if_neg]
    intro hall
    apply hnot
    have hconst : ∀ (j : Fin d₂) (a b : { i : Fin d₁ // f i = j }),
        (fiberEquiv f (fun _ => q) j).symm (idx₂ j) a =
        (fiberEquiv f (fun _ => q) j).symm (idx₂ j) b := fun j a b => by
      rcases a with ⟨ia, hia⟩
      rcases b with ⟨ib, hib⟩
      have ha := hall ia ib
      dsimp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk] at ha
      have h1 : (fiberEquiv f (fun _ => q) (f ia)).symm (idx₂ (f ia)) ⟨ia, rfl⟩ =
          (fiberEquiv f (fun _ => q) j).symm (idx₂ j) ⟨ia, hia⟩ := by cases hia; rfl
      have h2 : (fiberEquiv f (fun _ => q) (f ib)).symm (idx₂ (f ib)) ⟨ib, rfl⟩ =
          (fiberEquiv f (fun _ => q) j).symm (idx₂ j) ⟨ib, hib⟩ := by cases hib; rfl
      exact h1.symm.trans (ha.trans h2)
    refine ⟨fun j => (fiberEquiv f (fun _ => q) j).symm (idx₂ j) ⟨(hf j).choose, (hf j).choose_spec⟩, ?_⟩
    funext j
    dsimp only [emb]
    conv_rhs => rw [← (fiberEquiv f (fun _ => q) j).apply_symm_apply (idx₂ j)]
    congr 1; funext a
    exact hconst j ⟨(hf j).choose, (hf j).choose_spec⟩ a

/-- For surjective `f`, `add (relabel f X) (relabel f Y) ≅_O relabel f (add X Y)`. -/
private lemma oIso_relabel_add_of_surj [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) {d₁ d₂ : ℕ} (hd₂ : 0 < d₂)
    {f : Fin d₁ → Fin d₂} (hf : Function.Surjective f) (X Y : CoordObj K d₁) :
    OIso O (add (relabel f X) (relabel f Y)) (relabel f (add X Y)) := by
  let emb : ∀ j : Fin d₂, Fin ((relabel f X).dims j + (relabel f Y).dims j) →
      Fin ((relabel f (add X Y)).dims j) := fun j a =>
    if h : a.1 < (relabel f X).dims j then
      fiberEquiv f (add X Y).dims j (fun i =>
        ⟨((fiberEquiv f X.dims j).symm ⟨a.1, h⟩ i).1,
          by have := ((fiberEquiv f X.dims j).symm ⟨a.1, h⟩ i).2
             change _ < X.dims i.1 + Y.dims i.1; omega⟩)
    else
      fiberEquiv f (add X Y).dims j (fun i =>
        let idxY : Fin (∏ i : { i : Fin d₁ // f i = j }, Y.dims i.1) :=
          ⟨a.1 - (relabel f X).dims j, by have := a.2; change _ < _ + (∏ i : { i : Fin d₁ // f i = j }, Y.dims i.1) at this; omega⟩
        ⟨X.dims i.1 + ((fiberEquiv f Y.dims j).symm idxY i).1,
          by have := ((fiberEquiv f Y.dims j).symm idxY i).2
             change _ < X.dims i.1 + Y.dims i.1; omega⟩)
  have hemb_inj : ∀ j : Fin d₂, Function.Injective (emb j) := fun j a b hab => by
    obtain ⟨i₀, hi₀⟩ := hf j
    dsimp only [emb] at hab
    by_cases ha : a.1 < (relabel f X).dims j <;> by_cases hb : b.1 < (relabel f X).dims j
    · rw [dif_pos ha, dif_pos hb] at hab
      have hfun := (fiberEquiv f (add X Y).dims j).injective hab
      have hXeq : (fiberEquiv f X.dims j).symm ⟨a.1, ha⟩ = (fiberEquiv f X.dims j).symm ⟨b.1, hb⟩ := by
        funext i; apply Fin.ext
        have hv := congrArg Fin.val (congrFun hfun i)
        simpa using hv
      have hmk := (fiberEquiv f X.dims j).symm.injective hXeq
      exact Fin.ext (by simpa using congrArg Fin.val hmk)
    · rw [dif_pos ha, dif_neg hb] at hab
      exfalso
      have hfun := (fiberEquiv f (add X Y).dims j).injective hab
      have hval := congrArg Fin.val (congrFun hfun ⟨i₀, hi₀⟩)
      have hlt := ((fiberEquiv f X.dims j).symm ⟨a.1, ha⟩ ⟨i₀, hi₀⟩).2
      dsimp only [] at hval; omega
    · rw [dif_neg ha, dif_pos hb] at hab
      exfalso
      have hfun := (fiberEquiv f (add X Y).dims j).injective hab
      have hval := congrArg Fin.val (congrFun hfun ⟨i₀, hi₀⟩)
      have hlt := ((fiberEquiv f X.dims j).symm ⟨b.1, hb⟩ ⟨i₀, hi₀⟩).2
      dsimp only [] at hval; omega
    · rw [dif_neg ha, dif_neg hb] at hab
      have hfun := (fiberEquiv f (add X Y).dims j).injective hab
      have hYeq : (fiberEquiv f Y.dims j).symm
            ⟨a.1 - (relabel f X).dims j, by have := a.2; change _ < _ + (∏ i : { i : Fin d₁ // f i = j }, Y.dims i.1) at this; omega⟩ =
          (fiberEquiv f Y.dims j).symm
            ⟨b.1 - (relabel f X).dims j, by have := b.2; change _ < _ + (∏ i : { i : Fin d₁ // f i = j }, Y.dims i.1) at this; omega⟩ := by
        funext i; apply Fin.ext
        have hval := congrArg Fin.val (congrFun hfun i)
        dsimp only [relabel] at hval ⊢
        omega
      have hval := congrArg Fin.val ((fiberEquiv f Y.dims j).symm.injective hYeq)
      dsimp only [relabel] at ha hb hval
      exact Fin.ext (by omega)
  refine oIso_of_subblock h0 h1 emb hemb_inj ?_ ?_
  · intro idx
    change addCoord (relabel f X).entry (relabel f Y).entry idx =
      addCoord X.entry Y.entry ((relabelIdxEquiv f (add X Y).dims).symm (fun j => emb j (idx j)))
    dsimp only [addCoord]
    by_cases h1a : ∀ j, (idx j).1 < (relabel f X).dims j
    · have h1b : ∀ i : Fin d₁, ((relabelIdxEquiv f (add X Y).dims).symm (fun j => emb j (idx j)) i).1 < X.dims i := by
        intro i
        simp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk, emb, dif_pos (h1a (f i)), Equiv.symm_apply_apply]
        exact ((fiberEquiv f X.dims (f i)).symm ⟨(idx (f i)).1, h1a (f i)⟩ ⟨i, rfl⟩).2
      rw [dif_pos h1a, dif_pos h1b]
      congr 1; funext i; apply Fin.ext
      simp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk, emb, dif_pos (h1a (f i)), Equiv.symm_apply_apply]
    · by_cases h2a : ∀ j, (relabel f X).dims j ≤ (idx j).1
      · have h1b : ¬ ∀ i : Fin d₁, ((relabelIdxEquiv f (add X Y).dims).symm (fun j => emb j (idx j)) i).1 < X.dims i := by
          intro hall
          obtain ⟨i₀, hi₀⟩ := hf ⟨0, hd₂⟩
          have h := hall i₀
          have hge0 : (relabel f X).dims (f i₀) ≤ (idx (f i₀)).1 := hi₀.symm ▸ h2a ⟨0, hd₂⟩
          simp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk, emb, dif_neg (not_lt.mpr hge0),
            Equiv.symm_apply_apply] at h
          omega
        have h2b : ∀ i : Fin d₁, X.dims i ≤ ((relabelIdxEquiv f (add X Y).dims).symm (fun j => emb j (idx j)) i).1 := by
          intro i
          simp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk, emb,
            dif_neg (not_lt.mpr (h2a (f i))), Equiv.symm_apply_apply]
          omega
        rw [dif_neg h1a, dif_pos h2a, dif_neg h1b, dif_pos h2b]
        congr 1; funext i; apply Fin.ext
        simp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk, emb,
          dif_neg (not_lt.mpr (h2a (f i))), Equiv.symm_apply_apply]; omega
      · rw [dif_neg h1a, dif_neg h2a]
        push Not at h1a h2a
        obtain ⟨j₁, hj₁⟩ := h1a
        obtain ⟨j₂, hj₂⟩ := h2a
        obtain ⟨i₁, hi₁⟩ := hf j₁
        obtain ⟨i₂, hi₂⟩ := hf j₂
        have h1b : ¬ ∀ i : Fin d₁, ((relabelIdxEquiv f (add X Y).dims).symm (fun j => emb j (idx j)) i).1 < X.dims i := by
          intro hall
          have h := hall i₁
          have hge1 : (relabel f X).dims (f i₁) ≤ (idx (f i₁)).1 := hi₁.symm ▸ hj₁
          simp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk, emb, dif_neg (not_lt.mpr hge1),
            Equiv.symm_apply_apply] at h; omega
        have h2b : ¬ ∀ i : Fin d₁, X.dims i ≤ ((relabelIdxEquiv f (add X Y).dims).symm (fun j => emb j (idx j)) i).1 := by
          intro hall
          have h := hall i₂
          have hlt2 : (idx (f i₂)).1 < (relabel f X).dims (f i₂) := hi₂.symm ▸ hj₂
          simp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk, emb, dif_pos hlt2, Equiv.symm_apply_apply] at h
          have hlt := ((fiberEquiv f X.dims (f i₂)).symm ⟨(idx (f i₂)).1, hlt2⟩ ⟨i₂, rfl⟩).2
          omega
        rw [dif_neg h1b, dif_neg h2b]
  · intro idx₂ hnot
    change addCoord X.entry Y.entry ((relabelIdxEquiv f (add X Y).dims).symm idx₂) = 0
    dsimp only [addCoord]
    by_cases h1b : ∀ i : Fin d₁, ((relabelIdxEquiv f (add X Y).dims).symm idx₂ i).1 < X.dims i
    · exfalso; apply hnot
      let vX : ∀ j : Fin d₂, Fin ((relabel f X).dims j) := fun j =>
        fiberEquiv f X.dims j (fun i =>
          ⟨((fiberEquiv f (add X Y).dims j).symm (idx₂ j) i).1,
            by have := h1b i.1; dsimp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk] at this
               rcases i with ⟨ii, rfl⟩; exact this⟩)
      let idx₁ : ∀ j : Fin d₂, Fin ((relabel f X).dims j + (relabel f Y).dims j) := fun j =>
        ⟨(vX j).1, by have := (vX j).2; omega⟩
      refine ⟨idx₁, funext fun j => ?_⟩
      have hlt : (idx₁ j).1 < (relabel f X).dims j := (vX j).2
      dsimp only [emb]
      rw [dif_pos hlt]
      have hmk : (⟨(idx₁ j).1, hlt⟩ : Fin ((relabel f X).dims j)) = vX j := Fin.ext rfl
      conv_rhs => rw [← (fiberEquiv f (add X Y).dims j).apply_symm_apply (idx₂ j)]
      congr 1; funext i; apply Fin.ext; dsimp only []
      rw [hmk]; simp [vX]
    · by_cases h2b : ∀ i : Fin d₁, X.dims i ≤ ((relabelIdxEquiv f (add X Y).dims).symm idx₂ i).1
      · exfalso; apply hnot
        let vY : ∀ j : Fin d₂, Fin ((relabel f Y).dims j) := fun j =>
          fiberEquiv f Y.dims j (fun i =>
            ⟨((fiberEquiv f (add X Y).dims j).symm (idx₂ j) i).1 - X.dims i.1,
              by rcases i with ⟨ii, hii⟩
                 subst hii
                 have hge := h2b ii
                 have hlt := ((fiberEquiv f (add X Y).dims (f ii)).symm (idx₂ (f ii)) ⟨ii, rfl⟩).2
                 dsimp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk, add] at hge hlt ⊢
                 omega⟩)
        let idx₁ : ∀ j : Fin d₂, Fin ((relabel f X).dims j + (relabel f Y).dims j) := fun j =>
          ⟨(relabel f X).dims j + (vY j).1, by have := (vY j).2; omega⟩
        refine ⟨idx₁, funext fun j => ?_⟩
        have hge : ¬ (idx₁ j).1 < (relabel f X).dims j := by dsimp only [idx₁]; omega
        dsimp only [emb]
        rw [dif_neg hge]
        have hmk : (⟨(idx₁ j).1 - ∏ i : { i : Fin d₁ // f i = j }, X.dims i.1,
            by have := (vY j).2; dsimp only [idx₁, relabel] at this ⊢; omega⟩ :
            Fin (∏ i : { i : Fin d₁ // f i = j }, Y.dims i.1)) = vY j := by
          apply Fin.ext; dsimp only [idx₁, relabel]; omega
        conv_rhs => rw [← (fiberEquiv f (add X Y).dims j).apply_symm_apply (idx₂ j)]
        congr 1; funext ⟨ii, hii⟩; subst hii; apply Fin.ext; dsimp only []
        rw [hmk]; simp only [vY, Equiv.symm_apply_apply]
        have hge' := h2b ii; dsimp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk] at hge'; omega
      · rw [dif_neg h1b, dif_neg h2b]

/-! ### Closure lemmas and site-moving restriction on `CoordObj` -/


private lemma oRestrict_relabel_castAdd_close [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O)
    {m : ℕ} (X : CoordObj K (d + m))
    (ξ : ∀ r : Fin m, Fin (X.dims (Fin.natAdd d r)) → K) (hξO : ∀ r j, ξ r j ∈ O) :
    ORestrict O (relabel (Fin.castAdd m) (close X ξ)) X := by
  let ML : ∀ i : Fin d, Fin ((relabel (Fin.castAdd m) (close X ξ)).dims (Fin.castAdd m i)) →
      Fin (X.dims (Fin.castAdd m i)) → K := fun i a b =>
    if ((fiberEquiv (Fin.castAdd m) (close X ξ).dims (Fin.castAdd m i)).symm a ⟨i, rfl⟩) = b then 1 else 0
  let MR : ∀ r : Fin m, Fin ((relabel (Fin.castAdd m) (close X ξ)).dims (Fin.natAdd d r)) →
      Fin (X.dims (Fin.natAdd d r)) → K := fun r _ b => ξ r b
  let M : ∀ s : Fin (d + m), Fin ((relabel (Fin.castAdd m) (close X ξ)).dims s) →
      Fin (X.dims s) → K :=
    Fin.addCases (motive := fun s => Fin ((relabel (Fin.castAdd m) (close X ξ)).dims s) →
      Fin (X.dims s) → K) ML MR
  have hMO : ∀ s a b, M s a b ∈ O := fun s =>
    Fin.addCases (motive := fun s => ∀ a b, M s a b ∈ O)
      (fun i a b => by simp only [M, Fin.addCases_left, ML]; split_ifs <;> assumption)
      (fun r a b => by simp only [M, Fin.addCases_right, MR]; exact hξO r b) s
  refine ⟨M, hMO, ?_⟩
  intro idx₁
  let idx_d : ∀ i : Fin d, Fin (X.dims (Fin.castAdd m i)) :=
    (relabelIdxEquiv (Fin.castAdd m) (close X ξ).dims).symm idx₁
  change ∑ idx_m : ∀ r : Fin m, Fin (X.dims (Fin.natAdd d r)),
      X.entry (Fin.addCases (motive := fun s => Fin (X.dims s)) idx_d idx_m) *
      ∏ r : Fin m, ξ r (idx_m r) =
    ∑ idx₂ : ∀ s : Fin (d + m), Fin (X.dims s), X.entry idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)
  let eX : ((∀ i : Fin d, Fin (X.dims (Fin.castAdd m i))) ×
      (∀ r : Fin m, Fin (X.dims (Fin.natAdd d r)))) ≃ (∀ s : Fin (d + m), Fin (X.dims s)) :=
    { toFun := fun p => Fin.addCases (motive := fun s => Fin (X.dims s)) p.1 p.2
      invFun := fun idx => (fun i => idx (Fin.castAdd m i), fun r => idx (Fin.natAdd d r))
      left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun i => by simp) (funext fun r => by simp)
      right_inv := fun idx => funext fun s =>
        Fin.addCases (motive := fun s =>
          Fin.addCases (motive := fun s => Fin (X.dims s))
            (fun i => idx (Fin.castAdd m i)) (fun r => idx (Fin.natAdd d r)) s = idx s)
          (fun i => by simp) (fun r => by simp) s }
  symm
  refine (Fintype.sum_equiv eX.symm _ (fun p =>
      X.entry (Fin.addCases (motive := fun s => Fin (X.dims s)) p.1 p.2) *
      (∏ i : Fin d, ML i (idx₁ (Fin.castAdd m i)) (p.1 i)) *
      (∏ r : Fin m, ξ r (p.2 r))) (fun idx₂ => by
        have heq : Fin.addCases (motive := fun s => Fin (X.dims s))
            (eX.symm idx₂).1 (eX.symm idx₂).2 = idx₂ := eX.apply_symm_apply idx₂
        rw [heq, Fin.prod_univ_add (b := m) (f := fun s => M s (idx₁ s) (idx₂ s))]
        simp only [M, Fin.addCases_left, Fin.addCases_right, MR, eX, Equiv.coe_fn_symm_mk,
          mul_assoc])).trans ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single idx_d]
  · refine Finset.sum_congr rfl fun idx_m _ => ?_
    have hML1 : (∏ i : Fin d, ML i (idx₁ (Fin.castAdd m i)) (idx_d i)) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [ML, idx_d, relabelIdxEquiv]
    rw [hML1, mul_one]
  · intro a _ hne
    have hex : ∃ i, idx_d i ≠ a i := by
      by_contra hall; push Not at hall; exact hne (funext hall).symm
    obtain ⟨i₀, hi₀⟩ := hex
    have hML0 : (∏ i : Fin d, ML i (idx₁ (Fin.castAdd m i)) (a i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by dsimp only [ML]; rw [if_neg]; exact hi₀)
    exact Finset.sum_eq_zero fun idx_m _ => by rw [hML0, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ idx_d) h


private lemma oRestrict_move_one_leg [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O)
    {a b : Fin d} (hab : a ≠ b) (X : CoordObj K d) (ha1 : X.dims a = 1) :
    let q := X.dims b
    let fSwap : Fin d → Fin d := Equiv.swap a b
    ORestrict O (relabel fSwap X) (kron X (edge a b q)) := by
  intro q fSwap
  have hba : b ≠ a := hab.symm
  let getCoord : ∀ s : Fin d, Fin ((relabel fSwap X).dims s) → Fin (X.dims (fSwap s)) := fun s i =>
    (fiberEquiv fSwap X.dims s).symm i ⟨fSwap s, Equiv.swap_apply_self a b s⟩
  let M : ∀ s : Fin d, Fin ((relabel fSwap X).dims s) →
      Fin (X.dims s * (edge (K := K) a b q).dims s) → K := fun s i j =>
    let p := finProdFinEquiv.symm j
    if _ : s = a then
      if (getCoord s i).1 = p.2.1 then 1 else 0
    else if _ : s = b then
      if p.1.1 = p.2.1 then 1 else 0
    else
      if (getCoord s i).1 = p.1.1 then 1 else 0
  refine ⟨M, fun s i j => by dsimp only [M]; split_ifs <;> assumption, ?_⟩
  intro idx₁
  let c_a : Fin q := Fin.cast (by simp [fSwap, q]) (getCoord a (idx₁ a))
  have hXa_pos : 0 < X.dims a := by omega
  have hEd_a : (edge (K := K) a b q).dims a = q := by simp [edge, hab]
  have hEd_b : (edge (K := K) a b q).dims b = q := by simp [edge, hab]
  have hEd_o : ∀ s, s ≠ a → s ≠ b → (edge (K := K) a b q).dims s = 1 := fun s hsa hsb => by
    simp [edge, hab, hsa, hsb]
  let idx₂0 : ∀ s : Fin d, Fin (X.dims s * (edge (K := K) a b q).dims s) := fun s =>
    if hsa : s = a then
      finProdFinEquiv (⟨0, by rw [hsa]; exact hXa_pos⟩,
        ⟨c_a.1, by rw [hsa, hEd_a]; exact c_a.2⟩)
    else if hsb : s = b then
      finProdFinEquiv (⟨c_a.1, by rw [hsb]; exact c_a.2⟩,
        ⟨c_a.1, by rw [hsb, hEd_b]; exact c_a.2⟩)
    else
      finProdFinEquiv (⟨(getCoord s (idx₁ s)).1, by
          have hlt := (getCoord s (idx₁ s)).2
          have hfs : X.dims (fSwap s) = X.dims s :=
            congrArg X.dims (Equiv.swap_apply_of_ne_of_ne hsa hsb)
          omega⟩,
        ⟨0, by rw [hEd_o s hsa hsb]; omega⟩)
  change X.entry ((relabelIdxEquiv fSwap X.dims).symm idx₁) =
    ∑ idx₂, kronCoord X.entry (edge (K := K) a b q).entry idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)
  symm
  rw [Finset.sum_eq_single idx₂0]
  · have hM1 : (∏ s : Fin d, M s (idx₁ s) (idx₂0 s)) = 1 := by
      refine Finset.prod_eq_one fun s _ => ?_
      dsimp only [M, idx₂0]
      by_cases hsa : a = s
      · rcases hsa with rfl; simp [c_a]
      · have hsa' : s ≠ a := Ne.symm hsa
        by_cases hsb : b = s
        · rcases hsb with rfl; simp [hsa']
        · have hsb' : s ≠ b := Ne.symm hsb; simp [hsa', hsb']
    have hed_eval : ∀ g : ∀ s : Fin d, Fin ((edge (K := K) a b q).dims s),
        (edge (K := K) a b q).entry g = if (g a).1 = (g b).1 then 1 else 0 := by
      unfold edge
      rw [if_neg hab]
      intro g; rfl
    have hidx₂0_a : idx₂0 a = finProdFinEquiv (⟨0, hXa_pos⟩, ⟨c_a.1, by rw [hEd_a]; exact c_a.2⟩) := by
      dsimp only [idx₂0]; rw [dif_pos rfl]
    have hidx₂0_b : idx₂0 b = finProdFinEquiv (⟨c_a.1, c_a.2⟩, ⟨c_a.1, by rw [hEd_b]; exact c_a.2⟩) := by
      dsimp only [idx₂0]; rw [dif_neg hba, dif_pos rfl]
    have hed1 : (edge (K := K) a b q).entry (fun s => (finProdFinEquiv.symm (idx₂0 s)).2) = 1 := by
      rw [hed_eval]
      have hEq_ab : ((finProdFinEquiv.symm (idx₂0 a)).2).1 = ((finProdFinEquiv.symm (idx₂0 b)).2).1 := by
        rw [hidx₂0_a, hidx₂0_b, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact if_pos hEq_ab
    have hfib_val_congr : ∀ {s : Fin d} {u v : { i : Fin d // fSwap i = s }},
        u = v → ((fiberEquiv fSwap X.dims s).symm (idx₁ s) u).1 =
          ((fiberEquiv fSwap X.dims s).symm (idx₁ s) v).1 := by
      rintro s u _ rfl; rfl
    have hfib_base_congr : ∀ {x y : Fin d} (hxy : x = y) (k : Fin d) (hk : fSwap k = x),
        ((fiberEquiv fSwap X.dims x).symm (idx₁ x) ⟨k, hk⟩).1 =
          ((fiberEquiv fSwap X.dims y).symm (idx₁ y) ⟨k, hk.trans hxy⟩).1 := by
      rintro x _ rfl _ _; rfl
    have hXeq : (fun s => (finProdFinEquiv.symm (idx₂0 s)).1) =
        (relabelIdxEquiv fSwap X.dims).symm idx₁ := by
      funext s
      apply Fin.ext
      by_cases hsa : a = s
      · rcases hsa with rfl
        have h1' := ((relabelIdxEquiv fSwap X.dims).symm idx₁ a).2
        rw [hidx₂0_a, Equiv.symm_apply_apply]; dsimp only []; omega
      · have hsa' : s ≠ a := Ne.symm hsa
        by_cases hsb : b = s
        · rcases hsb with rfl
          rw [hidx₂0_b, Equiv.symm_apply_apply]
          dsimp only [c_a, Fin.val_cast, getCoord, relabelIdxEquiv, Equiv.coe_fn_symm_mk]
          have hfa : fSwap a = b := Equiv.swap_apply_left a b
          have hfb : fSwap b = a := Equiv.swap_apply_right a b
          exact (hfib_val_congr (u := ⟨fSwap a, Equiv.swap_apply_self a b a⟩)
            (v := ⟨b, hfb⟩) (Subtype.ext hfa)).trans (hfib_base_congr hfb.symm b hfb)
        · have hsb' : s ≠ b := Ne.symm hsb
          have hs_eq : idx₂0 s = finProdFinEquiv (⟨(getCoord s (idx₁ s)).1, by
              have hlt := (getCoord s (idx₁ s)).2
              have hfs : X.dims (fSwap s) = X.dims s :=
                congrArg X.dims (Equiv.swap_apply_of_ne_of_ne hsa' hsb')
              omega⟩, ⟨0, by rw [hEd_o s hsa' hsb']; omega⟩) := by
            dsimp only [idx₂0]; rw [dif_neg hsa', dif_neg hsb']
          rw [hs_eq, Equiv.symm_apply_apply]
          dsimp only [getCoord, relabelIdxEquiv, Equiv.coe_fn_symm_mk]
          have hfs : fSwap s = s := Equiv.swap_apply_of_ne_of_ne hsa' hsb'
          exact (hfib_val_congr (u := ⟨fSwap s, Equiv.swap_apply_self a b s⟩)
            (v := ⟨s, hfs⟩) (Subtype.ext hfs)).trans (hfib_base_congr hfs.symm s hfs)
    change (X.entry _ * (edge (K := K) a b q).entry _) * _ = _
    rw [hM1, hed1, mul_one, mul_one, hXeq]
  · intro idx₂ _ hne
    have hed_eval : ∀ g : ∀ s : Fin d, Fin ((edge (K := K) a b q).dims s),
        (edge (K := K) a b q).entry g = if (g a).1 = (g b).1 then 1 else 0 := by
      unfold edge; rw [if_neg hab]; intro g; rfl
    have hidx₂0_a : idx₂0 a = finProdFinEquiv (⟨0, hXa_pos⟩, ⟨c_a.1, by rw [hEd_a]; exact c_a.2⟩) := by
      dsimp only [idx₂0]; rw [dif_pos rfl]
    have hidx₂0_b : idx₂0 b = finProdFinEquiv (⟨c_a.1, c_a.2⟩, ⟨c_a.1, by rw [hEd_b]; exact c_a.2⟩) := by
      dsimp only [idx₂0]; rw [dif_neg hba, dif_pos rfl]
    by_cases hed0 : (edge (K := K) a b q).entry (fun s => (finProdFinEquiv.symm (idx₂ s)).2) = 0
    · change (X.entry _ * _) * _ = 0
      rw [hed0, mul_zero, zero_mul]
    · have hed_eq : ((finProdFinEquiv.symm (idx₂ a)).2).1 = ((finProdFinEquiv.symm (idx₂ b)).2).1 := by
        rw [hed_eval] at hed0
        by_contra h; exact hed0 (if_neg h)
      have hex : ∃ s, idx₂ s ≠ idx₂0 s := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨s₀, hs₀⟩ := hex
      by_cases hsa : a = s₀
      · rcases hsa with rfl
        have hne2 : (getCoord a (idx₁ a)).1 ≠ ((finProdFinEquiv.symm (idx₂ a)).2).1 := by
          intro heq
          apply hs₀
          apply finProdFinEquiv.symm.injective
          rw [hidx₂0_a, Equiv.symm_apply_apply]
          apply Prod.ext
          · apply Fin.ext; have := (finProdFinEquiv.symm (idx₂ a)).1.2; dsimp only []; omega
          · apply Fin.ext; dsimp only [c_a, Fin.val_cast]; omega
        have hMa0 : M a (idx₁ a) (idx₂ a) = 0 := by
          dsimp only [M]; rw [dif_pos rfl, if_neg hne2]
        rw [Finset.prod_eq_zero (Finset.mem_univ a) hMa0, mul_zero]
      · have hsa' : s₀ ≠ a := Ne.symm hsa
        by_cases hsb : b = s₀
        · rcases hsb with rfl
          by_cases heqa : (getCoord a (idx₁ a)).1 = ((finProdFinEquiv.symm (idx₂ a)).2).1
          · have hne_b : ((finProdFinEquiv.symm (idx₂ b)).1).1 ≠ ((finProdFinEquiv.symm (idx₂ b)).2).1 := by
              intro heqb
              apply hs₀
              apply finProdFinEquiv.symm.injective
              rw [hidx₂0_b, Equiv.symm_apply_apply]
              apply Prod.ext <;> (apply Fin.ext; dsimp only [c_a, Fin.val_cast]; omega)
            have hMb0 : M b (idx₁ b) (idx₂ b) = 0 := by
              dsimp only [M]; rw [dif_neg hba, dif_pos rfl, if_neg hne_b]
            rw [Finset.prod_eq_zero (Finset.mem_univ b) hMb0, mul_zero]
          · have hMa0 : M a (idx₁ a) (idx₂ a) = 0 := by
              dsimp only [M]; rw [dif_pos rfl, if_neg heqa]
            rw [Finset.prod_eq_zero (Finset.mem_univ a) hMa0, mul_zero]
        · have hsb' : s₀ ≠ b := Ne.symm hsb
          have hne_o : (getCoord s₀ (idx₁ s₀)).1 ≠ ((finProdFinEquiv.symm (idx₂ s₀)).1).1 := by
            intro heq
            apply hs₀
            apply finProdFinEquiv.symm.injective
            have hs_eq : idx₂0 s₀ = finProdFinEquiv (⟨(getCoord s₀ (idx₁ s₀)).1, by
                have hlt := (getCoord s₀ (idx₁ s₀)).2
                have hfs : X.dims (fSwap s₀) = X.dims s₀ :=
                  congrArg X.dims (Equiv.swap_apply_of_ne_of_ne hsa' hsb')
                omega⟩, ⟨0, by rw [hEd_o s₀ hsa' hsb']; omega⟩) := by
              dsimp only [idx₂0]; rw [dif_neg hsa', dif_neg hsb']
            rw [hs_eq, Equiv.symm_apply_apply]
            apply Prod.ext
            · apply Fin.ext; dsimp only []; omega
            · apply Fin.ext
              have hlt := (finProdFinEquiv.symm (idx₂ s₀)).2.2
              have h1 := hEd_o s₀ hsa' hsb'
              dsimp only []
              omega
          have hMs0 : M s₀ (idx₁ s₀) (idx₂ s₀) = 0 := by
            dsimp only [M]; rw [dif_neg hsa', dif_neg hsb', if_neg hne_o]
          rw [Finset.prod_eq_zero (Finset.mem_univ s₀) hMs0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ idx₂0) h

end CoordObj

/-- Axioms for a valued field `(K, ν, tPow)` as produced by `laurent_lift_and_star`. -/
private structure VField (K : Type) [Field K] where
  ν : K → WithTop ℚ
  tPow : ℚ → K
  ν_zero : ν 0 = ⊤
  ν_eq_top_iff : ∀ x, ν x = ⊤ ↔ x = 0
  ν_mul : ∀ x y, ν (x * y) = ν x + ν y
  ν_add : ∀ x y, min (ν x) (ν y) ≤ ν (x + y)
  ν_neg : ∀ x, ν (-x) = ν x
  ν_tPow : ∀ q : ℚ, ν (tPow q) = ↑q

namespace VField

variable {K : Type} [Field K] (V : VField K)

/-- Valuation ring `O = { x : K | 0 ≤ ν x }`. -/
@[reducible] private def O : Set K := { x : K | (0 : WithTop ℚ) ≤ V.ν x }

private lemma zero_mem_O : (0 : K) ∈ V.O := by simp [O, V.ν_zero]

private lemma ν_one : V.ν 1 = 0 := by
  have hne : V.ν (1 : K) ≠ ⊤ := fun h => one_ne_zero ((V.ν_eq_top_iff 1).mp h)
  cases h : V.ν (1 : K) with
  | top => exact absurd h hne
  | coe q =>
    have hmul := V.ν_mul 1 1
    rw [one_mul, h] at hmul
    have hq : q = q + q := WithTop.coe_injective (by simpa [WithTop.coe_add] using hmul)
    have hq0 : q = 0 := by linarith
    simp [hq0]

private lemma one_mem_O : (1 : K) ∈ V.O := by simp [O, V.ν_one]

private lemma add_mem_O {a b : K} (ha : a ∈ V.O) (hb : b ∈ V.O) : a + b ∈ V.O :=
  le_trans (le_min ha hb) (V.ν_add a b)

private lemma mul_mem_O {a b : K} (ha : a ∈ V.O) (hb : b ∈ V.O) : a * b ∈ V.O := by
  change (0 : WithTop ℚ) ≤ V.ν (a * b)
  rw [V.ν_mul]
  exact add_nonneg ha hb

private lemma neg_mem_O {a : K} (ha : a ∈ V.O) : -a ∈ V.O := by
  change (0 : WithTop ℚ) ≤ V.ν (-a); rw [V.ν_neg]; exact ha

private lemma inv_mem_O_of_ν_zero {a : K} (ha : V.ν a = 0) : a ≠ 0 ∧ a⁻¹ ∈ V.O := by
  have hne : a ≠ 0 := fun h => by rw [h, V.ν_zero] at ha; exact WithTop.top_ne_coe ha
  refine ⟨hne, ?_⟩
  have hinv_ne : V.ν a⁻¹ ≠ ⊤ := fun h => inv_ne_zero hne ((V.ν_eq_top_iff _).mp h)
  cases h : V.ν a⁻¹ with
  | top => exact absurd h hinv_ne
  | coe q =>
    have hmul := V.ν_mul a a⁻¹
    rw [mul_inv_cancel₀ hne, V.ν_one, ha, h, zero_add] at hmul
    have hq : q = 0 := WithTop.coe_injective hmul.symm
    change (0 : WithTop ℚ) ≤ V.ν a⁻¹
    rw [h, hq]; exact le_rfl

private lemma ν_eq_coe_of_ne_zero {a : K} (ha : a ≠ 0) : ∃ q : ℚ, V.ν a = ↑q := by
  have hne : V.ν a ≠ ⊤ := fun h => ha ((V.ν_eq_top_iff a).mp h)
  cases h : V.ν a with
  | top => exact absurd h hne
  | coe q => exact ⟨q, rfl⟩

/-- Minimum entry valuation of a nonzero coordinate tensor. -/
private lemma exists_min_ν {d : ℕ} {X : CoordObj K d} (hX : X.NeZero) :
    ∃ q : ℚ, (∀ idx, (q : WithTop ℚ) ≤ V.ν (X.entry idx)) ∧
      ∃ idx₀, V.ν (X.entry idx₀) = ↑q := by
  let S : Finset (WithTop ℚ) := Finset.univ.image (fun idx => V.ν (X.entry idx))
  obtain ⟨idx₁, hidx₁⟩ := hX
  have hS_ne : S.Nonempty := ⟨V.ν (X.entry idx₁), Finset.mem_image.mpr ⟨idx₁, Finset.mem_univ _, rfl⟩⟩
  let m := S.min' hS_ne
  have hm_mem : m ∈ S := Finset.min'_mem S hS_ne
  obtain ⟨idx₀, _, hidx₀⟩ := Finset.mem_image.mp hm_mem
  have hm_le : ∀ idx, m ≤ V.ν (X.entry idx) := fun idx =>
    Finset.min'_le S _ (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩)
  obtain ⟨q₁, hq₁⟩ := V.ν_eq_coe_of_ne_zero hidx₁
  have hm_lt_top : m ≠ ⊤ := by
    intro htop
    have hle := hm_le idx₁
    rw [htop, hq₁] at hle
    exact not_lt_of_ge hle (WithTop.coe_lt_top q₁)
  cases hm : m with
  | top => exact absurd hm hm_lt_top
  | coe q =>
    refine ⟨q, fun idx => ?_, idx₀, ?_⟩
    · have := hm_le idx; rwa [hm] at this
    · rw [hidx₀, hm]

/-- Concrete choice of minimum entry valuation `νMin V hX : ℚ` for a nonzero `CoordObj`. -/
private noncomputable def νMin {d : ℕ} {X : CoordObj K d} (hX : X.NeZero) : ℚ :=
  (V.exists_min_ν hX).choose

private lemma νMin_le {d : ℕ} {X : CoordObj K d} (hX : X.NeZero)
    (idx : ∀ s : Fin d, Fin (X.dims s)) :
    (V.νMin hX : WithTop ℚ) ≤ V.ν (X.entry idx) :=
  (V.exists_min_ν hX).choose_spec.1 idx

private lemma νMin_attained {d : ℕ} {X : CoordObj K d} (hX : X.NeZero) :
    ∃ idx₀, V.ν (X.entry idx₀) = ↑(V.νMin hX) :=
  (V.exists_min_ν hX).choose_spec.2


end VField

/-- A valued price of positive scale `D > 0` on `d` sites over a valued field `V : VField K`. -/
private structure ValuedPrice {K : Type} [Field K] (V : VField K) (D : ℝ) (d : ℕ) where
  val : CoordObj K d → ℝ
  mono : ∀ {X Y : CoordObj K d}, X.NeZero → CoordObj.ORestrict V.O X Y → val X ≤ val Y
  kron_add : ∀ {X Y : CoordObj K d}, X.NeZero → Y.NeZero →
    val (CoordObj.kron X Y) = val X + val Y
  direct_add : ∀ {X Y : CoordObj K d}, X.NeZero → Y.NeZero →
    val (CoordObj.add X Y) = D * Real.log (Real.exp (val X / D) + Real.exp (val Y / D))
  diag_val : ∀ q : ℕ, 0 < q → val (CoordObj.diag q) = D * Real.log (q : ℝ)
  smul_val : ∀ (a : K) (q : ℚ), V.ν a = ↑q → ∀ {X : CoordObj K d}, X.NeZero →
    val (CoordObj.smul a X) = val X - (q : ℝ)

namespace ValuedPrice

variable {K : Type} [Field K] {V : VField K} {D : ℝ} {d : ℕ}

private lemma val_congr_oIso (P : ValuedPrice V D d) {X Y : CoordObj K d}
    (hX : X.NeZero) (hY : Y.NeZero) (h : CoordObj.OIso V.O X Y) : P.val X = P.val Y :=
  le_antisymm (P.mono hX h.1) (P.mono hY h.2)

private lemma val_one (P : ValuedPrice V D d) : P.val CoordObj.one = 0 := by
  have heq : (CoordObj.one : CoordObj K d) = CoordObj.diag 1 := by
    dsimp only [CoordObj.one, CoordObj.diag]
    congr 1; funext idx
    simp [CoordObj.diagCoord, Fin.eq_zero]
  rw [heq, P.diag_val 1 Nat.one_pos, Nat.cast_one, Real.log_one, mul_zero]

private lemma val_kronPow (P : ValuedPrice V D d) {X : CoordObj K d} (hX : X.NeZero) (n : ℕ) :
    P.val (CoordObj.kronPow X n) = (n : ℝ) * P.val X := by
  induction n with
  | zero =>
    have heq : CoordObj.kronPow X 0 = CoordObj.one := by
      dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord, CoordObj.one]
      have hdims : (fun s : Fin d => X.dims s ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
      cases hdims; rfl
    rw [heq, P.val_one, Nat.cast_zero, zero_mul]
  | succ n ih =>
    have hpow_ne : ∀ m, (CoordObj.kronPow X m).NeZero := by
      intro m; induction m with
      | zero => exact ⟨fun _ => 0, one_ne_zero⟩
      | succ m ihm =>
        obtain ⟨idx₁, h₁⟩ := ihm
        obtain ⟨idx₂, h₂⟩ := hX
        exact ⟨fun s => finProdFinEquiv (idx₁ s, idx₂ s), by
          change CoordObj.kronPowCoord X.entry m _ * X.entry _ ≠ 0
          simp only [Equiv.symm_apply_apply]
          exact mul_ne_zero h₁ h₂⟩
    have heq : CoordObj.kronPow X (n + 1) = CoordObj.kron (CoordObj.kronPow X n) X := rfl
    rw [heq, P.kron_add (hpow_ne n) hX, ih, Nat.cast_add, Nat.cast_one]; ring


private noncomputable def pullback {d₂ : ℕ} (P : ValuedPrice V D d₂) (hd₂ : 0 < d₂)
    {d₁ : ℕ} (f : Fin d₁ → Fin d₂) (hf : Function.Surjective f) : ValuedPrice V D d₁ where
  val X := P.val (CoordObj.relabel f X)
  mono hX hXY := P.mono (CoordObj.relabel_neZero f hX)
    (CoordObj.oRestrict_relabel V.one_mem_O (fun _ ha _ hb => V.mul_mem_O ha hb) f hXY)
  kron_add {X Y} hX hY := by
    have hk_ne : (CoordObj.kron X Y).NeZero := by
      obtain ⟨i₁, h₁⟩ := hX; obtain ⟨i₂, h₂⟩ := hY
      exact ⟨fun s => finProdFinEquiv (i₁ s, i₂ s), by
        change X.entry _ * Y.entry _ ≠ 0; simp only [Equiv.symm_apply_apply]; exact mul_ne_zero h₁ h₂⟩
    have hkr_ne : (CoordObj.kron (CoordObj.relabel f X) (CoordObj.relabel f Y)).NeZero := by
      obtain ⟨i₁, h₁⟩ := CoordObj.relabel_neZero f hX
      obtain ⟨i₂, h₂⟩ := CoordObj.relabel_neZero f hY
      exact ⟨fun s => finProdFinEquiv (i₁ s, i₂ s), by
        change _ * _ ≠ 0; simp only [Equiv.symm_apply_apply]; exact mul_ne_zero h₁ h₂⟩
    rw [P.val_congr_oIso (CoordObj.relabel_neZero f hk_ne) hkr_ne
      (CoordObj.oIso_relabel_kron V.zero_mem_O V.one_mem_O f X Y)]
    exact P.kron_add (CoordObj.relabel_neZero f hX) (CoordObj.relabel_neZero f hY)
  direct_add {X Y} hX hY := by
    have ha_ne : (CoordObj.add X Y).NeZero := by
      obtain ⟨i₁, h₁⟩ := hX
      refine ⟨fun s => ⟨(i₁ s).1, by show (i₁ s).1 < X.dims s + Y.dims s; have := (i₁ s).2; omega⟩, ?_⟩
      change CoordObj.addCoord X.entry Y.entry _ ≠ 0
      have hlt : ∀ s, (⟨(i₁ s).1, by show (i₁ s).1 < X.dims s + Y.dims s; have := (i₁ s).2; omega⟩ :
          Fin (X.dims s + Y.dims s)).1 < X.dims s := fun s => (i₁ s).2
      dsimp only [CoordObj.addCoord]
      rw [dif_pos hlt]
      exact h₁
    have har_ne : (CoordObj.add (CoordObj.relabel f X) (CoordObj.relabel f Y)).NeZero := by
      obtain ⟨i₁, h₁⟩ := CoordObj.relabel_neZero f hX
      refine ⟨fun s => ⟨(i₁ s).1, by have hlt := (i₁ s).2; dsimp only [CoordObj.add] at hlt ⊢; omega⟩, ?_⟩
      change CoordObj.addCoord _ _ _ ≠ 0
      have hlt : ∀ s, (⟨(i₁ s).1, by have h := (i₁ s).2; dsimp only [CoordObj.add] at h ⊢; omega⟩ :
          Fin ((CoordObj.relabel f X).dims s + (CoordObj.relabel f Y).dims s)).1 <
          (CoordObj.relabel f X).dims s := fun s => (i₁ s).2
      simp only [CoordObj.addCoord, dif_pos hlt]; exact h₁
    rw [← P.val_congr_oIso har_ne (CoordObj.relabel_neZero f ha_ne)
      (CoordObj.oIso_relabel_add_of_surj V.zero_mem_O V.one_mem_O hd₂ hf X Y)]
    exact P.direct_add (CoordObj.relabel_neZero f hX) (CoordObj.relabel_neZero f hY)
  diag_val q hq := by
    have hd_ne : ∀ k, (CoordObj.diag (K := K) (d := k) q).NeZero := fun k =>
      ⟨fun _ => ⟨0, hq⟩, by simp [CoordObj.diag, CoordObj.diagCoord]⟩
    rw [← P.val_congr_oIso (hd_ne d₂) (CoordObj.relabel_neZero f (hd_ne d₁))
      (CoordObj.oIso_relabel_diag_of_surj V.zero_mem_O V.one_mem_O hf q)]
    exact P.diag_val q hq
  smul_val a q hq {X} hX := by
    have heq : CoordObj.relabel f (CoordObj.smul a X) = CoordObj.smul a (CoordObj.relabel f X) := rfl
    rw [heq]
    exact P.smul_val a q hq (CoordObj.relabel_neZero f hX)

/-- `MME.TensorObj.oneObj` is isomorphic to `coordTensor K (fun _ => 1) (fun _ => 1)`. -/
private lemma coordTensor_one_iso {K : Type} [Field K] {d : ℕ} :
    MME.TensorObj.Isomorphic (MME.TensorObj.oneObj : MME.TensorObj K d)
      (coordTensor K (fun _ => 1) (fun _ => 1)) := by
  let e : ∀ s : Fin d, K ≃ₗ[K] finSpace K (fun _ => 1) s := fun _ =>
    { toFun := fun x _ => x
      invFun := fun f => f 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => by rw [Fin.eq_zero i] }
  refine iso_of_equivs e ?_
  show PiTensorProduct.map (fun s => (e s).toLinearMap)
      (tprod K (s := fun _ : Fin d => K) fun _ => (1 : K)) =
    ∑ idx : ∀ _ : Fin d, Fin 1, (1 : K) • tprod K (s := finSpace K (fun _ => 1))
      (fun s => Pi.single (idx s) (1 : K))
  rw [PiTensorProduct.map_tprod]
  symm
  rw [Finset.sum_eq_single (fun _ : Fin d => (0 : Fin 1))]
  · rw [one_smul]; congr 1; funext s; funext i; rw [Fin.eq_zero i]; simp [e]
  · intro idx _ hne; exfalso; exact hne (funext fun s => Fin.eq_zero (idx s))
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `kron (coordTensor n₁ c₁) (coordTensor n₂ c₂) ≅ coordTensor (n₁ * n₂) (kronCoord c₁ c₂)`. -/
private lemma coordTensor_kron_iso {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K) :
    MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
      (coordTensor K (fun s => n₁ s * n₂ s) (CoordObj.kronCoord c₁ c₂)) := by
  let b₁ : ∀ s : Fin d, Module.Basis (Fin (n₁ s)) K (finSpace K n₁ s) :=
    fun s => Pi.basisFun K (Fin (n₁ s))
  let b₂ : ∀ s : Fin d, Module.Basis (Fin (n₂ s)) K (finSpace K n₂ s) :=
    fun s => Pi.basisFun K (Fin (n₂ s))
  let b12 : ∀ s : Fin d, Module.Basis (Fin (n₁ s) × Fin (n₂ s)) K
      (finSpace K n₁ s ⊗[K] finSpace K n₂ s) :=
    fun s => (b₁ s).tensorProduct (b₂ s)
  let e : ∀ s : Fin d, (finSpace K n₁ s ⊗[K] finSpace K n₂ s) ≃ₗ[K]
      finSpace K (fun s => n₁ s * n₂ s) s :=
    fun s => (b12 s).equivFun.trans (LinearEquiv.funCongrLeft K K finProdFinEquiv.symm)
  have he_tmul : ∀ s (i : Fin (n₁ s)) (j : Fin (n₂ s)),
      e s (Pi.single i (1 : K) ⊗ₜ[K] Pi.single j (1 : K)) =
        Pi.single (finProdFinEquiv (i, j)) (1 : K) := fun s i j => by
    ext k
    have hb₁ : Pi.single i (1 : K) = b₁ s i := (Pi.basisFun_apply K (Fin (n₁ s)) i).symm
    have hb₂ : Pi.single j (1 : K) = b₂ s j := (Pi.basisFun_apply K (Fin (n₂ s)) j).symm
    rw [hb₁, hb₂]
    change (b12 s).repr (b₁ s i ⊗ₜ[K] b₂ s j) (finProdFinEquiv.symm k) =
      (Pi.single (M := fun _ => K) (finProdFinEquiv (i, j)) (1 : K)) k
    rw [show b₁ s i ⊗ₜ[K] b₂ s j = b12 s (i, j) from (Module.Basis.tensorProduct_apply (b₁ s) (b₂ s) i j).symm,
      Module.Basis.repr_self, Finsupp.single_apply]
    change (if (i, j) = finProdFinEquiv.symm k then (1 : K) else 0) =
      (Pi.single (M := fun _ => K) (finProdFinEquiv (i, j)) (1 : K)) k
    by_cases h : k = finProdFinEquiv (i, j)
    · subst h; simp
    · have h' : (i, j) ≠ finProdFinEquiv.symm k := fun heq => h (by rw [heq, Equiv.apply_symm_apply])
      rw [if_neg h']
      exact (Pi.single_eq_of_ne (M := fun _ => K) h (1 : K)).symm
  have hinter : ∀ (v : ∀ s, finSpace K n₁ s) (w : ∀ s, finSpace K n₂ s),
      MME.interchange (tprod K v) (tprod K w) = tprod K (fun s => v s ⊗ₜ[K] w s) := fun v w => by
    show (MME.interchange (tprod K v)) (tprod K w) = _
    unfold MME.interchange
    rw [PiTensorProduct.lift.tprod]
    show (PiTensorProduct.lift (MME.interchangeInner v)) (tprod K w) = _
    rw [PiTensorProduct.lift.tprod]; rfl
  let t₁ : PiTensorProduct K (finSpace K n₁) :=
    ∑ idx₁, c₁ idx₁ • tprod K (s := finSpace K n₁) (fun s => Pi.single (idx₁ s) (1 : K))
  let t₂ : PiTensorProduct K (finSpace K n₂) :=
    ∑ idx₂, c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K))
  refine iso_of_equivs e ?_
  show PiTensorProduct.map (fun s => (e s).toLinearMap) (MME.interchange t₁ t₂) =
    ∑ idx, CoordObj.kronCoord c₁ c₂ idx •
      tprod K (s := finSpace K (fun s => n₁ s * n₂ s)) (fun s => Pi.single (idx s) (1 : K))
  dsimp only [t₁, t₂]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hinter,
    PiTensorProduct.map_tprod]
  let eIdx : ((∀ s, Fin (n₁ s)) × (∀ s, Fin (n₂ s))) ≃ (∀ s, Fin (n₁ s * n₂ s)) :=
    { toFun := fun p s => finProdFinEquiv (p.1 s, p.2 s)
      invFun := fun idx => (fun s => (finProdFinEquiv.symm (idx s)).1,
        fun s => (finProdFinEquiv.symm (idx s)).2)
      left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun s => by simp) (funext fun s => by simp)
      right_inv := fun idx => funext fun s => finProdFinEquiv.apply_symm_apply _ }
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv eIdx _ _ fun ⟨idx₁, idx₂⟩ => ?_
  rw [smul_smul, mul_comm (c₂ idx₂)]
  have hcoord : CoordObj.kronCoord c₁ c₂ (eIdx (idx₁, idx₂)) = c₁ idx₁ * c₂ idx₂ := by
    simp [CoordObj.kronCoord, eIdx]
  rw [hcoord]
  congr 1; congr 1; funext s
  exact he_tmul s (idx₁ s) (idx₂ s)

/-- `add (coordTensor n₁ c₁) (coordTensor n₂ c₂) ≅ coordTensor (n₁ + n₂) (addCoord c₁ c₂)`. -/
private lemma coordTensor_add_iso {K : Type} [Field K] {d : ℕ} (hd : 0 < d)
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K) :
    MME.TensorObj.Isomorphic
      (MME.TensorObj.add (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
      (coordTensor K (fun s => n₁ s + n₂ s) (CoordObj.addCoord c₁ c₂)) := by
  let e : ∀ s : Fin d, (finSpace K n₁ s × finSpace K n₂ s) ≃ₗ[K]
      finSpace K (fun s => n₁ s + n₂ s) s := fun s =>
    { toFun := fun p i =>
        if h : i.1 < n₁ s then p.1 ⟨i.1, h⟩
        else p.2 ⟨i.1 - n₁ s, by have hi := i.2; dsimp only [] at hi; omega⟩
      invFun := fun f =>
        (fun i => f ⟨i.1, by have hi := i.2; dsimp only []; omega⟩,
         fun j => f ⟨n₁ s + j.1, by have hj := j.2; dsimp only []; omega⟩)
      map_add' := fun p q => funext fun i => by
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> rfl
      map_smul' := fun r p => funext fun i => by
        simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]; split_ifs <;> rfl
      left_inv := fun ⟨u, v⟩ => Prod.ext
        (funext fun i => by dsimp only []; rw [dif_pos i.2])
        (funext fun j => by
          dsimp only []
          have hge : ¬ n₁ s + j.1 < n₁ s := by omega
          rw [dif_neg hge]; congr 1; apply Fin.ext; simp)
      right_inv := fun f => funext fun i => by
        dsimp only []
        by_cases h : i.1 < n₁ s
        · rw [dif_pos h]
        · rw [dif_neg h]; congr 1; apply Fin.ext; dsimp only []; omega }
  have he_inl : ∀ s (i : Fin (n₁ s)),
      e s (Pi.single i (1 : K), 0) = Pi.single (⟨i.1, by have := i.2; omega⟩ : Fin (n₁ s + n₂ s)) (1 : K) := by
    intro s i; funext k; dsimp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hk : k.1 < n₁ s
    · rw [dif_pos hk, Pi.single_apply, Pi.single_apply]
      by_cases hEq : k.1 = i.1
      · rw [if_pos (Fin.ext hEq), if_pos (Fin.ext hEq)]
      · rw [if_neg (fun h => hEq (congrArg Fin.val h)), if_neg (fun h => hEq (congrArg Fin.val h))]
    · rw [dif_neg hk, Pi.zero_apply, Pi.single_apply, if_neg]
      intro h; have hv := congrArg Fin.val h; have hi := i.2; dsimp only [] at hv; omega
  have he_inr : ∀ s (j : Fin (n₂ s)),
      e s (0, Pi.single j (1 : K)) = Pi.single (⟨n₁ s + j.1, by have := j.2; omega⟩ : Fin (n₁ s + n₂ s)) (1 : K) := by
    intro s j; funext k; dsimp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hk : k.1 < n₁ s
    · rw [dif_pos hk, Pi.zero_apply, Pi.single_apply, if_neg]
      intro h; have := congrArg Fin.val h; dsimp only [] at this; omega
    · rw [dif_neg hk, Pi.single_apply, Pi.single_apply]
      by_cases hEq : k.1 = n₁ s + j.1
      · rw [if_pos (Fin.ext (by dsimp only []; omega)), if_pos (Fin.ext hEq)]
      · rw [if_neg (fun h => hEq (by have := congrArg Fin.val h; dsimp only [] at this; omega)),
          if_neg (fun h => hEq (congrArg Fin.val h))]
  let t₁ : PiTensorProduct K (finSpace K n₁) :=
    ∑ idx₁, c₁ idx₁ • tprod K (s := finSpace K n₁) (fun s => Pi.single (idx₁ s) (1 : K))
  let t₂ : PiTensorProduct K (finSpace K n₂) :=
    ∑ idx₂, c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K))
  refine iso_of_equivs e ?_
  show PiTensorProduct.map (fun s => (e s).toLinearMap)
      (PiTensorProduct.map (fun s => LinearMap.inl K (finSpace K n₁ s) (finSpace K n₂ s)) t₁ +
       PiTensorProduct.map (fun s => LinearMap.inr K (finSpace K n₁ s) (finSpace K n₂ s)) t₂) =
    ∑ idx, CoordObj.addCoord c₁ c₂ idx •
      tprod K (s := finSpace K (fun s => n₁ s + n₂ s)) (fun s => Pi.single (idx s) (1 : K))
  dsimp only [t₁, t₂]
  rw [map_add]
  simp only [map_sum, map_smul, PiTensorProduct.map_tprod, LinearMap.inl_apply, LinearMap.inr_apply]
  let emb₁ : (∀ s, Fin (n₁ s)) → (∀ s, Fin (n₁ s + n₂ s)) :=
    fun a s => ⟨(a s).1, by have := (a s).2; omega⟩
  let emb₂ : (∀ s, Fin (n₂ s)) → (∀ s, Fin (n₁ s + n₂ s)) :=
    fun b s => ⟨n₁ s + (b s).1, by have := (b s).2; omega⟩
  have hemb₁_inj : Function.Injective emb₁ := fun a b h => funext fun s =>
    Fin.ext (congrArg (fun f => (f s).1) h)
  have hemb₂_inj : Function.Injective emb₂ := fun a b h => funext fun s =>
    Fin.ext (by have := congrArg (fun f => (f s).1) h; dsimp only [emb₂] at this; omega)
  have hdisj : Disjoint (Finset.univ.image emb₁) (Finset.univ.image emb₂) := by
    rw [Finset.disjoint_left]
    intro idx h1 h2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
    have h0 := congrArg (fun f => (f ⟨0, hd⟩).1) hb
    have ha := (a ⟨0, hd⟩).2
    dsimp only [emb₁, emb₂] at h0; omega
  symm
  rw [← Finset.sum_subset (s₁ := Finset.univ.image emb₁ ∪ Finset.univ.image emb₂) (Finset.subset_univ _)]
  · rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hemb₁_inj h),
      Finset.sum_image (fun a _ b _ h => hemb₂_inj h)]
    congr 1
    · refine Finset.sum_congr rfl fun idx₁ _ => ?_
      have h1a : ∀ s, (emb₁ idx₁ s).1 < n₁ s := fun s => (idx₁ s).2
      simp only [CoordObj.addCoord, dif_pos h1a, emb₁]
      congr 1; congr 1; funext s; exact (he_inl s (idx₁ s)).symm
    · refine Finset.sum_congr rfl fun idx₂ _ => ?_
      have h1a : ¬ ∀ s, (emb₂ idx₂ s).1 < n₁ s := fun hall => by
        have := hall ⟨0, hd⟩; dsimp only [emb₂] at this; omega
      have h2a : ∀ s, n₁ s ≤ (emb₂ idx₂ s).1 := fun s => Nat.le_add_right _ _
      simp only [CoordObj.addCoord, dif_neg h1a, dif_pos h2a, emb₂]
      congr 1
      · congr 1; funext s; apply Fin.ext; simp
      · congr 1; funext s; exact (he_inr s (idx₂ s)).symm
  · intro idx _ hnot
    rw [Finset.mem_union, not_or] at hnot
    have h0 : CoordObj.addCoord c₁ c₂ idx = 0 := by
      dsimp only [CoordObj.addCoord]
      split_ifs with h1a h2a
      · exfalso; exact hnot.1 (Finset.mem_image.mpr ⟨fun s => ⟨(idx s).1, h1a s⟩, Finset.mem_univ _,
          funext fun s => Fin.ext rfl⟩)
      · exfalso; exact hnot.2 (Finset.mem_image.mpr ⟨fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2a s; omega⟩,
          Finset.mem_univ _, funext fun s => Fin.ext (by dsimp only [emb₂]; have := h2a s; omega)⟩)
      · rfl
    rw [h0, zero_smul]

/-- Restrict a `ValuedPrice V D d` over `K` to an ordinary `ScalePrice F d hd` along `ι : F →+* K`
whenever `ι a ∈ V.O` for all `a : F`. -/
private noncomputable def restrictToF {F : Type} [Field F] (ι : F →+* K)
    (hιO : ∀ a : F, ι a ∈ V.O) (hD : 0 < D) (hd : 1 < d) (P : ValuedPrice V D d) :
    ScalePrice F d hd := by
  let SP := MME.TensorQ.tensorStrassen F d hd
  let toCoord (X : MME.TensorObj F d) : CoordObj K d :=
    let h := exists_coordTensor_iso X
    ⟨h.choose, fun idx => ι (h.choose_spec.choose idx)⟩
  have htoCoord_iso : ∀ X : MME.TensorObj F d,
      MME.TensorObj.Isomorphic X (coordTensor F (toCoord X).dims (exists_coordTensor_iso X).choose_spec.choose) :=
    fun X => (exists_coordTensor_iso X).choose_spec.choose_spec.2
  have htoCoord_ne : ∀ {X : MME.TensorObj F d}, X.t ≠ 0 → (toCoord X).NeZero := fun {X} hX => by
    have hc_ne : (coordTensor F (toCoord X).dims (exists_coordTensor_iso X).choose_spec.choose).t ≠ 0 := by
      intro h0; apply hX
      obtain ⟨f, hf⟩ := (htoCoord_iso X).1
      rw [h0, map_zero] at hf; exact hf.symm
    obtain ⟨idx, hidx⟩ := (coordTensor_ne_zero_iff _ _).mp hc_ne
    exact ⟨idx, by change ι _ ≠ 0; exact (map_ne_zero ι).mpr hidx⟩
  have htoCoord_mono : ∀ {X Y : MME.TensorObj F d},
      MME.TensorObj.Restrict X Y → CoordObj.ORestrict V.O (toCoord X) (toCoord Y) := by
    intro X Y hXY
    have hR : MME.TensorObj.Restrict
        (coordTensor F (toCoord X).dims (exists_coordTensor_iso X).choose_spec.choose)
        (coordTensor F (toCoord Y).dims (exists_coordTensor_iso Y).choose_spec.choose) :=
      MME.TensorObj.Restrict.trans (htoCoord_iso X).2 (MME.TensorObj.Restrict.trans hXY (htoCoord_iso Y).1)
    obtain ⟨M, hM⟩ := (coordTensor_restrict_iff _ _).mp hR
    refine ⟨fun s i j => ι (M s i j), fun s i j => hιO _, fun idx₁ => ?_⟩
    change ι _ = _
    rw [hM idx₁, map_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    rw [map_mul, map_prod]
  let evalObj (X : MME.TensorObj F d) : ℝ :=
    if X.t = 0 then 0 else Real.exp (P.val (toCoord X) / D)
  have heval_mono : ∀ {X Y : MME.TensorObj F d}, MME.TensorObj.Restrict X Y → evalObj X ≤ evalObj Y := by
    intro X Y hXY
    dsimp only [evalObj]
    by_cases hX : X.t = 0
    · rw [if_pos hX]; split_ifs; exact le_rfl; exact le_of_lt (Real.exp_pos _)
    · have hY : Y.t ≠ 0 := fun h0 => by
        obtain ⟨f, hf⟩ := hXY; rw [h0, map_zero] at hf; exact hX hf.symm
      rw [if_neg hX, if_neg hY]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (P.mono (htoCoord_ne hX) (htoCoord_mono hXY)) (le_of_lt hD))
  have heval_iso : ∀ {X Y : MME.TensorObj F d}, MME.TensorObj.Isomorphic X Y → evalObj X = evalObj Y :=
    fun h => le_antisymm (heval_mono h.1) (heval_mono h.2)
  have heval_coord : ∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → F), (∃ idx, c idx ≠ 0) →
      evalObj (coordTensor F n c) = Real.exp (P.val ⟨n, fun idx => ι (c idx)⟩ / D) := by
    intro n c hc
    have hne : (coordTensor F n c).t ≠ 0 := (coordTensor_ne_zero_iff n c).mpr hc
    dsimp only [evalObj]; rw [if_neg hne]
    congr 1; congr 1
    have h1 := (coordTensor_restrict_iff _ _).mp (htoCoord_iso (coordTensor F n c)).1
    have h2 := (coordTensor_restrict_iff _ _).mp (htoCoord_iso (coordTensor F n c)).2
    have hO1 : CoordObj.ORestrict V.O ⟨n, fun idx => ι (c idx)⟩ (toCoord (coordTensor F n c)) := by
      obtain ⟨M, hM⟩ := h1
      refine ⟨fun s i j => ι (M s i j), fun _ _ _ => hιO _, fun idx₁ => ?_⟩
      change ι (c idx₁) = _; rw [hM idx₁, map_sum]
      exact Finset.sum_congr rfl fun idx₂ _ => by rw [map_mul, map_prod]
    have hO2 : CoordObj.ORestrict V.O (toCoord (coordTensor F n c)) ⟨n, fun idx => ι (c idx)⟩ := by
      obtain ⟨M, hM⟩ := h2
      refine ⟨fun s i j => ι (M s i j), fun _ _ _ => hιO _, fun idx₁ => ?_⟩
      change ι _ = _; rw [hM idx₁, map_sum]
      exact Finset.sum_congr rfl fun idx₂ _ => by rw [map_mul, map_prod]
    obtain ⟨idx, hidx⟩ := hc
    exact P.val_congr_oIso (htoCoord_ne hne) ⟨idx, (map_ne_zero ι).mpr hidx⟩ ⟨hO2, hO1⟩
  let φ_fun : MME.TensorQ F d → ℝ :=
    Quotient.lift evalObj (fun _ _ h => heval_iso h)
  have hφ_mono : ∀ {a b : MME.TensorQ F d}, SP.le a b → φ_fun a ≤ φ_fun b := by
    intro a b hab
    induction a using Quotient.ind with | _ X =>
    induction b using Quotient.ind with | _ Y =>
    exact heval_mono hab
  have hφ_zero : φ_fun 0 = 0 := by
    change evalObj MME.TensorObj.zeroObj = 0; simp [evalObj, MME.TensorObj.zeroObj]
  have hφ_one : φ_fun 1 = 1 := by
    change evalObj MME.TensorObj.oneObj = 1
    rw [heval_iso coordTensor_one_iso, heval_coord (fun _ => 1) (fun _ => 1) ⟨fun _ => 0, one_ne_zero⟩]
    have heq : (⟨fun _ => 1, fun _ => ι (1 : F)⟩ : CoordObj K d) = CoordObj.one := by
      simp [CoordObj.one]
    rw [heq, P.val_one, zero_div, Real.exp_zero]
  have hφ_mul : ∀ a b : MME.TensorQ F d, φ_fun (a * b) = φ_fun a * φ_fun b := by
    intro a b
    induction a using Quotient.ind with | _ X =>
    induction b using Quotient.ind with | _ Y =>
    change evalObj (MME.TensorObj.kron X Y) = evalObj X * evalObj Y
    by_cases hX : X.t = 0
    · have hXY : (MME.TensorObj.kron X Y).t = 0 := by
        rw [← toQ_eq_zero_iff hd, ← MME.TensorQ.toQ_mul, (toQ_eq_zero_iff hd X).mpr hX, zero_mul]
      simp [evalObj, hX, hXY]
    · by_cases hY : Y.t = 0
      · have hXY : (MME.TensorObj.kron X Y).t = 0 := by
          rw [← toQ_eq_zero_iff hd, ← MME.TensorQ.toQ_mul, (toQ_eq_zero_iff hd Y).mpr hY, mul_zero]
        simp [evalObj, hY, hXY]
      · obtain ⟨n₁, c₁, _, h₁⟩ := exists_coordTensor_iso X
        obtain ⟨n₂, c₂, _, h₂⟩ := exists_coordTensor_iso Y
        have hc₁ : ∃ idx, c₁ idx ≠ 0 := (coordTensor_ne_zero_iff n₁ c₁).mp (by
          intro h0; apply hX; obtain ⟨f, hf⟩ := h₁.1; rw [h0, map_zero] at hf; exact hf.symm)
        have hc₂ : ∃ idx, c₂ idx ≠ 0 := (coordTensor_ne_zero_iff n₂ c₂).mp (by
          intro h0; apply hY; obtain ⟨f, hf⟩ := h₂.1; rw [h0, map_zero] at hf; exact hf.symm)
        have hc12 : ∃ idx, CoordObj.kronCoord c₁ c₂ idx ≠ 0 := by
          obtain ⟨i₁, hi₁⟩ := hc₁; obtain ⟨i₂, hi₂⟩ := hc₂
          exact ⟨fun s => finProdFinEquiv (i₁ s, i₂ s), by
            simp [CoordObj.kronCoord, mul_ne_zero hi₁ hi₂]⟩
        rw [heval_iso h₁, heval_iso h₂,
          heval_iso ((MME.TensorQ.mul_respects_iso h₁ h₂).trans (coordTensor_kron_iso c₁ c₂)),
          heval_coord _ _ hc₁, heval_coord _ _ hc₂, heval_coord _ _ hc12]
        have hKeq : (⟨fun s => n₁ s * n₂ s, fun idx => ι (CoordObj.kronCoord c₁ c₂ idx)⟩ : CoordObj K d) =
            CoordObj.kron ⟨n₁, fun idx => ι (c₁ idx)⟩ ⟨n₂, fun idx => ι (c₂ idx)⟩ := by
          congr 1; funext idx; simp [CoordObj.kronCoord]
        obtain ⟨i₁, hi₁⟩ := hc₁; obtain ⟨i₂, hi₂⟩ := hc₂
        rw [hKeq, P.kron_add ⟨i₁, (map_ne_zero ι).mpr hi₁⟩ ⟨i₂, (map_ne_zero ι).mpr hi₂⟩,
          add_div, Real.exp_add]
  have hφ_add : ∀ a b : MME.TensorQ F d, φ_fun (a + b) = φ_fun a + φ_fun b := by
    intro a b
    induction a using Quotient.ind with | _ X =>
    induction b using Quotient.ind with | _ Y =>
    change evalObj (MME.TensorObj.add X Y) = evalObj X + evalObj Y
    by_cases hX : X.t = 0
    · have hQ : MME.TensorQ.toQ (MME.TensorObj.add X Y) = MME.TensorQ.toQ Y := by
        rw [← MME.TensorQ.toQ_add, (toQ_eq_zero_iff hd X).mpr hX, zero_add]
      rw [heval_iso (Quotient.exact hQ)]
      simp [evalObj, hX]
    · by_cases hY : Y.t = 0
      · have hQ : MME.TensorQ.toQ (MME.TensorObj.add X Y) = MME.TensorQ.toQ X := by
          rw [← MME.TensorQ.toQ_add, (toQ_eq_zero_iff hd Y).mpr hY, add_zero]
        rw [heval_iso (Quotient.exact hQ)]
        simp [evalObj, hY]
      · obtain ⟨n₁, c₁, _, h₁⟩ := exists_coordTensor_iso X
        obtain ⟨n₂, c₂, _, h₂⟩ := exists_coordTensor_iso Y
        have hc₁ : ∃ idx, c₁ idx ≠ 0 := (coordTensor_ne_zero_iff n₁ c₁).mp (by
          intro h0; apply hX; obtain ⟨f, hf⟩ := h₁.1; rw [h0, map_zero] at hf; exact hf.symm)
        have hc₂ : ∃ idx, c₂ idx ≠ 0 := (coordTensor_ne_zero_iff n₂ c₂).mp (by
          intro h0; apply hY; obtain ⟨f, hf⟩ := h₂.1; rw [h0, map_zero] at hf; exact hf.symm)
        have hc12 : ∃ idx, CoordObj.addCoord c₁ c₂ idx ≠ 0 := by
          obtain ⟨i₁, hi₁⟩ := hc₁
          refine ⟨fun s => ⟨(i₁ s).1, by have := (i₁ s).2; omega⟩, ?_⟩
          have hlt : ∀ s, (⟨(i₁ s).1, by have := (i₁ s).2; omega⟩ : Fin (n₁ s + n₂ s)).1 < n₁ s :=
            fun s => (i₁ s).2
          simp only [CoordObj.addCoord, dif_pos hlt]; exact hi₁
        rw [heval_iso h₁, heval_iso h₂,
          heval_iso ((MME.TensorQ.add_respects_iso h₁ h₂).trans (coordTensor_add_iso (by omega) c₁ c₂)),
          heval_coord _ _ hc₁, heval_coord _ _ hc₂, heval_coord _ _ hc12]
        have hKeq : (⟨fun s => n₁ s + n₂ s, fun idx => ι (CoordObj.addCoord c₁ c₂ idx)⟩ : CoordObj K d) =
            CoordObj.add ⟨n₁, fun idx => ι (c₁ idx)⟩ ⟨n₂, fun idx => ι (c₂ idx)⟩ := by
          congr 1; funext idx; dsimp only [CoordObj.addCoord]; split_ifs <;> simp
        obtain ⟨i₁, hi₁⟩ := hc₁; obtain ⟨i₂, hi₂⟩ := hc₂
        rw [hKeq, P.direct_add ⟨i₁, (map_ne_zero ι).mpr hi₁⟩ ⟨i₂, (map_ne_zero ι).mpr hi₂⟩,
          mul_div_cancel_left₀ _ (ne_of_gt hD), Real.exp_log (by positivity)]
  exact ⟨D, hD,
    { toRingHom :=
        { toFun := φ_fun
          map_zero' := hφ_zero
          map_one' := hφ_one
          map_add' := hφ_add
          map_mul' := hφ_mul }
      monotone' := hφ_mono }⟩

/-- Evaluation of `restrictToF` on a nonzero `coordTensor F n c` equals `P.val (ι ∘ c)`. -/
private lemma restrictToF_eval_coord {F : Type} [Field F] (ι : F →+* K)
    (hιO : ∀ a : F, ι a ∈ V.O) (hD : 0 < D) (hd : 1 < d) (P : ValuedPrice V D d)
    (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → F) (hc : ∃ idx, c idx ≠ 0) :
    Price.eval (some (P.restrictToF ι hιO hD hd)) (coordTensor F n c) =
      P.val ⟨n, fun idx => ι (c idx)⟩ := by
  have hne : (coordTensor F n c).t ≠ 0 := (coordTensor_ne_zero_iff n c).mpr hc
  simp only [Price.eval, restrictToF]
  change D * Real.log (if (coordTensor F n c).t = 0 then 0 else Real.exp _) = _
  rw [if_neg hne, Real.log_exp, mul_div_cancel₀ _ (ne_of_gt hD)]
  have h1 := (coordTensor_restrict_iff _ _).mp
    (exists_coordTensor_iso (coordTensor F n c)).choose_spec.choose_spec.2.1
  have h2 := (coordTensor_restrict_iff _ _).mp
    (exists_coordTensor_iso (coordTensor F n c)).choose_spec.choose_spec.2.2
  let X' : CoordObj K d := ⟨(exists_coordTensor_iso (coordTensor F n c)).choose,
    fun idx => ι ((exists_coordTensor_iso (coordTensor F n c)).choose_spec.choose idx)⟩
  have hO1 : CoordObj.ORestrict V.O ⟨n, fun idx => ι (c idx)⟩ X' := by
    obtain ⟨M, hM⟩ := h1
    refine ⟨fun s i j => ι (M s i j), fun _ _ _ => hιO _, fun idx₁ => ?_⟩
    change ι (c idx₁) = _; rw [hM idx₁, map_sum]
    exact Finset.sum_congr rfl fun idx₂ _ => by rw [map_mul, map_prod]
  have hO2 : CoordObj.ORestrict V.O X' ⟨n, fun idx => ι (c idx)⟩ := by
    obtain ⟨M, hM⟩ := h2
    refine ⟨fun s i j => ι (M s i j), fun _ _ _ => hιO _, fun idx₁ => ?_⟩
    change ι _ = _; rw [hM idx₁, map_sum]
    exact Finset.sum_congr rfl fun idx₂ _ => by rw [map_mul, map_prod]
  have hX'_ne : X'.NeZero := by
    have ht : (coordTensor F (exists_coordTensor_iso (coordTensor F n c)).choose
        (exists_coordTensor_iso (coordTensor F n c)).choose_spec.choose).t ≠ 0 := by
      intro h0; apply hne
      obtain ⟨f, hf⟩ := (exists_coordTensor_iso (coordTensor F n c)).choose_spec.choose_spec.2.1
      rw [h0, map_zero] at hf; exact hf.symm
    obtain ⟨idx, hidx⟩ := (coordTensor_ne_zero_iff _ _).mp ht
    exact ⟨idx, (map_ne_zero ι).mpr hidx⟩
  obtain ⟨idx, hidx⟩ := hc
  exact P.val_congr_oIso hX'_ne ⟨idx, (map_ne_zero ι).mpr hidx⟩ ⟨hO2, hO1⟩

/-! ### Section 2c: Valued-price lower extension functional `betaVal` and concave support -/

/-- `ValuedPrice` extension predicate: `Q` on `d + m` sites extends `P` on `d` sites. -/
private def Extends {m : ℕ} (P : ValuedPrice V D d) (Q : ValuedPrice V D (d + m)) : Prop :=
  ∀ X : CoordObj K d, X.NeZero → Q.val (CoordObj.relabel (Fin.castAdd m) X) = P.val X

/-- Lower extension functional `β_P(X)` for a valued price `P : ValuedPrice V D d`. -/
private noncomputable def betaVal {m : ℕ} (P : ValuedPrice V D d) (X : CoordObj K (d + m)) : ℝ :=
  sSup { r : ℝ | ∃ (n : ℕ) (_ : 0 < n)
    (ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n) → K),
    (∀ j i, ξ j i ∈ V.O) ∧ (CoordObj.close (CoordObj.kronPow X n) ξ).NeZero ∧
    r = P.val (CoordObj.close (CoordObj.kronPow X n) ξ) / (n : ℝ) }

private lemma kron_neZero {X Y : CoordObj K d} (hX : X.NeZero) (hY : Y.NeZero) :
    (CoordObj.kron X Y).NeZero := by
  obtain ⟨i₁, h₁⟩ := hX; obtain ⟨i₂, h₂⟩ := hY
  exact ⟨fun s => finProdFinEquiv (i₁ s, i₂ s), by
    change X.entry _ * Y.entry _ ≠ 0; simp only [Equiv.symm_apply_apply]; exact mul_ne_zero h₁ h₂⟩

private lemma kronPow_neZero {X : CoordObj K d} (hX : X.NeZero) (n : ℕ) :
    (CoordObj.kronPow X n).NeZero := by
  induction n with
  | zero => exact ⟨fun _ => 0, one_ne_zero⟩
  | succ n ih => exact kron_neZero ih hX

private lemma smul_neZero {a : K} (ha : a ≠ 0) {X : CoordObj K d} (hX : X.NeZero) :
    (CoordObj.smul a X).NeZero := by
  obtain ⟨idx, hidx⟩ := hX; exact ⟨idx, mul_ne_zero ha hidx⟩

private lemma add_neZero_left {X Y : CoordObj K d} (hX : X.NeZero) :
    (CoordObj.add X Y).NeZero := by
  obtain ⟨i₁, h₁⟩ := hX
  refine ⟨fun s => ⟨(i₁ s).1, by show (i₁ s).1 < X.dims s + Y.dims s; have := (i₁ s).2; omega⟩, ?_⟩
  change CoordObj.addCoord X.entry Y.entry _ ≠ 0
  have hlt : ∀ s, (⟨(i₁ s).1, by show (i₁ s).1 < X.dims s + Y.dims s; have := (i₁ s).2; omega⟩ :
      Fin (X.dims s + Y.dims s)).1 < X.dims s := fun s => (i₁ s).2
  dsimp only [CoordObj.addCoord]; rw [dif_pos hlt]; exact h₁


private lemma diag_neZero {q : ℕ} (hq : 0 < q) : (CoordObj.diag (K := K) (d := d) q).NeZero :=
  ⟨fun _ => ⟨0, hq⟩, by simp [CoordObj.diag, CoordObj.diagCoord]⟩

/-- Coordinate closure at a nonzero entry `idx₀` yields a nonzero closed tensor with entry `X.entry idx₀`. -/
private lemma exists_O_close_at_entry {m : ℕ} (X : CoordObj K (d + m))
    (idx₀ : ∀ s : Fin (d + m), Fin (X.dims s)) :
    ∃ ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j)) → K,
      (∀ j i, ξ j i ∈ V.O) ∧
      (CoordObj.close X ξ).entry (fun i => idx₀ (Fin.castAdd m i)) = X.entry idx₀ := by
  let ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j)) → K :=
    fun j i => if i = idx₀ (Fin.natAdd d j) then 1 else 0
  refine ⟨ξ, fun j i => by dsimp only [ξ]; split_ifs; exact V.one_mem_O; exact V.zero_mem_O, ?_⟩
  change ∑ idx_m, X.entry (Fin.addCases (motive := fun s => Fin (X.dims s))
      (fun i => idx₀ (Fin.castAdd m i)) idx_m) * ∏ r, ξ r (idx_m r) = X.entry idx₀
  rw [Finset.sum_eq_single (fun r => idx₀ (Fin.natAdd d r))]
  · have hprod1 : (∏ r : Fin m, ξ r (idx₀ (Fin.natAdd d r))) = 1 :=
      Finset.prod_eq_one fun r _ => by simp [ξ]
    rw [hprod1, mul_one]
    congr 1; funext s
    exact Fin.addCases (motive := fun s =>
        Fin.addCases (motive := fun s => Fin (X.dims s))
          (fun i => idx₀ (Fin.castAdd m i)) (fun r => idx₀ (Fin.natAdd d r)) s = idx₀ s)
      (fun i => by simp) (fun r => by simp) s
  · intro idx_m _ hne
    have hex : ∃ r, idx_m r ≠ idx₀ (Fin.natAdd d r) := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨r₀, hr₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [ξ, hr₀]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h


private lemma betaVal_set_nonempty (P : ValuedPrice V D d) {m : ℕ}
    {X : CoordObj K (d + m)} (hX : X.NeZero) :
    { r : ℝ | ∃ (n : ℕ) (_ : 0 < n)
      (ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n) → K),
      (∀ j i, ξ j i ∈ V.O) ∧ (CoordObj.close (CoordObj.kronPow X n) ξ).NeZero ∧
      r = P.val (CoordObj.close (CoordObj.kronPow X n) ξ) / (n : ℝ) }.Nonempty := by
  obtain ⟨idx₀, hidx₀⟩ := kronPow_neZero hX 1
  obtain ⟨ξ, hξO, hξeq⟩ := exists_O_close_at_entry (V := V) (CoordObj.kronPow X 1) idx₀
  exact ⟨_, 1, Nat.one_pos, ξ, hξO, ⟨fun i => idx₀ (Fin.castAdd m i), by rw [hξeq]; exact hidx₀⟩, rfl⟩


private lemma betaVal_le_of_extends (P : ValuedPrice V D d) {m : ℕ}
    (Q : ValuedPrice V D (d + m)) (hExt : P.Extends Q)
    {Y : CoordObj K (d + m)} (hY : Y.NeZero) : P.betaVal Y ≤ Q.val Y := by
  refine csSup_le (P.betaVal_set_nonempty hY) ?_
  rintro r ⟨n, hn, ξ, hξO, hcl_ne, rfl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn_pos, mul_comm (Q.val Y) (n : ℝ), ← Q.val_kronPow hY n, ← hExt _ hcl_ne]
  exact Q.mono (CoordObj.relabel_neZero _ hcl_ne)
    (CoordObj.oRestrict_relabel_castAdd_close V.zero_mem_O V.one_mem_O (CoordObj.kronPow Y n) ξ hξO)

end ValuedPrice

namespace CoordObj

@[reducible] private def kronFold {K : Type} [CommSemiring K] {d : ℕ} (q : ℕ)
    (A : Fin q → CoordObj K d) : CoordObj K d :=
  Fin.foldl q (fun acc r => kron acc (A r)) one

end CoordObj

namespace ValuedPrice

variable {K : Type} [Field K] {V : VField K} {D : ℝ} {d : ℕ}

private lemma oIso_trans {A B C : CoordObj K d}
    (h1 : CoordObj.OIso V.O A B) (h2 : CoordObj.OIso V.O B C) :
    CoordObj.OIso V.O A C :=
  ⟨CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
      (fun _ ha _ hb => V.mul_mem_O ha hb) h1.1 h2.1,
   CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
      (fun _ ha _ hb => V.mul_mem_O ha hb) h2.2 h1.2⟩

private lemma oIso_refl (A : CoordObj K d) : CoordObj.OIso V.O A A :=
  ⟨CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O A,
   CoordObj.oRestrict_refl V.zero_mem_O V.one_mem_O A⟩

private lemma oIso_symm {A B : CoordObj K d} (h : CoordObj.OIso V.O A B) :
    CoordObj.OIso V.O B A := ⟨h.2, h.1⟩

private lemma oIso_kron {A₁ B₁ A₂ B₂ : CoordObj K d}
    (h1 : CoordObj.OIso V.O A₁ B₁) (h2 : CoordObj.OIso V.O A₂ B₂) :
    CoordObj.OIso V.O (CoordObj.kron A₁ A₂) (CoordObj.kron B₁ B₂) :=
  ⟨CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) h1.1 h2.1,
   CoordObj.oRestrict_kron (fun _ ha _ hb => V.mul_mem_O ha hb) h1.2 h2.2⟩

private lemma oIso_add {A₁ B₁ A₂ B₂ : CoordObj K d}
    (h1 : CoordObj.OIso V.O A₁ B₁) (h2 : CoordObj.OIso V.O A₂ B₂) :
    CoordObj.OIso V.O (CoordObj.add A₁ A₂) (CoordObj.add B₁ B₂) :=
  ⟨CoordObj.oRestrict_add V.zero_mem_O h1.1 h2.1,
   CoordObj.oRestrict_add V.zero_mem_O h1.2 h2.2⟩

private lemma neZero_of_oRestrict {A B : CoordObj K d}
    (hA : A.NeZero) (hAB : CoordObj.ORestrict V.O A B) : B.NeZero := by
  obtain ⟨idx₁, hidx₁⟩ := hA
  obtain ⟨M, _, hM⟩ := hAB
  by_contra hall; push Not at hall
  apply hidx₁; rw [hM idx₁]
  exact Finset.sum_eq_zero fun idx₂ _ => by rw [hall idx₂, zero_mul]

private lemma oRestrict_smul {a : K} {A B : CoordObj K d}
    (hAB : CoordObj.ORestrict V.O A B) :
    CoordObj.ORestrict V.O (CoordObj.smul a A) (CoordObj.smul a B) := by
  obtain ⟨M, hMO, hM⟩ := hAB
  refine ⟨M, hMO, fun idx₁ => ?_⟩
  change a * A.entry idx₁ = ∑ idx₂, (a * B.entry idx₂) * ∏ s, M s (idx₁ s) (idx₂ s)
  rw [hM idx₁, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring


private lemma kronFold_neZero {q : ℕ} {A : Fin q → CoordObj K d}
    (hA : ∀ i, (A i).NeZero) : (CoordObj.kronFold q A).NeZero := by
  induction q with
  | zero => exact ⟨fun _ => (0 : Fin 1), one_ne_zero⟩
  | succ q ih =>
    rw [CoordObj.kronFold, Fin.foldl_succ_last]
    exact kron_neZero (ih fun i => hA i.castSucc) (hA (Fin.last q))

private lemma val_kronFold (P : ValuedPrice V D d) {q : ℕ} {A : Fin q → CoordObj K d}
    (hA : ∀ i, (A i).NeZero) :
    P.val (CoordObj.kronFold q A) = ∑ i : Fin q, P.val (A i) := by
  induction q with
  | zero =>
    rw [CoordObj.kronFold, Fin.foldl_zero, Fin.sum_univ_zero]
    have h1 : (CoordObj.one : CoordObj K d) = CoordObj.diag 1 := by
      dsimp only [CoordObj.one, CoordObj.diag]; congr 1; funext idx
      simp [CoordObj.diagCoord, Fin.eq_zero]
    rw [h1, P.diag_val 1 Nat.one_pos]; simp
  | succ q ih =>
    rw [CoordObj.kronFold, Fin.foldl_succ_last, Fin.sum_univ_castSucc,
      P.kron_add (kronFold_neZero fun i => hA i.castSucc) (hA (Fin.last q)),
      ih fun i => hA i.castSucc]


private lemma oIso_relabel_castAdd_padRight {d m : ℕ} (X : CoordObj K d) :
    let dims_r : Fin (d + m) → ℕ := Fin.addCases X.dims (fun _ => 1)
    let ent_r : (∀ s : Fin (d + m), Fin (dims_r s)) → K :=
      fun idx => X.entry (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd m i)))
    CoordObj.OIso V.O (CoordObj.relabel (Fin.castAdd m) X) ⟨dims_r, ent_r⟩ := by
  intro dims_r ent_r
  let e_fib (j : Fin (d + m)) : (∀ k : { k : Fin d // Fin.castAdd m k = j }, Fin (X.dims k.1)) ≃ Fin (dims_r j) :=
    Fin.addCases (motive := fun j => (∀ k : { k : Fin d // Fin.castAdd m k = j }, Fin (X.dims k.1)) ≃ Fin (dims_r j))
      (fun i =>
        { toFun := fun g => Fin.cast (by dsimp only [dims_r]; rw [Fin.addCases_left]) (g ⟨i, rfl⟩)
          invFun := fun y k => Fin.cast (by rw [Fin.castAdd_injective d m k.2]; dsimp only [dims_r]; rw [Fin.addCases_left]) y
          left_inv := fun g => funext fun ⟨k, hk⟩ => by
            have hk' : k = i := Fin.castAdd_injective d m hk
            subst hk'; exact Fin.ext rfl
          right_inv := fun y => Fin.ext rfl })
      (fun r =>
        { toFun := fun _ => Fin.cast (by dsimp only [dims_r]; rw [Fin.addCases_right]) (0 : Fin 1)
          invFun := fun _ ⟨k, hk⟩ => False.elim (by have := congrArg Fin.val hk; simp at this; omega)
          left_inv := fun g => funext fun ⟨k, hk⟩ => False.elim (by have := congrArg Fin.val hk; simp at this; omega)
          right_inv := fun y => by
            apply Fin.ext
            have hlt : y.1 < 1 := by simpa [dims_r, Fin.addCases_right] using y.2
            simp [Nat.lt_one_iff.mp hlt] })
      j
  let e (j : Fin (d + m)) : Fin ((CoordObj.relabel (Fin.castAdd m) X).dims j) ≃ Fin (dims_r j) :=
    (CoordObj.fiberEquiv (Fin.castAdd m) X.dims j).symm.trans (e_fib j)
  refine CoordObj.oIso_of_modeEquivs V.zero_mem_O V.one_mem_O e (fun idx => ?_)
  change X.entry ((CoordObj.relabelIdxEquiv (Fin.castAdd m) X.dims).symm idx) =
    X.entry (fun i => Fin.cast (Fin.addCases_left i) (e (Fin.castAdd m i) (idx (Fin.castAdd m i))))
  congr 1; funext i
  apply Fin.ext
  change ((CoordObj.relabelIdxEquiv (Fin.castAdd m) X.dims).symm idx i).1 =
    (e (Fin.castAdd m i) (idx (Fin.castAdd m i))).1
  dsimp only [e, Equiv.trans_apply, e_fib]
  rw [Fin.addCases_left]
  rfl

private lemma oIso_relabel_f2_padMid {d a b : ℕ} (X : CoordObj K (d + b)) :
    let f2 : Fin (d + b) → Fin (d + a + b) :=
      Fin.addCases (fun i => Fin.castAdd b (Fin.castAdd a i)) (fun j => Fin.natAdd (d + a) j)
    let dims_m : Fin (d + a + b) → ℕ :=
      Fin.addCases (Fin.addCases (fun i => X.dims (Fin.castAdd b i)) (fun _ => 1))
        (fun j => X.dims (Fin.natAdd d j))
    let ent_m : (∀ s : Fin (d + a + b), Fin (dims_m s)) → K :=
      fun idx =>
        X.entry (Fin.addCases (motive := fun s => Fin (X.dims s))
          (fun i => Fin.cast ((Fin.addCases_left (Fin.castAdd a i)).trans (Fin.addCases_left i))
            (idx (Fin.castAdd b (Fin.castAdd a i))))
          (fun j => Fin.cast (Fin.addCases_right j) (idx (Fin.natAdd (d + a) j))))
    CoordObj.OIso V.O (CoordObj.relabel f2 X) ⟨dims_m, ent_m⟩ := by
  intro f2 dims_m ent_m
  have hf2_inj : Function.Injective f2 := by
    intro x y hxy
    refine Fin.addCases (motive := fun x => f2 x = f2 y → x = y) (fun i => ?_) (fun j => ?_) x hxy
    · refine Fin.addCases (motive := fun y => f2 (Fin.castAdd b i) = f2 y → Fin.castAdd b i = y) (fun i' => ?_) (fun j' => ?_) y
      · intro h; simp only [f2, Fin.addCases_left] at h
        have := congrArg Fin.val h; simp at this; exact congrArg (Fin.castAdd b) (Fin.ext this)
      · intro h; simp only [f2, Fin.addCases_left, Fin.addCases_right] at h
        have := congrArg Fin.val h; simp at this; omega
    · refine Fin.addCases (motive := fun y => f2 (Fin.natAdd d j) = f2 y → Fin.natAdd d j = y) (fun i' => ?_) (fun j' => ?_) y
      · intro h; simp only [f2, Fin.addCases_left, Fin.addCases_right] at h
        have := congrArg Fin.val h; simp at this; omega
      · intro h; simp only [f2, Fin.addCases_right] at h
        have := congrArg Fin.val h; simp at this; exact congrArg (Fin.natAdd d) (Fin.ext (by omega))
  let e_fib (s : Fin (d + a + b)) : (∀ k : { k : Fin (d + b) // f2 k = s }, Fin (X.dims k.1)) ≃ Fin (dims_m s) :=
    Fin.addCases (motive := fun s => (∀ k : { k : Fin (d + b) // f2 k = s }, Fin (X.dims k.1)) ≃ Fin (dims_m s))
      (fun u =>
        Fin.addCases (motive := fun u =>
            (∀ k : { k : Fin (d + b) // f2 k = Fin.castAdd b u }, Fin (X.dims k.1)) ≃ Fin (dims_m (Fin.castAdd b u)))
          (fun i =>
            { toFun := fun g =>
                Fin.cast (by dsimp only [dims_m]; rw [Fin.addCases_left, Fin.addCases_left])
                  (g ⟨Fin.castAdd b i, by simp [f2]⟩)
              invFun := fun y k =>
                Fin.cast (by
                  have hk' : k.1 = Fin.castAdd b i := hf2_inj (k.2.trans (by simp [f2] : f2 (Fin.castAdd b i) = Fin.castAdd b (Fin.castAdd a i)).symm)
                  rw [hk']; dsimp only [dims_m]; rw [Fin.addCases_left, Fin.addCases_left]) y
              left_inv := fun g => funext fun ⟨k, hk⟩ => by
                have hk' : k = Fin.castAdd b i := hf2_inj (hk.trans (by simp [f2] : f2 (Fin.castAdd b i) = Fin.castAdd b (Fin.castAdd a i)).symm)
                subst hk'; exact Fin.ext rfl
              right_inv := fun y => Fin.ext rfl })
          (fun r =>
            { toFun := fun _ =>
                Fin.cast (by dsimp only [dims_m]; rw [Fin.addCases_left, Fin.addCases_right]) (0 : Fin 1)
              invFun := fun _ ⟨k, hk⟩ => False.elim (by
                refine Fin.addCases (motive := fun k => f2 k = Fin.castAdd b (Fin.natAdd d r) → False)
                  (fun i h => by simp only [f2, Fin.addCases_left] at h; have := congrArg Fin.val h; simp at this; omega)
                  (fun j h => by simp only [f2, Fin.addCases_right] at h; have := congrArg Fin.val h; simp at this; omega) k hk)
              left_inv := fun g => funext fun ⟨k, hk⟩ => False.elim (by
                refine Fin.addCases (motive := fun k => f2 k = Fin.castAdd b (Fin.natAdd d r) → False)
                  (fun i h => by simp only [f2, Fin.addCases_left] at h; have := congrArg Fin.val h; simp at this; omega)
                  (fun j h => by simp only [f2, Fin.addCases_right] at h; have := congrArg Fin.val h; simp at this; omega) k hk)
              right_inv := fun y => by
                apply Fin.ext
                have hlt : y.1 < 1 := by simpa [dims_m, Fin.addCases_left, Fin.addCases_right] using y.2
                simp [Nat.lt_one_iff.mp hlt] })
          u)
      (fun j =>
        { toFun := fun g => Fin.cast (by dsimp only [dims_m]; rw [Fin.addCases_right]) (g ⟨Fin.natAdd d j, by simp [f2]⟩)
          invFun := fun y k =>
            Fin.cast (by
              have hk' : k.1 = Fin.natAdd d j := hf2_inj (k.2.trans (by simp [f2] : f2 (Fin.natAdd d j) = Fin.natAdd (d + a) j).symm)
              rw [hk']; dsimp only [dims_m]; rw [Fin.addCases_right]) y
          left_inv := fun g => funext fun ⟨k, hk⟩ => by
            have hk' : k = Fin.natAdd d j := hf2_inj (hk.trans (by simp [f2] : f2 (Fin.natAdd d j) = Fin.natAdd (d + a) j).symm)
            subst hk'; exact Fin.ext rfl
          right_inv := fun y => Fin.ext rfl })
      s
  let e (s : Fin (d + a + b)) : Fin ((CoordObj.relabel f2 X).dims s) ≃ Fin (dims_m s) :=
    (CoordObj.fiberEquiv f2 X.dims s).symm.trans (e_fib s)
  refine CoordObj.oIso_of_modeEquivs V.zero_mem_O V.one_mem_O e (fun idx => ?_)
  change X.entry ((CoordObj.relabelIdxEquiv f2 X.dims).symm idx) = _
  congr 1; funext s
  have hfib_eq : ∀ (x : Fin (d + b)) (y : Fin (d + a + b)) (hxy : f2 x = y),
      ((CoordObj.fiberEquiv f2 X.dims (f2 x)).symm (idx (f2 x)) ⟨x, rfl⟩).1 =
        ((CoordObj.fiberEquiv f2 X.dims y).symm (idx y) ⟨x, hxy⟩).1 := fun x y hxy => by
    subst hxy; rfl
  refine Fin.addCases (motive := fun s =>
      (CoordObj.relabelIdxEquiv f2 X.dims).symm idx s =
        Fin.addCases (motive := fun s => Fin (X.dims s))
          (fun i => Fin.cast ((Fin.addCases_left (Fin.castAdd a i)).trans (Fin.addCases_left i))
            (e (Fin.castAdd b (Fin.castAdd a i)) (idx (Fin.castAdd b (Fin.castAdd a i)))))
          (fun j => Fin.cast (Fin.addCases_right j) (e (Fin.natAdd (d + a) j) (idx (Fin.natAdd (d + a) j)))) s)
    (fun i => ?_) (fun j => ?_) s
  · rw [Fin.addCases_left]
    apply Fin.ext
    change ((CoordObj.fiberEquiv f2 X.dims (f2 (Fin.castAdd b i))).symm (idx (f2 (Fin.castAdd b i))) ⟨Fin.castAdd b i, rfl⟩).1 =
      (e (Fin.castAdd b (Fin.castAdd a i)) (idx (Fin.castAdd b (Fin.castAdd a i)))).1
    dsimp only [e, Equiv.trans_apply, e_fib]
    rw [Fin.addCases_left, Fin.addCases_left]
    exact hfib_eq (Fin.castAdd b i) (Fin.castAdd b (Fin.castAdd a i)) (by simp [f2])
  · rw [Fin.addCases_right]
    apply Fin.ext
    change ((CoordObj.fiberEquiv f2 X.dims (f2 (Fin.natAdd d j))).symm (idx (f2 (Fin.natAdd d j))) ⟨Fin.natAdd d j, rfl⟩).1 =
      (e (Fin.natAdd (d + a) j) (idx (Fin.natAdd (d + a) j))).1
    dsimp only [e, Equiv.trans_apply, e_fib]
    rw [Fin.addCases_right]
    exact hfib_eq (Fin.natAdd d j) (Fin.natAdd (d + a) j) (by simp [f2])


end ValuedPrice


/-- Abstract valued-price extension/amalgamation oracle (supplied by `frozen_valued_ext`). -/
private class ValExtOracle {K : Type} [Field K] (V : VField K) (D : ℝ) : Prop where
  attain : ∀ {d : ℕ} (P : ValuedPrice V D d) (_hD : 0 < D) (_hd : 0 < d) {m : ℕ}
    (T₀ : CoordObj K (d + m)), T₀.NeZero →
    ∃ Q : ValuedPrice V D (d + m), P.Extends Q ∧ Q.val T₀ = P.betaVal T₀
  convex_comb : ∀ {d : ℕ} (P : ValuedPrice V D d) (_hD : 0 < D) (_hd : 0 < d) {m k : ℕ}
    (w : Fin k → ℝ) (P_e : Fin k → ValuedPrice V D (d + m)),
    (∀ e : Fin k, 0 ≤ w e) →
    (∀ X : CoordObj K d, X.NeZero →
      P.val X ≤ ∑ e : Fin k, w e * (P_e e).val (CoordObj.relabel (Fin.castAdd m) X)) →
    ∃ Q : ValuedPrice V D (d + m), P.Extends Q ∧
      ∀ X : CoordObj K (d + m), X.NeZero → Q.val X ≤ ∑ e : Fin k, w e * (P_e e).val X
  amalg : ∀ {d : ℕ} (P : ValuedPrice V D d) (_hD : 0 < D) (_hd : 0 < d) {a b : ℕ}
    (P1 : ValuedPrice V D (d + a)) (P2 : ValuedPrice V D (d + b)),
    P.Extends P1 → P.Extends P2 →
    ∃ Q : ValuedPrice V D (d + a + b), P1.Extends Q ∧
      let f2 : Fin (d + b) → Fin (d + a + b) :=
        Fin.addCases (fun i => Fin.castAdd b (Fin.castAdd a i)) (fun j => Fin.natAdd (d + a) j)
      ∀ X : CoordObj K (d + b), X.NeZero → Q.val (CoordObj.relabel f2 X) ≤ P2.val X

namespace ValuedPrice

variable {K : Type} [Field K] {V : VField K} {D : ℝ} {d : ℕ}

private lemma exists_valued_extension_attaining_beta [hVO : ValExtOracle V D]
    (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d) {m : ℕ}
    (T₀ : CoordObj K (d + m)) (hT₀ : T₀.NeZero) :
    ∃ Q : ValuedPrice V D (d + m), P.Extends Q ∧ Q.val T₀ = P.betaVal T₀ :=
  hVO.attain P hD hd T₀ hT₀

private lemma exists_valued_convex_comb [hVO : ValExtOracle V D]
    (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d) {m k : ℕ}
    (w : Fin k → ℝ) (P_e : Fin k → ValuedPrice V D (d + m))
    (hw : ∀ e : Fin k, 0 ≤ w e)
    (hdom : ∀ X : CoordObj K d, X.NeZero →
      P.val X ≤ ∑ e : Fin k, w e * (P_e e).val (CoordObj.relabel (Fin.castAdd m) X)) :
    ∃ Q : ValuedPrice V D (d + m), P.Extends Q ∧
      ∀ X : CoordObj K (d + m), X.NeZero → Q.val X ≤ ∑ e : Fin k, w e * (P_e e).val X :=
  hVO.convex_comb P hD hd w P_e hw hdom

private lemma exists_valued_amalgamation [hVO : ValExtOracle V D]
    (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d) {a b : ℕ}
    (P1 : ValuedPrice V D (d + a)) (P2 : ValuedPrice V D (d + b))
    (h1 : P.Extends P1) (h2 : P.Extends P2) :
    ∃ Q : ValuedPrice V D (d + a + b), P1.Extends Q ∧
      let f2 : Fin (d + b) → Fin (d + a + b) :=
        Fin.addCases (fun i => Fin.castAdd b (Fin.castAdd a i)) (fun j => Fin.natAdd (d + a) j)
      ∀ X : CoordObj K (d + b), X.NeZero → Q.val (CoordObj.relabel f2 X) ≤ P2.val X :=
  hVO.amalg P hD hd P1 P2 h1 h2

end ValuedPrice


/-- Exact type of the `hBusProp` hypothesis from `busemann_convexity`. -/
private abbrev BusPropType (F : Type) [Field F] : Prop :=
  (∀ {d : ℕ} (hd : 1 < d) (P : Price F d hd)
      (a b z z' : Fin d) (t : ℝ),
    0 ≤ t → t ≤ 1 →
    P.dist a z = t * P.dist a b →
    P.dist z b = (1 - t) * P.dist a b →
    P.dist a z' = t * P.dist a b →
    P.dist z' b = (1 - t) * P.dist a b →
    P.dist z z' = 0) ∧
  (∀ {d k : ℕ} (hd : 1 < d)
      (w : Fin k → ℝ) (H₀ : Price F (d + 1) (by omega))
      (H_e : Fin k → Price F (d + 1) (by omega)),
    (∀ e : Fin k, 0 ≤ w e) →
    (∀ X : MME.TensorObj F d, X.t ≠ 0 →
      H₀.eval (relabelObj F (Fin.castAdd 1) X) ≤
        ∑ e : Fin k, w e * (H_e e).eval (relabelObj F (Fin.castAdd 1) X)) →
    (∃ a b : Fin d,
      let a' : Fin (d + 1) := Fin.castAdd 1 a
      let b' : Fin (d + 1) := Fin.castAdd 1 b
      let y : Fin (d + 1) := Fin.last d
      H₀.dist a' y + H₀.dist y b' = H₀.dist a' b' ∧
      (∑ e : Fin k, w e * (H_e e).dist a' y) ≤ H₀.dist a' y ∧
      (∑ e : Fin k, w e * (H_e e).dist y b') ≤ H₀.dist y b') →
    ∀ T : MME.TensorObj F (d + 1), T.t ≠ 0 →
      H₀.eval T ≤ ∑ e : Fin k, w e * (H_e e).eval T) ∧
  (∀ {d m : ℕ} (hd : 1 < d) (P : Price F d hd)
      (a b z : Fin m → Fin d) (t : Fin m → ℝ) (μ : (Fin m → Bool) → ℝ),
    (∀ r : Fin m, 0 ≤ t r ∧ t r ≤ 1) →
    (∀ r : Fin m, P.dist (a r) (z r) = t r * P.dist (a r) (b r) ∧
      P.dist (z r) (b r) = (1 - t r) * P.dist (a r) (b r)) →
    (∀ x : Fin m → Bool, 0 ≤ μ x) →
    (∑ x : Fin m → Bool, μ x) = 1 →
    (∀ r : Fin m,
      (∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x r = true), μ x) = t r) →
    ∀ T : MME.TensorObj F m, T.t ≠ 0 →
      P.eval (relabelObj F z T) ≤
        ∑ x : Fin m → Bool,
          μ x * P.eval (relabelObj F (fun r => if x r then b r else a r) T)) ∧
  (∀ (X : SpectralSpace F) (a b a' b' : X.carrier) (t : ℝ),
    0 ≤ t → t ≤ 1 →
    dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b') ∧
  (∀ (S₀ : Type)
      (P : ∀ {d : ℕ} (hd : 1 < d), (Fin d → S₀) → Price F d hd),
    (∀ {d d' : ℕ} (hd : 1 < d) (hd' : 1 < d') (f : Fin d → Fin d')
        (x : Fin d' → S₀) (T : MME.TensorObj F d),
      T.t ≠ 0 → (P hd (x ∘ f)).eval T = (P hd' x).eval (relabelObj F f T)) →
    ∃ (X : SpectralSpace F) (ι : S₀ → X.carrier),
      ∀ {d : ℕ} (hd : 1 < d) (x : Fin d → S₀) (T : MME.TensorObj F d),
        T.t ≠ 0 → (X.price hd (ι ∘ x)).eval T = (P hd x).eval T) ∧
  (∀ {d : ℕ} (hd : 1 < d) (P : Price F d hd),
    ∃ (X : SpectralSpace F) (ι : Fin d → X.carrier),
      (∀ T : MME.TensorObj F d, T.t ≠ 0 → (X.price hd ι).eval T = P.eval T) ∧
      (∀ i j : Fin d, dist (ι i) (ι j) = P.dist i j))


private noncomputable def fD (D r : ℝ) : ℝ :=
  D * Real.log (1 + Real.exp (r * Real.log 2 / D))

private noncomputable def cD (D : ℝ) : ℝ :=
  (Real.log 2) ^ 2 / (40 * D)

private lemma cD_pos {D : ℝ} (hD : 0 < D) : 0 < cD D := by
  dsimp only [cD]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

private lemma fD_strong_midpoint {D : ℝ} (hD : 0 < D) {r' r'' r_m δ : ℝ}
    (hr'0 : 0 ≤ r') (hr'D : r' ≤ D) (hr''0 : 0 ≤ r'') (hr''D : r'' ≤ D)
    (hrm0 : 0 ≤ r_m) (_hδ0 : 0 ≤ δ)
    (htri : (r' - r'') ^ 2 ≤ δ ^ 2)
    (hmid : r_m ^ 2 ≤ (1 / 2) * r' ^ 2 + (1 / 2) * r'' ^ 2 - (1 / 4) * δ ^ 2) :
    fD D r_m ≤ (1 / 2) * fD D r' + (1 / 2) * fD D r'' - cD D * δ ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let g : ℝ → ℝ := fun r => fD D r - 4 * cD D * r ^ 2
  let g' : ℝ → ℝ := fun r =>
    Real.log 2 * (Real.exp (r * Real.log 2 / D) / (1 + Real.exp (r * Real.log 2 / D))) -
      8 * cD D * r
  let g'' : ℝ → ℝ := fun r =>
    (Real.log 2) ^ 2 / D * (Real.exp (r * Real.log 2 / D) / (1 + Real.exp (r * Real.log 2 / D)) ^ 2) -
      8 * cD D
  have hderiv_lin : ∀ r : ℝ, HasDerivAt (fun x : ℝ => x * Real.log 2 / D) (Real.log 2 / D) r := fun r => by
    simpa [one_mul] using ((hasDerivAt_id r).mul_const (Real.log 2)).div_const D
  have hderiv_e : ∀ r : ℝ, HasDerivAt (fun x : ℝ => Real.exp (x * Real.log 2 / D))
      (Real.exp (r * Real.log 2 / D) * (Real.log 2 / D)) r := fun r =>
    (Real.hasDerivAt_exp _).comp r (hderiv_lin r)
  have hderiv_g : ∀ r : ℝ, HasDerivAt g (g' r) r := fun r => by
    have h1e : HasDerivAt (fun x : ℝ => 1 + Real.exp (x * Real.log 2 / D))
        (Real.exp (r * Real.log 2 / D) * (Real.log 2 / D)) r :=
      ((hasDerivAt_const r (1 : ℝ)).add (hderiv_e r)).congr_deriv (by ring)
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + Real.exp (x * Real.log 2 / D)))
        (Real.exp (r * Real.log 2 / D) * (Real.log 2 / D) / (1 + Real.exp (r * Real.log 2 / D))) r :=
      h1e.log (ne_of_gt (by positivity))
    have hf : HasDerivAt (fun x : ℝ => fD D x)
        (D * (Real.exp (r * Real.log 2 / D) * (Real.log 2 / D) / (1 + Real.exp (r * Real.log 2 / D)))) r :=
      hlog.const_mul D
    have hsq : HasDerivAt (fun x : ℝ => 4 * cD D * x ^ 2) (4 * cD D * (2 * r ^ (2 - 1))) r :=
      (hasDerivAt_pow 2 r).const_mul (4 * cD D)
    refine (hf.sub hsq).congr_deriv ?_
    dsimp only [g']
    field_simp [ne_of_gt hD]; ring
  have hderiv_g' : ∀ r : ℝ, HasDerivAt g' (g'' r) r := fun r => by
    have h1e : HasDerivAt (fun x : ℝ => 1 + Real.exp (x * Real.log 2 / D))
        (Real.exp (r * Real.log 2 / D) * (Real.log 2 / D)) r :=
      ((hasDerivAt_const r (1 : ℝ)).add (hderiv_e r)).congr_deriv (by ring)
    have hq := (hderiv_e r).div h1e (ne_of_gt (by positivity : (0 : ℝ) < 1 + Real.exp (r * Real.log 2 / D)))
    have h1 := hq.const_mul (Real.log 2)
    have h2 : HasDerivAt (fun x : ℝ => 8 * cD D * x) (8 * cD D * 1) r :=
      (hasDerivAt_id r).const_mul (8 * cD D)
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [g'']
    field_simp [ne_of_gt hD, ne_of_gt (by positivity : (0 : ℝ) < 1 + Real.exp (r * Real.log 2 / D))]
    ring
  have hg''_nn : ∀ r ∈ Set.Icc (0 : ℝ) D, 0 ≤ g'' r := fun r ⟨hr0, hrD⟩ => by
    let E := Real.exp (r * Real.log 2 / D)
    have hE1 : 1 ≤ E := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
    have hE2 : E ≤ 2 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr ((div_le_iff₀ hD).mpr (by nlinarith))
    have hEfrac : (1 : ℝ) / 5 ≤ E / (1 + E) ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 + E) ^ 2)]
      nlinarith
    have h8c : 8 * cD D = (Real.log 2) ^ 2 / D * (1 / 5) := by dsimp only [cD]; ring
    dsimp only [g'']; rw [h8c]
    have hfac : 0 ≤ (Real.log 2) ^ 2 / D := by positivity
    nlinarith
  have hg'_mono : MonotoneOn g' (Set.Icc 0 D) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 D)
      (fun r _ => (hderiv_g' r).continuousAt.continuousWithinAt)
      (fun r _ => (hderiv_g' r).differentiableAt.differentiableWithinAt)
      (fun r hr => by rw [(hderiv_g' r).deriv]; exact hg''_nn r (interior_subset hr))
  have hg'_nn : ∀ r ∈ Set.Icc (0 : ℝ) D, 0 ≤ g' r := fun r hr => by
    have h0 : 0 ≤ g' 0 := by
      dsimp only [g']; simp only [zero_mul, zero_div, Real.exp_zero, mul_zero, sub_zero]
      positivity
    exact le_trans h0 (hg'_mono ⟨le_rfl, le_of_lt hD⟩ hr hr.1)
  have hg_mono : MonotoneOn g (Set.Icc 0 D) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 D)
      (fun r _ => (hderiv_g r).continuousAt.continuousWithinAt)
      (fun r _ => (hderiv_g r).differentiableAt.differentiableWithinAt)
      (fun r hr => by rw [(hderiv_g r).deriv]; exact hg'_nn r (interior_subset hr))
  have hg_mid : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) D → b ∈ Set.Icc (0 : ℝ) D →
      g ((a + b) / 2) ≤ (1 / 2) * g a + (1 / 2) * g b := by
    have haux : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ D → g ((a + b) / 2) ≤ (1 / 2) * g a + (1 / 2) * g b := by
      intro a b ha0 hab hbD
      rcases eq_or_lt_of_le hab with rfl | hlt
      · ring_nf; exact le_rfl
      · let m := (a + b) / 2
        have ham : a < m := by dsimp only [m]; linarith
        have hmb : m < b := by dsimp only [m]; linarith
        obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope g g' ham
          (fun x _ => (hderiv_g x).continuousAt.continuousWithinAt)
          (fun x _ => hderiv_g x)
        obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope g g' hmb
          (fun x _ => (hderiv_g x).continuousAt.continuousWithinAt)
          (fun x _ => hderiv_g x)
        have hc₁_mem : c₁ ∈ Set.Icc (0 : ℝ) D := ⟨by linarith [hc₁.1], by linarith [hc₁.2]⟩
        have hc₂_mem : c₂ ∈ Set.Icc (0 : ℝ) D := ⟨by linarith [hc₂.1], by linarith [hc₂.2]⟩
        have hgc : g' c₁ ≤ g' c₂ := hg'_mono hc₁_mem hc₂_mem (le_of_lt (lt_trans hc₁.2 hc₂.1))
        have hd1 : g m - g a = g' c₁ * (m - a) := ((eq_div_iff (ne_of_gt (sub_pos.mpr ham))).mp hslope₁).symm
        have hd2 : g b - g m = g' c₂ * (b - m) := ((eq_div_iff (ne_of_gt (sub_pos.mpr hmb))).mp hslope₂).symm
        have hlen : m - a = b - m := by dsimp only [m]; ring
        have hdiff_pos : 0 < m - a := sub_pos.mpr ham
        dsimp only [m] at hd1 hd2 hlen hdiff_pos
        nlinarith
    intro a b ha hb
    rcases le_total a b with hab | hba
    · exact haux a b ha.1 hab hb.2
    · rw [add_comm a b]; linarith [haux b a hb.1 hba ha.2]
  have hrm_le : r_m ≤ (r' + r'') / 2 := by
    have hsq : r_m ^ 2 ≤ ((r' + r'') / 2) ^ 2 := by nlinarith
    nlinarith
  have hrm_mem : r_m ∈ Set.Icc (0 : ℝ) D := ⟨hrm0, by linarith⟩
  have havg_mem : (r' + r'') / 2 ∈ Set.Icc (0 : ℝ) D := ⟨by linarith, by linarith⟩
  have hstep1 : g r_m ≤ g ((r' + r'') / 2) := hg_mono hrm_mem havg_mem hrm_le
  have hstep2 : g ((r' + r'') / 2) ≤ (1 / 2) * g r' + (1 / 2) * g r'' :=
    hg_mid r' r'' ⟨hr'0, hr'D⟩ ⟨hr''0, hr''D⟩
  have hc_pos : 0 < cD D := cD_pos hD
  dsimp only [g] at hstep1 hstep2
  nlinarith

/-! ### Section 3b: Relabeling / edge bridges and valued pinning inequality -/

namespace CoordObj

variable {K : Type}

private lemma oIso_relabel_id [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) {d : ℕ} (X : CoordObj K d) :
    OIso O (relabel id X) X := by
  let e : ∀ j : Fin d, Fin ((relabel id X).dims j) ≃ Fin (X.dims j) := fun j =>
    { toFun := fun t => (fiberEquiv id X.dims j).symm t ⟨j, rfl⟩
      invFun := fun a => fiberEquiv id X.dims j (fun ⟨i, hi⟩ => Fin.cast (congrArg X.dims hi.symm) a)
      left_inv := fun t => by
        dsimp only []
        conv_rhs => rw [← (fiberEquiv id X.dims j).apply_symm_apply t]
        congr 1; funext ⟨i, hi⟩; cases hi; rfl
      right_inv := fun a => by simp }
  exact oIso_of_modeEquivs h0 h1 e fun idx => rfl

private lemma oIso_relabel_comp [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) {d₁ d₂ d₃ : ℕ}
    (f : Fin d₁ → Fin d₂) (g : Fin d₂ → Fin d₃) (X : CoordObj K d₁) :
    OIso O (relabel g (relabel f X)) (relabel (g ∘ f) X) := by
  let e : ∀ k : Fin d₃, Fin ((relabel g (relabel f X)).dims k) ≃ Fin ((relabel (g ∘ f) X).dims k) :=
    fun k =>
      { toFun := fun t =>
          fiberEquiv (g ∘ f) X.dims k fun ⟨i, hi⟩ =>
            (fiberEquiv f X.dims (f i)).symm
              ((fiberEquiv g (relabel f X).dims k).symm t ⟨f i, hi⟩) ⟨i, rfl⟩
        invFun := fun u =>
          fiberEquiv g (relabel f X).dims k fun ⟨j, hj⟩ =>
            fiberEquiv f X.dims j fun ⟨i, hi⟩ =>
              (fiberEquiv (g ∘ f) X.dims k).symm u ⟨i, by change g (f i) = k; rw [hi, hj]⟩
        left_inv := fun t => by
          dsimp only []
          conv_rhs => rw [← (fiberEquiv g (relabel f X).dims k).apply_symm_apply t]
          simp only [Equiv.symm_apply_apply]; congr 1; funext ⟨j, hj⟩
          conv_rhs => rw [← (fiberEquiv f X.dims j).apply_symm_apply ((fiberEquiv g (relabel f X).dims k).symm t ⟨j, hj⟩)]
          congr 1; funext ⟨i, hi⟩
          have hgen : ∀ (j' : Fin d₂) (h1 : f i = j') (h2 : g j' = k),
              (fiberEquiv f X.dims j').symm ((fiberEquiv g (relabel f X).dims k).symm t ⟨j', h2⟩) ⟨i, h1⟩ =
              (fiberEquiv f X.dims (f i)).symm ((fiberEquiv g (relabel f X).dims k).symm t ⟨f i, h1.symm ▸ h2⟩) ⟨i, rfl⟩ := by
            rintro _ rfl _; rfl
          exact (hgen j hi hj).symm
        right_inv := fun u => by
          dsimp only []
          conv_rhs => rw [← (fiberEquiv (g ∘ f) X.dims k).apply_symm_apply u]
          simp only [Equiv.symm_apply_apply] }
  refine oIso_of_modeEquivs h0 h1 e fun idx => ?_
  change X.entry ((relabelIdxEquiv f X.dims).symm ((relabelIdxEquiv g (relabel f X).dims).symm idx)) =
    X.entry ((relabelIdxEquiv (g ∘ f) X.dims).symm (fun k => e k (idx k)))
  congr 1; funext i
  dsimp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk, e, Equiv.coe_fn_mk]
  rw [Equiv.symm_apply_apply]; rfl

/-- Any `O`-valued tensor with dimension `1` outside a single site `s₀` and at least one entry `= 1`
is `O`-isomorphic to `one`. -/
private lemma oIso_one_of_single_site [CommRing K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) {d : ℕ} (hd : 0 < d)
    (X : CoordObj K d) (s₀ : Fin d) (hdim1 : ∀ s, s ≠ s₀ → X.dims s = 1)
    (hO : ∀ idx, X.entry idx ∈ O) (idx₀ : ∀ s, Fin (X.dims s)) (hidx₀ : X.entry idx₀ = 1) :
    OIso O X one := by
  refine ⟨?_, oRestrict_one_of_unit h0 h1 hd h1 (by rw [hidx₀, mul_one])⟩
  have hpos : ∀ s, s ≠ s₀ → 0 < X.dims s := fun s hs => by rw [hdim1 s hs]; exact Nat.one_pos
  let mkIdx : Fin (X.dims s₀) → (∀ s : Fin d, Fin (X.dims s)) := fun i s =>
    if hs : s = s₀ then Fin.cast (congrArg X.dims hs.symm) i else ⟨0, hpos s hs⟩
  let M : ∀ s : Fin d, Fin (X.dims s) → Fin 1 → K := fun s i _ =>
    if hs : s = s₀ then X.entry (mkIdx (Fin.cast (congrArg X.dims hs) i)) else 1
  refine ⟨M, fun s i _ => by dsimp only [M]; split_ifs; exact hO _; exact h1, fun idx => ?_⟩
  change X.entry idx = ∑ idx₂ : ∀ _ : Fin d, Fin 1, (1 : K) * ∏ s, M s (idx s) (idx₂ s)
  rw [Finset.sum_eq_single (fun _ : Fin d => (0 : Fin 1))]
  · rw [one_mul, Finset.prod_eq_single s₀]
    · dsimp only [M]; rw [dif_pos rfl]
      congr 1; funext s; dsimp only [mkIdx]
      by_cases hs : s = s₀
      · subst hs; simp
      · rw [dif_neg hs]; apply Fin.ext; have := (idx s).2; have := hdim1 s hs; omega
    · intro s _ hs; dsimp only [M]; rw [dif_neg hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro idx₂ _ hne; exfalso; exact hne (funext fun s => Fin.eq_zero (idx₂ s))
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `relabel f (edge a b q)` when `f a = f b` (`q > 0`) is `O`-isomorphic to `one`. -/
private lemma oIso_relabel_edge_eq [CommRing K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) {d₁ d₂ : ℕ} (hd₂ : 0 < d₂)
    (f : Fin d₁ → Fin d₂) {a b : Fin d₁} (hfab : f a = f b) {q : ℕ} (hq : 0 < q) :
    OIso O (relabel f (edge a b q)) one := by
  have hdim1 : ∀ s : Fin d₂, s ≠ f a → (relabel f (edge a b q)).dims s = 1 := fun s hs => by
    change ∏ i : { i : Fin d₁ // f i = s }, (edge (K := K) a b q).dims i.1 = 1
    refine Finset.prod_eq_one fun ⟨i, hi⟩ _ => ?_
    by_cases hab : a = b
    · rw [edge, if_pos hab]
    · rw [edge, if_neg hab]; dsimp only []
      rw [if_neg]
      rintro (hia | hib)
      · exact hs (by rw [← hia, hi])
      · exact hs (by rw [hfab, ← hib, hi])
  have hO : ∀ idx, (relabel f (edge (K := K) a b q)).entry idx ∈ O := fun idx => by
    change (edge (K := K) a b q).entry _ ∈ O
    by_cases hab : a = b
    · have heq : ∀ g, (edge (K := K) a b q).entry g = 1 := by unfold edge; rw [if_pos hab]; intro g; rfl
      rw [heq]; exact h1
    · have heq : ∀ g, (edge (K := K) a b q).entry g = if (g a).1 = (g b).1 then 1 else 0 := by
        unfold edge; rw [if_neg hab]; intro g; rfl
      rw [heq]; split_ifs <;> assumption
  have hpos : ∀ s : Fin d₁, 0 < (edge (K := K) a b q).dims s := fun s => by
    by_cases hab : a = b
    · dsimp only [edge]; rw [if_pos hab]; exact Nat.one_pos
    · dsimp only [edge]; rw [if_neg hab]; dsimp only []; split_ifs <;> omega
  let idx₀ : ∀ s : Fin d₁, Fin ((edge (K := K) a b q).dims s) := fun s => ⟨0, hpos s⟩
  have hidx₀ : (relabel f (edge (K := K) a b q)).entry (relabelIdxEquiv f _ idx₀) = 1 := by
    change (edge (K := K) a b q).entry ((relabelIdxEquiv f _).symm (relabelIdxEquiv f _ idx₀)) = 1
    rw [Equiv.symm_apply_apply]
    by_cases hab : a = b
    · have heq : ∀ g, (edge (K := K) a b q).entry g = 1 := by unfold edge; rw [if_pos hab]; intro g; rfl
      exact heq idx₀
    · have heq : ∀ g, (edge (K := K) a b q).entry g = if (g a).1 = (g b).1 then 1 else 0 := by
        unfold edge; rw [if_neg hab]; intro g; rfl
      rw [heq]; dsimp only [idx₀]; simp
  exact oIso_one_of_single_site h0 h1 hd₂ (relabel f (edge a b q)) (f a) hdim1 hO _ hidx₀

/-- `relabel f (edge a b q)` when `f a ≠ f b` is `O`-isomorphic to `edge (f a) (f b) q`. -/
private lemma oIso_relabel_edge_ne [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) {d₁ d₂ : ℕ}
    (f : Fin d₁ → Fin d₂) {a b : Fin d₁} (hfab : f a ≠ f b) (q : ℕ) :
    OIso O (relabel f (edge a b q)) (edge (f a) (f b) q) := by
  have hab : a ≠ b := fun h => hfab (congrArg f h)
  have hdim_ed1 : ∀ s : Fin d₁, (edge (K := K) a b q).dims s = if s = a ∨ s = b then q else 1 := fun s => by
    dsimp only [edge]; rw [if_neg hab]
  have hdim_ed2 : ∀ t : Fin d₂, (edge (K := K) (f a) (f b) q).dims t = if t = f a ∨ t = f b then q else 1 := fun t => by
    dsimp only [edge]; rw [if_neg hfab]
  let e : ∀ t : Fin d₂, Fin ((relabel f (edge (K := K) a b q)).dims t) ≃
      Fin ((edge (K := K) (f a) (f b) q).dims t) := fun t =>
    if hta : t = f a then
      { toFun := fun u =>
          Fin.cast (by rw [hdim_ed1 a, if_pos (Or.inl rfl), hdim_ed2 t, if_pos (Or.inl hta)])
            ((fiberEquiv f _ t).symm u ⟨a, hta.symm⟩)
        invFun := fun v =>
          fiberEquiv f _ t fun ⟨i, hi⟩ =>
            if hia : i = a then
              Fin.cast (by rw [hdim_ed2 t, if_pos (Or.inl hta), hdim_ed1 i, if_pos (Or.inl hia)]) v
            else
              ⟨0, by
                have hib : i ≠ b := fun h => hfab (hta.symm.trans (hi.symm.trans (congrArg f h)))
                rw [hdim_ed1 i, if_neg (not_or.mpr ⟨hia, hib⟩)]; exact Nat.one_pos⟩
        left_inv := fun u => by
          dsimp only []
          conv_rhs => rw [← (fiberEquiv f _ t).apply_symm_apply u]
          congr 1; funext ⟨i, hi⟩
          by_cases hia : i = a
          · subst hia; simp
          · rw [dif_neg hia]; apply Fin.ext
            have hib : i ≠ b := fun h => hfab (hta.symm.trans (hi.symm.trans (congrArg f h)))
            have hdim_i : (edge (K := K) a b q).dims i = 1 := by rw [hdim_ed1 i, if_neg (not_or.mpr ⟨hia, hib⟩)]
            have hlt : ((fiberEquiv f _ t).symm u ⟨i, hi⟩).1 < 1 := by
              rw [← hdim_i]; exact ((fiberEquiv f _ t).symm u ⟨i, hi⟩).2
            dsimp only []; omega
        right_inv := fun v => by simp }
    else if htb : t = f b then
      { toFun := fun u =>
          Fin.cast (by rw [hdim_ed1 b, if_pos (Or.inr rfl), hdim_ed2 t, if_pos (Or.inr htb)])
            ((fiberEquiv f _ t).symm u ⟨b, htb.symm⟩)
        invFun := fun v =>
          fiberEquiv f _ t fun ⟨i, hi⟩ =>
            if hib : i = b then
              Fin.cast (by rw [hdim_ed2 t, if_pos (Or.inr htb), hdim_ed1 i, if_pos (Or.inr hib)]) v
            else
              ⟨0, by
                have hia : i ≠ a := fun h => hta (hi.symm.trans (congrArg f h))
                rw [hdim_ed1 i, if_neg (not_or.mpr ⟨hia, hib⟩)]; exact Nat.one_pos⟩
        left_inv := fun u => by
          dsimp only []
          conv_rhs => rw [← (fiberEquiv f _ t).apply_symm_apply u]
          congr 1; funext ⟨i, hi⟩
          by_cases hib : i = b
          · subst hib; simp
          · rw [dif_neg hib]; apply Fin.ext
            have hia : i ≠ a := fun h => hta (hi.symm.trans (congrArg f h))
            have hdim_i : (edge (K := K) a b q).dims i = 1 := by rw [hdim_ed1 i, if_neg (not_or.mpr ⟨hia, hib⟩)]
            have hlt : ((fiberEquiv f _ t).symm u ⟨i, hi⟩).1 < 1 := by
              rw [← hdim_i]; exact ((fiberEquiv f _ t).symm u ⟨i, hi⟩).2
            dsimp only []; omega
        right_inv := fun v => by simp }
    else
      have h1 : (relabel f (edge (K := K) a b q)).dims t = 1 := by
        change ∏ i : { i : Fin d₁ // f i = t }, (edge (K := K) a b q).dims i.1 = 1
        refine Finset.prod_eq_one fun ⟨i, hi⟩ _ => ?_
        rw [hdim_ed1 i, if_neg]
        rintro (rfl | rfl); exact hta hi.symm; exact htb hi.symm
      have h2 : (edge (K := K) (f a) (f b) q).dims t = 1 := by
        rw [hdim_ed2 t, if_neg (not_or.mpr ⟨hta, htb⟩)]
      (finCongr h1).trans (finCongr h2).symm
  refine oIso_of_modeEquivs h0 h1 e fun idx => ?_
  change (edge (K := K) a b q).entry ((relabelIdxEquiv f _).symm idx) =
    (edge (K := K) (f a) (f b) q).entry (fun t => e t (idx t))
  have hed1 : ∀ g, (edge (K := K) a b q).entry g = if (g a).1 = (g b).1 then 1 else 0 := by
    unfold edge; rw [if_neg hab]; intro g; rfl
  have hed2 : ∀ g, (edge (K := K) (f a) (f b) q).entry g = if (g (f a)).1 = (g (f b)).1 then 1 else 0 := by
    unfold edge; rw [if_neg hfab]; intro g; rfl
  rw [hed1, hed2]
  have hval_a : (e (f a) (idx (f a))).1 = ((relabelIdxEquiv f (edge (K := K) a b q).dims).symm idx a).1 := by
    dsimp only [e]; rw [dif_pos rfl]; rfl
  have hval_b : (e (f b) (idx (f b))).1 = ((relabelIdxEquiv f (edge (K := K) a b q).dims).symm idx b).1 := by
    dsimp only [e]; rw [dif_neg hfab.symm, dif_pos rfl]; rfl
  simp only [hval_a, hval_b]

end CoordObj

/-- `relabelObj F f (coordTensor F X.dims X.entry) ≅ coordTensor F (CoordObj.relabel f X).dims ...`. -/
private lemma coordTensor_relabel_iso {F : Type} [Field F] {d₁ d₂ : ℕ}
    (f : Fin d₁ → Fin d₂) (X : CoordObj F d₁) :
    MME.TensorObj.Isomorphic
      (relabelObj F f (coordTensor F X.dims X.entry))
      (coordTensor F (CoordObj.relabel f X).dims (CoordObj.relabel f X).entry) := by
  let b : ∀ j : Fin d₂, Module.Basis (∀ i : { i : Fin d₁ // f i = j }, Fin (X.dims i.1)) F
      (PiTensorProduct F (fun i : { i : Fin d₁ // f i = j } => finSpace F X.dims i.1)) :=
    fun j => Basis.piTensorProduct (fun i => Pi.basisFun F (Fin (X.dims i.1)))
  let e : ∀ j : Fin d₂,
      (relabelObj F f (coordTensor F X.dims X.entry)).V j ≃ₗ[F]
        finSpace F (CoordObj.relabel f X).dims j :=
    fun j => (b j).equivFun.trans (LinearEquiv.funCongrLeft F F (CoordObj.fiberEquiv f X.dims j).symm)
  have he_tprod : ∀ (j : Fin d₂) (g : ∀ i : { i : Fin d₁ // f i = j }, Fin (X.dims i.1)),
      e j (tprod F (fun i => Pi.single (g i) (1 : F))) =
        Pi.single (CoordObj.fiberEquiv f X.dims j g) (1 : F) := fun j g => by
    ext k
    have htp : tprod F (s := fun i : { i : Fin d₁ // f i = j } => finSpace F X.dims i.1)
        (fun i => Pi.single (g i) (1 : F)) = b j g := by
      change _ = Basis.piTensorProduct (fun i => Pi.basisFun F (Fin (X.dims i.1))) g
      rw [Basis.piTensorProduct_apply]; congr 1; funext i; exact (Pi.basisFun_apply F _ (g i)).symm
    change (b j).repr (tprod F (fun i => Pi.single (g i) (1 : F)))
        ((CoordObj.fiberEquiv f X.dims j).symm k) =
      (Pi.single (M := fun _ => F) (CoordObj.fiberEquiv f X.dims j g) (1 : F)) k
    rw [htp, Module.Basis.repr_self, Finsupp.single_apply]
    change (if g = (CoordObj.fiberEquiv f X.dims j).symm k then (1 : F) else 0) = _
    by_cases h : k = CoordObj.fiberEquiv f X.dims j g
    · subst h; simp
    · have h' : g ≠ (CoordObj.fiberEquiv f X.dims j).symm k :=
        fun heq => h (by rw [heq, Equiv.apply_symm_apply])
      rw [if_neg h']; exact (Pi.single_eq_of_ne (M := fun _ => F) h (1 : F)).symm
  refine iso_of_equivs e ?_
  let L : PiTensorProduct F (finSpace F X.dims) →ₗ[F]
      PiTensorProduct F (finSpace F (CoordObj.relabel f X).dims) :=
    (PiTensorProduct.map (fun j => (e j).toLinearMap)).comp
      (PiTensorProduct.lift (relabelMultilinear F f (coordTensor F X.dims X.entry)))
  show L (∑ idx, X.entry idx • tprod F (s := finSpace F X.dims) (fun s => Pi.single (idx s) (1 : F))) =
    ∑ idx₂, (CoordObj.relabel f X).entry idx₂ •
      tprod F (s := finSpace F (CoordObj.relabel f X).dims) (fun j => Pi.single (idx₂ j) (1 : F))
  rw [map_sum]
  refine Fintype.sum_equiv (CoordObj.relabelIdxEquiv f X.dims) _ _ fun idx => ?_
  have hentry : (CoordObj.relabel f X).entry (CoordObj.relabelIdxEquiv f X.dims idx) = X.entry idx := by
    simp
  rw [hentry, map_smul]; congr 1
  let T₀ := coordTensor F X.dims X.entry
  let _ := T₀.acg; let _ := T₀.mod
  have hstep : (PiTensorProduct.lift (relabelMultilinear F f T₀))
      (tprod F (s := T₀.V) (fun s => (Pi.single (idx s) (1 : F) : T₀.V s))) =
      tprod F (fun j => tprod F (fun i : { i : Fin d₁ // f i = j } => (Pi.single (idx i.1) (1 : F) : T₀.V i.1))) :=
    PiTensorProduct.lift.tprod _
  have hstep' : L (tprod F (s := finSpace F X.dims) (fun s => Pi.single (idx s) (1 : F))) =
      PiTensorProduct.map (fun j => (e j).toLinearMap)
        (tprod F (s := (relabelObj F f T₀).V) (fun j => tprod F (s := fun i : { i : Fin d₁ // f i = j } => T₀.V i.1) (fun i => (Pi.single (idx i.1) (1 : F) : T₀.V i.1)))) :=
    congrArg (PiTensorProduct.map fun j => (e j).toLinearMap) hstep
  have hstep2 : PiTensorProduct.map (fun j => (e j).toLinearMap)
      (tprod F (s := (relabelObj F f T₀).V) (fun j => tprod F (s := fun i : { i : Fin d₁ // f i = j } => T₀.V i.1) (fun i => (Pi.single (idx i.1) (1 : F) : T₀.V i.1)))) =
      tprod F (s := finSpace F (CoordObj.relabel f X).dims)
        (fun j => (e j).toLinearMap (tprod F (s := fun i : { i : Fin d₁ // f i = j } => T₀.V i.1) (fun i => (Pi.single (idx i.1) (1 : F) : T₀.V i.1)))) :=
    PiTensorProduct.map_tprod _ _
  exact hstep'.trans (hstep2.trans (by congr 1; funext j; exact he_tprod j (fun i => idx i.1)))

/-- `edgeObj F d a b q` is isomorphic to `coordTensor F` of `CoordObj.edge a b q`. -/
private lemma edgeObj_iso_coordTensor {F : Type} [Field F] {d : ℕ} (a b : Fin d) (q : ℕ) :
    MME.TensorObj.Isomorphic (edgeObj F d a b q)
      (coordTensor F (CoordObj.edge (K := F) a b q).dims (CoordObj.edge (K := F) a b q).entry) := by
  by_cases hab : a = b
  · subst hab
    have h1 : edgeObj F d a a q = MME.TensorObj.oneObj := by simp [edgeObj]
    have h2 : CoordObj.edge (K := F) a a q = CoordObj.one := by simp [CoordObj.edge, CoordObj.one]
    rw [h1, h2]; exact ValuedPrice.coordTensor_one_iso
  · have hEq : edgeObj F d a b q =
        coordTensor F (CoordObj.edge (K := F) a b q).dims (CoordObj.edge (K := F) a b q).entry := by
      dsimp only [edgeObj, CoordObj.edge, coordTensor, mkFinObj]
      rw [dif_neg hab, if_neg hab]
      congr 1
      let dims : Fin d → ℕ := fun s => if s = a ∨ s = b then q else 1
      let emb : Fin q → (∀ s : Fin d, Fin (dims s)) := fun k s =>
        if hs : s = a ∨ s = b then ⟨k.1, by simp only [dims, if_pos hs]; exact k.2⟩
        else ⟨0, by simp only [dims, if_neg hs]; omega⟩
      have hemb_inj : Function.Injective emb := fun k₁ k₂ h => by
        have := congrArg (fun g => (g a).1) h
        simp only [emb, dif_pos (Or.inl rfl)] at this; exact Fin.ext this
      symm
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
      · rw [Finset.sum_image fun k₁ _ k₂ _ h => hemb_inj h]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hEq_ab : (emb k a).1 = (emb k b).1 := by simp [emb]
        dsimp only []
        rw [if_pos hEq_ab, one_smul]
        congr 1; funext s; dsimp only [emb]; split_ifs <;> rfl
      · intro idx _ hnot
        have hne : (idx a).1 ≠ (idx b).1 := by
          intro heq
          apply hnot
          have ha_lt : (idx a).1 < q := by
            have := (idx a).2; simp only [dims, if_pos (Or.inl rfl)] at this; exact this
          refine Finset.mem_image.mpr ⟨⟨(idx a).1, ha_lt⟩, Finset.mem_univ _, funext fun s => ?_⟩
          dsimp only [emb]
          by_cases hsa : s = a
          · subst hsa; rw [dif_pos (Or.inl rfl)]
          · by_cases hsb : s = b
            · subst hsb; rw [dif_pos (Or.inr rfl)]; exact Fin.ext heq
            · rw [dif_neg (not_or.mpr ⟨hsa, hsb⟩)]
              have hds : dims s = 1 := by dsimp only [dims]; rw [if_neg (not_or.mpr ⟨hsa, hsb⟩)]
              have hlt : (idx s).1 < dims s := (idx s).2
              exact Fin.ext (by omega)
        dsimp only []; rw [if_neg hne, zero_smul]
    rw [hEq]; exact ⟨MME.TensorObj.Restrict.refl _, MME.TensorObj.Restrict.refl _⟩

private lemma edge_neZero_any {K : Type} [Field K] {d : ℕ} (a b : Fin d) {q : ℕ} (hq : 0 < q) :
    (CoordObj.edge (K := K) a b q).NeZero := by
  by_cases hab : a = b
  · rw [CoordObj.edge, if_pos hab]; exact ⟨fun _ => 0, one_ne_zero⟩
  · rw [CoordObj.edge, if_neg hab]
    exact ⟨fun s => ⟨0, by dsimp only []; split_ifs <;> omega⟩, by simp⟩

/-- If `P'` agrees with `P ∘ relabelObj f`, then `P'.dist a b = P.dist (f a) (f b)`. -/
private lemma price_relabel_dist {F : Type} [Field F] {d₁ d₂ : ℕ} {hd₁ : 1 < d₁} {hd₂ : 1 < d₂}
    (P : Price F d₂ hd₂) (f : Fin d₁ → Fin d₂) (P' : Price F d₁ hd₁)
    (hagree : ∀ X : MME.TensorObj F d₁, X.t ≠ 0 → P'.eval X = P.eval (relabelObj F f X))
    (a b : Fin d₁) : P'.dist a b = P.dist (f a) (f b) := by
  have hed_ne : (edgeObj F d₁ a b 2).t ≠ 0 := by
    intro h0
    have hiso := edgeObj_iso_coordTensor (F := F) a b 2
    obtain ⟨g, hg⟩ := hiso.2
    rw [h0, map_zero] at hg
    exact (coordTensor_ne_zero_iff _ _).mpr (edge_neZero_any (K := F) a b (by omega : 0 < 2)) hg.symm
  dsimp only [Price.dist]
  rw [hagree (edgeObj F d₁ a b 2) hed_ne]
  congr 1
  have h1 : MME.TensorObj.Isomorphic (relabelObj F f (edgeObj F d₁ a b 2))
      (coordTensor F (CoordObj.relabel f (CoordObj.edge (K := F) a b 2)).dims
        (CoordObj.relabel f (CoordObj.edge (K := F) a b 2)).entry) := by
    have map_rel : ∀ {A B : MME.TensorObj F d₁}, MME.TensorObj.Restrict A B →
        MME.TensorObj.Restrict (relabelObj F f A) (relabelObj F f B) := by
      intro A B ⟨φ, hφ⟩
      let _ := A.acg; let _ := A.mod; let _ := B.acg; let _ := B.mod
      refine ⟨fun j => PiTensorProduct.map (fun i : { i : Fin d₁ // f i = j } => φ i.1), ?_⟩
      show PiTensorProduct.map (fun j => PiTensorProduct.map (fun i : { i : Fin d₁ // f i = j } => φ i.1))
          (PiTensorProduct.lift (relabelMultilinear F f B) B.t) =
        PiTensorProduct.lift (relabelMultilinear F f A) A.t
      rw [← hφ]
      have heq_lin :
          (PiTensorProduct.map (fun j => PiTensorProduct.map (fun i : { i : Fin d₁ // f i = j } => φ i.1))).comp
            (PiTensorProduct.lift (relabelMultilinear F f B)) =
          (PiTensorProduct.lift (relabelMultilinear F f A)).comp (PiTensorProduct.map φ) := by
        apply PiTensorProduct.ext; ext v
        simp [relabelMultilinear, PiTensorProduct.lift.tprod, PiTensorProduct.map_tprod]
      exact LinearMap.congr_fun heq_lin B.t
    have hiso := edgeObj_iso_coordTensor (F := F) a b 2
    exact ⟨MME.TensorObj.Restrict.trans (map_rel hiso.1) (coordTensor_relabel_iso f _).1,
           MME.TensorObj.Restrict.trans (coordTensor_relabel_iso f _).2 (map_rel hiso.2)⟩
  have h2 : MME.TensorObj.Isomorphic
      (coordTensor F (CoordObj.relabel f (CoordObj.edge (K := F) a b 2)).dims
        (CoordObj.relabel f (CoordObj.edge (K := F) a b 2)).entry)
      (edgeObj F d₂ (f a) (f b) 2) := by
    by_cases hfab : f a = f b
    · have ho := CoordObj.oIso_relabel_edge_eq (K := F) (O := Set.univ) trivial trivial (by omega) f hfab (by omega : 0 < 2)
      have h12 : MME.TensorObj.Isomorphic
          (coordTensor F (CoordObj.relabel f (CoordObj.edge (K := F) a b 2)).dims
            (CoordObj.relabel f (CoordObj.edge (K := F) a b 2)).entry)
          (coordTensor F (CoordObj.one : CoordObj F d₂).dims (CoordObj.one : CoordObj F d₂).entry) :=
        ⟨(coordTensor_restrict_iff _ _).mpr ⟨ho.1.choose, ho.1.choose_spec.2⟩,
         (coordTensor_restrict_iff _ _).mpr ⟨ho.2.choose, ho.2.choose_spec.2⟩⟩
      have h3 : edgeObj F d₂ (f a) (f b) 2 = MME.TensorObj.oneObj := by simp [edgeObj, hfab]
      rw [h3]
      exact ⟨MME.TensorObj.Restrict.trans h12.1 ValuedPrice.coordTensor_one_iso.2,
             MME.TensorObj.Restrict.trans ValuedPrice.coordTensor_one_iso.1 h12.2⟩
    · have ho := CoordObj.oIso_relabel_edge_ne (K := F) (O := Set.univ) trivial trivial f hfab 2
      have h12 : MME.TensorObj.Isomorphic
          (coordTensor F (CoordObj.relabel f (CoordObj.edge (K := F) a b 2)).dims
            (CoordObj.relabel f (CoordObj.edge (K := F) a b 2)).entry)
          (coordTensor F (CoordObj.edge (K := F) (f a) (f b) 2).dims
            (CoordObj.edge (K := F) (f a) (f b) 2).entry) :=
        ⟨(coordTensor_restrict_iff _ _).mpr ⟨ho.1.choose, ho.1.choose_spec.2⟩,
         (coordTensor_restrict_iff _ _).mpr ⟨ho.2.choose, ho.2.choose_spec.2⟩⟩
      exact ⟨MME.TensorObj.Restrict.trans h12.1 (edgeObj_iso_coordTensor (F := F) (f a) (f b) 2).2,
             MME.TensorObj.Restrict.trans (edgeObj_iso_coordTensor (F := F) (f a) (f b) 2).1 h12.2⟩
  exact price_eval_congr_iso P ⟨MME.TensorObj.Restrict.trans h1.1 h2.1, MME.TensorObj.Restrict.trans h2.2 h1.2⟩

namespace ValuedPrice

variable {K : Type} [Field K] {V : VField K} {D : ℝ} {d : ℕ}

private lemma edge_neZero (a b : Fin d) {q : ℕ} (hq : 0 < q) :
    (CoordObj.edge (K := K) a b q).NeZero := edge_neZero_any a b hq

/-- `P.val (CoordObj.edge a b q) = (some (P.restrictToF ...)).dist a b * Real.log q`. -/
private lemma val_edge_eq_dist {F : Type} [Field F] (ι : F →+* K)
    (hιO : ∀ a : F, ι a ∈ V.O) (hD : 0 < D) (hd : 1 < d) (P : ValuedPrice V D d)
    (a b : Fin d) {q : ℕ} (hq : 0 < q) :
    P.val (CoordObj.edge a b q) =
      Price.dist (some (P.restrictToF ι hιO hD hd)) a b * Real.log (q : ℝ) := by
  have h1 := (price_basics.2.2.1 F hd (some (P.restrictToF ι hιO hD hd))).2.2.2.2.2 a b q hq
  rw [← h1]
  have hiso := edgeObj_iso_coordTensor (F := F) a b q
  have hcF : ∃ idx, (CoordObj.edge (K := F) a b q).entry idx ≠ 0 := edge_neZero_any (K := F) a b hq
  rw [price_eval_congr_iso _ hiso, P.restrictToF_eval_coord ι hιO hD hd _ _ hcF]
  congr 1
  by_cases hab : a = b
  · rw [CoordObj.edge, if_pos hab, CoordObj.edge, if_pos hab]
    congr 1; funext _; simp
  · rw [CoordObj.edge, if_neg hab, CoordObj.edge, if_neg hab]
    dsimp only []; congr 1; funext idx; split_ifs <;> simp

private lemma snoc_castAdd1 {α : Type} {n : ℕ} (f : Fin n → α) (x : α) (i : Fin n) :
    Fin.snoc (α := fun _ => α) f x (Fin.castAdd 1 i) = f i := Fin.snoc_castSucc (α := fun _ => α) x f i

private lemma snoc_last_val {α : Type} {n : ℕ} (f : Fin n → α) (x : α) :
    Fin.snoc (α := fun _ => α) f x (Fin.last n) = x := Fin.snoc_last (α := fun _ => α) x f

/-- General `Extends` along any injective `emb_d : Fin d → Fin n`:
placing `one ⊕ edge o y 2` via `Fin.snoc emb_d y` has value `fD D (d_{P_F}(emb_d o, y))`. -/
private lemma val_relabel_add_edge_gen {F : Type} [Field F] (ι : F →+* K)
    (hιO : ∀ a : F, ι a ∈ V.O) (hD : 0 < D) (hd : 1 < d)
    (pVal : ValuedPrice V D d) {n : ℕ} (hn : 1 < n) (P : ValuedPrice V D n)
    (emb_d : Fin d → Fin n) (hExt : ∀ X : CoordObj K d, X.NeZero → P.val (CoordObj.relabel emb_d X) = pVal.val X)
    (o : Fin d) (y : Fin n) :
    let emb : Fin (d + 1) → Fin n := Fin.snoc emb_d y
    P.val (CoordObj.relabel emb (CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2))) =
      fD D (Price.dist (some (P.restrictToF ι hιO hD hn)) (emb_d o) y) := by
  intro emb
  let P_F : ScalePrice F n hn := P.restrictToF ι hιO hD hn
  obtain ⟨P', hP'_le, hP'_eq⟩ := price_basics.2.2.2.1 F hn (by omega : 1 < d + 1) emb (some P_F)
  -- Show `P'.scale = D` by testing `diagObj F d 2` embedded via `Fin.castAdd 1`
  have hP'_ge : D ≤ P'.scale := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiag_le : CoordObj.ORestrict (Set.univ : Set F)
        (CoordObj.relabel (Fin.castAdd 1) (CoordObj.diag (K := F) (d := d) 2))
        (CoordObj.diag (K := F) (d := d + 1) 2) := by
      have hcl : CoordObj.close (CoordObj.diag (K := F) (d := d + 1) 2) (fun _ _ => (1 : F)) =
          CoordObj.diag (K := F) (d := d) 2 := by
        dsimp only [CoordObj.close, CoordObj.diag]
        congr 1; funext idx_d
        dsimp only [CoordObj.closeCoord, CoordObj.diagCoord]
        by_cases hall : ∀ s t : Fin d, idx_d s = idx_d t
        · rw [if_pos hall]
          let c0 : Fin 2 := idx_d ⟨0, by omega⟩
          rw [Finset.sum_eq_single (fun _ : Fin 1 => c0)]
          · rw [Finset.prod_const_one, mul_one, if_pos]
            intro s t
            refine Fin.addCases (motive := fun s =>
              Fin.addCases (motive := fun _ => Fin 2) idx_d (fun _ => c0) s =
              Fin.addCases (motive := fun _ => Fin 2) idx_d (fun _ => c0) t) (fun i => ?_) (fun r => ?_) s
            · refine Fin.addCases (motive := fun t =>
                Fin.addCases (motive := fun _ => Fin 2) idx_d (fun _ => c0) (Fin.castAdd 1 i) =
                Fin.addCases (motive := fun _ => Fin 2) idx_d (fun _ => c0) t) (fun j => ?_) (fun r' => ?_) t
              · rw [Fin.addCases_left, Fin.addCases_left]; exact hall i j
              · rw [Fin.addCases_left, Fin.addCases_right]; exact hall i ⟨0, by omega⟩
            · refine Fin.addCases (motive := fun t =>
                Fin.addCases (motive := fun _ => Fin 2) idx_d (fun _ => c0) (Fin.natAdd d r) =
                Fin.addCases (motive := fun _ => Fin 2) idx_d (fun _ => c0) t) (fun j => ?_) (fun r' => ?_) t
              · rw [Fin.addCases_right, Fin.addCases_left]; exact hall ⟨0, by omega⟩ j
              · rw [Fin.addCases_right, Fin.addCases_right]
          · intro idx_1 _ hne
            rw [Finset.prod_const_one, mul_one, if_neg]
            intro h; apply hne; funext r
            have hr0 : r = 0 := Fin.eq_zero r; subst hr0
            have := h (Fin.natAdd d 0) (Fin.castAdd 1 ⟨0, by omega⟩)
            simpa only [Fin.addCases_left, Fin.addCases_right] using this
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hall]
          refine Finset.sum_eq_zero fun idx_1 _ => ?_
          rw [if_neg, zero_mul]
          intro h; apply hall; intro s t
          have := h (Fin.castAdd 1 s) (Fin.castAdd 1 t)
          simpa only [Fin.addCases_left] using this
      rw [← hcl]
      exact CoordObj.oRestrict_relabel_castAdd_close (O := Set.univ) trivial trivial _ _ (fun _ _ => trivial)
    have hdiag_F_le : MME.TensorObj.Restrict
        (relabelObj F (Fin.castAdd 1) (coordTensor F (CoordObj.diag (K := F) (d := d) 2).dims
          (CoordObj.diag (K := F) (d := d) 2).entry))
        (coordTensor F (CoordObj.diag (K := F) (d := d + 1) 2).dims
          (CoordObj.diag (K := F) (d := d + 1) 2).entry) :=
      MME.TensorObj.Restrict.trans (coordTensor_relabel_iso (Fin.castAdd 1) _).1
        ((coordTensor_restrict_iff _ _).mpr ⟨hdiag_le.choose, hdiag_le.choose_spec.2⟩)
    have hrel_ne : (relabelObj F (Fin.castAdd 1) (coordTensor F (CoordObj.diag (K := F) (d := d) 2).dims
        (CoordObj.diag (K := F) (d := d) 2).entry)).t ≠ 0 := by
      intro h0; apply (coordTensor_ne_zero_iff _ _).mpr
        (CoordObj.relabel_neZero (Fin.castAdd 1) (diag_neZero (K := F) (d := d) (by omega : 0 < 2)))
      obtain ⟨g, hg⟩ := (coordTensor_relabel_iso (Fin.castAdd 1) (CoordObj.diag (K := F) (d := d) 2)).2
      rw [h0, map_zero] at hg; exact hg.symm
    have hdiag_iso : MME.TensorObj.Isomorphic (MME.TensorObj.diagObj F (d + 1) 2)
        (coordTensor F (CoordObj.diag (K := F) (d := d + 1) 2).dims
          (CoordObj.diag (K := F) (d := d + 1) 2).entry) := by
      have hEq : MME.TensorObj.diagObj F (d + 1) 2 =
          coordTensor F (CoordObj.diag (K := F) (d := d + 1) 2).dims
            (CoordObj.diag (K := F) (d := d + 1) 2).entry := by
        dsimp only [MME.TensorObj.diagObj, coordTensor, mkFinObj, CoordObj.diag, CoordObj.diagCoord]
        congr 1; symm
        let embD : Fin 2 → (∀ _ : Fin (d + 1), Fin 2) := fun k _ => k
        have hinj : Function.Injective embD := fun k₁ k₂ h => congrFun h 0
        rw [← Finset.sum_subset (s₁ := Finset.univ.image embD) (Finset.subset_univ _)]
        · rw [Finset.sum_image fun k₁ _ k₂ _ h => hinj h]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [embD]
        · intro idx _ hnot
          rw [if_neg, zero_smul]
          intro hall; apply hnot
          exact Finset.mem_image.mpr ⟨idx 0, Finset.mem_univ _, funext fun s => hall 0 s⟩
      rw [hEq]; exact ⟨MME.TensorObj.Restrict.refl _, MME.TensorObj.Restrict.refl _⟩
    have hP'_eval_diag : P'.eval (coordTensor F (CoordObj.diag (K := F) (d := d + 1) 2).dims
        (CoordObj.diag (K := F) (d := d + 1) 2).entry) = P'.scale * Real.log 2 := by
      rw [← price_eval_congr_iso P' hdiag_iso]
      exact (price_basics.1 F (by omega) P').2.2.2.2.2.1 2 (by omega)
    have hmono := (price_basics.1 F (by omega) P').2.2.1 _ _ hdiag_F_le hrel_ne
    rw [hP'_eval_diag, hP'_eq _ hrel_ne] at hmono
    have hcomp_iso : MME.TensorObj.Isomorphic
        (relabelObj F emb (relabelObj F (Fin.castAdd 1) (coordTensor F (CoordObj.diag (K := F) (d := d) 2).dims
          (CoordObj.diag (K := F) (d := d) 2).entry)))
        (coordTensor F (CoordObj.relabel emb_d (CoordObj.diag (K := F) (d := d) 2)).dims
          (CoordObj.relabel emb_d (CoordObj.diag (K := F) (d := d) 2)).entry) := by
      have map_rel : ∀ {A B : MME.TensorObj F (d + 1)}, MME.TensorObj.Restrict A B →
          MME.TensorObj.Restrict (relabelObj F emb A) (relabelObj F emb B) := by
        intro A B ⟨φ, hφ⟩
        let _ := A.acg; let _ := A.mod; let _ := B.acg; let _ := B.mod
        refine ⟨fun j => PiTensorProduct.map (fun i : { i : Fin (d + 1) // emb i = j } => φ i.1), ?_⟩
        show PiTensorProduct.map (fun j => PiTensorProduct.map (fun i : { i : Fin (d + 1) // emb i = j } => φ i.1))
            (PiTensorProduct.lift (relabelMultilinear F emb B) B.t) =
          PiTensorProduct.lift (relabelMultilinear F emb A) A.t
        rw [← hφ]
        have heq_lin :
            (PiTensorProduct.map (fun j => PiTensorProduct.map (fun i : { i : Fin (d + 1) // emb i = j } => φ i.1))).comp
              (PiTensorProduct.lift (relabelMultilinear F emb B)) =
            (PiTensorProduct.lift (relabelMultilinear F emb A)).comp (PiTensorProduct.map φ) := by
          apply PiTensorProduct.ext; ext v
          simp [relabelMultilinear, PiTensorProduct.lift.tprod, PiTensorProduct.map_tprod]
        exact LinearMap.congr_fun heq_lin B.t
      have h1 := coordTensor_relabel_iso (Fin.castAdd 1) (CoordObj.diag (K := F) (d := d) 2)
      have h2 := coordTensor_relabel_iso emb (CoordObj.relabel (Fin.castAdd 1) (CoordObj.diag (K := F) (d := d) 2))
      have ho := CoordObj.oIso_relabel_comp (K := F) (O := Set.univ) trivial trivial (Fin.castAdd 1) emb
        (CoordObj.diag (K := F) (d := d) 2)
      have hemb_cast : emb ∘ Fin.castAdd 1 = emb_d := funext fun i => snoc_castAdd1 emb_d y i
      rw [hemb_cast] at ho
      have h3 : MME.TensorObj.Isomorphic
          (coordTensor F (CoordObj.relabel emb (CoordObj.relabel (Fin.castAdd 1) (CoordObj.diag (K := F) (d := d) 2))).dims
            (CoordObj.relabel emb (CoordObj.relabel (Fin.castAdd 1) (CoordObj.diag (K := F) (d := d) 2))).entry)
          (coordTensor F (CoordObj.relabel emb_d (CoordObj.diag (K := F) (d := d) 2)).dims
            (CoordObj.relabel emb_d (CoordObj.diag (K := F) (d := d) 2)).entry) :=
        ⟨(coordTensor_restrict_iff _ _).mpr ⟨ho.1.choose, ho.1.choose_spec.2⟩,
         (coordTensor_restrict_iff _ _).mpr ⟨ho.2.choose, ho.2.choose_spec.2⟩⟩
      exact ⟨MME.TensorObj.Restrict.trans (map_rel h1.1) (MME.TensorObj.Restrict.trans h2.1 h3.1),
             MME.TensorObj.Restrict.trans h3.2 (MME.TensorObj.Restrict.trans h2.2 (map_rel h1.2))⟩
    have hc_rel_ne : ∃ idx, (CoordObj.relabel emb_d (CoordObj.diag (K := F) (d := d) 2)).entry idx ≠ 0 :=
      CoordObj.relabel_neZero emb_d (diag_neZero (K := F) (d := d) (by omega : 0 < 2))
    rw [price_eval_congr_iso _ hcomp_iso, P.restrictToF_eval_coord ι hιO hD hn _ _ hc_rel_ne] at hmono
    have hKeq : (⟨(CoordObj.relabel emb_d (CoordObj.diag (K := F) (d := d) 2)).dims,
        fun idx => ι ((CoordObj.relabel emb_d (CoordObj.diag (K := F) (d := d) 2)).entry idx)⟩ : CoordObj K n) =
        CoordObj.relabel emb_d (CoordObj.diag (K := K) (d := d) 2) := by
      dsimp only [CoordObj.relabel, CoordObj.diag, CoordObj.diagCoord]
      congr 1; funext idx; split_ifs <;> simp
    rw [hKeq, hExt _ (diag_neZero (by omega)), pVal.diag_val 2 (by omega)] at hmono
    have h2' : D * Real.log 2 ≤ P'.scale * Real.log 2 := by simpa using hmono
    exact le_of_mul_le_mul_right h2' hlog2
  have hP'_scale : P'.scale = D := le_antisymm hP'_le hP'_ge
  rcases hP'eq_some : P' with _ | H'
  · rw [hP'eq_some] at hP'_scale; simp [Price.scale] at hP'_scale; linarith
  · subst hP'eq_some
    have hH'_scale : H'.scale = D := hP'_scale
    let W_F := CoordObj.add (CoordObj.one : CoordObj F (d + 1))
      (CoordObj.edge (K := F) (Fin.castAdd 1 o) (Fin.last d) 2)
    have hW_ne : W_F.NeZero := add_neZero_left ⟨fun _ => 0, one_ne_zero⟩
    have hW_iso : MME.TensorObj.Isomorphic
        (MME.TensorObj.add MME.TensorObj.oneObj (edgeObj F (d + 1) (Fin.castAdd 1 o) (Fin.last d) 2))
        (coordTensor F W_F.dims W_F.entry) :=
      MME.TensorQ.add_respects_iso coordTensor_one_iso (edgeObj_iso_coordTensor _ _ 2) |>
        fun h => ⟨MME.TensorObj.Restrict.trans h.1 (coordTensor_add_iso (by omega) _ _).1,
                  MME.TensorObj.Restrict.trans (coordTensor_add_iso (by omega) _ _).2 h.2⟩
    have hrelW_ne : (CoordObj.relabel emb W_F).NeZero := CoordObj.relabel_neZero emb hW_ne
    have hKeq : CoordObj.relabel emb (CoordObj.add CoordObj.one
        (CoordObj.edge (K := K) (Fin.castAdd 1 o) (Fin.last d) 2)) =
        ⟨(CoordObj.relabel emb W_F).dims, fun idx => ι ((CoordObj.relabel emb W_F).entry idx)⟩ := by
      have hne_oy : (Fin.castAdd 1 o : Fin (d + 1)) ≠ Fin.last d := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hE_eq : CoordObj.edge (K := K) (Fin.castAdd 1 o) (Fin.last d) 2 =
          ⟨(CoordObj.edge (K := F) (Fin.castAdd 1 o) (Fin.last d) 2).dims,
            fun idx => ι ((CoordObj.edge (K := F) (Fin.castAdd 1 o) (Fin.last d) 2).entry idx)⟩ := by
        rw [CoordObj.edge, if_neg hne_oy, CoordObj.edge, if_neg hne_oy]
        dsimp only []; congr 1; funext idx; split_ifs <;> simp
      rw [hE_eq]
      dsimp only [CoordObj.relabel, W_F, CoordObj.add, CoordObj.addCoord, CoordObj.one]
      congr 1; funext idx; split_ifs <;> simp
    rw [hKeq, ← P.restrictToF_eval_coord ι hιO hD hn _ _ hrelW_ne,
      ← price_eval_congr_iso (some P_F) (coordTensor_relabel_iso emb W_F),
      ← hP'_eq _ ((coordTensor_ne_zero_iff _ _).mpr hW_ne)]
    have hed_ne : (edgeObj F (d + 1) (Fin.castAdd 1 o) (Fin.last d) 2).t ≠ 0 := by
      intro h0
      have h1 := edgeObj_iso_coordTensor (F := F) (Fin.castAdd 1 o) (Fin.last d) 2
      obtain ⟨g, hg⟩ := h1.2; rw [h0, map_zero] at hg
      exact (coordTensor_ne_zero_iff _ _).mpr (edge_neZero (K := F) _ _ (by omega : 0 < 2)) hg.symm
    rw [← price_eval_congr_iso (some H') hW_iso,
      price_basics.2.1 F (by omega) H' _ _ (oneObj_t_ne_zero (by omega)) hed_ne,
      hH'_scale]
    have hone_val : Price.eval (some H') MME.TensorObj.oneObj = 0 := by
      have := (price_basics.1 F (by omega) (some H')).2.2.2.2.2.1 1 Nat.one_pos
      have hd1 : MME.TensorObj.Isomorphic (MME.TensorObj.diagObj F (d + 1) 1) MME.TensorObj.oneObj := by
        have hEq : MME.TensorObj.diagObj F (d + 1) 1 = coordTensor F (fun _ => 1) (fun _ => (1 : F)) := by
          dsimp only [MME.TensorObj.diagObj, coordTensor, mkFinObj]
          congr 1
          symm
          rw [Finset.sum_eq_single (fun _ : Fin (d + 1) => (0 : Fin 1))]
          · simp
          · intro idx _ hne; exfalso; exact hne (funext fun s => Fin.eq_zero (idx s))
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hEq]; exact ⟨coordTensor_one_iso.2, coordTensor_one_iso.1⟩
      rw [← price_eval_congr_iso (some H') hd1, this]; simp
    have hedge_val : Price.eval (some H') (edgeObj F (d + 1) (Fin.castAdd 1 o) (Fin.last d) 2) =
        Price.dist (some P_F) (emb_d o) y * Real.log 2 := by
      have h1 := (price_basics.2.2.1 F (by omega) (some H')).2.2.2.2.2 (Fin.castAdd 1 o) (Fin.last d) 2 (by omega)
      have h2 := price_relabel_dist (some P_F) emb (some H') hP'_eq (Fin.castAdd 1 o) (Fin.last d)
      have hemb_o : emb (Fin.castAdd 1 o) = emb_d o := snoc_castAdd1 emb_d y o
      have hemb_y : emb (Fin.last d) = y := snoc_last_val emb_d y
      rw [h1, h2, hemb_o, hemb_y]; norm_num
    rw [hone_val, zero_div, Real.exp_zero, hedge_val]
    rfl

/-- General `betaVal` lower bound along ANY injective `emb_d : Fin d → Fin n` and fresh site `y ∉ range emb_d`:
if `Q : ValuedPrice V D n` extends `pVal` along `emb_d`, then `pVal.betaVal W ≤ Q.val (relabel (snoc emb_d y) W)`. -/
private lemma betaVal_le_val_relabel_snoc_gen (pVal : ValuedPrice V D d) {n : ℕ}
    (Q : ValuedPrice V D n) (emb_d : Fin d → Fin n) (hemb_inj : Function.Injective emb_d)
    (hExt : ∀ X : CoordObj K d, X.NeZero → Q.val (CoordObj.relabel emb_d X) = pVal.val X)
    (y : Fin n) (hy : ∀ i : Fin d, emb_d i ≠ y)
    (W : CoordObj K (d + 1)) (hW : W.NeZero) :
    pVal.betaVal W ≤ Q.val (CoordObj.relabel (Fin.snoc emb_d y) W) := by
  let emb : Fin (d + 1) → Fin n := Fin.snoc emb_d y
  have hemb_snoc_inj : Function.Injective emb := by
    intro a b hab
    refine Fin.lastCases ?_ (fun i => ?_) a hab
    · refine Fin.lastCases (fun _ => rfl) (fun j h => ?_) b
      simp only [emb, Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h.symm (hy j)
    · refine Fin.lastCases (fun h => ?_) (fun j h => ?_) b
      · simp only [emb, Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h (hy i)
      · simp only [emb, Fin.snoc_castSucc] at h; exact congrArg Fin.castSucc (hemb_inj h)
  have hpow_rel : ∀ q : ℕ, CoordObj.OIso V.O (CoordObj.kronPow (CoordObj.relabel emb W) q)
      (CoordObj.relabel emb (CoordObj.kronPow W q)) := by
    intro q; induction q with
    | zero =>
      have h0 : ∀ {k'} (Z : CoordObj K k'), CoordObj.kronPow Z 0 = CoordObj.one := fun Z => by
        dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord, CoordObj.one]
        have hd0 : (fun s => Z.dims s ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
        cases hd0; rfl
      rw [h0, h0]
      refine CoordObj.oIso_of_modeEquivs V.zero_mem_O V.one_mem_O
        (fun s =>
          { toFun := fun _ => ⟨0, by simp⟩
            invFun := fun _ => 0
            left_inv := fun i => by dsimp only [CoordObj.one] at i; exact (Fin.eq_zero i).symm
            right_inv := fun k => Fin.ext (by have hlt : k.1 < 1 := (by simpa using k.2); dsimp only []; omega) })
        (fun _ => rfl)
    | succ q ihq =>
      change CoordObj.OIso V.O (CoordObj.kron (CoordObj.kronPow (CoordObj.relabel emb W) q) (CoordObj.relabel emb W))
        (CoordObj.relabel emb (CoordObj.kron (CoordObj.kronPow W q) W))
      exact oIso_trans (V := V) (oIso_kron (V := V) ihq (oIso_refl (V := V) _))
        (oIso_symm (V := V) (CoordObj.oIso_relabel_kron V.zero_mem_O V.one_mem_O emb (CoordObj.kronPow W q) W))
  refine csSup_le (pVal.betaVal_set_nonempty hW) ?_
  rintro r ⟨q, hq, ξ, hξO, hcl_ne, rfl⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let Wq := CoordObj.kronPow W q
  have hlast_eq : (Fin.natAdd d (0 : Fin 1) : Fin (d + 1)) = Fin.last d := Fin.ext (by simp)
  -- Direct `O`-restriction `relabel emb_d (close Wq ξ) ≤_O relabel emb Wq`!
  have hR_close : CoordObj.ORestrict V.O (CoordObj.relabel emb_d (CoordObj.close Wq ξ))
      (CoordObj.relabel emb Wq) := by
    let getEmbD : ∀ (s : Fin n) (i : Fin d), emb_d i = s →
        Fin ((CoordObj.relabel emb_d (CoordObj.close Wq ξ)).dims s) → Fin (Wq.dims (Fin.castAdd 1 i)) :=
      fun s i hi a => (CoordObj.fiberEquiv emb_d (CoordObj.close Wq ξ).dims s).symm a ⟨i, hi⟩
    let getEmb : ∀ (s : Fin n) (u : Fin (d + 1)), emb u = s →
        Fin ((CoordObj.relabel emb Wq).dims s) → Fin (Wq.dims u) :=
      fun s u hu b => (CoordObj.fiberEquiv emb Wq.dims s).symm b ⟨u, hu⟩
    let M : ∀ s : Fin n, Fin ((CoordObj.relabel emb_d (CoordObj.close Wq ξ)).dims s) →
        Fin ((CoordObj.relabel emb Wq).dims s) → K := fun s a b =>
      if h : ∃ i : Fin d, emb_d i = s then
        if (getEmbD s h.choose h.choose_spec a).1 =
           (getEmb s (Fin.castAdd 1 h.choose) (by dsimp only [emb]; rw [snoc_castAdd1, h.choose_spec]) b).1
        then 1 else 0
      else if hsy : s = y then
        ξ 0 (Fin.cast (by rw [hlast_eq]) (getEmb s (Fin.last d) (by dsimp only [emb]; rw [snoc_last_val, hsy]) b))
      else 1
    have hM_O : ∀ s a b, M s a b ∈ V.O := fun s a b => by
      dsimp only [M]; split_ifs
      · exact V.one_mem_O
      · exact V.zero_mem_O
      · exact hξO 0 _
      · exact V.one_mem_O
    refine ⟨M, hM_O, fun idx₁ => ?_⟩
    change ∑ idx_1 : (∀ t : Fin 1, Fin (Wq.dims (Fin.natAdd d t))),
        Wq.entry (Fin.addCases (motive := fun s => Fin (Wq.dims s))
          ((CoordObj.relabelIdxEquiv emb_d (CoordObj.close Wq ξ).dims).symm idx₁) idx_1) *
          ∏ t : Fin 1, ξ t (idx_1 t) =
      ∑ idx₂ : (∀ s : Fin n, Fin ((CoordObj.relabel emb Wq).dims s)),
        Wq.entry ((CoordObj.relabelIdxEquiv emb Wq.dims).symm idx₂) *
          ∏ s : Fin n, M s (idx₁ s) (idx₂ s)
    -- Map `idx_1` bijectively to the unique `idx₂` matching `idx₁` on `range emb_d` and `idx_1 0` on `y`
    let mkIdx₂ : (∀ t : Fin 1, Fin (Wq.dims (Fin.natAdd d t))) →
        (∀ s : Fin n, Fin ((CoordObj.relabel emb Wq).dims s)) := fun idx_1 =>
      CoordObj.relabelIdxEquiv emb Wq.dims
        (Fin.addCases (motive := fun u => Fin (Wq.dims u))
          ((CoordObj.relabelIdxEquiv emb_d (CoordObj.close Wq ξ).dims).symm idx₁) idx_1)
    have hmk_inj : Function.Injective mkIdx₂ := fun g₁ g₂ h => by
      have h1 := (CoordObj.relabelIdxEquiv emb Wq.dims).injective h
      funext t; have := congrFun h1 (Fin.natAdd d t); simpa only [Fin.addCases_right] using this
    symm
    rw [← Finset.sum_subset (s₁ := Finset.univ.image mkIdx₂) (Finset.subset_univ _)]
    · rw [Finset.sum_image fun g₁ _ g₂ _ h => hmk_inj h]
      refine Finset.sum_congr rfl fun idx_1 _ => ?_
      dsimp only [mkIdx₂]; rw [Equiv.symm_apply_apply]; congr 1
      rw [Fin.prod_univ_one]
      rw [Finset.prod_eq_single y]
      · dsimp only [M]
        have hnot : ¬ ∃ i : Fin d, emb_d i = y := fun ⟨i, hi⟩ => hy i hi
        rw [dif_neg hnot, dif_pos rfl]
        congr 1; apply Fin.ext
        dsimp only [getEmb, CoordObj.relabelIdxEquiv, Equiv.coe_fn_mk]
        rw [Equiv.symm_apply_apply]
        change (Fin.addCases (motive := fun u => Fin (Wq.dims u))
          ((CoordObj.relabelIdxEquiv emb_d (CoordObj.close Wq ξ).dims).symm idx₁) idx_1 (Fin.last d)).1 = (idx_1 0).1
        rw [← hlast_eq, Fin.addCases_right]
      · intro s _ hsy
        dsimp only [M]
        by_cases hex : ∃ i : Fin d, emb_d i = s
        · rw [dif_pos hex, if_pos]
          dsimp only [getEmbD, getEmb, CoordObj.relabelIdxEquiv, Equiv.coe_fn_mk]
          rw [Equiv.symm_apply_apply, Fin.addCases_left]
          have hgen : ∀ (t : Fin n) (ht : emb_d hex.choose = t),
              ((CoordObj.fiberEquiv emb_d (CoordObj.close Wq ξ).dims t).symm (idx₁ t) ⟨hex.choose, ht⟩).1 =
              ((CoordObj.relabelIdxEquiv emb_d (CoordObj.close Wq ξ).dims).symm idx₁ hex.choose).1 := by
            rintro _ rfl; rfl
          exact hgen s hex.choose_spec
        · rw [dif_neg hex, dif_neg hsy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro idx₂ _ hnot
      -- If `idx₂` is not in the image of `mkIdx₂`, some `s = emb_d i` fails the Kronecker delta in `M s`
      have hex_zero : ∃ s : Fin n, M s (idx₁ s) (idx₂ s) = 0 := by
        by_contra hall; push Not at hall
        apply hnot
        let idx_1 : ∀ t : Fin 1, Fin (Wq.dims (Fin.natAdd d t)) := fun t =>
          (CoordObj.relabelIdxEquiv emb Wq.dims).symm idx₂ (Fin.natAdd d t)
        refine Finset.mem_image.mpr ⟨idx_1, Finset.mem_univ _, ?_⟩
        apply (CoordObj.relabelIdxEquiv emb Wq.dims).symm.injective
        dsimp only [mkIdx₂]; rw [Equiv.symm_apply_apply]
        funext u
        refine Fin.addCases (motive := fun u =>
            Fin.addCases (motive := fun u => Fin (Wq.dims u))
              ((CoordObj.relabelIdxEquiv emb_d (CoordObj.close Wq ξ).dims).symm idx₁) idx_1 u =
            (CoordObj.relabelIdxEquiv emb Wq.dims).symm idx₂ u)
          (fun i => ?_) (fun t => ?_) u
        · rw [Fin.addCases_left]
          have hne0 := hall (emb_d i)
          have hex : ∃ j : Fin d, emb_d j = emb_d i := ⟨i, rfl⟩
          dsimp only [M] at hne0; rw [dif_pos hex] at hne0
          have heq_j : hex.choose = i := hemb_inj hex.choose_spec
          have hcond : (getEmbD (emb_d i) hex.choose hex.choose_spec (idx₁ (emb_d i))).1 =
              (getEmb (emb_d i) (Fin.castAdd 1 hex.choose) (by dsimp only [emb]; rw [snoc_castAdd1, hex.choose_spec]) (idx₂ (emb_d i))).1 := by
            by_contra hc; rw [if_neg hc] at hne0; exact hne0 rfl
          apply Fin.ext
          have hL_gen : ∀ (j : Fin d) (hj : emb_d j = emb_d i),
              ((CoordObj.relabelIdxEquiv emb_d (CoordObj.close Wq ξ).dims).symm idx₁ i).1 =
              (getEmbD (emb_d i) j hj (idx₁ (emb_d i))).1 := fun j hj => by
            have : j = i := hemb_inj hj; subst this; rfl
          have hR_gen : ∀ (j : Fin d) (hj : emb (Fin.castAdd 1 j) = emb_d i),
              ((CoordObj.relabelIdxEquiv emb Wq.dims).symm idx₂ (Fin.castAdd 1 i)).1 =
              (getEmb (emb_d i) (Fin.castAdd 1 j) hj (idx₂ (emb_d i))).1 := fun j hj => by
            have hj' : emb_d j = emb_d i := by simpa only [emb, snoc_castAdd1] using hj
            have : j = i := hemb_inj hj'; subst this
            have hgen : ∀ (t : Fin n) (ht : emb (Fin.castAdd 1 j) = t),
                ((CoordObj.relabelIdxEquiv emb Wq.dims).symm idx₂ (Fin.castAdd 1 j)).1 =
                (getEmb t (Fin.castAdd 1 j) ht (idx₂ t)).1 := by rintro _ rfl; rfl
            exact hgen (emb_d j) hj
          rw [hL_gen hex.choose hex.choose_spec,
              hR_gen hex.choose (by dsimp only [emb]; rw [snoc_castAdd1, hex.choose_spec])]
          exact hcond
        · rw [Fin.addCases_right]
      obtain ⟨s, hs⟩ := hex_zero
      rw [Finset.prod_eq_zero (Finset.mem_univ s) hs, mul_zero]
  have hR_tot : CoordObj.ORestrict V.O (CoordObj.relabel emb_d (CoordObj.close Wq ξ))
      (CoordObj.kronPow (CoordObj.relabel emb W) q) :=
    CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
      (fun _ ha _ hb => V.mul_mem_O ha hb) hR_close (hpow_rel q).2
  have hval_le : pVal.val (CoordObj.close Wq ξ) ≤ (q : ℝ) * Q.val (CoordObj.relabel emb W) := by
    calc pVal.val (CoordObj.close Wq ξ)
        = Q.val (CoordObj.relabel emb_d (CoordObj.close Wq ξ)) := (hExt _ hcl_ne).symm
      _ ≤ Q.val (CoordObj.kronPow (CoordObj.relabel emb W) q) :=
            Q.mono (CoordObj.relabel_neZero _ hcl_ne) hR_tot
      _ = (q : ℝ) * Q.val (CoordObj.relabel emb W) := Q.val_kronPow (CoordObj.relabel_neZero emb hW) q
  exact (div_le_iff₀ hq_pos).mpr (by linarith)

/-- **Valued pinning inequality (Lemma 4.2(2) core — arbitrary `n`, injective `emb_d : Fin d → Fin n`):**
For `W = U ⊗ (⟨1⟩ ⊕ E_{oy}(2))`, any valued extension `P : ValuedPrice V D n` of `pVal` along `emb_d`,
and any two sites `y', y'' : Fin n`,
`pVal.betaVal W ≤ (1/2) P(W at y') + (1/2) P(W at y'') - c_D · d_{P_F}(y', y'')²`. -/
private lemma valued_pinning_ineq [ValExtOracle V D] {F : Type} [Field F] (ι : F →+* K)
    (hιO : ∀ a : F, ι a ∈ V.O) (hD : 0 < D) (hd : 1 < d)
    (hBusProp : BusPropType F)
    (pVal : ValuedPrice V D d) {n : ℕ} (hn : 1 < n) (P : ValuedPrice V D n)
    (emb_d : Fin d → Fin n) (hemb_inj : Function.Injective emb_d)
    (hExt : ∀ X : CoordObj K d, X.NeZero → P.val (CoordObj.relabel emb_d X) = pVal.val X)
    (o : Fin d) (U : CoordObj K (d + 1)) (hU : U.NeZero) (y' y'' : Fin n) :
    let W : CoordObj K (d + 1) :=
      CoordObj.kron U (CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2))
    let emb : Fin n → (Fin (d + 1) → Fin n) := fun y => Fin.snoc emb_d y
    pVal.betaVal W ≤
      (1 / 2) * P.val (CoordObj.relabel (emb y') W) +
      (1 / 2) * P.val (CoordObj.relabel (emb y'') W) -
      cD D * (Price.dist (some (P.restrictToF ι hιO hD hn)) y' y'') ^ 2 := by
  intro W emb
  let E_oy : CoordObj K (d + 1) := CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2)
  have hE_ne : E_oy.NeZero := add_neZero_left ⟨fun _ => 0, one_ne_zero⟩
  have hW_ne : W.NeZero := kron_neZero hU hE_ne
  let f1 : Fin (n + 1) → Fin n := Fin.snoc id y'
  let f2 : Fin (n + 1) → Fin n := Fin.snoc id y''
  have hf1_surj : Function.Surjective f1 := fun j => ⟨Fin.castAdd 1 j, snoc_castAdd1 id y' j⟩
  have hf2_surj : Function.Surjective f2 := fun j => ⟨Fin.castAdd 1 j, snoc_castAdd1 id y'' j⟩
  let P1 : ValuedPrice V D (n + 1) := P.pullback (by omega) f1 hf1_surj
  let P2 : ValuedPrice V D (n + 1) := P.pullback (by omega) f2 hf2_surj
  have hP1_ext : P.Extends P1 := fun X hX => by
    change P.val (CoordObj.relabel f1 (CoordObj.relabel (Fin.castAdd 1) X)) = P.val X
    have hcomp := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O (Fin.castAdd 1) f1 X
    have hfeq : f1 ∘ Fin.castAdd 1 = id := funext fun j => snoc_castAdd1 id y' j
    rw [hfeq] at hcomp
    have hiso := oIso_trans (V := V) hcomp (CoordObj.oIso_relabel_id V.zero_mem_O V.one_mem_O X)
    exact P.val_congr_oIso (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ hX)) hX hiso
  have hP2_ext : P.Extends P2 := fun X hX => by
    change P.val (CoordObj.relabel f2 (CoordObj.relabel (Fin.castAdd 1) X)) = P.val X
    have hcomp := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O (Fin.castAdd 1) f2 X
    have hfeq : f2 ∘ Fin.castAdd 1 = id := funext fun j => snoc_castAdd1 id y'' j
    rw [hfeq] at hcomp
    have hiso := oIso_trans (V := V) hcomp (CoordObj.oIso_relabel_id V.zero_mem_O V.one_mem_O X)
    exact P.val_congr_oIso (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ hX)) hX hiso
  obtain ⟨Q, hQ_extP, hQ_le⟩ := P.exists_valued_convex_comb hD (by omega) (m := 1)
    ![(1 / 2 : ℝ), (1 / 2 : ℝ)] ![P1, P2]
    (fun e => by fin_cases e <;> norm_num)
    (fun X hX => by
      rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hP1_ext X hX, hP2_ext X hX]; linarith)
  have hQ_le' : ∀ X : CoordObj K (n + 1), X.NeZero → Q.val X ≤ (1 / 2) * P1.val X + (1 / 2) * P2.val X :=
    fun X hX => by simpa [Fin.sum_univ_two] using hQ_le X hX
  let emb_dQ : Fin d → Fin (n + 1) := Fin.castAdd 1 ∘ emb_d
  have hemb_dQ_inj : Function.Injective emb_dQ := (Fin.castAdd_injective n 1).comp hemb_inj
  have hQ_ext_pVal : ∀ X : CoordObj K d, X.NeZero → Q.val (CoordObj.relabel emb_dQ X) = pVal.val X := fun X hX => by
    have hcomp := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O emb_d (Fin.castAdd 1) X
    rw [Q.val_congr_oIso (CoordObj.relabel_neZero _ hX) (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ hX))
        (oIso_symm (V := V) hcomp),
      hQ_extP _ (CoordObj.relabel_neZero _ hX), hExt X hX]
  let P_F := P.restrictToF ι hιO hD hn
  let Q_F := Q.restrictToF ι hιO hD (by omega)
  let o_q : Fin (n + 1) := Fin.castAdd 1 (emb_d o)
  let y'_q : Fin (n + 1) := Fin.castAdd 1 y'
  let y''_q : Fin (n + 1) := Fin.castAdd 1 y''
  let y_m : Fin (n + 1) := Fin.last n
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdist_P : ∀ a b : Fin n, Price.dist (some Q_F) (Fin.castAdd 1 a) (Fin.castAdd 1 b) =
      Price.dist (some P_F) a b := fun a b => by
    have h1 := Q.val_edge_eq_dist ι hιO hD (by omega) (Fin.castAdd 1 a) (Fin.castAdd 1 b) (by omega : 0 < 2)
    have h2 := P.val_edge_eq_dist ι hιO hD hn a b (by omega : 0 < 2)
    have hval_eq : Q.val (CoordObj.edge (Fin.castAdd 1 a) (Fin.castAdd 1 b) 2) = P.val (CoordObj.edge a b 2) := by
      by_cases hab : a = b
      · subst hab; rw [CoordObj.edge, if_pos rfl, CoordObj.edge, if_pos rfl]; exact (Q.val_one.trans P.val_one.symm)
      · have hne : (Fin.castAdd 1 a : Fin (n + 1)) ≠ Fin.castAdd 1 b :=
          fun h => hab (Fin.castAdd_injective n 1 h)
        have ho := CoordObj.oIso_relabel_edge_ne V.zero_mem_O V.one_mem_O (Fin.castAdd 1) hne 2
        rw [← Q.val_congr_oIso (CoordObj.relabel_neZero _ (edge_neZero a b (by omega)))
            (edge_neZero _ _ (by omega)) ho,
          hQ_extP _ (edge_neZero a b (by omega))]
    norm_num at h1 h2
    have hmul : Price.dist (some Q_F) (Fin.castAdd 1 a) (Fin.castAdd 1 b) * Real.log 2 =
        Price.dist (some P_F) a b * Real.log 2 := by linarith
    exact mul_right_cancel₀ (ne_of_gt hlog2) hmul
  have hQ_dist_left : Price.dist (some Q_F) y'_q y_m ≤ (1 / 2) * Price.dist (some P_F) y' y'' := by
    have h1 := hQ_le' (CoordObj.edge y'_q y_m 2) (edge_neZero y'_q y_m (by omega))
    have hP1_val : P1.val (CoordObj.edge y'_q y_m 2) = 0 := by
      change P.val (CoordObj.relabel f1 (CoordObj.edge y'_q y_m 2)) = 0
      have hfeq : f1 y'_q = f1 y_m := by dsimp only [f1, y'_q, y_m]; rw [snoc_castAdd1, snoc_last_val]; rfl
      rw [P.val_congr_oIso (CoordObj.relabel_neZero _ (edge_neZero _ _ (by omega))) ⟨fun _ => 0, one_ne_zero⟩
        (CoordObj.oIso_relabel_edge_eq V.zero_mem_O V.one_mem_O (by omega) f1 hfeq (by omega)), P.val_one]
    have hP2_val : P2.val (CoordObj.edge y'_q y_m 2) = Price.dist (some P_F) y' y'' * Real.log 2 := by
      change P.val (CoordObj.relabel f2 (CoordObj.edge y'_q y_m 2)) = _
      have hf2a : f2 y'_q = y' := snoc_castAdd1 id y'' y'
      have hf2b : f2 y_m = y'' := snoc_last_val id y''
      by_cases hy : y' = y''
      · have hfeq : f2 y'_q = f2 y_m := by rw [hf2a, hf2b, hy]
        rw [P.val_congr_oIso (CoordObj.relabel_neZero _ (edge_neZero _ _ (by omega))) ⟨fun _ => 0, one_ne_zero⟩
          (CoordObj.oIso_relabel_edge_eq V.zero_mem_O V.one_mem_O (by omega) f2 hfeq (by omega)), P.val_one, hy]
        rw [(price_basics.2.2.1 F hn (some P_F)).1 y'', zero_mul]
      · have hfne : f2 y'_q ≠ f2 y_m := by rw [hf2a, hf2b]; exact hy
        rw [P.val_congr_oIso (CoordObj.relabel_neZero _ (edge_neZero _ _ (by omega)))
          (edge_neZero _ _ (by omega)) (CoordObj.oIso_relabel_edge_ne V.zero_mem_O V.one_mem_O f2 hfne 2),
          hf2a, hf2b, P.val_edge_eq_dist ι hιO hD hn y' y'' (by omega : 0 < 2)]
        norm_num; rfl
    rw [Q.val_edge_eq_dist ι hιO hD (by omega) y'_q y_m (by omega : 0 < 2), hP1_val, hP2_val] at h1
    have h2 : Price.dist (some Q_F) y'_q y_m * Real.log 2 ≤
        ((1 / 2) * Price.dist (some P_F) y' y'') * Real.log 2 := by norm_num at h1; linarith
    exact le_of_mul_le_mul_right h2 hlog2
  have hQ_dist_right : Price.dist (some Q_F) y_m y''_q ≤ (1 / 2) * Price.dist (some P_F) y' y'' := by
    have h1 := hQ_le' (CoordObj.edge y_m y''_q 2) (edge_neZero y_m y''_q (by omega))
    have hP2_val : P2.val (CoordObj.edge y_m y''_q 2) = 0 := by
      change P.val (CoordObj.relabel f2 (CoordObj.edge y_m y''_q 2)) = 0
      have hfeq : f2 y_m = f2 y''_q := by dsimp only [f2, y_m, y''_q]; rw [snoc_last_val, snoc_castAdd1]; rfl
      rw [P.val_congr_oIso (CoordObj.relabel_neZero _ (edge_neZero _ _ (by omega))) ⟨fun _ => 0, one_ne_zero⟩
        (CoordObj.oIso_relabel_edge_eq V.zero_mem_O V.one_mem_O (by omega) f2 hfeq (by omega)), P.val_one]
    have hP1_val : P1.val (CoordObj.edge y_m y''_q 2) = Price.dist (some P_F) y' y'' * Real.log 2 := by
      change P.val (CoordObj.relabel f1 (CoordObj.edge y_m y''_q 2)) = _
      have hf1a : f1 y_m = y' := snoc_last_val id y'
      have hf1b : f1 y''_q = y'' := snoc_castAdd1 id y' y''
      by_cases hy : y' = y''
      · have hfeq : f1 y_m = f1 y''_q := by rw [hf1a, hf1b, hy]
        rw [P.val_congr_oIso (CoordObj.relabel_neZero _ (edge_neZero _ _ (by omega))) ⟨fun _ => 0, one_ne_zero⟩
          (CoordObj.oIso_relabel_edge_eq V.zero_mem_O V.one_mem_O (by omega) f1 hfeq (by omega)), P.val_one, hy]
        rw [(price_basics.2.2.1 F hn (some P_F)).1 y'', zero_mul]
      · have hfne : f1 y_m ≠ f1 y''_q := by rw [hf1a, hf1b]; exact hy
        rw [P.val_congr_oIso (CoordObj.relabel_neZero _ (edge_neZero _ _ (by omega)))
          (edge_neZero _ _ (by omega)) (CoordObj.oIso_relabel_edge_ne V.zero_mem_O V.one_mem_O f1 hfne 2),
          hf1a, hf1b, P.val_edge_eq_dist ι hιO hD hn y' y'' (by omega : 0 < 2)]
        norm_num; rfl
    rw [Q.val_edge_eq_dist ι hιO hD (by omega) y_m y''_q (by omega : 0 < 2), hP1_val, hP2_val] at h1
    have h2 : Price.dist (some Q_F) y_m y''_q * Real.log 2 ≤
        ((1 / 2) * Price.dist (some P_F) y' y'') * Real.log 2 := by norm_num at h1; linarith
    exact le_of_mul_le_mul_right h2 hlog2
  have hQ_tri := (price_basics.2.2.1 F (by omega) (some Q_F)).2.2.2.1 y'_q y_m y''_q
  rw [hdist_P y' y''] at hQ_tri
  have hQ_midL : Price.dist (some Q_F) y'_q y_m = (1 / 2) * Price.dist (some P_F) y' y'' := by linarith
  have hQ_midR : Price.dist (some Q_F) y_m y''_q = (1 / 2) * Price.dist (some P_F) y' y'' := by linarith
  obtain ⟨X_sp, ι_sp, _, hι_dist⟩ := hBusProp.2.2.2.2.2 (by omega : 1 < n + 1) (some Q_F)
  have hseg_eq : ι_sp y_m = X_sp.seg (ι_sp y'_q) (ι_sp y''_q) (1 / 2) :=
    X_sp.seg_unique (ι_sp y'_q) (ι_sp y''_q) (ι_sp y_m) (1 / 2) (by norm_num) (by norm_num)
      (by rw [hι_dist, hι_dist, hdist_P y' y'', hQ_midL])
      (by rw [hι_dist, hι_dist, hdist_P y' y'', hQ_midR]; ring)
  have hsq_mid := spectral_space_squared_midpoint F X_sp (hBusProp.2.2.2.1 X_sp) (ι_sp y'_q) (ι_sp y''_q) (ι_sp o_q)
  rw [← hseg_eq, hι_dist, hι_dist, hι_dist, hι_dist, hdist_P (emb_d o) y',
    hdist_P (emb_d o) y'', hdist_P y' y''] at hsq_mid
  have hP_dprops := price_basics.2.2.1 F hn (some P_F)
  have hQ_dprops := price_basics.2.2.1 F (by omega) (some Q_F)
  have htri_sq : (Price.dist (some P_F) (emb_d o) y' -
      Price.dist (some P_F) (emb_d o) y'') ^ 2 ≤ (Price.dist (some P_F) y' y'') ^ 2 := by
    have h1 := hP_dprops.2.2.2.1 (emb_d o) y' y''
    have h2 := hP_dprops.2.2.2.1 (emb_d o) y'' y'
    rw [hP_dprops.2.2.1 y'' y'] at h2
    nlinarith
  have hfD_ineq := fD_strong_midpoint hD
    (hP_dprops.2.1 _ _) (hP_dprops.2.2.2.2.1 _ _)
    (hP_dprops.2.1 _ _) (hP_dprops.2.2.2.2.1 _ _)
    (hQ_dprops.2.1 _ _) (hP_dprops.2.1 _ _) htri_sq hsq_mid
  let emb_q : Fin (d + 1) → Fin (n + 1) := Fin.snoc emb_dQ y_m
  have hy_fresh : ∀ i : Fin d, emb_dQ i ≠ y_m := fun i h => by
    have := congrArg Fin.val h; simp [emb_dQ, y_m] at this; omega
  have hbeta_le : pVal.betaVal W ≤ Q.val (CoordObj.relabel emb_q W) :=
    pVal.betaVal_le_val_relabel_snoc_gen Q emb_dQ hemb_dQ_inj hQ_ext_pVal y_m hy_fresh W hW_ne
  have hrelW_iso : CoordObj.OIso V.O (CoordObj.relabel emb_q W)
      (CoordObj.kron (CoordObj.relabel emb_q U) (CoordObj.relabel emb_q E_oy)) :=
    CoordObj.oIso_relabel_kron V.zero_mem_O V.one_mem_O emb_q U E_oy
  rw [Q.val_congr_oIso (CoordObj.relabel_neZero emb_q hW_ne)
      (kron_neZero (CoordObj.relabel_neZero emb_q hU) (CoordObj.relabel_neZero emb_q hE_ne)) hrelW_iso,
    Q.kron_add (CoordObj.relabel_neZero emb_q hU) (CoordObj.relabel_neZero emb_q hE_ne)] at hbeta_le
  have hQ_E : Q.val (CoordObj.relabel emb_q E_oy) = fD D (Price.dist (some Q_F) o_q y_m) :=
    val_relabel_add_edge_gen ι hιO hD hd pVal (by omega) Q emb_dQ hQ_ext_pVal o y_m
  have hQ_U : Q.val (CoordObj.relabel emb_q U) ≤
      (1 / 2) * P.val (CoordObj.relabel (emb y') U) + (1 / 2) * P.val (CoordObj.relabel (emb y'') U) := by
    have hle := hQ_le' (CoordObj.relabel emb_q U) (CoordObj.relabel_neZero emb_q hU)
    have hcomp1 : f1 ∘ emb_q = emb y' := funext fun s => by
      refine Fin.lastCases ?_ (fun i => ?_) s
      · simp only [Function.comp_apply, emb_q, emb, Fin.snoc_last]; exact snoc_last_val id y'
      · simp only [Function.comp_apply, emb_q, emb, Fin.snoc_castSucc]; exact snoc_castAdd1 id y' (emb_d i)
    have hcomp2 : f2 ∘ emb_q = emb y'' := funext fun s => by
      refine Fin.lastCases ?_ (fun i => ?_) s
      · simp only [Function.comp_apply, emb_q, emb, Fin.snoc_last]; exact snoc_last_val id y''
      · simp only [Function.comp_apply, emb_q, emb, Fin.snoc_castSucc]; exact snoc_castAdd1 id y'' (emb_d i)
    have hP1U : P1.val (CoordObj.relabel emb_q U) = P.val (CoordObj.relabel (emb y') U) := by
      change P.val (CoordObj.relabel f1 (CoordObj.relabel emb_q U)) = _
      have ho := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O emb_q f1 U
      rw [hcomp1] at ho
      exact P.val_congr_oIso (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ hU))
        (CoordObj.relabel_neZero _ hU) ho
    have hP2U : P2.val (CoordObj.relabel emb_q U) = P.val (CoordObj.relabel (emb y'') U) := by
      change P.val (CoordObj.relabel f2 (CoordObj.relabel emb_q U)) = _
      have ho := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O emb_q f2 U
      rw [hcomp2] at ho
      exact P.val_congr_oIso (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ hU))
        (CoordObj.relabel_neZero _ hU) ho
    linarith
  have hPW : ∀ y : Fin n, P.val (CoordObj.relabel (emb y) W) =
      P.val (CoordObj.relabel (emb y) U) + fD D (Price.dist (some P_F) (emb_d o) y) := fun y => by
    rw [P.val_congr_oIso (CoordObj.relabel_neZero (emb y) hW_ne)
        (kron_neZero (CoordObj.relabel_neZero (emb y) hU) (CoordObj.relabel_neZero (emb y) hE_ne))
        (CoordObj.oIso_relabel_kron V.zero_mem_O V.one_mem_O (emb y) U E_oy),
      P.kron_add (CoordObj.relabel_neZero (emb y) hU) (CoordObj.relabel_neZero (emb y) hE_ne),
      val_relabel_add_edge_gen ι hιO hD hd pVal hn P emb_d hExt o y]
  rw [hPW y', hPW y'']
  linarith

/-- Simultaneous minimizer of `r` tensors `V_fam : Fin r → CoordObj K (d + 1)` over `pVal`. -/
private lemma exists_sim_minimizer [ValExtOracle V D] (pVal : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d)
    (r : ℕ) (V_fam : Fin r → CoordObj K (d + 1)) (hV : ∀ k, (V_fam k).NeZero) :
    ∃ P₀ : ValuedPrice V D (d + r), pVal.Extends P₀ ∧
      ∀ k : Fin r,
        P₀.val (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (V_fam k)) =
          pVal.betaVal (V_fam k) := by
  induction r with
  | zero =>
    refine ⟨pVal, fun X hX => ?_, fun k => Fin.elim0 k⟩
    have hid : (Fin.castAdd 0 : Fin d → Fin (d + 0)) = id := funext fun i => Fin.ext rfl
    rw [hid]
    exact pVal.val_congr_oIso (CoordObj.relabel_neZero _ hX) hX (CoordObj.oIso_relabel_id V.zero_mem_O V.one_mem_O X)
  | succ r ihr =>
    obtain ⟨P1, hP1_ext, hP1_min⟩ := ihr (fun k => V_fam k.castSucc) (fun k => hV k.castSucc)
    obtain ⟨P2, hP2_ext, hP2_min⟩ := pVal.exists_valued_extension_attaining_beta hD hd (V_fam (Fin.last r)) (hV (Fin.last r))
    obtain ⟨Q, hQ_ext1, hQ_le2⟩ := pVal.exists_valued_amalgamation hD hd P1 P2 hP1_ext hP2_ext
    have hQ_ext : pVal.Extends (m := r + 1) Q := fun X hX => by
      have hfeq : (Fin.castAdd (r + 1) : Fin d → Fin (d + (r + 1))) = Fin.castAdd 1 ∘ Fin.castAdd r :=
        funext fun i => Fin.ext rfl
      have hcomp := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O (Fin.castAdd r) (Fin.castAdd 1) X
      rw [← hfeq] at hcomp
      rw [Q.val_congr_oIso (CoordObj.relabel_neZero _ hX) (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ hX))
          (oIso_symm (V := V) hcomp),
        hQ_ext1 _ (CoordObj.relabel_neZero _ hX), hP1_ext X hX]
    refine ⟨Q, hQ_ext, fun k => ?_⟩
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · let f2 : Fin (d + 1) → Fin (d + r + 1) :=
        Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd r i)) (fun j => Fin.natAdd (d + r) j)
      have hf2_eq : f2 = Fin.snoc (Fin.castAdd (r + 1)) (Fin.natAdd d (Fin.last r)) := funext fun s => by
        refine Fin.addCases (motive := fun s => f2 s = _) (fun i => ?_) (fun j => ?_) s
        · simp only [f2, Fin.addCases_left, snoc_castAdd1]; exact Fin.ext rfl
        · simp only [f2, Fin.addCases_right]
          have hj0 : j = 0 := Fin.eq_zero j; subst hj0
          have hls : Fin.natAdd d (0 : Fin 1) = Fin.last d := Fin.ext (by simp)
          rw [hls, Fin.snoc_last]; exact Fin.ext (by simp)
      have hle : Q.val (CoordObj.relabel (Fin.snoc (Fin.castAdd (r + 1)) (Fin.natAdd d (Fin.last r))) (V_fam (Fin.last r))) ≤
          pVal.betaVal (V_fam (Fin.last r)) := by
        rw [← hf2_eq, ← hP2_min]; exact hQ_le2 _ (hV (Fin.last r))
      have hy_fresh : ∀ i : Fin d, Fin.castAdd (r + 1) i ≠ Fin.natAdd d (Fin.last r) := fun i h => by
        have := congrArg Fin.val h; simp at this; omega
      exact le_antisymm hle (pVal.betaVal_le_val_relabel_snoc_gen Q (Fin.castAdd (r + 1))
        (Fin.castAdd_injective d (r + 1)) hQ_ext (Fin.natAdd d (Fin.last r)) hy_fresh _ (hV (Fin.last r)))
    · have hcomp_f : Fin.castAdd 1 ∘ Fin.snoc (Fin.castAdd r) (Fin.natAdd d k') =
          Fin.snoc (Fin.castAdd (r + 1)) (Fin.natAdd d k'.castSucc) := funext fun s => by
        refine Fin.lastCases ?_ (fun i => ?_) s
        · simp only [Function.comp_apply, Fin.snoc_last]; exact Fin.ext (by simp)
        · simp only [Function.comp_apply, Fin.snoc_castSucc]; exact Fin.ext rfl
      have ho := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O
        (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k')) (Fin.castAdd 1) (V_fam k'.castSucc)
      rw [hcomp_f] at ho
      rw [Q.val_congr_oIso (CoordObj.relabel_neZero _ (hV k'.castSucc))
          (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ (hV k'.castSucc))) (oIso_symm (V := V) ho),
        hQ_ext1 _ (CoordObj.relabel_neZero _ (hV k'.castSucc)), hP1_min k']

/-- Moving the last `r` legs of a tensor `T : CoordObj K (d + r)` in `Q : ValuedPrice V D (d + r + r)`
from `natAdd (d + r)` to `castAdd r ∘ natAdd d` costs at most `∑ k, d_Q(y_k, y'_k) * log(dims (natAdd d k))`. -/
private lemma val_move_r_legs {F : Type} [Field F] (ι : F →+* K)
    (hιO : ∀ a : F, ι a ∈ V.O) (hD : 0 < D) (hd : 1 < d) {r : ℕ}
    (Q : ValuedPrice V D (d + r + r)) (T : CoordObj K (d + r)) (hT : T.NeZero) :
    let f2 : Fin (d + r) → Fin (d + r + r) :=
      Fin.addCases (fun i => Fin.castAdd r (Fin.castAdd r i)) (fun k => Fin.natAdd (d + r) k)
    let Q_F := Q.restrictToF ι hιO hD (by omega)
    Q.val (CoordObj.relabel (Fin.castAdd r) T) ≤
      Q.val (CoordObj.relabel f2 T) +
        ∑ k : Fin r, Price.dist (some Q_F) (Fin.castAdd r (Fin.natAdd d k)) (Fin.natAdd (d + r) k) *
          Real.log (T.dims (Fin.natAdd d k) : ℝ) := by
  intro f2 Q_F
  -- Induct over `j ≤ r` with maps `g j` sending `k < j` to `castAdd r (natAdd d k)` and `k ≥ j` to `natAdd (d + r) k`
  let g : ∀ j : ℕ, Fin (d + r) → Fin (d + r + r) := fun j =>
    Fin.addCases (fun i => Fin.castAdd r (Fin.castAdd r i))
      (fun k => if k.1 < j then Fin.castAdd r (Fin.natAdd d k) else Fin.natAdd (d + r) k)
  have hstep : ∀ j : ℕ, (hj : j < r) →
      Q.val (CoordObj.relabel (g (j + 1)) T) ≤
        Q.val (CoordObj.relabel (g j) T) +
          Price.dist (some Q_F) (Fin.castAdd r (Fin.natAdd d ⟨j, hj⟩)) (Fin.natAdd (d + r) ⟨j, hj⟩) *
            Real.log (T.dims (Fin.natAdd d ⟨j, hj⟩) : ℝ) := by
    intro j hj
    let k₀ : Fin r := ⟨j, hj⟩
    let a : Fin (d + r + r) := Fin.castAdd r (Fin.natAdd d k₀)
    let b : Fin (d + r + r) := Fin.natAdd (d + r) k₀
    have hab : a ≠ b := fun h => by
      have := congrArg Fin.val h; simp [a, b] at this; omega
    have hgj_inj : Function.Injective (g j) := by
      intro x y hxy
      refine Fin.addCases (motive := fun x => g j x = g j y → x = y) (fun i => ?_) (fun k => ?_) x hxy
      · refine Fin.addCases (motive := fun y => g j (Fin.castAdd r i) = g j y → Fin.castAdd r i = y) (fun i' h => ?_) (fun k' h => ?_) y
        · simp only [g, Fin.addCases_left] at h
          have := congrArg Fin.val h; simp at this; exact congrArg (Fin.castAdd r) (Fin.ext this)
        · simp only [g, Fin.addCases_left, Fin.addCases_right] at h
          split_ifs at h <;> (have := congrArg Fin.val h; simp at this; omega)
      · refine Fin.addCases (motive := fun y => g j (Fin.natAdd d k) = g j y → Fin.natAdd d k = y) (fun i' h => ?_) (fun k' h => ?_) y
        · simp only [g, Fin.addCases_left, Fin.addCases_right] at h
          split_ifs at h <;> (have := congrArg Fin.val h; simp at this; omega)
        · simp only [g, Fin.addCases_right] at h
          split_ifs at h <;> (have := congrArg Fin.val h; simp at this; try omega)
          · exact congrArg (Fin.natAdd d) (Fin.ext (by omega))
          · exact congrArg (Fin.natAdd d) (Fin.ext (by omega))
    have ha_empty : IsEmpty { s : Fin (d + r) // g j s = a } :=
      ⟨fun ⟨s, hs⟩ => by
        refine Fin.addCases (motive := fun s => g j s = a → False) (fun i h => ?_) (fun k h => ?_) s hs
        · simp only [g, Fin.addCases_left] at h; have := congrArg Fin.val h; simp [a] at this; omega
        · simp only [g, Fin.addCases_right] at h
          split_ifs at h with hlt
          · have := congrArg Fin.val h; simp [a, k₀] at this; omega
          · have := congrArg Fin.val h; simp [a] at this; omega⟩
    have ha1 : (CoordObj.relabel (g j) T).dims a = 1 := by
      change ∏ s : { s : Fin (d + r) // g j s = a }, T.dims s.1 = 1
      exact Fintype.prod_empty _
    have hb_dim : (CoordObj.relabel (g j) T).dims b = T.dims (Fin.natAdd d k₀) := by
      change ∏ s : { s : Fin (d + r) // g j s = b }, T.dims s.1 = T.dims (Fin.natAdd d k₀)
      have hb_hit : g j (Fin.natAdd d k₀) = b := by
        dsimp only [g, b]; rw [Fin.addCases_right]; simp [k₀]
      rw [Finset.prod_eq_single (⟨Fin.natAdd d k₀, hb_hit⟩ : { s : Fin (d + r) // g j s = b })]
      · intro ⟨s, hs⟩ _ hne; exfalso; exact hne (Subtype.ext (hgj_inj (hs.trans hb_hit.symm)))
      · intro h; exact absurd (Finset.mem_univ _) h
    have hswap_g : (Equiv.swap a b : Fin (d + r + r) → Fin (d + r + r)) ∘ g j = g (j + 1) := funext fun s => by
      refine Fin.addCases (motive := fun s => Equiv.swap a b (g j s) = g (j + 1) s) (fun i => ?_) (fun k => ?_) s
      · simp only [g, Fin.addCases_left]
        have h1 : Fin.castAdd r (Fin.castAdd r i) ≠ a := fun h => by
          have := congrArg Fin.val h; simp [a] at this; omega
        have h2 : Fin.castAdd r (Fin.castAdd r i) ≠ b := fun h => by
          have := congrArg Fin.val h; simp [b] at this; omega
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
      · simp only [g, Fin.addCases_right]
        by_cases hkj : k.1 < j
        · rw [if_pos hkj, if_pos (by omega : k.1 < j + 1)]
          have h1 : Fin.castAdd r (Fin.natAdd d k) ≠ a := fun h => by
            have := congrArg Fin.val h; simp [a, k₀] at this; omega
          have h2 : Fin.castAdd r (Fin.natAdd d k) ≠ b := fun h => by
            have := congrArg Fin.val h; simp [b] at this; omega
          exact Equiv.swap_apply_of_ne_of_ne h1 h2
        · by_cases hkeq : k.1 = j
          · have hkk : k = k₀ := Fin.ext hkeq
            rw [if_neg hkj, if_pos (by omega : k.1 < j + 1), hkk]
            exact Equiv.swap_apply_right a b
          · rw [if_neg hkj, if_neg (by omega : ¬ k.1 < j + 1)]
            have h1 : Fin.natAdd (d + r) k ≠ a := fun h => by
              have := congrArg Fin.val h; simp [a] at this; omega
            have h2 : Fin.natAdd (d + r) k ≠ b := fun h => by
              have := congrArg Fin.val h; simp [b, k₀] at this; omega
            exact Equiv.swap_apply_of_ne_of_ne h1 h2
    have hcomp := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O (g j) (Equiv.swap a b) T
    rw [hswap_g] at hcomp
    have hmove := CoordObj.oRestrict_move_one_leg V.zero_mem_O V.one_mem_O hab (CoordObj.relabel (g j) T) ha1
    have hq_pos : 0 < T.dims (Fin.natAdd d k₀) := by obtain ⟨idx, _⟩ := hT; exact Fin.pos (idx (Fin.natAdd d k₀))
    have hR := CoordObj.oRestrict_trans V.zero_mem_O (fun _ ha _ hb => V.add_mem_O ha hb)
      (fun _ ha _ hb => V.mul_mem_O ha hb) hcomp.2 hmove
    have hle := Q.mono (CoordObj.relabel_neZero (g (j + 1)) hT) hR
    rw [hb_dim] at hle
    rw [Q.kron_add (CoordObj.relabel_neZero (g j) hT) (edge_neZero a b hq_pos),
      Q.val_edge_eq_dist ι hιO hD (by omega) a b hq_pos] at hle
    exact hle
  have hind : ∀ j : ℕ, j ≤ r →
      Q.val (CoordObj.relabel (g j) T) ≤ Q.val (CoordObj.relabel (g 0) T) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 < j),
          Price.dist (some Q_F) (Fin.castAdd r (Fin.natAdd d k)) (Fin.natAdd (d + r) k) *
            Real.log (T.dims (Fin.natAdd d k) : ℝ) := by
    intro j hj; induction j with
    | zero =>
      have hemp : Finset.univ.filter (fun k : Fin r => k.1 < 0) = ∅ := by ext k; simp
      rw [hemp, Finset.sum_empty, add_zero]
    | succ j ihj =>
      have hjr : j < r := by omega
      have hfilt : Finset.univ.filter (fun k : Fin r => k.1 < j + 1) =
          insert ⟨j, hjr⟩ (Finset.univ.filter (fun k : Fin r => k.1 < j)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨j, hjr⟩ : Fin r) ∉ Finset.univ.filter (fun k : Fin r => k.1 < j) := by simp
      rw [hfilt, Finset.sum_insert hnot]
      linarith [hstep j hjr, ihj (by omega)]
  have hfinal := hind r le_rfl
  have hfilt_all : Finset.univ.filter (fun k : Fin r => k.1 < r) = Finset.univ := by
    ext k; simp
  have hg0 : g 0 = f2 := funext fun s => by
    refine Fin.addCases (motive := fun s => g 0 s = f2 s) (fun i => by simp [g, f2]) (fun k => by simp [g, f2]) s
  have hgr : g r = Fin.castAdd r := funext fun s => by
    refine Fin.addCases (motive := fun s => g r s = Fin.castAdd r s) (fun i => ?_) (fun k => ?_) s
    · simp only [g, Fin.addCases_left]
    · simp only [g, Fin.addCases_right, if_pos k.2]
  rw [hfilt_all, hg0, hgr] at hfinal
  exact hfinal

/-- **Lemma 4.2(2) `C_T / n` estimate:**
For `V_fam k = U_k ⊗ (⟨1⟩ ⊕ E_{oy}(2))`, simultaneous minimizer `P₀`, and any nonzero `T : CoordObj K (d + r)`,
`P₀(T) - C_T / n ≤ β_{pVal}((⨂_k V_k)^{⊗ n} ⊗ T) - n ∑_k β_{pVal}(V_k) ≤ P₀(T)`. -/
private lemma valued_pinning_CT_over_n [ValExtOracle V D] {F : Type} [Field F] (ι : F →+* K)
    (hιO : ∀ a : F, ι a ∈ V.O) (hD : 0 < D) (hd : 1 < d)
    (hBusProp : BusPropType F)
    (pVal : ValuedPrice V D d) (o : Fin d) {r : ℕ}
    (U_fam : Fin r → CoordObj K (d + 1)) (hU : ∀ k, (U_fam k).NeZero)
    (P₀ : ValuedPrice V D (d + r)) (hP₀_ext : pVal.Extends P₀)
    (hP₀_min : ∀ k : Fin r,
      let V_k := CoordObj.kron (U_fam k) (CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2))
      P₀.val (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) V_k) = pVal.betaVal V_k)
    (T : CoordObj K (d + r)) (hT : T.NeZero) (n : ℕ) (hn : 0 < n) :
    let V_fam : Fin r → CoordObj K (d + 1) := fun k =>
      CoordObj.kron (U_fam k) (CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2))
    let W_all : CoordObj K (d + r) :=
      CoordObj.kronFold r fun k => CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (V_fam k)
    let C_T : ℝ := (∑ k : Fin r, (Real.log (T.dims (Fin.natAdd d k) : ℝ)) ^ 2) / (8 * cD D)
    P₀.val T - C_T / (n : ℝ) ≤
      pVal.betaVal (CoordObj.kron (CoordObj.kronPow W_all n) T) - (n : ℝ) * ∑ k : Fin r, pVal.betaVal (V_fam k) ∧
    pVal.betaVal (CoordObj.kron (CoordObj.kronPow W_all n) T) - (n : ℝ) * ∑ k : Fin r, pVal.betaVal (V_fam k) ≤
      P₀.val T := by
  intro V_fam W_all C_T
  have hE_ne : (CoordObj.add (CoordObj.one : CoordObj K (d + 1)) (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2)).NeZero :=
    add_neZero_left ⟨fun _ => 0, one_ne_zero⟩
  have hV_ne : ∀ k, (V_fam k).NeZero := fun k => kron_neZero (hU k) hE_ne
  have hW_ne : W_all.NeZero := kronFold_neZero fun k => CoordObj.relabel_neZero _ (hV_ne k)
  have hWT_ne : (CoordObj.kron (CoordObj.kronPow W_all n) T).NeZero := kron_neZero (kronPow_neZero hW_ne n) hT
  have hP₀_W : P₀.val W_all = ∑ k : Fin r, pVal.betaVal (V_fam k) := by
    rw [P₀.val_kronFold fun k => CoordObj.relabel_neZero _ (hV_ne k)]
    exact Finset.sum_congr rfl fun k _ => hP₀_min k
  constructor
  · -- Lower bound via amalgamating `P₀` and a minimizer `P_n` of `W_all^{⊗ n} ⊗ T`
    obtain ⟨P_n, hPn_ext, hPn_eq⟩ := pVal.exists_valued_extension_attaining_beta hD (by omega)
      (CoordObj.kron (CoordObj.kronPow W_all n) T) hWT_ne
    obtain ⟨Q, hQ_ext0, hQ_le_n⟩ := pVal.exists_valued_amalgamation hD (by omega) P₀ P_n hP₀_ext hPn_ext
    let emb_dQ : Fin d → Fin (d + r + r) := Fin.castAdd r ∘ Fin.castAdd r
    have hemb_dQ_inj : Function.Injective emb_dQ := (Fin.castAdd_injective (d + r) r).comp (Fin.castAdd_injective d r)
    have hQ_ext_pVal : ∀ X : CoordObj K d, X.NeZero → Q.val (CoordObj.relabel emb_dQ X) = pVal.val X := fun X hX => by
      have hcomp := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O (Fin.castAdd r) (Fin.castAdd r) X
      rw [Q.val_congr_oIso (CoordObj.relabel_neZero _ hX) (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ hX))
          (oIso_symm (V := V) hcomp),
        hQ_ext0 _ (CoordObj.relabel_neZero _ hX), hP₀_ext X hX]
    let f2 : Fin (d + r) → Fin (d + r + r) :=
      Fin.addCases (fun i => Fin.castAdd r (Fin.castAdd r i)) (fun k => Fin.natAdd (d + r) k)
    let Q_F := Q.restrictToF ι hιO hD (by omega)
    let d_k : Fin r → ℝ := fun k =>
      Price.dist (some Q_F) (Fin.castAdd r (Fin.natAdd d k)) (Fin.natAdd (d + r) k)
    have hpin : ∀ k : Fin r,
        pVal.betaVal (V_fam k) + 2 * cD D * (d_k k) ^ 2 ≤
          Q.val (CoordObj.relabel f2 (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (V_fam k))) := fun k => by
      have hpi := valued_pinning_ineq ι hιO hD hd hBusProp pVal (by omega : 1 < d + r + r) Q
        emb_dQ hemb_dQ_inj hQ_ext_pVal o (U_fam k) (hU k)
        (Fin.castAdd r (Fin.natAdd d k)) (Fin.natAdd (d + r) k)
      have hc1 : Fin.castAdd r ∘ Fin.snoc (Fin.castAdd r) (Fin.natAdd d k) =
          Fin.snoc emb_dQ (Fin.castAdd r (Fin.natAdd d k)) := funext fun s => by
        refine Fin.lastCases (by simp) (fun i => by simp [emb_dQ]) s
      have hc2 : f2 ∘ Fin.snoc (Fin.castAdd r) (Fin.natAdd d k) =
          Fin.snoc emb_dQ (Fin.natAdd (d + r) k) := funext fun s => by
        refine Fin.lastCases (by simp [f2]) (fun i => by simp [f2, emb_dQ]) s
      have hQ1 : Q.val (CoordObj.relabel (Fin.snoc emb_dQ (Fin.castAdd r (Fin.natAdd d k))) (V_fam k)) =
          pVal.betaVal (V_fam k) := by
        have ho := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O
          (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (Fin.castAdd r) (V_fam k)
        rw [hc1] at ho
        rw [Q.val_congr_oIso (CoordObj.relabel_neZero _ (hV_ne k))
            (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ (hV_ne k))) (oIso_symm (V := V) ho),
          hQ_ext0 _ (CoordObj.relabel_neZero _ (hV_ne k)), hP₀_min k]
      have hQ2 : Q.val (CoordObj.relabel (Fin.snoc emb_dQ (Fin.natAdd (d + r) k)) (V_fam k)) =
          Q.val (CoordObj.relabel f2 (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (V_fam k))) := by
        have ho := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O
          (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) f2 (V_fam k)
        rw [hc2] at ho
        exact Q.val_congr_oIso (CoordObj.relabel_neZero _ (hV_ne k))
          (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ (hV_ne k))) (oIso_symm (V := V) ho)
      change pVal.betaVal (V_fam k) ≤ _ at hpi
      rw [hQ1, hQ2] at hpi
      linarith
    have hfold_rel : ∀ {t : ℕ} (g : Fin t → CoordObj K (d + r)),
        CoordObj.OIso V.O (CoordObj.relabel f2 (CoordObj.kronFold t g))
          (CoordObj.kronFold t fun k => CoordObj.relabel f2 (g k)) := by
      intro t g; induction t with
      | zero =>
        rw [CoordObj.kronFold, Fin.foldl_zero, CoordObj.kronFold, Fin.foldl_zero]
        refine oIso_symm (V := V) (CoordObj.oIso_of_modeEquivs V.zero_mem_O V.one_mem_O
          (fun s =>
            { toFun := fun _ => ⟨0, by simp⟩
              invFun := fun _ => 0
              left_inv := fun i => by dsimp only [CoordObj.one] at i; exact (Fin.eq_zero i).symm
              right_inv := fun k => Fin.ext (by have hlt : k.1 < 1 := (by simpa using k.2); dsimp only []; omega) })
          (fun _ => rfl))
      | succ t iht =>
        rw [CoordObj.kronFold, Fin.foldl_succ_last, CoordObj.kronFold, Fin.foldl_succ_last]
        exact oIso_trans (V := V)
          (CoordObj.oIso_relabel_kron V.zero_mem_O V.one_mem_O f2 (CoordObj.kronFold t fun k => g k.castSucc) (g (Fin.last t)))
          (oIso_kron (V := V) (iht fun k => g k.castSucc) (oIso_refl (V := V) _))
    have hpow_rel : ∀ q : ℕ, CoordObj.OIso V.O (CoordObj.relabel f2 (CoordObj.kronPow W_all q))
        (CoordObj.kronPow (CoordObj.relabel f2 W_all) q) := by
      intro q; induction q with
      | zero =>
        have h0 : ∀ {k'} (Z : CoordObj K k'), CoordObj.kronPow Z 0 = CoordObj.one := fun Z => by
          dsimp only [CoordObj.kronPow, CoordObj.kronPowCoord, CoordObj.one]
          have hd0 : (fun s => Z.dims s ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
          cases hd0; rfl
        rw [h0, h0]
        refine oIso_symm (V := V) (CoordObj.oIso_of_modeEquivs V.zero_mem_O V.one_mem_O
          (fun s =>
            { toFun := fun _ => ⟨0, by simp⟩
              invFun := fun _ => 0
              left_inv := fun i => by dsimp only [CoordObj.one] at i; exact (Fin.eq_zero i).symm
              right_inv := fun k => Fin.ext (by have hlt : k.1 < 1 := (by simpa using k.2); dsimp only []; omega) })
          (fun _ => rfl))
      | succ q ihq =>
        change CoordObj.OIso V.O (CoordObj.relabel f2 (CoordObj.kron (CoordObj.kronPow W_all q) W_all))
          (CoordObj.kron (CoordObj.kronPow (CoordObj.relabel f2 W_all) q) (CoordObj.relabel f2 W_all))
        exact oIso_trans (V := V) (CoordObj.oIso_relabel_kron V.zero_mem_O V.one_mem_O f2 (CoordObj.kronPow W_all q) W_all)
          (oIso_kron (V := V) ihq (oIso_refl (V := V) _))
    have hQ_W : (∑ k : Fin r, pVal.betaVal (V_fam k)) + 2 * cD D * ∑ k : Fin r, (d_k k) ^ 2 ≤
        Q.val (CoordObj.relabel f2 W_all) := by
      rw [Q.val_congr_oIso (CoordObj.relabel_neZero f2 hW_ne)
          (kronFold_neZero fun k => CoordObj.relabel_neZero f2 (CoordObj.relabel_neZero _ (hV_ne k)))
          (hfold_rel _),
        Q.val_kronFold fun k => CoordObj.relabel_neZero f2 (CoordObj.relabel_neZero _ (hV_ne k))]
      calc _ = ∑ k : Fin r, (pVal.betaVal (V_fam k) + 2 * cD D * (d_k k) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun k _ => hpin k
    have hQ_WT : (n : ℝ) * Q.val (CoordObj.relabel f2 W_all) + Q.val (CoordObj.relabel f2 T) ≤
        pVal.betaVal (CoordObj.kron (CoordObj.kronPow W_all n) T) := by
      have h1 := hQ_le_n _ hWT_ne
      rw [hPn_eq] at h1
      rw [Q.val_congr_oIso (CoordObj.relabel_neZero f2 hWT_ne)
          (kron_neZero (CoordObj.relabel_neZero f2 (kronPow_neZero hW_ne n)) (CoordObj.relabel_neZero f2 hT))
          (CoordObj.oIso_relabel_kron V.zero_mem_O V.one_mem_O f2 _ _),
        Q.kron_add (CoordObj.relabel_neZero f2 (kronPow_neZero hW_ne n)) (CoordObj.relabel_neZero f2 hT),
        Q.val_congr_oIso (CoordObj.relabel_neZero f2 (kronPow_neZero hW_ne n))
          (kronPow_neZero (CoordObj.relabel_neZero f2 hW_ne) n) (hpow_rel n),
        Q.val_kronPow (CoordObj.relabel_neZero f2 hW_ne) n] at h1
      exact h1
    have hmove := val_move_r_legs ι hιO hD hd Q T hT
    rw [hQ_ext0 T hT] at hmove
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hc_pos : 0 < cD D := cD_pos hD
    have hsq_sum : ∑ k : Fin r, (d_k k * Real.log (T.dims (Fin.natAdd d k) : ℝ) -
        2 * (n : ℝ) * cD D * (d_k k) ^ 2) ≤ C_T / (n : ℝ) := by
      have hCT_eq : C_T / (n : ℝ) = ∑ k : Fin r,
          (Real.log (T.dims (Fin.natAdd d k) : ℝ)) ^ 2 / (8 * (n : ℝ) * cD D) := by
        dsimp only [C_T]
        rw [div_div, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hCT_eq]
      refine Finset.sum_le_sum fun k _ => ?_
      have h8pos : 0 < 8 * (n : ℝ) * cD D := by positivity
      rw [le_div_iff₀ h8pos]
      nlinarith [sq_nonneg (4 * (n : ℝ) * cD D * d_k k - Real.log (T.dims (Fin.natAdd d k) : ℝ))]
    have hlin_sum : ∑ k : Fin r, (d_k k * Real.log (T.dims (Fin.natAdd d k) : ℝ) -
        2 * (n : ℝ) * cD D * (d_k k) ^ 2) =
        (∑ k : Fin r, d_k k * Real.log (T.dims (Fin.natAdd d k) : ℝ)) -
          2 * (n : ℝ) * cD D * ∑ k : Fin r, (d_k k) ^ 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hmul_W : (n : ℝ) * ((∑ k : Fin r, pVal.betaVal (V_fam k)) + 2 * cD D * ∑ k : Fin r, (d_k k) ^ 2) ≤
        (n : ℝ) * Q.val (CoordObj.relabel f2 W_all) :=
      mul_le_mul_of_nonneg_left hQ_W (le_of_lt hn_pos)
    linarith
  · -- Upper bound directly from `betaVal_le_of_extends` on `P₀`
    have h1 := pVal.betaVal_le_of_extends P₀ hP₀_ext hWT_ne
    rw [P₀.kron_add (kronPow_neZero hW_ne n) hT, P₀.val_kronPow hW_ne n, hP₀_W] at h1
    linarith

/-- **Compatibility of simultaneous minimizers on `F`-tensors along ANY `f : Fin r → Fin r'`:**
If `P₀` minimizes `V_fam ∘ f` on `d + r` sites and `P₀'` minimizes `V_fam` on `d + r'` sites,
then their restricted `F`-prices on `r` vs `r'` sites satisfy `P₀_F(T at natAdd d) = P₀'_F(T at natAdd d ∘ f)`! -/
private lemma valued_pinning_compat [ValExtOracle V D] {F : Type} [Field F] (ι : F →+* K)
    (hιO : ∀ a : F, ι a ∈ V.O) (hD : 0 < D) (hd : 1 < d)
    (hBusProp : BusPropType F)
    (pVal : ValuedPrice V D d) (o : Fin d) {r r' : ℕ} (hr : 1 < r) (f : Fin r → Fin r')
    (U_fam : Fin r' → CoordObj K (d + 1)) (hU : ∀ j, (U_fam j).NeZero)
    (P₀ : ValuedPrice V D (d + r)) (hP₀_ext : pVal.Extends P₀)
    (hP₀_min : ∀ k : Fin r,
      let V_k := CoordObj.kron (U_fam (f k)) (CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2))
      P₀.val (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) V_k) = pVal.betaVal V_k)
    (P₀' : ValuedPrice V D (d + r')) (hP₀'_ext : pVal.Extends P₀')
    (hP₀'_min : ∀ j : Fin r',
      let V_j := CoordObj.kron (U_fam j) (CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2))
      P₀'.val (CoordObj.relabel (Fin.snoc (Fin.castAdd r') (Fin.natAdd d j)) V_j) = pVal.betaVal V_j)
    (T : MME.TensorObj F r) (hT : T.t ≠ 0) :
    Price.eval (some (P₀.restrictToF ι hιO hD (by omega))) (relabelObj F (Fin.natAdd d) T) =
      Price.eval (some (P₀'.restrictToF ι hιO hD (by omega))) (relabelObj F (Fin.natAdd d ∘ f) T) := by
  let V_fam : Fin r' → CoordObj K (d + 1) := fun j =>
    CoordObj.kron (U_fam j) (CoordObj.add CoordObj.one (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2))
  have hE_ne : (CoordObj.add (CoordObj.one : CoordObj K (d + 1)) (CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2)).NeZero :=
    add_neZero_left ⟨fun _ => 0, one_ne_zero⟩
  have hV_ne : ∀ j, (V_fam j).NeZero := fun j => kron_neZero (hU j) hE_ne
  obtain ⟨nT, cT, _, hT_iso⟩ := exists_coordTensor_iso T
  have hcT_ne : ∃ idx, cT idx ≠ 0 := (coordTensor_ne_zero_iff nT cT).mp (by
    intro h0; apply hT; obtain ⟨g, hg⟩ := hT_iso.1; rw [h0, map_zero] at hg; exact hg.symm)
  let T_c : CoordObj F r := ⟨nT, cT⟩
  let T_K : CoordObj K r := ⟨nT, fun idx => ι (cT idx)⟩
  have hTK_ne : T_K.NeZero := by obtain ⟨idx, hidx⟩ := hcT_ne; exact ⟨idx, (map_ne_zero ι).mpr hidx⟩
  -- Helper: for any `Q : ValuedPrice V D m`, `Q_F.eval (relabelObj F g T) = Q.val (relabel g T_K)`
  have eval_relabel_T : ∀ {m : ℕ} (hm : 1 < m) (Q : ValuedPrice V D m) (g : Fin r → Fin m),
      Price.eval (some (Q.restrictToF ι hιO hD hm)) (relabelObj F g T) = Q.val (CoordObj.relabel g T_K) := by
    intro m hm Q g
    have map_rel : ∀ {A B : MME.TensorObj F r}, MME.TensorObj.Restrict A B →
        MME.TensorObj.Restrict (relabelObj F g A) (relabelObj F g B) := by
      intro A B ⟨φ, hφ⟩
      let _ := A.acg; let _ := A.mod; let _ := B.acg; let _ := B.mod
      refine ⟨fun j => PiTensorProduct.map (fun i : { i : Fin r // g i = j } => φ i.1), ?_⟩
      show PiTensorProduct.map (fun j => PiTensorProduct.map (fun i : { i : Fin r // g i = j } => φ i.1))
          (PiTensorProduct.lift (relabelMultilinear F g B) B.t) =
        PiTensorProduct.lift (relabelMultilinear F g A) A.t
      rw [← hφ]
      have heq_lin :
          (PiTensorProduct.map (fun j => PiTensorProduct.map (fun i : { i : Fin r // g i = j } => φ i.1))).comp
            (PiTensorProduct.lift (relabelMultilinear F g B)) =
          (PiTensorProduct.lift (relabelMultilinear F g A)).comp (PiTensorProduct.map φ) := by
        apply PiTensorProduct.ext; ext v
        simp [relabelMultilinear, PiTensorProduct.lift.tprod, PiTensorProduct.map_tprod]
      exact LinearMap.congr_fun heq_lin B.t
    have hiso : MME.TensorObj.Isomorphic (relabelObj F g T)
        (coordTensor F (CoordObj.relabel g T_c).dims (CoordObj.relabel g T_c).entry) :=
      ⟨MME.TensorObj.Restrict.trans (map_rel hT_iso.1) (coordTensor_relabel_iso g T_c).1,
       MME.TensorObj.Restrict.trans (coordTensor_relabel_iso g T_c).2 (map_rel hT_iso.2)⟩
    rw [price_eval_congr_iso _ hiso,
      Q.restrictToF_eval_coord ι hιO hD hm _ _ (CoordObj.relabel_neZero g hcT_ne)]
  rw [eval_relabel_T (by omega) P₀ (Fin.natAdd d), eval_relabel_T (by omega) P₀' (Fin.natAdd d ∘ f)]
  apply le_antisymm
  · obtain ⟨Q, hQ_ext0, hQ_le'⟩ := pVal.exists_valued_amalgamation hD (by omega) P₀ P₀' hP₀_ext hP₀'_ext
    let f2 : Fin (d + r') → Fin (d + r + r') :=
      Fin.addCases (fun i => Fin.castAdd r' (Fin.castAdd r i)) (fun j => Fin.natAdd (d + r) j)
    let emb_dQ : Fin d → Fin (d + r + r') := Fin.castAdd r' ∘ Fin.castAdd r
    have hemb_dQ_inj : Function.Injective emb_dQ := (Fin.castAdd_injective (d + r) r').comp (Fin.castAdd_injective d r)
    have hQ_ext_pVal : ∀ X : CoordObj K d, X.NeZero → Q.val (CoordObj.relabel emb_dQ X) = pVal.val X := fun X hX => by
      have hcomp := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O (Fin.castAdd r) (Fin.castAdd r') X
      rw [Q.val_congr_oIso (CoordObj.relabel_neZero _ hX) (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ hX))
          (oIso_symm (V := V) hcomp),
        hQ_ext0 _ (CoordObj.relabel_neZero _ hX), hP₀_ext X hX]
    let Q_F := Q.restrictToF ι hιO hD (by omega)
    have hdist0 : ∀ k : Fin r, Price.dist (some Q_F) (Fin.castAdd r' (Fin.natAdd d k)) (Fin.natAdd (d + r) (f k)) = 0 := fun k => by
      have hpi := valued_pinning_ineq ι hιO hD hd hBusProp pVal (by omega : 1 < d + r + r') Q
        emb_dQ hemb_dQ_inj hQ_ext_pVal o (U_fam (f k)) (hU (f k))
        (Fin.castAdd r' (Fin.natAdd d k)) (Fin.natAdd (d + r) (f k))
      have hc1 : Fin.castAdd r' ∘ Fin.snoc (Fin.castAdd r) (Fin.natAdd d k) =
          Fin.snoc emb_dQ (Fin.castAdd r' (Fin.natAdd d k)) := funext fun s => by
        refine Fin.lastCases (by simp) (fun i => by simp [emb_dQ]) s
      have hc2 : f2 ∘ Fin.snoc (Fin.castAdd r') (Fin.natAdd d (f k)) =
          Fin.snoc emb_dQ (Fin.natAdd (d + r) (f k)) := funext fun s => by
        refine Fin.lastCases (by simp [f2]) (fun i => by simp [f2, emb_dQ]) s
      have hQ1 : Q.val (CoordObj.relabel (Fin.snoc emb_dQ (Fin.castAdd r' (Fin.natAdd d k))) (V_fam (f k))) =
          pVal.betaVal (V_fam (f k)) := by
        have ho := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O
          (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) (Fin.castAdd r') (V_fam (f k))
        rw [hc1] at ho
        rw [Q.val_congr_oIso (CoordObj.relabel_neZero _ (hV_ne (f k)))
            (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ (hV_ne (f k)))) (oIso_symm (V := V) ho),
          hQ_ext0 _ (CoordObj.relabel_neZero _ (hV_ne (f k))), hP₀_min k]
      have hQ2 : Q.val (CoordObj.relabel (Fin.snoc emb_dQ (Fin.natAdd (d + r) (f k))) (V_fam (f k))) ≤
          pVal.betaVal (V_fam (f k)) := by
        have ho := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O
          (Fin.snoc (Fin.castAdd r') (Fin.natAdd d (f k))) f2 (V_fam (f k))
        rw [hc2] at ho
        rw [Q.val_congr_oIso (CoordObj.relabel_neZero _ (hV_ne (f k)))
            (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ (hV_ne (f k)))) (oIso_symm (V := V) ho),
          ← hP₀'_min (f k)]
        exact hQ_le' _ (CoordObj.relabel_neZero _ (hV_ne (f k)))
      change pVal.betaVal (V_fam (f k)) ≤ _ at hpi
      rw [hQ1] at hpi
      have hc_pos := cD_pos hD
      have hsq0 : Price.dist (some Q_F) (Fin.castAdd r' (Fin.natAdd d k)) (Fin.natAdd (d + r) (f k)) ^ 2 ≤ 0 := by nlinarith
      nlinarith [sq_nonneg (Price.dist (some Q_F) (Fin.castAdd r' (Fin.natAdd d k)) (Fin.natAdd (d + r) (f k)))]
    obtain ⟨X_sp, ι_sp, hι_eval, hι_dist⟩ := hBusProp.2.2.2.2.2 (by omega : 1 < d + r + r') (some Q_F)
    let g1 : Fin r → Fin (d + r + r') := fun k => Fin.castAdd r' (Fin.natAdd d k)
    let g2 : Fin r → Fin (d + r + r') := fun k => Fin.natAdd (d + r) (f k)
    have hι_eq : ι_sp ∘ g1 = ι_sp ∘ g2 := funext fun k =>
      dist_eq_zero.mp (by change dist (ι_sp (g1 k)) (ι_sp (g2 k)) = 0; rw [hι_dist]; exact hdist0 k)
    have hQ_eq : Q.val (CoordObj.relabel g1 T_K) = Q.val (CoordObj.relabel g2 T_K) := by
      rw [← eval_relabel_T (by omega) Q g1, ← eval_relabel_T (by omega) Q g2]
      have hne_g : ∀ g : Fin r → Fin (d + r + r'), (relabelObj F g T).t ≠ 0 := fun g h0 => by
        have := coordTensor_relabel_iso g T_c
        apply (coordTensor_ne_zero_iff _ _).mpr (CoordObj.relabel_neZero (X := T_c) g hcT_ne)
        obtain ⟨φ, hφ⟩ := hT_iso.2
        let _ := T.acg; let _ := T.mod
        have hrelR : MME.TensorObj.Restrict (relabelObj F g (coordTensor F T_c.dims T_c.entry)) (relabelObj F g T) := by
          refine ⟨fun j => PiTensorProduct.map (fun i : { i : Fin r // g i = j } => φ i.1), ?_⟩
          show PiTensorProduct.map _ (PiTensorProduct.lift (relabelMultilinear F g T) T.t) =
            PiTensorProduct.lift (relabelMultilinear F g _) _
          rw [← hφ]
          have heq_lin : (PiTensorProduct.map (fun j => PiTensorProduct.map (fun i : { i : Fin r // g i = j } => φ i.1))).comp
              (PiTensorProduct.lift (relabelMultilinear F g T)) =
            (PiTensorProduct.lift (relabelMultilinear F g _)).comp (PiTensorProduct.map φ) := by
            apply PiTensorProduct.ext; ext v; simp [relabelMultilinear, PiTensorProduct.lift.tprod, PiTensorProduct.map_tprod]
          exact LinearMap.congr_fun heq_lin T.t
        obtain ⟨ψ, hψ⟩ := MME.TensorObj.Restrict.trans this.2 hrelR
        rw [h0, map_zero] at hψ; exact hψ.symm
      rw [← hι_eval _ (hne_g g1), ← hι_eval _ (hne_g g2), ← X_sp.price_relabel hr (by omega) g1 ι_sp T hT,
        ← X_sp.price_relabel hr (by omega) g2 ι_sp T hT, hι_eq]
    have hg1_eq : Fin.castAdd r' ∘ Fin.natAdd d = g1 := rfl
    have hg2_eq : f2 ∘ (Fin.natAdd d ∘ f) = g2 := funext fun k => by simp [f2, g2]
    have hL : P₀.val (CoordObj.relabel (Fin.natAdd d) T_K) = Q.val (CoordObj.relabel g1 T_K) := by
      have ho := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O (Fin.natAdd d) (Fin.castAdd r') T_K
      rw [hg1_eq] at ho
      rw [← hQ_ext0 _ (CoordObj.relabel_neZero _ hTK_ne)]
      exact Q.val_congr_oIso (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ hTK_ne))
        (CoordObj.relabel_neZero _ hTK_ne) ho
    have hR : Q.val (CoordObj.relabel g2 T_K) ≤ P₀'.val (CoordObj.relabel (Fin.natAdd d ∘ f) T_K) := by
      have ho := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O (Fin.natAdd d ∘ f) f2 T_K
      rw [hg2_eq] at ho
      rw [Q.val_congr_oIso (CoordObj.relabel_neZero _ hTK_ne)
        (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ hTK_ne)) (oIso_symm (V := V) ho)]
      exact hQ_le' _ (CoordObj.relabel_neZero _ hTK_ne)
    linarith
  · obtain ⟨Q, hQ_ext', hQ_le0⟩ := pVal.exists_valued_amalgamation hD (by omega) P₀' P₀ hP₀'_ext hP₀_ext
    let f2 : Fin (d + r) → Fin (d + r' + r) :=
      Fin.addCases (fun i => Fin.castAdd r (Fin.castAdd r' i)) (fun k => Fin.natAdd (d + r') k)
    let emb_dQ : Fin d → Fin (d + r' + r) := Fin.castAdd r ∘ Fin.castAdd r'
    have hemb_dQ_inj : Function.Injective emb_dQ := (Fin.castAdd_injective (d + r') r).comp (Fin.castAdd_injective d r')
    have hQ_ext_pVal : ∀ X : CoordObj K d, X.NeZero → Q.val (CoordObj.relabel emb_dQ X) = pVal.val X := fun X hX => by
      have hcomp := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O (Fin.castAdd r') (Fin.castAdd r) X
      rw [Q.val_congr_oIso (CoordObj.relabel_neZero _ hX) (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ hX))
          (oIso_symm (V := V) hcomp),
        hQ_ext' _ (CoordObj.relabel_neZero _ hX), hP₀'_ext X hX]
    let Q_F := Q.restrictToF ι hιO hD (by omega)
    have hdist0 : ∀ k : Fin r, Price.dist (some Q_F) (Fin.castAdd r (Fin.natAdd d (f k))) (Fin.natAdd (d + r') k) = 0 := fun k => by
      have hpi := valued_pinning_ineq ι hιO hD hd hBusProp pVal (by omega : 1 < d + r' + r) Q
        emb_dQ hemb_dQ_inj hQ_ext_pVal o (U_fam (f k)) (hU (f k))
        (Fin.castAdd r (Fin.natAdd d (f k))) (Fin.natAdd (d + r') k)
      have hc1 : Fin.castAdd r ∘ Fin.snoc (Fin.castAdd r') (Fin.natAdd d (f k)) =
          Fin.snoc emb_dQ (Fin.castAdd r (Fin.natAdd d (f k))) := funext fun s => by
        refine Fin.lastCases (by simp) (fun i => by simp [emb_dQ]) s
      have hc2 : f2 ∘ Fin.snoc (Fin.castAdd r) (Fin.natAdd d k) =
          Fin.snoc emb_dQ (Fin.natAdd (d + r') k) := funext fun s => by
        refine Fin.lastCases (by simp [f2]) (fun i => by simp [f2, emb_dQ]) s
      have hQ1 : Q.val (CoordObj.relabel (Fin.snoc emb_dQ (Fin.castAdd r (Fin.natAdd d (f k)))) (V_fam (f k))) =
          pVal.betaVal (V_fam (f k)) := by
        have ho := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O
          (Fin.snoc (Fin.castAdd r') (Fin.natAdd d (f k))) (Fin.castAdd r) (V_fam (f k))
        rw [hc1] at ho
        rw [Q.val_congr_oIso (CoordObj.relabel_neZero _ (hV_ne (f k)))
            (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ (hV_ne (f k)))) (oIso_symm (V := V) ho),
          hQ_ext' _ (CoordObj.relabel_neZero _ (hV_ne (f k))), hP₀'_min (f k)]
      have hQ2 : Q.val (CoordObj.relabel (Fin.snoc emb_dQ (Fin.natAdd (d + r') k)) (V_fam (f k))) ≤
          pVal.betaVal (V_fam (f k)) := by
        have ho := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O
          (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) f2 (V_fam (f k))
        rw [hc2] at ho
        rw [Q.val_congr_oIso (CoordObj.relabel_neZero _ (hV_ne (f k)))
            (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ (hV_ne (f k)))) (oIso_symm (V := V) ho),
          ← hP₀_min k]
        exact hQ_le0 _ (CoordObj.relabel_neZero _ (hV_ne (f k)))
      change pVal.betaVal (V_fam (f k)) ≤ _ at hpi
      rw [hQ1] at hpi
      have hc_pos := cD_pos hD
      have hsq0 : Price.dist (some Q_F) (Fin.castAdd r (Fin.natAdd d (f k))) (Fin.natAdd (d + r') k) ^ 2 ≤ 0 := by nlinarith
      nlinarith [sq_nonneg (Price.dist (some Q_F) (Fin.castAdd r (Fin.natAdd d (f k))) (Fin.natAdd (d + r') k))]
    obtain ⟨X_sp, ι_sp, hι_eval, hι_dist⟩ := hBusProp.2.2.2.2.2 (by omega : 1 < d + r' + r) (some Q_F)
    let g1 : Fin r → Fin (d + r' + r) := fun k => Fin.castAdd r (Fin.natAdd d (f k))
    let g2 : Fin r → Fin (d + r' + r) := fun k => Fin.natAdd (d + r') k
    have hι_eq : ι_sp ∘ g1 = ι_sp ∘ g2 := funext fun k =>
      dist_eq_zero.mp (by change dist (ι_sp (g1 k)) (ι_sp (g2 k)) = 0; rw [hι_dist]; exact hdist0 k)
    have hQ_eq : Q.val (CoordObj.relabel g1 T_K) = Q.val (CoordObj.relabel g2 T_K) := by
      rw [← eval_relabel_T (by omega) Q g1, ← eval_relabel_T (by omega) Q g2]
      have hne_g : ∀ g : Fin r → Fin (d + r' + r), (relabelObj F g T).t ≠ 0 := fun g h0 => by
        have := coordTensor_relabel_iso g T_c
        apply (coordTensor_ne_zero_iff _ _).mpr (CoordObj.relabel_neZero (X := T_c) g hcT_ne)
        obtain ⟨φ, hφ⟩ := hT_iso.2
        let _ := T.acg; let _ := T.mod
        have hrelR : MME.TensorObj.Restrict (relabelObj F g (coordTensor F T_c.dims T_c.entry)) (relabelObj F g T) := by
          refine ⟨fun j => PiTensorProduct.map (fun i : { i : Fin r // g i = j } => φ i.1), ?_⟩
          show PiTensorProduct.map _ (PiTensorProduct.lift (relabelMultilinear F g T) T.t) =
            PiTensorProduct.lift (relabelMultilinear F g _) _
          rw [← hφ]
          have heq_lin : (PiTensorProduct.map (fun j => PiTensorProduct.map (fun i : { i : Fin r // g i = j } => φ i.1))).comp
              (PiTensorProduct.lift (relabelMultilinear F g T)) =
            (PiTensorProduct.lift (relabelMultilinear F g _)).comp (PiTensorProduct.map φ) := by
            apply PiTensorProduct.ext; ext v; simp [relabelMultilinear, PiTensorProduct.lift.tprod, PiTensorProduct.map_tprod]
          exact LinearMap.congr_fun heq_lin T.t
        obtain ⟨ψ, hψ⟩ := MME.TensorObj.Restrict.trans this.2 hrelR
        rw [h0, map_zero] at hψ; exact hψ.symm
      rw [← hι_eval _ (hne_g g1), ← hι_eval _ (hne_g g2), ← X_sp.price_relabel hr (by omega) g1 ι_sp T hT,
        ← X_sp.price_relabel hr (by omega) g2 ι_sp T hT, hι_eq]
    have hg1_eq : Fin.castAdd r ∘ (Fin.natAdd d ∘ f) = g1 := rfl
    have hg2_eq : f2 ∘ Fin.natAdd d = g2 := funext fun k => by simp [f2, g2]
    have hL : P₀'.val (CoordObj.relabel (Fin.natAdd d ∘ f) T_K) = Q.val (CoordObj.relabel g1 T_K) := by
      have ho := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O (Fin.natAdd d ∘ f) (Fin.castAdd r) T_K
      rw [hg1_eq] at ho
      rw [← hQ_ext' _ (CoordObj.relabel_neZero _ hTK_ne)]
      exact Q.val_congr_oIso (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ hTK_ne))
        (CoordObj.relabel_neZero _ hTK_ne) ho
    have hR : Q.val (CoordObj.relabel g2 T_K) ≤ P₀.val (CoordObj.relabel (Fin.natAdd d) T_K) := by
      have ho := CoordObj.oIso_relabel_comp V.zero_mem_O V.one_mem_O (Fin.natAdd d) f2 T_K
      rw [hg2_eq] at ho
      rw [Q.val_congr_oIso (CoordObj.relabel_neZero _ hTK_ne)
        (CoordObj.relabel_neZero _ (CoordObj.relabel_neZero _ hTK_ne)) (oIso_symm (V := V) ho)]
      exact hQ_le0 _ (CoordObj.relabel_neZero _ hTK_ne)
    linarith

end ValuedPrice



/-! ## Bridge lemmas for `padSite`, `starProd`, `betaVal` mode-equiv invariance, and `Q_F` -/

namespace ValuedPrice

variable {K : Type} [Field K] {V : VField K} {D : ℝ}

omit [Field K] in
private lemma modeEquiv_relabel_snoc_padSite {d r : ℕ} (k : Fin r) (X : CoordObj K (d + 1)) :
    let dims_s : Fin (d + r) → ℕ :=
      Fin.addCases (fun i => X.dims (Fin.castAdd 1 i)) (fun j => if j = k then X.dims (Fin.last d) else 1)
    let ent_s : (∀ s : Fin (d + r), Fin (dims_s s)) → K :=
      fun idx =>
        X.entry (Fin.lastCases (motive := fun s => Fin (X.dims s))
          (Fin.cast ((Fin.addCases_right k).trans (if_pos rfl)) (idx (Fin.natAdd d k)))
          (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))))
    ∃ e : ∀ s : Fin (d + r),
        Fin ((CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) X).dims s) ≃ Fin (dims_s s),
      ∀ idx, (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) X).entry idx =
        ent_s (fun s => e s (idx s)) := by
  intro dims_s ent_s
  let f : Fin (d + 1) → Fin (d + r) := Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    refine Fin.lastCases (motive := fun x => f x = f y → x = y) ?_ (fun i => ?_) x hxy
    · refine Fin.lastCases (motive := fun y => f (Fin.last d) = f y → Fin.last d = y) (fun _ => rfl) (fun i' h => ?_) y
      simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at h
      have := congrArg Fin.val h; simp at this; omega
    · refine Fin.lastCases (motive := fun y => f i.castSucc = f y → i.castSucc = y) (fun h => ?_) (fun i' h => ?_) y
      · simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at h
        have := congrArg Fin.val h; simp at this; omega
      · simp only [f, Fin.snoc_castSucc] at h
        have := congrArg Fin.val h; simp at this
        exact congrArg Fin.castSucc (Fin.ext this)
  have hfc : ∀ i : Fin d, f (Fin.castAdd 1 i) = Fin.castAdd r i := fun i =>
    Fin.snoc_castSucc (α := fun _ => Fin (d + r)) (Fin.natAdd d k) (Fin.castAdd r) i
  have hfl : f (Fin.last d) = Fin.natAdd d k := Fin.snoc_last _ _
  let e_fib (s : Fin (d + r)) : (∀ t : { t : Fin (d + 1) // f t = s }, Fin (X.dims t.1)) ≃ Fin (dims_s s) :=
    Fin.addCases (motive := fun s => (∀ t : { t : Fin (d + 1) // f t = s }, Fin (X.dims t.1)) ≃ Fin (dims_s s))
      (fun i =>
        { toFun := fun g =>
            Fin.cast (by dsimp only [dims_s]; rw [Fin.addCases_left])
              (g ⟨Fin.castAdd 1 i, hfc i⟩)
          invFun := fun y t =>
            Fin.cast (by
              have ht' : t.1 = Fin.castAdd 1 i := hf_inj (t.2.trans (hfc i).symm)
              rw [ht']; dsimp only [dims_s]; rw [Fin.addCases_left]) y
          left_inv := fun g => funext fun ⟨t, ht⟩ => by
            have ht' : t = Fin.castAdd 1 i := hf_inj (ht.trans (hfc i).symm)
            subst ht'; exact Fin.ext rfl
          right_inv := fun y => Fin.ext rfl })
      (fun j =>
        if hjk : j = k then
          have hfj : f (Fin.last d) = Fin.natAdd d j := hfl.trans (congrArg (Fin.natAdd d) hjk.symm)
          { toFun := fun g =>
              Fin.cast (by dsimp only [dims_s]; rw [Fin.addCases_right, if_pos hjk])
                (g ⟨Fin.last d, hfj⟩)
            invFun := fun y t =>
              Fin.cast (by
                have ht' : t.1 = Fin.last d := hf_inj (t.2.trans hfj.symm)
                rw [ht']; dsimp only [dims_s]; rw [Fin.addCases_right, if_pos hjk]) y
            left_inv := fun g => funext fun ⟨t, ht⟩ => by
              have ht' : t = Fin.last d := hf_inj (ht.trans hfj.symm)
              subst ht'; exact Fin.ext rfl
            right_inv := fun y => Fin.ext rfl }
        else
          { toFun := fun _ => Fin.cast (by dsimp only [dims_s]; rw [Fin.addCases_right, if_neg hjk]) (0 : Fin 1)
            invFun := fun _ ⟨t, ht⟩ => False.elim (by
              refine Fin.lastCases (motive := fun t => f t = Fin.natAdd d j → False) ?_ (fun i h => ?_) t ht
              · intro h; rw [hfl] at h
                exact hjk (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)).symm
              · rw [show i.castSucc = Fin.castAdd 1 i from rfl, hfc i] at h
                have := congrArg Fin.val h; simp at this; omega)
            left_inv := fun g => funext fun ⟨t, ht⟩ => False.elim (by
              refine Fin.lastCases (motive := fun t => f t = Fin.natAdd d j → False) ?_ (fun i h => ?_) t ht
              · intro h; rw [hfl] at h
                exact hjk (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)).symm
              · rw [show i.castSucc = Fin.castAdd 1 i from rfl, hfc i] at h
                have := congrArg Fin.val h; simp at this; omega)
            right_inv := fun y => by
              apply Fin.ext
              have hlt : y.1 < 1 := by simpa [dims_s, Fin.addCases_right, if_neg hjk] using y.2
              simp [Nat.lt_one_iff.mp hlt] })
      s
  let e (s : Fin (d + r)) : Fin ((CoordObj.relabel f X).dims s) ≃ Fin (dims_s s) :=
    (CoordObj.fiberEquiv f X.dims s).symm.trans (e_fib s)
  refine ⟨e, fun idx => ?_⟩
  change X.entry ((CoordObj.relabelIdxEquiv f X.dims).symm idx) = _
  congr 1; funext t
  have hfib_eq : ∀ (x : Fin (d + 1)) (y : Fin (d + r)) (hxy : f x = y),
      ((CoordObj.fiberEquiv f X.dims (f x)).symm (idx (f x)) ⟨x, rfl⟩).1 =
        ((CoordObj.fiberEquiv f X.dims y).symm (idx y) ⟨x, hxy⟩).1 := fun x y hxy => by
    subst hxy; rfl
  refine Fin.lastCases (motive := fun t =>
      (CoordObj.relabelIdxEquiv f X.dims).symm idx t =
        Fin.lastCases (motive := fun s => Fin (X.dims s))
          (Fin.cast ((Fin.addCases_right k).trans (if_pos rfl)) (e (Fin.natAdd d k) (idx (Fin.natAdd d k))))
          (fun i => Fin.cast (Fin.addCases_left i) (e (Fin.castAdd r i) (idx (Fin.castAdd r i)))) t)
    ?_ (fun i => ?_) t
  · rw [Fin.lastCases_last]; apply Fin.ext
    change ((CoordObj.fiberEquiv f X.dims (f (Fin.last d))).symm (idx (f (Fin.last d))) ⟨Fin.last d, rfl⟩).1 =
      (e (Fin.natAdd d k) (idx (Fin.natAdd d k))).1
    dsimp only [e, Equiv.trans_apply, e_fib]; rw [Fin.addCases_right, dif_pos rfl]
    exact hfib_eq (Fin.last d) (Fin.natAdd d k) (by dsimp only [f]; rw [Fin.snoc_last])
  · rw [Fin.lastCases_castSucc]; apply Fin.ext
    change ((CoordObj.fiberEquiv f X.dims (f i.castSucc)).symm (idx (f i.castSucc)) ⟨i.castSucc, rfl⟩).1 =
      (e (Fin.castAdd r i) (idx (Fin.castAdd r i))).1
    dsimp only [e, Equiv.trans_apply, e_fib]; rw [Fin.addCases_left]
    exact hfib_eq i.castSucc (Fin.castAdd r i) (by dsimp only [f]; exact Fin.snoc_castSucc _ _ i)

private lemma oIso_relabel_snoc_padSite {d r : ℕ} (k : Fin r) (X : CoordObj K (d + 1)) :
    let dims_s : Fin (d + r) → ℕ :=
      Fin.addCases (fun i => X.dims (Fin.castAdd 1 i)) (fun j => if j = k then X.dims (Fin.last d) else 1)
    let ent_s : (∀ s : Fin (d + r), Fin (dims_s s)) → K :=
      fun idx =>
        X.entry (Fin.lastCases (motive := fun s => Fin (X.dims s))
          (Fin.cast ((Fin.addCases_right k).trans (if_pos rfl)) (idx (Fin.natAdd d k)))
          (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))))
    CoordObj.OIso V.O (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) X) ⟨dims_s, ent_s⟩ := by
  intro dims_s ent_s
  obtain ⟨e, he⟩ := modeEquiv_relabel_snoc_padSite (K := K) k X
  exact CoordObj.oIso_of_modeEquivs V.zero_mem_O V.one_mem_O e he

private def powEquiv (m : ℕ) : ∀ q : ℕ, Fin (m ^ q) ≃ (Fin q → Fin m)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => ⟨0, by simp⟩
      left_inv := fun idx => Fin.ext (by
        have h : idx.1 < 1 := by simpa using idx.2
        simp [Nat.lt_one_iff.mp h])
      right_inv := fun f => funext fun i => Fin.elim0 i }
  | q + 1 =>
    { toFun := fun idx => Fin.snoc ((powEquiv m q) (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2
      invFun := fun f => finProdFinEquiv ((powEquiv m q).symm (fun k => f k.castSucc), f (Fin.last q))
      left_inv := fun idx => by
        dsimp only []
        have h1 : (fun k : Fin q => Fin.snoc (α := fun _ => Fin m)
            ((powEquiv m q) (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 k.castSucc) =
            (powEquiv m q) (finProdFinEquiv.symm idx).1 := funext fun k => Fin.snoc_castSucc _ _ k
        rw [h1, Equiv.symm_apply_apply, Fin.snoc_last, Prod.mk.eta]
        exact finProdFinEquiv.apply_symm_apply idx
      right_inv := fun f => funext fun k => by
        dsimp only []
        rw [Equiv.symm_apply_apply]
        refine Fin.lastCases ?_ (fun i => ?_) k
        · rw [Fin.snoc_last]
        · rw [Fin.snoc_castSucc, Equiv.apply_symm_apply] }

private lemma powEquiv_succ_finProd (m t : ℕ) (a : Fin (m ^ t)) (b : Fin m) :
    (powEquiv m (t + 1)) (finProdFinEquiv (a, b)) = Fin.snoc ((powEquiv m t) a) b := by
  change Fin.snoc (α := fun _ => Fin m)
    ((powEquiv m t) (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (a, b))).2 = _
  have h : finProdFinEquiv.symm (finProdFinEquiv (a, b)) = (a, b) :=
    finProdFinEquiv.symm_apply_apply (a, b)
  rw [h]

private lemma powEquiv_toFun_eq_decodePow (m : ℕ) :
    ∀ (q : ℕ) (idx : Fin (m ^ q)),
      (powEquiv m q) idx =
        Nat.rec (motive := fun t => Fin (m ^ t) → Fin t → Fin m)
          (fun _ i => Fin.elim0 i)
          (fun _ ih j => Fin.snoc (ih (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2) q idx
  | 0, _ => rfl
  | q + 1, idx => by
    change Fin.snoc (α := fun _ => Fin m) ((powEquiv m q) (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 =
      Fin.snoc (α := fun _ => Fin m) _ (finProdFinEquiv.symm idx).2
    congr 1
    exact powEquiv_toFun_eq_decodePow m q _

private lemma modeEquiv_kronPow {d : ℕ} {A B : CoordObj K d}
    (e : ∀ s : Fin d, Fin (A.dims s) ≃ Fin (B.dims s))
    (he : ∀ idx, A.entry idx = B.entry (fun s => e s (idx s))) :
    ∀ n : ℕ, ∃ en : ∀ s : Fin d, Fin (A.dims s ^ n) ≃ Fin (B.dims s ^ n),
      ∀ idx, (CoordObj.kronPow A n).entry idx = (CoordObj.kronPow B n).entry (fun s => en s (idx s))
  | 0 => ⟨fun s => Equiv.cast (by simp), fun _ => rfl⟩
  | n + 1 => by
    obtain ⟨en, hen⟩ := modeEquiv_kronPow e he n
    refine ⟨fun s => finProdFinEquiv.symm.trans ((Equiv.prodCongr (en s) (e s)).trans finProdFinEquiv), fun idx => ?_⟩
    change (CoordObj.kronPow A n).entry (fun s => (finProdFinEquiv.symm (idx s)).1) *
        A.entry (fun s => (finProdFinEquiv.symm (idx s)).2) =
      (CoordObj.kronPow B n).entry (fun s => (finProdFinEquiv.symm (finProdFinEquiv (en s (finProdFinEquiv.symm (idx s)).1, e s (finProdFinEquiv.symm (idx s)).2))).1) *
        B.entry (fun s => (finProdFinEquiv.symm (finProdFinEquiv (en s (finProdFinEquiv.symm (idx s)).1, e s (finProdFinEquiv.symm (idx s)).2))).2)
    have hL : ∀ s, (finProdFinEquiv.symm (finProdFinEquiv (en s (finProdFinEquiv.symm (idx s)).1, e s (finProdFinEquiv.symm (idx s)).2))).1 =
        en s (finProdFinEquiv.symm (idx s)).1 := fun s => by rw [Equiv.symm_apply_apply]
    have hR : ∀ s, (finProdFinEquiv.symm (finProdFinEquiv (en s (finProdFinEquiv.symm (idx s)).1, e s (finProdFinEquiv.symm (idx s)).2))).2 =
        e s (finProdFinEquiv.symm (idx s)).2 := fun s => by rw [Equiv.symm_apply_apply]
    simp only [hL, hR]
    exact congrArg₂ (· * ·) (hen (fun s => (finProdFinEquiv.symm (idx s)).1))
      (he (fun s => (finProdFinEquiv.symm (idx s)).2))

private lemma modeEquiv_kron {d : ℕ} {A₁ B₁ A₂ B₂ : CoordObj K d}
    (e₁ : ∀ s : Fin d, Fin (A₁.dims s) ≃ Fin (B₁.dims s))
    (he₁ : ∀ idx, A₁.entry idx = B₁.entry (fun s => e₁ s (idx s)))
    (e₂ : ∀ s : Fin d, Fin (A₂.dims s) ≃ Fin (B₂.dims s))
    (he₂ : ∀ idx, A₂.entry idx = B₂.entry (fun s => e₂ s (idx s))) :
    ∃ e : ∀ s : Fin d, Fin ((CoordObj.kron A₁ A₂).dims s) ≃ Fin ((CoordObj.kron B₁ B₂).dims s),
      ∀ idx, (CoordObj.kron A₁ A₂).entry idx = (CoordObj.kron B₁ B₂).entry (fun s => e s (idx s)) := by
  refine ⟨fun s => finProdFinEquiv.symm.trans ((Equiv.prodCongr (e₁ s) (e₂ s)).trans finProdFinEquiv), fun idx => ?_⟩
  change A₁.entry _ * A₂.entry _ = B₁.entry _ * B₂.entry _
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply]
  exact congrArg₂ (· * ·) (he₁ _) (he₂ _)

private lemma betaVal_congr_modeEquiv {d m : ℕ} (P : ValuedPrice V D d)
    {A B : CoordObj K (d + m)}
    (e : ∀ s : Fin (d + m), Fin (A.dims s) ≃ Fin (B.dims s))
    (he : ∀ idx, A.entry idx = B.entry (fun s => e s (idx s))) :
    P.betaVal A = P.betaVal B := by
  have hle_dir : ∀ {X Y : CoordObj K (d + m)}
      (f : ∀ s : Fin (d + m), Fin (X.dims s) ≃ Fin (Y.dims s))
      (hf : ∀ idx, X.entry idx = Y.entry (fun s => f s (idx s))),
      { r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n) → K),
          (∀ j i, ξ j i ∈ V.O) ∧ (CoordObj.close (CoordObj.kronPow X n) ξ).NeZero ∧
          r = P.val (CoordObj.close (CoordObj.kronPow X n) ξ) / (n : ℝ) } ⊆
      { r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (ξ : ∀ j : Fin m, Fin (Y.dims (Fin.natAdd d j) ^ n) → K),
          (∀ j i, ξ j i ∈ V.O) ∧ (CoordObj.close (CoordObj.kronPow Y n) ξ).NeZero ∧
          r = P.val (CoordObj.close (CoordObj.kronPow Y n) ξ) / (n : ℝ) } := by
    intro X Y f hf r hr
    rcases hr with ⟨n, hn, ξ, hξO, hcl_ne, rfl⟩
    obtain ⟨fn, hfn⟩ := modeEquiv_kronPow f hf n
    let ξ' : ∀ j : Fin m, Fin (Y.dims (Fin.natAdd d j) ^ n) → K :=
      fun j i => ξ j ((fn (Fin.natAdd d j)).symm i)
    have hξ'O : ∀ j i, ξ' j i ∈ V.O := fun j i => hξO j _
    let e_m : (∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n)) ≃
        (∀ j : Fin m, Fin (Y.dims (Fin.natAdd d j) ^ n)) :=
      Equiv.piCongrRight fun j => fn (Fin.natAdd d j)
    have hcl_eq : ∀ idx_d,
        (CoordObj.close (CoordObj.kronPow X n) ξ).entry idx_d =
          (CoordObj.close (CoordObj.kronPow Y n) ξ').entry (fun i => fn (Fin.castAdd m i) (idx_d i)) := fun idx_d => by
      dsimp only [CoordObj.close, CoordObj.closeCoord]
      refine Fintype.sum_equiv e_m _ _ fun idx_m => ?_
      change (CoordObj.kronPow X n).entry _ * _ = (CoordObj.kronPow Y n).entry _ * _
      rw [hfn]
      congr 1
      · congr 1; funext s
        refine Fin.addCases (motive := fun s => fn s (Fin.addCases (motive := fun s => Fin (X.dims s ^ n)) idx_d idx_m s) =
            Fin.addCases (motive := fun s => Fin (Y.dims s ^ n)) (fun i => fn (Fin.castAdd m i) (idx_d i)) (e_m idx_m) s)
          (fun i => by rw [Fin.addCases_left, Fin.addCases_left])
          (fun j => by rw [Fin.addCases_right, Fin.addCases_right]; rfl) s
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp only [ξ', e_m, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
    have ho : CoordObj.OIso V.O (CoordObj.close (CoordObj.kronPow X n) ξ)
        (CoordObj.close (CoordObj.kronPow Y n) ξ') :=
      CoordObj.oIso_of_modeEquivs V.zero_mem_O V.one_mem_O (fun i => fn (Fin.castAdd m i)) hcl_eq
    have hcl'_ne : (CoordObj.close (CoordObj.kronPow Y n) ξ').NeZero :=
      neZero_of_oRestrict (V := V) hcl_ne ho.1
    refine ⟨n, hn, ξ', hξ'O, hcl'_ne, ?_⟩
    rw [P.val_congr_oIso hcl_ne hcl'_ne ho]
  have hset :
      { r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (ξ : ∀ j : Fin m, Fin (A.dims (Fin.natAdd d j) ^ n) → K),
          (∀ j i, ξ j i ∈ V.O) ∧ (CoordObj.close (CoordObj.kronPow A n) ξ).NeZero ∧
          r = P.val (CoordObj.close (CoordObj.kronPow A n) ξ) / (n : ℝ) } =
      { r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (ξ : ∀ j : Fin m, Fin (B.dims (Fin.natAdd d j) ^ n) → K),
          (∀ j i, ξ j i ∈ V.O) ∧ (CoordObj.close (CoordObj.kronPow B n) ξ).NeZero ∧
          r = P.val (CoordObj.close (CoordObj.kronPow B n) ξ) / (n : ℝ) } :=
    Set.Subset.antisymm (hle_dir e he)
      (hle_dir (fun s => (e s).symm) (fun idx => by rw [he]; simp))
  exact congrArg sSup hset

private lemma modeEquiv_kronFold_starProd {d r : ℕ} {n_V : Fin (d + 1) → ℕ}
    (V_fam : Fin r → ((∀ s : Fin (d + 1), Fin (n_V s)) → K)) :
    let W_fold : CoordObj K (d + r) :=
      CoordObj.kronFold r fun k => CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) ⟨n_V, V_fam k⟩
    let starDims : Fin (d + r) → ℕ :=
      Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ r) (fun _ => n_V (Fin.last d))
    let starEnt : (∀ s : Fin (d + r), Fin (starDims s)) → K :=
      fun idx =>
        ∏ k : Fin r,
          V_fam k (Fin.lastCases (motive := fun s => Fin (n_V s))
            (Fin.cast (Fin.addCases_right k) (idx (Fin.natAdd d k)))
            (fun i => (powEquiv (n_V (Fin.castAdd 1 i)) r)
              (Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))) k))
    ∃ e : ∀ s : Fin (d + r), Fin (W_fold.dims s) ≃ Fin (starDims s),
      ∀ idx, W_fold.entry idx = starEnt (fun s => e s (idx s)) := by
  intro W_fold starDims starEnt
  -- Induct on `t ≤ r`: build a CoordObj `S t` with `dims` = `n_V(i)^t` on `castAdd r i` and `if j < t then n_V(last d) else 1` on `natAdd d j`.
  have hrec : ∀ (t : ℕ) (ht : t ≤ r),
      let W_t : CoordObj K (d + r) :=
        CoordObj.kronFold t fun k : Fin t =>
          CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht⟩))
            ⟨n_V, V_fam ⟨k.1, lt_of_lt_of_le k.2 ht⟩⟩
      let S_dims : Fin (d + r) → ℕ :=
        Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ t)
          (fun j => if j.1 < t then n_V (Fin.last d) else 1)
      let S_ent : (∀ s : Fin (d + r), Fin (S_dims s)) → K :=
        fun idx =>
          ∏ k : Fin t,
            V_fam ⟨k.1, lt_of_lt_of_le k.2 ht⟩ (Fin.lastCases (motive := fun s => Fin (n_V s))
              (Fin.cast (by dsimp only [S_dims]; rw [Fin.addCases_right, if_pos k.2])
                (idx (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht⟩)))
              (fun i => (powEquiv (n_V (Fin.castAdd 1 i)) t)
                (Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))) k))
      ∃ e : ∀ s : Fin (d + r), Fin (W_t.dims s) ≃ Fin (S_dims s),
        ∀ idx, W_t.entry idx = S_ent (fun s => e s (idx s)) := by
    intro t; induction t with
    | zero =>
      intro _
      dsimp only []
      rw [CoordObj.kronFold, Fin.foldl_zero]
      let e0 (s : Fin (d + r)) : Fin ((CoordObj.one (K := K) (d := d + r)).dims s) ≃
          Fin (Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ 0) (fun j => if j.1 < 0 then n_V (Fin.last d) else 1) s) :=
        Equiv.cast (congrArg Fin (Fin.addCases (motive := fun s =>
            (CoordObj.one (K := K) (d := d + r)).dims s =
              Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ 0) (fun j => if j.1 < 0 then n_V (Fin.last d) else 1) s)
          (fun i => by rw [Fin.addCases_left, pow_zero])
          (fun j => by rw [Fin.addCases_right, if_neg (Nat.not_lt_zero _)]) s))
      refine ⟨e0, fun _ => by simp [CoordObj.one]⟩
    | succ t iht =>
      intro ht
      dsimp only []
      rw [CoordObj.kronFold, Fin.foldl_succ_last]
      have ht_le : t ≤ r := Nat.le_of_succ_le ht
      obtain ⟨e_prev, he_prev⟩ := iht ht_le
      let k_last : Fin r := ⟨t, ht⟩
      obtain ⟨e_last, he_last⟩ := modeEquiv_relabel_snoc_padSite (K := K) k_last ⟨n_V, V_fam k_last⟩
      let S_dims_prev : Fin (d + r) → ℕ :=
        Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ t) (fun j => if j.1 < t then n_V (Fin.last d) else 1)
      let P_dims_last : Fin (d + r) → ℕ :=
        Fin.addCases (fun i => n_V (Fin.castAdd 1 i)) (fun j => if j = k_last then n_V (Fin.last d) else 1)
      let S_dims_next : Fin (d + r) → ℕ :=
        Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ (t + 1)) (fun j => if j.1 < t + 1 then n_V (Fin.last d) else 1)
      have hdim_comb : ∀ s : Fin (d + r), S_dims_prev s * P_dims_last s = S_dims_next s := fun s =>
        Fin.addCases (motive := fun s => S_dims_prev s * P_dims_last s = S_dims_next s)
          (fun i => by
            dsimp only [S_dims_prev, P_dims_last, S_dims_next]
            rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left, pow_succ])
          (fun j => by
            dsimp only [S_dims_prev, P_dims_last, S_dims_next]
            rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]
            by_cases h1 : j.1 < t
            · have hne : j ≠ k_last := fun h => by subst h; exact Nat.lt_irrefl t h1
              rw [if_pos h1, if_neg hne, if_pos (Nat.lt_succ_of_lt h1), mul_one]
            · by_cases h2 : j = k_last
              · rw [if_neg h1, if_pos h2, if_pos (by rw [h2]; exact Nat.lt_succ_self t), one_mul]
              · have hnot : ¬ j.1 < t + 1 := fun hlt => by
                  have : j.1 = t := by omega
                  exact h2 (Fin.ext this)
                rw [if_neg h1, if_neg h2, if_neg hnot, one_mul]) s
      let e_comb (s : Fin (d + r)) : Fin (S_dims_prev s * P_dims_last s) ≃ Fin (S_dims_next s) :=
        { toFun := Fin.cast (hdim_comb s)
          invFun := Fin.cast (hdim_comb s).symm
          left_inv := fun _ => Fin.ext rfl
          right_inv := fun _ => Fin.ext rfl }
      let e_step (s : Fin (d + r)) :
          Fin (((CoordObj.kronFold t fun k : Fin t =>
            CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht_le⟩))
              ⟨n_V, V_fam ⟨k.1, lt_of_lt_of_le k.2 ht_le⟩⟩).kron
            (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k_last)) ⟨n_V, V_fam k_last⟩)).dims s) ≃ Fin (S_dims_next s) :=
        (finProdFinEquiv.symm.trans ((Equiv.prodCongr (e_prev s) (e_last s)).trans finProdFinEquiv)).trans (e_comb s)
      refine ⟨e_step, fun idx => ?_⟩
      change (CoordObj.kronFold t _).entry (fun s => (finProdFinEquiv.symm (idx s)).1) *
          (CoordObj.relabel _ _).entry (fun s => (finProdFinEquiv.symm (idx s)).2) =
        ∏ k : Fin (t + 1), _
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [he_prev]
      have hlast_eq : (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k_last)) ⟨n_V, V_fam k_last⟩).entry
          (fun s => (finProdFinEquiv.symm (idx s)).2) =
          (fun idx => V_fam k_last (Fin.lastCases (motive := fun s => Fin (n_V s))
            (Fin.cast ((Fin.addCases_right k_last).trans (if_pos rfl)) (idx (Fin.natAdd d k_last)))
            (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i)))))
            (fun s => e_last s (finProdFinEquiv.symm (idx s)).2) := he_last _
      rw [show V_fam ⟨t, ht⟩ ((CoordObj.relabelIdxEquiv (Fin.snoc (Fin.castAdd r) (Fin.natAdd d ⟨t, ht⟩)) n_V).symm
            (fun s => (finProdFinEquiv.symm (idx s)).2)) =
          (CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k_last)) ⟨n_V, V_fam k_last⟩).entry
            (fun s => (finProdFinEquiv.symm (idx s)).2) from rfl, hlast_eq, Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        congr 1; funext s
        cases s using Fin.lastCases with
        | last =>
          rw [Fin.lastCases_last, Fin.lastCases_last]; apply Fin.ext
          simp only [Fin.val_castSucc]
          have h1 : (⟨k.1, lt_of_lt_of_le k.2 ht_le⟩ : Fin r) ≠ k_last := fun h => by
            have := congrArg Fin.val h; exact Nat.ne_of_lt k.2 this
          have h2 : P_dims_last (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht_le⟩) = 1 := by
            dsimp only [P_dims_last]; rw [Fin.addCases_right, if_neg h1]
          have h0 : (e_last (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht_le⟩) (finProdFinEquiv.symm (idx _)).2).1 = 0 := by
            have hlt : (e_last (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht_le⟩) (finProdFinEquiv.symm (idx _)).2).1 <
                P_dims_last (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht_le⟩) :=
              (e_last (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht_le⟩) (finProdFinEquiv.symm (idx _)).2).2
            rw [h2] at hlt; omega
          change (e_prev _ _).1 =
            (e_last (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht_le⟩) (finProdFinEquiv.symm (idx _)).2).1 +
            P_dims_last (Fin.natAdd d ⟨k.1, lt_of_lt_of_le k.2 ht_le⟩) * (e_prev _ _).1
          rw [h2, h0, one_mul, zero_add]; rfl
        | cast i =>
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          have hcast_eq : Fin.cast (Fin.addCases_left i) (e_step (Fin.castAdd r i) (idx (Fin.castAdd r i))) =
              finProdFinEquiv (Fin.cast (Fin.addCases_left i) (e_prev (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).1),
                Fin.cast (Fin.addCases_left i) (e_last (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).2)) := by
            apply Fin.ext
            change (e_last (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).2).1 +
                P_dims_last (Fin.castAdd r i) *
                  (e_prev (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).1).1 =
              (e_last (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).2).1 +
                n_V (Fin.castAdd 1 i) *
                  (e_prev (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).1).1
            have hP : P_dims_last (Fin.castAdd r i) = n_V (Fin.castAdd 1 i) := by
              dsimp only [P_dims_last]; rw [Fin.addCases_left]
            rw [hP]
          rw [hcast_eq, powEquiv_succ_finProd, Fin.snoc_castSucc]
      · simp only [Fin.val_last]
        congr 1; funext s
        cases s using Fin.lastCases with
        | last =>
          rw [Fin.lastCases_last, Fin.lastCases_last]; apply Fin.ext
          have h2 : S_dims_prev (Fin.natAdd d k_last) = 1 := by
            dsimp only [S_dims_prev]; rw [Fin.addCases_right, if_neg (Nat.lt_irrefl t)]
          have h0 : (e_prev (Fin.natAdd d k_last) (finProdFinEquiv.symm (idx _)).1).1 = 0 := by
            have hlt : (e_prev (Fin.natAdd d k_last) (finProdFinEquiv.symm (idx _)).1).1 < S_dims_prev (Fin.natAdd d k_last) :=
              (e_prev (Fin.natAdd d k_last) (finProdFinEquiv.symm (idx _)).1).2
            rw [h2] at hlt; omega
          change (e_last _ _).1 =
            (e_last _ _).1 + P_dims_last (Fin.natAdd d k_last) *
              (e_prev (Fin.natAdd d k_last) (finProdFinEquiv.symm (idx _)).1).1
          rw [h0, mul_zero, add_zero]; rfl
        | cast i =>
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          have hcast_eq : Fin.cast (Fin.addCases_left i) (e_step (Fin.castAdd r i) (idx (Fin.castAdd r i))) =
              finProdFinEquiv (Fin.cast (Fin.addCases_left i) (e_prev (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).1),
                Fin.cast (Fin.addCases_left i) (e_last (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).2)) := by
            apply Fin.ext
            change (e_last (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).2).1 +
                P_dims_last (Fin.castAdd r i) *
                  (e_prev (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).1).1 =
              (e_last (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).2).1 +
                n_V (Fin.castAdd 1 i) *
                  (e_prev (Fin.castAdd r i) (finProdFinEquiv.symm (idx (Fin.castAdd r i))).1).1
            have hP : P_dims_last (Fin.castAdd r i) = n_V (Fin.castAdd 1 i) := by
              dsimp only [P_dims_last]; rw [Fin.addCases_left]
            rw [hP]
          rw [hcast_eq, powEquiv_succ_finProd, Fin.snoc_last]
  obtain ⟨er, her⟩ := hrec r le_rfl
  have hdim_fin : ∀ s : Fin (d + r),
      Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ r) (fun j => if j.1 < r then n_V (Fin.last d) else 1) s = starDims s := fun s =>
    Fin.addCases (motive := fun s =>
        Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ r) (fun j => if j.1 < r then n_V (Fin.last d) else 1) s = starDims s)
      (fun i => by dsimp only [starDims]; rw [Fin.addCases_left, Fin.addCases_left])
      (fun j => by dsimp only [starDims]; rw [Fin.addCases_right, Fin.addCases_right, if_pos j.2]) s
  let e_fin (s : Fin (d + r)) :
      Fin (Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ r) (fun j => if j.1 < r then n_V (Fin.last d) else 1) s) ≃ Fin (starDims s) :=
    { toFun := Fin.cast (hdim_fin s)
      invFun := Fin.cast (hdim_fin s).symm
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  refine ⟨fun s => (er s).trans (e_fin s), fun idx => ?_⟩
  rw [her idx]
  exact Finset.prod_congr rfl fun k _ => rfl

private lemma price_eval_eq_restrictToF {F : Type} [Field F] (ι : F →+* K)
    (hιO : ∀ a : F, ι a ∈ V.O) (hD : 0 < D) {m : ℕ} (hm : 1 < m)
    (Q : ValuedPrice V D m) (Q_F : Price F m hm)
    (hcoord : ∀ (n : Fin m → ℕ) (c : (∀ s, Fin (n s)) → F), (∃ idx, c idx ≠ 0) →
      Q_F.eval (coordTensor F n c) = Q.val ⟨n, fun idx => ι (c idx)⟩)
    (T : MME.TensorObj F m) (hT : T.t ≠ 0) :
    Q_F.eval T = Price.eval (some (Q.restrictToF ι hιO hD hm)) T := by
  obtain ⟨nT, cT, _, hT_iso⟩ := exists_coordTensor_iso T
  have hcT : (∃ idx, cT idx ≠ 0) := (coordTensor_ne_zero_iff nT cT).mp (by
    intro h0; apply hT; obtain ⟨g, hg⟩ := hT_iso.1; rw [h0, map_zero] at hg; exact hg.symm)
  rw [price_eval_congr_iso Q_F hT_iso,
      price_eval_congr_iso (some (Q.restrictToF ι hιO hD hm)) hT_iso,
      hcoord nT cT hcT, Q.restrictToF_eval_coord ι hιO hD hm nT cT hcT]

end ValuedPrice

end SimpleOmega94.FrozenPinningCore

open SimpleOmega94 in
theorem solution :
    ∀ (F : Type) [Field F] (K : Type) [Field K]
      (ι : F →+* K)
      (ν : K → WithTop ℚ)
      (_hν_zero : ν 0 = ⊤)
      (_hν_eq_top : ∀ x : K, ν x = ⊤ ↔ x = 0)
      (_hν_mul : ∀ x y : K, ν (x * y) = ν x + ν y)
      (_hν_add : ∀ x y : K, min (ν x) (ν y) ≤ ν (x + y))
      (_hν_neg : ∀ x : K, ν (-x) = ν x)
      (tPow : ℚ → K)
      (_hν_tPow : ∀ q : ℚ, ν (tPow q) = ↑q)
      (_hιO : ∀ a : F, (0 : WithTop ℚ) ≤ ν (ι a))
      (D : ℝ) (_hD : 0 < D) {d : ℕ} (hd : 1 < d),
      let O : Set K := { x : K | (0 : WithTop ℚ) ≤ ν x }
      let kronCoord {k : ℕ} {n₁ n₂ : Fin k → ℕ}
          (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K) :
          (∀ s, Fin (n₁ s * n₂ s)) → K :=
        fun idx =>
          c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
          c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)
      let kronPowCoord {k : ℕ} {dims : Fin k → ℕ}
          (c : (∀ s, Fin (dims s)) → K) : ∀ m : ℕ, (∀ s, Fin (dims s ^ m)) → K :=
        Nat.rec (motive := fun m => (∀ s, Fin (dims s ^ m)) → K)
          (fun _ => 1) (fun _ ih => kronCoord ih c)
      let addCoord {k : ℕ} {n₁ n₂ : Fin k → ℕ}
          (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K) :
          (∀ s, Fin (n₁ s + n₂ s)) → K :=
        fun idx =>
          if h1 : ∀ s, (idx s).1 < n₁ s then
            c₁ (fun s => ⟨(idx s).1, h1 s⟩)
          else if h2 : ∀ s, n₁ s ≤ (idx s).1 then
            c₂ (fun s => ⟨(idx s).1 - n₁ s, Nat.sub_lt_left_of_lt_add (h2 s) (idx s).2⟩)
          else 0
      let diagCoord {k : ℕ} (q : ℕ) : (∀ _ : Fin k, Fin q) → K :=
        fun idx => if ∀ s t : Fin k, idx s = idx t then 1 else 0
      let closeCoord {d' m : ℕ} {dims : Fin (d' + m) → ℕ}
          (c : (∀ s : Fin (d' + m), Fin (dims s)) → K)
          (ξ : ∀ r : Fin m, Fin (dims (Fin.natAdd d' r)) → K) :
          (∀ i : Fin d', Fin (dims (Fin.castAdd m i))) → K :=
        fun idx_d =>
          ∑ idx_m : (∀ r : Fin m, Fin (dims (Fin.natAdd d' r))),
            c (Fin.addCases (motive := fun s => Fin (dims s)) idx_d idx_m) *
            ∏ r : Fin m, ξ r (idx_m r)
      let padRightDims {d' m : ℕ} (n : Fin d' → ℕ) : Fin (d' + m) → ℕ :=
        Fin.addCases n (fun _ => 1)
      let padRightEntry {d' m : ℕ} {n : Fin d' → ℕ} (c : (∀ s : Fin d', Fin (n s)) → K) :
          (∀ s : Fin (d' + m), Fin (padRightDims n s)) → K :=
        fun idx => c (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd m i)))
      let padMidDims {d' a b : ℕ} (n : Fin (d' + b) → ℕ) : Fin (d' + a + b) → ℕ :=
        Fin.addCases (Fin.addCases (fun i => n (Fin.castAdd b i)) (fun _ => 1))
          (fun j => n (Fin.natAdd d' j))
      let padMidEntry {d' a b : ℕ} {n : Fin (d' + b) → ℕ} (c : (∀ s : Fin (d' + b), Fin (n s)) → K) :
          (∀ s : Fin (d' + a + b), Fin (padMidDims (a := a) n s)) → K :=
        fun idx =>
          c (Fin.addCases (motive := fun s => Fin (n s))
            (fun i => Fin.cast ((Fin.addCases_left (Fin.castAdd a i)).trans (Fin.addCases_left i))
              (idx (Fin.castAdd b (Fin.castAdd a i))))
            (fun j => Fin.cast (Fin.addCases_right j) (idx (Fin.natAdd (d' + a) j))))
      let IsValPrice {k : ℕ} (q : ∀ (n : Fin k → ℕ), ((∀ s : Fin k, Fin (n s)) → K) → ℝ) : Prop :=
        (∀ (n₁ n₂ : Fin k → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) →
          (∃ M : ∀ s : Fin k, Fin (n₁ s) → Fin (n₂ s) → K,
            (∀ s i j, M s i j ∈ O) ∧
            ∀ idx₁, c₁ idx₁ = ∑ idx₂, c₂ idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)) →
          q n₁ c₁ ≤ q n₂ c₂) ∧
        (∀ (n₁ n₂ : Fin k → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
          q (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) = q n₁ c₁ + q n₂ c₂) ∧
        (∀ (n₁ n₂ : Fin k → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
          q (fun s => n₁ s + n₂ s) (addCoord c₁ c₂) =
            D * Real.log (Real.exp (q n₁ c₁ / D) + Real.exp (q n₂ c₂ / D))) ∧
        (∀ r : ℕ, 0 < r → q (fun _ => r) (diagCoord r) = D * Real.log (r : ℝ)) ∧
        (∀ (a : K) (r : ℚ), ν a = ↑r →
          ∀ (n : Fin k → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
          q n (fun idx => a * c idx) = q n c - (r : ℝ))
      let ExtendsVal {d' m : ℕ}
          (p₀ : ∀ (n : Fin d' → ℕ), ((∀ s : Fin d', Fin (n s)) → K) → ℝ)
          (q : ∀ (n : Fin (d' + m) → ℕ), ((∀ s : Fin (d' + m), Fin (n s)) → K) → ℝ) : Prop :=
        ∀ (n : Fin d' → ℕ) (c : (∀ s : Fin d', Fin (n s)) → K),
          (∃ idx, c idx ≠ 0) → q (padRightDims n) (padRightEntry c) = p₀ n c
      let betaVal {d' m : ℕ}
          (p₀ : ∀ (n : Fin d' → ℕ), ((∀ s : Fin d', Fin (n s)) → K) → ℝ)
          (dims : Fin (d' + m) → ℕ) (c : (∀ s : Fin (d' + m), Fin (dims s)) → K) : ℝ :=
        sSup { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
          (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d' j) ^ n_pow) → K),
          (∀ j i, ξ j i ∈ O) ∧
          (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
          r = p₀ (fun i => dims (Fin.castAdd m i) ^ n_pow)
                (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }
      ∀ (_hBusProp :
          (∀ {d' : ℕ} (hd' : 1 < d') (P : Price F d' hd')
              (a b z z' : Fin d') (t : ℝ),
            0 ≤ t → t ≤ 1 →
            P.dist a z = t * P.dist a b →
            P.dist z b = (1 - t) * P.dist a b →
            P.dist a z' = t * P.dist a b →
            P.dist z' b = (1 - t) * P.dist a b →
            P.dist z z' = 0) ∧
          (∀ {d' k : ℕ} (hd' : 1 < d')
              (w : Fin k → ℝ) (H₀ : Price F (d' + 1) (by omega))
              (H_e : Fin k → Price F (d' + 1) (by omega)),
            (∀ e : Fin k, 0 ≤ w e) →
            (∀ X : MME.TensorObj F d', X.t ≠ 0 →
              H₀.eval (relabelObj F (Fin.castAdd 1) X) ≤
                ∑ e : Fin k, w e * (H_e e).eval (relabelObj F (Fin.castAdd 1) X)) →
            (∃ a b : Fin d',
              let a' : Fin (d' + 1) := Fin.castAdd 1 a
              let b' : Fin (d' + 1) := Fin.castAdd 1 b
              let y : Fin (d' + 1) := Fin.last d'
              H₀.dist a' y + H₀.dist y b' = H₀.dist a' b' ∧
              (∑ e : Fin k, w e * (H_e e).dist a' y) ≤ H₀.dist a' y ∧
              (∑ e : Fin k, w e * (H_e e).dist y b') ≤ H₀.dist y b') →
            ∀ T : MME.TensorObj F (d' + 1), T.t ≠ 0 →
              H₀.eval T ≤ ∑ e : Fin k, w e * (H_e e).eval T) ∧
          (∀ {d' m : ℕ} (hd' : 1 < d') (P : Price F d' hd')
              (a b z : Fin m → Fin d') (t : Fin m → ℝ) (μ : (Fin m → Bool) → ℝ),
            (∀ r : Fin m, 0 ≤ t r ∧ t r ≤ 1) →
            (∀ r : Fin m, P.dist (a r) (z r) = t r * P.dist (a r) (b r) ∧
              P.dist (z r) (b r) = (1 - t r) * P.dist (a r) (b r)) →
            (∀ x : Fin m → Bool, 0 ≤ μ x) →
            (∑ x : Fin m → Bool, μ x) = 1 →
            (∀ r : Fin m,
              (∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x r = true), μ x) = t r) →
            ∀ T : MME.TensorObj F m, T.t ≠ 0 →
              P.eval (relabelObj F z T) ≤
                ∑ x : Fin m → Bool,
                  μ x * P.eval (relabelObj F (fun r => if x r then b r else a r) T)) ∧
          (∀ (X : SpectralSpace F) (a b a' b' : X.carrier) (t : ℝ),
            0 ≤ t → t ≤ 1 →
            dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b') ∧
          (∀ (S₀ : Type)
              (P : ∀ {d' : ℕ} (hd' : 1 < d'), (Fin d' → S₀) → Price F d' hd'),
            (∀ {d₁ d₂ : ℕ} (hd₁ : 1 < d₁) (hd₂ : 1 < d₂) (f : Fin d₁ → Fin d₂)
                (x : Fin d₂ → S₀) (T : MME.TensorObj F d₁),
              T.t ≠ 0 → (P hd₁ (x ∘ f)).eval T = (P hd₂ x).eval (relabelObj F f T)) →
            ∃ (X : SpectralSpace F) (ι₀ : S₀ → X.carrier),
              ∀ {d' : ℕ} (hd' : 1 < d') (x : Fin d' → S₀) (T : MME.TensorObj F d'),
                T.t ≠ 0 → (X.price hd' (ι₀ ∘ x)).eval T = (P hd' x).eval T) ∧
          (∀ {d' : ℕ} (hd' : 1 < d') (P : Price F d' hd'),
            ∃ (X : SpectralSpace F) (ι₀ : Fin d' → X.carrier),
              (∀ T : MME.TensorObj F d', T.t ≠ 0 → (X.price hd' ι₀).eval T = P.eval T) ∧
              (∀ i j : Fin d', dist (ι₀ i) (ι₀ j) = P.dist i j)))
        (_hValExt :
          ∀ {d₀ : ℕ}, 0 < d₀ →
            ∀ (p₀ : ∀ (n : Fin d₀ → ℕ), ((∀ s : Fin d₀, Fin (n s)) → K) → ℝ),
              IsValPrice p₀ →
              (∀ (m : ℕ) (dims : Fin (d₀ + m) → ℕ) (c : (∀ s, Fin (dims s)) → K),
                (∃ idx, c idx ≠ 0) →
                ∃ q : ∀ (n : Fin (d₀ + m) → ℕ), ((∀ s : Fin (d₀ + m), Fin (n s)) → K) → ℝ,
                  IsValPrice q ∧ ExtendsVal p₀ q ∧ q dims c = betaVal p₀ dims c) ∧
              (∀ (m k : ℕ) (w : Fin k → ℝ)
                  (q_e : Fin k → ∀ (n : Fin (d₀ + m) → ℕ), ((∀ s : Fin (d₀ + m), Fin (n s)) → K) → ℝ),
                (∀ e : Fin k, 0 ≤ w e) →
                (∀ e : Fin k, IsValPrice (q_e e)) →
                (∀ (n : Fin d₀ → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
                  p₀ n c ≤ ∑ e : Fin k, w e * q_e e (padRightDims n) (padRightEntry c)) →
                ∃ q : ∀ (n : Fin (d₀ + m) → ℕ), ((∀ s : Fin (d₀ + m), Fin (n s)) → K) → ℝ,
                  IsValPrice q ∧ ExtendsVal p₀ q ∧
                  ∀ (n : Fin (d₀ + m) → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
                    q n c ≤ ∑ e : Fin k, w e * q_e e n c) ∧
              (∀ (a b : ℕ)
                  (q₁ : ∀ (n : Fin (d₀ + a) → ℕ), ((∀ s : Fin (d₀ + a), Fin (n s)) → K) → ℝ)
                  (q₂ : ∀ (n : Fin (d₀ + b) → ℕ), ((∀ s : Fin (d₀ + b), Fin (n s)) → K) → ℝ),
                IsValPrice q₁ → IsValPrice q₂ → ExtendsVal p₀ q₁ → ExtendsVal p₀ q₂ →
                ∃ q : ∀ (n : Fin (d₀ + a + b) → ℕ), ((∀ s : Fin (d₀ + a + b), Fin (n s)) → K) → ℝ,
                  IsValPrice q ∧ ExtendsVal q₁ q ∧
                  ∀ (n : Fin (d₀ + b) → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
                    q (padMidDims (a := a) n) (padMidEntry (a := a) c) ≤ q₂ n c))
        (p : ∀ (n : Fin d → ℕ), ((∀ s : Fin d, Fin (n s)) → K) → ℝ),
        IsValPrice p →
        let cD : ℝ := (Real.log 2) ^ 2 / (40 * D)
        let padSiteDims {r : ℕ} (k : Fin r) (n : Fin (d + 1) → ℕ) : Fin (d + r) → ℕ :=
          Fin.addCases (fun i => n (Fin.castAdd 1 i)) (fun j => if j = k then n (Fin.last d) else 1)
        let padSiteEntry {r : ℕ} (k : Fin r) {n : Fin (d + 1) → ℕ}
            (c : (∀ s : Fin (d + 1), Fin (n s)) → K) :
            (∀ s : Fin (d + r), Fin (padSiteDims k n s)) → K :=
          fun idx =>
            c (Fin.lastCases (motive := fun s => Fin (n s))
              (Fin.cast ((Fin.addCases_right k).trans (if_pos rfl)) (idx (Fin.natAdd d k)))
              (fun i => Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))))
        let eoyDims (o : Fin d) : Fin (d + 1) → ℕ :=
          fun s => 1 + (if s = Fin.castAdd 1 o ∨ s = Fin.last d then 2 else 1)
        let eoyCoord (o : Fin d) : (∀ s : Fin (d + 1), Fin (eoyDims o s)) → K :=
          addCoord (k := d + 1) (n₁ := fun _ => 1)
            (n₂ := fun s => if s = Fin.castAdd 1 o ∨ s = Fin.last d then 2 else 1)
            (fun _ => (1 : K))
            (fun idx => if (idx (Fin.castAdd 1 o)).1 = (idx (Fin.last d)).1 then 1 else 0)
        -- (1) Pinning inequality on `d + 2` sites
        (∀ (q : ∀ (n : Fin (d + 2) → ℕ), ((∀ s : Fin (d + 2), Fin (n s)) → K) → ℝ),
          IsValPrice q → ExtendsVal p q →
          ∀ (o : Fin d) (n_U : Fin (d + 1) → ℕ) (U : (∀ s : Fin (d + 1), Fin (n_U s)) → K),
            (∃ idx, U idx ≠ 0) →
            let n_V : Fin (d + 1) → ℕ := fun s => n_U s * eoyDims o s
            let V : (∀ s : Fin (d + 1), Fin (n_V s)) → K := kronCoord U (eoyCoord o)
            let edge01Dims : Fin (d + 2) → ℕ :=
              fun s => if s = Fin.natAdd d (0 : Fin 2) ∨ s = Fin.natAdd d (1 : Fin 2) then 2 else 1
            let edge01Coord : (∀ s : Fin (d + 2), Fin (edge01Dims s)) → K :=
              fun idx => if (idx (Fin.natAdd d (0 : Fin 2))).1 = (idx (Fin.natAdd d (1 : Fin 2))).1 then 1 else 0
            betaVal p n_V V ≤
              (1 / 2) * q (padSiteDims (r := 2) 0 n_V) (padSiteEntry (r := 2) 0 V) +
              (1 / 2) * q (padSiteDims (r := 2) 1 n_V) (padSiteEntry (r := 2) 1 V) -
              cD * (q edge01Dims edge01Coord / Real.log 2) ^ 2) ∧
        -- (2) Simultaneous minimizer on `d + r` sites
        (∀ (r : ℕ) (n_V : Fin r → Fin (d + 1) → ℕ)
            (V_fam : ∀ k : Fin r, (∀ s : Fin (d + 1), Fin (n_V k s)) → K),
          (∀ k, ∃ idx, V_fam k idx ≠ 0) →
          ∃ q : ∀ (n : Fin (d + r) → ℕ), ((∀ s : Fin (d + r), Fin (n s)) → K) → ℝ,
            IsValPrice q ∧ ExtendsVal p q ∧
            ∀ k : Fin r, q (padSiteDims k (n_V k)) (padSiteEntry k (V_fam k)) = betaVal p (n_V k) (V_fam k)) ∧
        -- (3) `C_T / n` estimate for a simultaneous minimizer
        (∀ (r : ℕ) (o : Fin d) (n_U : Fin (d + 1) → ℕ)
            (U_fam : Fin r → ((∀ s : Fin (d + 1), Fin (n_U s)) → K)),
          (∀ k, ∃ idx, U_fam k idx ≠ 0) →
          let n_V : Fin (d + 1) → ℕ := fun s => n_U s * eoyDims o s
          let V_fam : Fin r → ((∀ s : Fin (d + 1), Fin (n_V s)) → K) := fun k => kronCoord (U_fam k) (eoyCoord o)
          let decodePow {m : ℕ} : ∀ t : ℕ, Fin (m ^ t) → Fin t → Fin m :=
            Nat.rec (motive := fun t => Fin (m ^ t) → Fin t → Fin m)
              (fun _ i => Fin.elim0 i)
              (fun _ ih idx => Fin.snoc (ih (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2)
          let starDims : Fin (d + r) → ℕ :=
            Fin.addCases (fun i => n_V (Fin.castAdd 1 i) ^ r) (fun _ => n_V (Fin.last d))
          let starEnt : (∀ s : Fin (d + r), Fin (starDims s)) → K :=
            fun idx =>
              ∏ k : Fin r,
                V_fam k (Fin.lastCases (motive := fun s => Fin (n_V s))
                  (Fin.cast (Fin.addCases_right k) (idx (Fin.natAdd d k)))
                  (fun i => decodePow r (Fin.cast (Fin.addCases_left i) (idx (Fin.castAdd r i))) k))
          ∀ (q : ∀ (n : Fin (d + r) → ℕ), ((∀ s : Fin (d + r), Fin (n s)) → K) → ℝ),
            IsValPrice q → ExtendsVal p q →
            (∀ k : Fin r, q (padSiteDims k n_V) (padSiteEntry k (V_fam k)) = betaVal p n_V (V_fam k)) →
            ∀ (n_T : Fin (d + r) → ℕ) (T : (∀ s : Fin (d + r), Fin (n_T s)) → K),
              (∃ idx, T idx ≠ 0) →
              ∀ (n : ℕ), 0 < n →
                let C_T : ℝ := (∑ k : Fin r, (Real.log (n_T (Fin.natAdd d k) : ℝ)) ^ 2) / (8 * cD)
                let WT_dims : Fin (d + r) → ℕ := fun s => starDims s ^ n * n_T s
                let WT_ent : (∀ s : Fin (d + r), Fin (WT_dims s)) → K :=
                  kronCoord (kronPowCoord starEnt n) T
                q n_T T - C_T / (n : ℝ) ≤
                  betaVal p WT_dims WT_ent - (n : ℝ) * ∑ k : Fin r, betaVal p n_V (V_fam k) ∧
                betaVal p WT_dims WT_ent - (n : ℝ) * ∑ k : Fin r, betaVal p n_V (V_fam k) ≤
                  q n_T T) ∧
        -- (4) Compatibility of simultaneous minimizers on `F`-tensors along `f : Fin r → Fin r'`
        (∀ {r r' : ℕ} (hr : 1 < r) (f : Fin r → Fin r') (o : Fin d)
            (n_U : Fin (d + 1) → ℕ) (U_fam : Fin r' → ((∀ s : Fin (d + 1), Fin (n_U s)) → K)),
          (∀ j, ∃ idx, U_fam j idx ≠ 0) →
          let n_V : Fin (d + 1) → ℕ := fun s => n_U s * eoyDims o s
          let V_fam : Fin r' → ((∀ s : Fin (d + 1), Fin (n_V s)) → K) := fun j => kronCoord (U_fam j) (eoyCoord o)
          ∀ (q : ∀ (n : Fin (d + r) → ℕ), ((∀ s : Fin (d + r), Fin (n s)) → K) → ℝ)
            (q' : ∀ (n : Fin (d + r') → ℕ), ((∀ s : Fin (d + r'), Fin (n s)) → K) → ℝ),
            IsValPrice q → ExtendsVal p q →
            (∀ k : Fin r, q (padSiteDims k n_V) (padSiteEntry k (V_fam (f k))) = betaVal p n_V (V_fam (f k))) →
            IsValPrice q' → ExtendsVal p q' →
            (∀ j : Fin r', q' (padSiteDims j n_V) (padSiteEntry j (V_fam j)) = betaVal p n_V (V_fam j)) →
            ∀ (Q_F : Price F (d + r) (by omega)) (Q'_F : Price F (d + r') (by omega)),
              (∀ (n : Fin (d + r) → ℕ) (c : (∀ s, Fin (n s)) → F), (∃ idx, c idx ≠ 0) →
                Q_F.eval (coordTensor F n c) = q n (fun idx => ι (c idx))) →
              (∀ (n : Fin (d + r') → ℕ) (c : (∀ s, Fin (n s)) → F), (∃ idx, c idx ≠ 0) →
                Q'_F.eval (coordTensor F n c) = q' n (fun idx => ι (c idx))) →
              ∀ (T : MME.TensorObj F r), T.t ≠ 0 →
                Q_F.eval (relabelObj F (Fin.natAdd d) T) =
                  Q'_F.eval (relabelObj F (Fin.natAdd d ∘ f) T)) := by

  intro F _ K _ ι ν hν_zero hν_eq_top hν_mul hν_add hν_neg tPow hν_tPow hιO D hD d hd
    O kronCoord kronPowCoord addCoord diagCoord closeCoord
    padRightDims padRightEntry padMidDims padMidEntry
    IsValPrice ExtendsVal betaVal hBusProp hValExt p hp
    cD padSiteDims padSiteEntry eoyDims eoyCoord
  let V : SimpleOmega94.FrozenPinningCore.VField K :=
    ⟨ν, tPow, hν_zero, hν_eq_top, hν_mul, hν_add, hν_neg, hν_tPow⟩
  let toVP {k : ℕ} (q : ∀ (n : Fin k → ℕ), ((∀ s : Fin k, Fin (n s)) → K) → ℝ)
      (hq : IsValPrice q) : SimpleOmega94.FrozenPinningCore.ValuedPrice V D k :=
    { val := fun X => q X.dims X.entry
      mono := fun hX hR => hq.1 _ _ _ _ hX hR
      kron_add := fun hX hY => hq.2.1 _ _ _ _ hX hY
      direct_add := fun hX hY => hq.2.2.1 _ _ _ _ hX hY
      diag_val := fun r hr => hq.2.2.2.1 r hr
      smul_val := fun a r hr {_} hX => hq.2.2.2.2 a r hr _ _ hX }
  have fromVP : ∀ {k : ℕ} (Q : SimpleOmega94.FrozenPinningCore.ValuedPrice V D k),
      IsValPrice (fun n e => Q.val ⟨n, e⟩) := fun Q =>
    ⟨fun _ _ _ _ hX hR => Q.mono hX hR,
     fun n₁ n₂ c₁ c₂ hX hY => Q.kron_add (X := ⟨n₁, c₁⟩) (Y := ⟨n₂, c₂⟩) hX hY,
     fun n₁ n₂ c₁ c₂ hX hY => Q.direct_add (X := ⟨n₁, c₁⟩) (Y := ⟨n₂, c₂⟩) hX hY,
     fun r hr => Q.diag_val r hr,
     fun a r hr n c hX => Q.smul_val a r hr (X := ⟨n, c⟩) hX⟩
  have hpadR_eq : ∀ {d' m : ℕ} (Q : SimpleOmega94.FrozenPinningCore.ValuedPrice V D (d' + m))
      (X : SimpleOmega94.FrozenPinningCore.CoordObj K d'), X.NeZero →
      Q.val ⟨padRightDims X.dims, padRightEntry X.entry⟩ =
      Q.val (SimpleOmega94.FrozenPinningCore.CoordObj.relabel (Fin.castAdd m) X) := fun {d' m} Q X hX => by
    have ho := SimpleOmega94.FrozenPinningCore.ValuedPrice.oIso_relabel_castAdd_padRight (V := V) (m := m) X
    have hne : (⟨padRightDims X.dims, padRightEntry X.entry⟩ :
        SimpleOmega94.FrozenPinningCore.CoordObj K (d' + m)).NeZero :=
      SimpleOmega94.FrozenPinningCore.ValuedPrice.neZero_of_oRestrict (V := V)
        (SimpleOmega94.FrozenPinningCore.CoordObj.relabel_neZero (Fin.castAdd m) hX) ho.1
    exact (Q.val_congr_oIso (SimpleOmega94.FrozenPinningCore.CoordObj.relabel_neZero (Fin.castAdd m) hX) hne ho).symm
  have hpadM_eq : ∀ {d' a b : ℕ} (Q : SimpleOmega94.FrozenPinningCore.ValuedPrice V D (d' + a + b))
      (X : SimpleOmega94.FrozenPinningCore.CoordObj K (d' + b)), X.NeZero →
      let f2 : Fin (d' + b) → Fin (d' + a + b) :=
        Fin.addCases (fun i => Fin.castAdd b (Fin.castAdd a i)) (fun j => Fin.natAdd (d' + a) j)
      Q.val ⟨padMidDims (a := a) X.dims, padMidEntry (a := a) X.entry⟩ =
      Q.val (SimpleOmega94.FrozenPinningCore.CoordObj.relabel f2 X) := fun {d' a b} Q X hX => by
    have ho := SimpleOmega94.FrozenPinningCore.ValuedPrice.oIso_relabel_f2_padMid (V := V) (a := a) X
    have hne := SimpleOmega94.FrozenPinningCore.ValuedPrice.neZero_of_oRestrict (V := V)
      (SimpleOmega94.FrozenPinningCore.CoordObj.relabel_neZero _ hX) ho.1
    exact (Q.val_congr_oIso (SimpleOmega94.FrozenPinningCore.CoordObj.relabel_neZero _ hX) hne ho).symm
  have hpadS_eq : ∀ {r : ℕ} (Q : SimpleOmega94.FrozenPinningCore.ValuedPrice V D (d + r))
      (k : Fin r) (X : SimpleOmega94.FrozenPinningCore.CoordObj K (d + 1)), X.NeZero →
      Q.val ⟨padSiteDims k X.dims, padSiteEntry k X.entry⟩ =
      Q.val (SimpleOmega94.FrozenPinningCore.CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) X) :=
      fun {r} Q k X hX => by
    have ho := SimpleOmega94.FrozenPinningCore.ValuedPrice.oIso_relabel_snoc_padSite (V := V) k X
    have hne := SimpleOmega94.FrozenPinningCore.ValuedPrice.neZero_of_oRestrict (V := V)
      (SimpleOmega94.FrozenPinningCore.CoordObj.relabel_neZero _ hX) ho.1
    exact (Q.val_congr_oIso (SimpleOmega94.FrozenPinningCore.CoordObj.relabel_neZero _ hX) hne ho).symm
  have hVO : SimpleOmega94.FrozenPinningCore.ValExtOracle V D := {
    attain := fun {d₀} P _ hd₀ {m} T₀ hT₀ => by
      obtain ⟨q, hq, hExt, hAtt⟩ := (hValExt hd₀ (fun n e => P.val ⟨n, e⟩) (fromVP P)).1 m T₀.dims T₀.entry hT₀
      refine ⟨toVP q hq, fun X hX => ?_, hAtt⟩
      rw [← hpadR_eq (toVP q hq) X hX]; exact hExt X.dims X.entry hX
    convex_comb := fun {d₀} P _ hd₀ {m k} w P_e hw hdom => by
      obtain ⟨q, hq, hExt, hle⟩ := (hValExt hd₀ (fun n e => P.val ⟨n, e⟩) (fromVP P)).2.1 m k w
        (fun e n c => (P_e e).val ⟨n, c⟩) hw (fun e => fromVP (P_e e)) (fun n c hc => by
          have h1 := hdom ⟨n, c⟩ hc
          refine le_trans h1 (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
          congr 1; exact (hpadR_eq (P_e e) ⟨n, c⟩ hc).symm)
      refine ⟨toVP q hq, fun X hX => ?_, fun X hX => hle X.dims X.entry hX⟩
      rw [← hpadR_eq (toVP q hq) X hX]; exact hExt X.dims X.entry hX
    amalg := fun {d₀} P _ hd₀ {a b} P1 P2 h1 h2 => by
      have hE1 : ExtendsVal (fun n e => P.val ⟨n, e⟩) (fun n e => P1.val ⟨n, e⟩) := fun n c hc => by
        dsimp only; rw [hpadR_eq P1 ⟨n, c⟩ hc]; exact h1 ⟨n, c⟩ hc
      have hE2 : ExtendsVal (fun n e => P.val ⟨n, e⟩) (fun n e => P2.val ⟨n, e⟩) := fun n c hc => by
        dsimp only; rw [hpadR_eq P2 ⟨n, c⟩ hc]; exact h2 ⟨n, c⟩ hc
      obtain ⟨q, hq, hExt1, hle2⟩ := (hValExt hd₀ (fun n e => P.val ⟨n, e⟩) (fromVP P)).2.2 a b
        (fun n e => P1.val ⟨n, e⟩) (fun n e => P2.val ⟨n, e⟩) (fromVP P1) (fromVP P2) hE1 hE2
      refine ⟨toVP q hq, fun X hX => ?_, fun X hX => ?_⟩
      · rw [← hpadR_eq (toVP q hq) X hX]; exact hExt1 X.dims X.entry hX
      · rw [← hpadM_eq (toVP q hq) X hX]; exact hle2 X.dims X.entry hX }
  have hιO' : ∀ a : F, ι a ∈ V.O := fun a => hιO a
  let P : SimpleOmega94.FrozenPinningCore.ValuedPrice V D d := toVP p hp
  have heoy_eq : ∀ o : Fin d,
      (⟨eoyDims o, eoyCoord o⟩ : SimpleOmega94.FrozenPinningCore.CoordObj K (d + 1)) =
        SimpleOmega94.FrozenPinningCore.CoordObj.add SimpleOmega94.FrozenPinningCore.CoordObj.one
          (SimpleOmega94.FrozenPinningCore.CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2) := fun o => by
    have hne_ol : Fin.castAdd 1 o ≠ Fin.last d := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    rw [SimpleOmega94.FrozenPinningCore.CoordObj.edge, if_neg hne_ol]
  have heoy_ne : ∀ o : Fin d,
      (⟨eoyDims o, eoyCoord o⟩ : SimpleOmega94.FrozenPinningCore.CoordObj K (d + 1)).NeZero := fun o => by
    rw [heoy_eq o]
    exact SimpleOmega94.FrozenPinningCore.ValuedPrice.add_neZero_left ⟨fun _ => 0, one_ne_zero⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Pinning inequality on `d + 2` sites
    intro q hq hExt o n_U U hU n_V V_ent edge01Dims edge01Coord
    let Q := toVP q hq
    have hQ_ext : P.Extends Q := fun X hX => by rw [← hpadR_eq Q X hX]; exact hExt X.dims X.entry hX
    have hpin := SimpleOmega94.FrozenPinningCore.ValuedPrice.valued_pinning_ineq ι hιO' hD hd hBusProp
      P (by omega : 1 < d + 2) Q (Fin.castAdd 2) (Fin.castAdd_injective d 2) hQ_ext o ⟨n_U, U⟩ hU
      (Fin.natAdd d (0 : Fin 2)) (Fin.natAdd d (1 : Fin 2))
    have hV_eq : (⟨n_V, V_ent⟩ : SimpleOmega94.FrozenPinningCore.CoordObj K (d + 1)) =
        SimpleOmega94.FrozenPinningCore.CoordObj.kron ⟨n_U, U⟩
          (SimpleOmega94.FrozenPinningCore.CoordObj.add SimpleOmega94.FrozenPinningCore.CoordObj.one
            (SimpleOmega94.FrozenPinningCore.CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2)) := by
      rw [← heoy_eq o]
    have hV_ne : (⟨n_V, V_ent⟩ : SimpleOmega94.FrozenPinningCore.CoordObj K (d + 1)).NeZero :=
      SimpleOmega94.FrozenPinningCore.ValuedPrice.kron_neZero (X := ⟨n_U, U⟩) (Y := ⟨eoyDims o, eoyCoord o⟩) hU (heoy_ne o)
    have h0 := hpadS_eq Q (0 : Fin 2) ⟨n_V, V_ent⟩ hV_ne
    have h1 := hpadS_eq Q (1 : Fin 2) ⟨n_V, V_ent⟩ hV_ne
    have hedge01_eq : (⟨edge01Dims, edge01Coord⟩ : SimpleOmega94.FrozenPinningCore.CoordObj K (d + 2)) =
        SimpleOmega94.FrozenPinningCore.CoordObj.edge (Fin.natAdd d (0 : Fin 2)) (Fin.natAdd d (1 : Fin 2)) 2 := by
      have hne01 : Fin.natAdd d (0 : Fin 2) ≠ Fin.natAdd d (1 : Fin 2) := fun h => by
        have := congrArg Fin.val h; simp at this
      rw [SimpleOmega94.FrozenPinningCore.CoordObj.edge, if_neg hne01]
    have hdist_eq : Price.dist (some (Q.restrictToF ι hιO' hD (by omega)))
          (Fin.natAdd d (0 : Fin 2)) (Fin.natAdd d (1 : Fin 2)) =
        q edge01Dims edge01Coord / Real.log 2 := by
      have hedge := Q.val_edge_eq_dist ι hιO' hD (by omega)
        (Fin.natAdd d (0 : Fin 2)) (Fin.natAdd d (1 : Fin 2)) (by omega : 0 < 2)
      have hlog2 : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      rw [← hedge01_eq] at hedge
      have hval : Q.val ⟨edge01Dims, edge01Coord⟩ = q edge01Dims edge01Coord := rfl
      rw [hval] at hedge
      exact (eq_div_iff hlog2).mpr hedge.symm
    dsimp only [] at hpin
    rw [← hV_eq, ← h0, ← h1, hdist_eq] at hpin
    exact hpin
  · -- (2) Simultaneous minimizer on `d + r` sites
    intro r n_V V_fam hV
    obtain ⟨Q, hQ_ext, hQ_min⟩ := P.exists_sim_minimizer hD (by omega) r
      (fun k => ⟨n_V k, V_fam k⟩) hV
    refine ⟨fun n c => Q.val ⟨n, c⟩, fromVP Q, fun n c hc => ?_, fun k => ?_⟩
    · dsimp only; rw [hpadR_eq Q ⟨n, c⟩ hc]; exact hQ_ext ⟨n, c⟩ hc
    · dsimp only; rw [hpadS_eq Q k ⟨n_V k, V_fam k⟩ (hV k)]; exact hQ_min k
  · -- (3) `C_T / n` estimate
    intro r o n_U U_fam hU n_V V_fam decodePow starDims starEnt q hq hExt hmin n_T T hT n hn C_T WT_dims WT_ent
    let Q := toVP q hq
    have hQ_ext : P.Extends Q := fun X hX => by rw [← hpadR_eq Q X hX]; exact hExt X.dims X.entry hX
    have hV_eq : ∀ k : Fin r, (⟨n_V, V_fam k⟩ : SimpleOmega94.FrozenPinningCore.CoordObj K (d + 1)) =
        SimpleOmega94.FrozenPinningCore.CoordObj.kron ⟨n_U, U_fam k⟩
          (SimpleOmega94.FrozenPinningCore.CoordObj.add SimpleOmega94.FrozenPinningCore.CoordObj.one
            (SimpleOmega94.FrozenPinningCore.CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2)) := fun k => by
      rw [← heoy_eq o]
    have hV_ne : ∀ k : Fin r, (⟨n_V, V_fam k⟩ : SimpleOmega94.FrozenPinningCore.CoordObj K (d + 1)).NeZero :=
      fun k => SimpleOmega94.FrozenPinningCore.ValuedPrice.kron_neZero (X := ⟨n_U, U_fam k⟩) (Y := ⟨eoyDims o, eoyCoord o⟩) (hU k) (heoy_ne o)
    have hQ_min : ∀ k : Fin r,
        let V_k := SimpleOmega94.FrozenPinningCore.CoordObj.kron ⟨n_U, U_fam k⟩
          (SimpleOmega94.FrozenPinningCore.CoordObj.add SimpleOmega94.FrozenPinningCore.CoordObj.one
            (SimpleOmega94.FrozenPinningCore.CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2))
        Q.val (SimpleOmega94.FrozenPinningCore.CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) V_k) =
          P.betaVal V_k := fun k => by
      dsimp only []; rw [← hV_eq k, ← hpadS_eq Q k ⟨n_V, V_fam k⟩ (hV_ne k)]; exact hmin k
    have hct := SimpleOmega94.FrozenPinningCore.ValuedPrice.valued_pinning_CT_over_n ι hιO' hD hd hBusProp
      P o (fun k => ⟨n_U, U_fam k⟩) hU Q hQ_ext hQ_min ⟨n_T, T⟩ hT n hn
    obtain ⟨eW, heW⟩ := SimpleOmega94.FrozenPinningCore.ValuedPrice.modeEquiv_kronFold_starProd (K := K) V_fam
    have heW' : ∀ idx, (SimpleOmega94.FrozenPinningCore.CoordObj.kronFold r fun k =>
        SimpleOmega94.FrozenPinningCore.CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) ⟨n_V, V_fam k⟩).entry idx =
        (⟨starDims, starEnt⟩ : SimpleOmega94.FrozenPinningCore.CoordObj K (d + r)).entry (fun s => eW s (idx s)) := fun idx => by
      rw [heW idx]
      refine Finset.prod_congr rfl fun k _ => ?_
      congr 1; funext s
      refine Fin.lastCases (motive := fun s =>
          Fin.lastCases (motive := fun s => Fin (n_V s))
            (Fin.cast (Fin.addCases_right k) (eW (Fin.natAdd d k) (idx (Fin.natAdd d k))))
            (fun i => (SimpleOmega94.FrozenPinningCore.ValuedPrice.powEquiv (n_V (Fin.castAdd 1 i)) r)
              (Fin.cast (Fin.addCases_left i) (eW (Fin.castAdd r i) (idx (Fin.castAdd r i)))) k) s =
          Fin.lastCases (motive := fun s => Fin (n_V s))
            (Fin.cast (Fin.addCases_right k) (eW (Fin.natAdd d k) (idx (Fin.natAdd d k))))
            (fun i => decodePow r (Fin.cast (Fin.addCases_left i) (eW (Fin.castAdd r i) (idx (Fin.castAdd r i)))) k) s)
        (by rw [Fin.lastCases_last, Fin.lastCases_last])
        (fun i => by
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          exact congrFun (SimpleOmega94.FrozenPinningCore.ValuedPrice.powEquiv_toFun_eq_decodePow (n_V (Fin.castAdd 1 i)) r _) k) s
    let W_fold_obj : SimpleOmega94.FrozenPinningCore.CoordObj K (d + r) :=
      SimpleOmega94.FrozenPinningCore.CoordObj.kronFold r fun k =>
        SimpleOmega94.FrozenPinningCore.CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) ⟨n_V, V_fam k⟩
    obtain ⟨eWn, heWn⟩ := SimpleOmega94.FrozenPinningCore.ValuedPrice.modeEquiv_kronPow (K := K)
      (A := W_fold_obj) (B := ⟨starDims, starEnt⟩) eW heW' n
    obtain ⟨eWT, heWT⟩ := SimpleOmega94.FrozenPinningCore.ValuedPrice.modeEquiv_kron (K := K)
      (A₁ := SimpleOmega94.FrozenPinningCore.CoordObj.kronPow W_fold_obj n)
      (B₁ := SimpleOmega94.FrozenPinningCore.CoordObj.kronPow ⟨starDims, starEnt⟩ n)
      (A₂ := ⟨n_T, T⟩) (B₂ := ⟨n_T, T⟩) eWn heWn (fun _ => Equiv.refl _) (fun _ => rfl)
    have hbeta_eq := SimpleOmega94.FrozenPinningCore.ValuedPrice.betaVal_congr_modeEquiv P eWT heWT
    dsimp only [] at hct
    rw [← heoy_eq o] at hct
    change Q.val ⟨n_T, T⟩ - C_T / (n : ℝ) ≤
      P.betaVal (SimpleOmega94.FrozenPinningCore.CoordObj.kron
        (SimpleOmega94.FrozenPinningCore.CoordObj.kronPow W_fold_obj n) ⟨n_T, T⟩) -
        (n : ℝ) * ∑ k : Fin r, P.betaVal ⟨n_V, V_fam k⟩ ∧
      P.betaVal (SimpleOmega94.FrozenPinningCore.CoordObj.kron
        (SimpleOmega94.FrozenPinningCore.CoordObj.kronPow W_fold_obj n) ⟨n_T, T⟩) -
        (n : ℝ) * ∑ k : Fin r, P.betaVal ⟨n_V, V_fam k⟩ ≤
      Q.val ⟨n_T, T⟩ at hct
    rw [hbeta_eq] at hct
    exact hct
  · -- (4) Compatibility of simultaneous minimizers on `F`-tensors
    intro r r' hr f o n_U U_fam hU n_V V_fam q q' hq hExt hmin hq' hExt' hmin' Q_F Q'_F hQF hQ'F T hT
    let Q := toVP q hq
    let Q' := toVP q' hq'
    have hQ_ext : P.Extends Q := fun X hX => by rw [← hpadR_eq Q X hX]; exact hExt X.dims X.entry hX
    have hQ'_ext : P.Extends Q' := fun X hX => by rw [← hpadR_eq Q' X hX]; exact hExt' X.dims X.entry hX
    have hV_eq : ∀ j : Fin r', (⟨n_V, V_fam j⟩ : SimpleOmega94.FrozenPinningCore.CoordObj K (d + 1)) =
        SimpleOmega94.FrozenPinningCore.CoordObj.kron ⟨n_U, U_fam j⟩
          (SimpleOmega94.FrozenPinningCore.CoordObj.add SimpleOmega94.FrozenPinningCore.CoordObj.one
            (SimpleOmega94.FrozenPinningCore.CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2)) := fun j => by
      rw [← heoy_eq o]
    have hV_ne : ∀ j : Fin r', (⟨n_V, V_fam j⟩ : SimpleOmega94.FrozenPinningCore.CoordObj K (d + 1)).NeZero :=
      fun j => SimpleOmega94.FrozenPinningCore.ValuedPrice.kron_neZero (X := ⟨n_U, U_fam j⟩) (Y := ⟨eoyDims o, eoyCoord o⟩) (hU j) (heoy_ne o)
    have hQ_min : ∀ k : Fin r,
        let V_k := SimpleOmega94.FrozenPinningCore.CoordObj.kron ⟨n_U, U_fam (f k)⟩
          (SimpleOmega94.FrozenPinningCore.CoordObj.add SimpleOmega94.FrozenPinningCore.CoordObj.one
            (SimpleOmega94.FrozenPinningCore.CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2))
        Q.val (SimpleOmega94.FrozenPinningCore.CoordObj.relabel (Fin.snoc (Fin.castAdd r) (Fin.natAdd d k)) V_k) =
          P.betaVal V_k := fun k => by
      dsimp only []; rw [← hV_eq (f k), ← hpadS_eq Q k ⟨n_V, V_fam (f k)⟩ (hV_ne (f k))]; exact hmin k
    have hQ'_min : ∀ j : Fin r',
        let V_j := SimpleOmega94.FrozenPinningCore.CoordObj.kron ⟨n_U, U_fam j⟩
          (SimpleOmega94.FrozenPinningCore.CoordObj.add SimpleOmega94.FrozenPinningCore.CoordObj.one
            (SimpleOmega94.FrozenPinningCore.CoordObj.edge (Fin.castAdd 1 o) (Fin.last d) 2))
        Q'.val (SimpleOmega94.FrozenPinningCore.CoordObj.relabel (Fin.snoc (Fin.castAdd r') (Fin.natAdd d j)) V_j) =
          P.betaVal V_j := fun j => by
      dsimp only []; rw [← hV_eq j, ← hpadS_eq Q' j ⟨n_V, V_fam j⟩ (hV_ne j)]; exact hmin' j
    have hcompat := SimpleOmega94.FrozenPinningCore.ValuedPrice.valued_pinning_compat ι hιO' hD hd hBusProp
      P o hr f (fun j => ⟨n_U, U_fam j⟩) hU Q hQ_ext hQ_min Q' hQ'_ext hQ'_min T hT
    have hrel_ne : ∀ {m : ℕ} (g : Fin r → Fin m), (relabelObj F g T).t ≠ 0 := fun {m} g => by
      obtain ⟨nT, cT, _, hT_iso⟩ := SimpleOmega94.FrozenPinningCore.exists_coordTensor_iso T
      have hcT : (⟨nT, cT⟩ : SimpleOmega94.FrozenPinningCore.CoordObj F r).NeZero :=
        (SimpleOmega94.FrozenPinningCore.coordTensor_ne_zero_iff nT cT).mp (by
          intro h0; apply hT; obtain ⟨φ, hφ⟩ := hT_iso.1; rw [h0, map_zero] at hφ; exact hφ.symm)
      intro h0
      apply (SimpleOmega94.FrozenPinningCore.coordTensor_ne_zero_iff _ _).mpr
        (SimpleOmega94.FrozenPinningCore.CoordObj.relabel_neZero g hcT)
      have hmap : MME.TensorObj.Restrict (relabelObj F g (coordTensor F nT cT)) (relabelObj F g T) := by
        obtain ⟨φ, hφ⟩ := hT_iso.2
        let _ := T.acg; let _ := T.mod; let _ := (coordTensor F nT cT).acg; let _ := (coordTensor F nT cT).mod
        refine ⟨fun j => PiTensorProduct.map (fun i : { i : Fin r // g i = j } => φ i.1), ?_⟩
        show PiTensorProduct.map _ (PiTensorProduct.lift (relabelMultilinear F g T) T.t) =
          PiTensorProduct.lift (relabelMultilinear F g (coordTensor F nT cT)) (coordTensor F nT cT).t
        rw [← hφ]
        have heq_lin : (PiTensorProduct.map (fun j => PiTensorProduct.map (fun i : { i : Fin r // g i = j } => φ i.1))).comp
            (PiTensorProduct.lift (relabelMultilinear F g T)) =
          (PiTensorProduct.lift (relabelMultilinear F g (coordTensor F nT cT))).comp (PiTensorProduct.map φ) := by
          apply PiTensorProduct.ext; ext v
          simp [relabelMultilinear, PiTensorProduct.lift.tprod, PiTensorProduct.map_tprod]
        exact LinearMap.congr_fun heq_lin T.t
      obtain ⟨ψ, hψ⟩ := MME.TensorObj.Restrict.trans
        (SimpleOmega94.FrozenPinningCore.coordTensor_relabel_iso g ⟨nT, cT⟩).2 hmap
      rw [h0, map_zero] at hψ; exact hψ.symm
    rw [SimpleOmega94.FrozenPinningCore.ValuedPrice.price_eval_eq_restrictToF ι hιO' hD (by omega) Q Q_F hQF _ (hrel_ne _),
        SimpleOmega94.FrozenPinningCore.ValuedPrice.price_eval_eq_restrictToF ι hιO' hD (by omega) Q' Q'_F hQ'F _ (hrel_ne _)]
    exact hcompat
