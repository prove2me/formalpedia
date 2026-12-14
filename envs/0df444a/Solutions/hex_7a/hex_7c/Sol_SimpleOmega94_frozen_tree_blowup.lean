-- Prove2me | solution 1 for SimpleOmega94.frozen_tree_blowup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T19:04:09.885531+00:00
-- url     : https://prove2.me/submissions/62b66fa7-787c-4060-afcb-51dca1e46bd4

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Definitions.hex_f6.hex_7f.Def_mme_omega
import Theorems.hex_72.hex_84.Thm_SimpleOmega94_price_basics
import Theorems.hex_5b.hex_6a.Thm_SimpleOmega94_squared_midpoint_consequences
import Theorems.hex_78.hex_39.Thm_SimpleOmega94_spectral_space_squared_midpoint
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Rat.Defs
import Mathlib.Order.WithBot
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

open PiTensorProduct TensorProduct BigOperators Filter Topology
open scoped Classical

namespace SimpleOmega94.FrozenTreeBlowup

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


private lemma diagObj_t_ne_zero {K : Type} [Field K] {d : ℕ} (hd : 1 < d) {q : ℕ} (hq : 0 < q) :
    (MME.TensorObj.diagObj K d q).t ≠ 0 := by
  rw [← toQ_ne_zero_iff hd]
  intro h
  have h1q : (MME.TensorQ.tensorStrassen K d hd).le (1 : ℕ) (q : ℕ) :=
    ((MME.TensorQ.tensorStrassen K d hd).nat_order_embedding 1 q).mpr hq
  rw [Nat.cast_one] at h1q
  have hq0 : ((q : ℕ) : MME.TensorQ K d) = 0 := h
  rw [hq0] at h1q
  exact MME.StrassenPreorder.not_le_one_zero (MME.TensorQ.tensorStrassen K d hd) h1q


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



/-- Move-one-leg lemma: `relabel (swap a b) X ≤_O X ⊗ edge a b q`. -/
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

private lemma ν_eq_coe_of_ne_zero {a : K} (ha : a ≠ 0) : ∃ q : ℚ, V.ν a = ↑q := by
  have hne : V.ν a ≠ ⊤ := fun h => ha ((V.ν_eq_top_iff a).mp h)
  cases h : V.ν a with
  | top => exact absurd h hne
  | coe q => exact ⟨q, rfl⟩

end VField

namespace ValuedPrice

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

/-- Exact type of the `hProp4Star` hypothesis from `symmetric_four_star_propagation`. -/
private abbrev Prop4StarType (F : Type) [Field F] : Prop :=
  ∀ (X : SpectralSpace F)
    (hCoupled : ∀ {d m : ℕ} (hd : 1 < d) (hm : 1 < m) (x : Fin d → X.carrier)
        (a b z : Fin m → Fin d) (t : Fin m → ℝ),
      (∀ r, 0 ≤ t r ∧ t r ≤ 1) →
      (∀ r, dist (x (a r)) (x (z r)) = t r * dist (x (a r)) (x (b r)) ∧
            dist (x (z r)) (x (b r)) = (1 - t r) * dist (x (a r)) (x (b r))) →
      ∀ (μ : (Fin m → Bool) → ℝ),
        (∀ v, 0 ≤ μ v) → (∑ v, μ v = 1) →
        (∀ r, (∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => v r = true), μ v) = t r) →
        ∀ (T : MME.TensorObj F m), T.t ≠ 0 →
          (X.price hd x).eval (relabelObj F z T) ≤
            ∑ v : Fin m → Bool, μ v *
              (X.price hd x).eval (relabelObj F (fun r => if v r then b r else a r) T))
    (O : X.carrier) (ray : Fin 4 → ℝ → X.carrier),
    (∀ i : Fin 4, ray i 0 = O) →
    (∀ (i : Fin 4) (r : ℝ), 0 ≤ r → dist O (ray i r) = r) →
    (∀ (i j : Fin 4) (a b : ℝ), i ≠ j → 0 ≤ a → 0 ≤ b →
      dist (ray i a) (ray j b) = a + b) →
    (∀ (i : Fin 4) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      dist (ray i a) (ray i b) = |a - b|) →
    (∀ {d : ℕ} (hd : 1 < d) (idx : Fin d → Fin 4) (r : Fin d → ℝ),
      (∀ s, 0 ≤ r s) → ∀ lam : ℝ, 0 < lam → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
        (X.price hd (fun s => ray (idx s) (lam * r s))).eval T =
          lam * (X.price hd (fun s => ray (idx s) (r s))).eval T) →
    (∀ {d : ℕ} (hd : 1 < d) (σ : Equiv.Perm (Fin 4))
      (idx : Fin d → Fin 4) (r : Fin d → ℝ),
      (∀ s, 0 ≤ r s) → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
        (X.price hd (fun s => ray (σ (idx s)) (r s))).eval T =
          (X.price hd (fun s => ray (idx s) (r s))).eval T) →
    (X.price (by omega : 1 < 4) (fun i : Fin 4 => ray i 1)).scale ≤ 3 →
    (X.price (by omega : 1 < 3) (fun i : Fin 3 => ray i.castSucc 1)).scale = (8 : ℝ) / 3 ∧
      (9 : ℝ) / 4 ≤ MME.matMulExp F

/-! ### Section 3a: Strong convexity of `f_D(r) = D log(1 + 2^{r/D})` -/


namespace CoordObj

variable {K : Type} {d : ℕ}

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

private abbrev FieldE (F : Type) [Field F] := FractionRing (MvPolynomial (Option ℕ) F)
private abbrev RingR (F : Type) [Field F] := AddMonoidAlgebra (FieldE F) ℚ
private abbrev FieldK (F : Type) [Field F] := FractionRing (RingR F)

private noncomputable def tPowK (F : Type) [Field F] (q : ℚ) : FieldK F :=
  algebraMap (RingR F) (FieldK F) (AddMonoidAlgebra.single q (1 : FieldE F))

private noncomputable def varUK (F : Type) [Field F] (u : Option ℕ) : FieldK F :=
  algebraMap (FieldE F) (FieldK F) (algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) (MvPolynomial.X u))

private lemma tPowK_zero (F : Type) [Field F] : tPowK F 0 = 1 := by
  dsimp only [tPowK]
  rw [← AddMonoidAlgebra.one_def, map_one]

private lemma tPowK_add (F : Type) [Field F] (q₁ q₂ : ℚ) :
    tPowK F (q₁ + q₂) = tPowK F q₁ * tPowK F q₂ := by
  dsimp only [tPowK]
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]

private lemma tPowK_mul_neg (F : Type) [Field F] (q : ℚ) :
    tPowK F q * tPowK F (-q) = 1 := by
  rw [← tPowK_add, add_neg_cancel, tPowK_zero]

private lemma tPowK_ne_zero (F : Type) [Field F] (q : ℚ) : tPowK F q ≠ 0 := fun h => by
  have h1 := tPowK_mul_neg F q
  rw [h, zero_mul] at h1
  exact zero_ne_one h1



/-- Lightweight Laurent valuation & symmetry context for Theorem 4.1 Step 2 (ultrametric tree blow-up). -/
private structure LaurentCtx (F : Type) [Field F] [Infinite F] where
  ν : FieldK F → WithTop ℚ
  σ_K : Equiv.Perm (Option ℕ) → (FieldK F ≃+* FieldK F)
  ν_zero : ν 0 = ⊤
  ν_eq_top : ∀ x, ν x = ⊤ ↔ x = 0
  ν_R : ∀ a : RingR F, ν (algebraMap (RingR F) (FieldK F) a) = a.coeff.support.min
  ν_mul : ∀ x y, ν (x * y) = ν x + ν y
  ν_add : ∀ x y, min (ν x) (ν y) ≤ ν (x + y)
  ν_neg : ∀ x, ν (-x) = ν x
  ν_tPow : ∀ q : ℚ, ν (tPowK F q) = ↑q
  ν_E : ∀ e : FieldE F, e ≠ 0 → ν (algebraMap (FieldE F) (FieldK F) e) = 0
  ν_varU : ∀ u : Option ℕ, ν (varUK F u) = 0
  σ_F : ∀ π (a : F), σ_K π (algebraMap F (FieldK F) a) = algebraMap F (FieldK F) a
  σ_tPow : ∀ π (q : ℚ), σ_K π (tPowK F q) = tPowK F q
  σ_varU : ∀ π (u : Option ℕ), σ_K π (varUK F u) = varUK F (π u)
  σ_ν : ∀ π x, ν (σ_K π x) = ν x
  σ_one : σ_K 1 = RingEquiv.refl (FieldK F)
  σ_mul : ∀ π₁ π₂ x, σ_K (π₁ * π₂) x = σ_K π₁ (σ_K π₂ x)
  σ_fin_supp : ∀ x : FieldK F, ∃ S : Finset (Option ℕ),
    ∀ π : Equiv.Perm (Option ℕ), (∀ v ∈ S, π v = v) → σ_K π x = x

namespace LaurentCtx

variable {F : Type} [Field F] [Infinite F]
variable (L : LaurentCtx F)

private noncomputable def V : VField (FieldK F) where
  ν := L.ν
  tPow := tPowK F
  ν_zero := L.ν_zero
  ν_eq_top_iff := L.ν_eq_top
  ν_mul := L.ν_mul
  ν_add := L.ν_add
  ν_neg := L.ν_neg
  ν_tPow := L.ν_tPow

private noncomputable def uVar (_L : LaurentCtx F) (n : ℕ) : FieldK F := varUK F (some n)
private def liftPerm (π : Equiv.Perm ℕ) : Equiv.Perm (Option ℕ) := Equiv.optionCongr π

private lemma liftPerm_none (π : Equiv.Perm ℕ) : liftPerm π none = none := rfl
private lemma liftPerm_some (π : Equiv.Perm ℕ) (n : ℕ) : liftPerm π (some n) = some (π n) := rfl

/-- Subfield `K_0 = Frac(F(U_0)[t^ℚ]) ⊂ K` of elements not depending on `s = none`. -/
private def K0 : Set (FieldK F) :=
  { x | ∃ S : Finset ℕ, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S, π (some n) = some n) → L.σ_K π x = x }

private def O0 : Set (FieldK F) := { x | x ∈ L.K0 ∧ (0 : WithTop ℚ) ≤ L.ν x }
private def J : Set (FieldK F) := { x | x ∈ L.K0 ∧ (0 : WithTop ℚ) < L.ν x }

private lemma K0_zero : (0 : FieldK F) ∈ L.K0 := ⟨∅, fun π _ => map_zero (L.σ_K π)⟩
private lemma K0_one : (1 : FieldK F) ∈ L.K0 := ⟨∅, fun π _ => map_one (L.σ_K π)⟩
private lemma K0_algebraMap_F (a : F) : algebraMap F (FieldK F) a ∈ L.K0 := ⟨∅, fun π _ => L.σ_F π a⟩
private lemma K0_tPow (q : ℚ) : tPowK F q ∈ L.K0 := ⟨∅, fun π _ => L.σ_tPow π q⟩
private lemma K0_uVar (n : ℕ) : L.uVar n ∈ L.K0 :=
  ⟨{n}, fun π hπ => by dsimp only [uVar]; rw [L.σ_varU, hπ n (Finset.mem_singleton_self n)]⟩

private lemma K0_add {x y : FieldK F} (hx : x ∈ L.K0) (hy : y ∈ L.K0) : x + y ∈ L.K0 := by
  obtain ⟨Sx, hSx⟩ := hx; obtain ⟨Sy, hSy⟩ := hy
  exact ⟨Sx ∪ Sy, fun π hπ => by
    rw [map_add, hSx π (fun n hn => hπ n (Finset.mem_union_left _ hn)),
      hSy π (fun n hn => hπ n (Finset.mem_union_right _ hn))]⟩

private lemma K0_neg {x : FieldK F} (hx : x ∈ L.K0) : -x ∈ L.K0 := by
  obtain ⟨Sx, hSx⟩ := hx; exact ⟨Sx, fun π hπ => by rw [map_neg, hSx π hπ]⟩

private lemma K0_sub {x y : FieldK F} (hx : x ∈ L.K0) (hy : y ∈ L.K0) : x - y ∈ L.K0 := by
  rw [sub_eq_add_neg]; exact L.K0_add hx (L.K0_neg hy)

private lemma K0_mul {x y : FieldK F} (hx : x ∈ L.K0) (hy : y ∈ L.K0) : x * y ∈ L.K0 := by
  obtain ⟨Sx, hSx⟩ := hx; obtain ⟨Sy, hSy⟩ := hy
  exact ⟨Sx ∪ Sy, fun π hπ => by
    rw [map_mul, hSx π (fun n hn => hπ n (Finset.mem_union_left _ hn)),
      hSy π (fun n hn => hπ n (Finset.mem_union_right _ hn))]⟩

private lemma K0_inv {x : FieldK F} (hx : x ∈ L.K0) : x⁻¹ ∈ L.K0 := by
  obtain ⟨Sx, hSx⟩ := hx; exact ⟨Sx, fun π hπ => by rw [map_inv₀, hSx π hπ]⟩

private lemma K0_perm (τ : Equiv.Perm ℕ) {x : FieldK F} (hx : x ∈ L.K0) :
    L.σ_K (liftPerm τ) x ∈ L.K0 := by
  obtain ⟨Sx, hSx⟩ := hx
  refine ⟨Sx.image τ, fun π hπ => ?_⟩
  let ρ : Equiv.Perm (Option ℕ) := (liftPerm τ)⁻¹ * π * liftPerm τ
  have hρ : ∀ n ∈ Sx, ρ (some n) = some n := fun n hn => by
    dsimp only [ρ, Equiv.Perm.mul_apply]
    rw [liftPerm_some, hπ (τ n) (Finset.mem_image_of_mem τ hn)]
    change (liftPerm τ)⁻¹ (liftPerm τ (some n)) = some n
    exact (liftPerm τ).symm_apply_apply (some n)
  have h1 := hSx ρ hρ
  have hcomp : π * liftPerm τ = liftPerm τ * ρ := by
    simp only [ρ, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [← L.σ_mul, hcomp, L.σ_mul, h1]


omit [Infinite F] in
private lemma relabelObj_map_restrict {a b : ℕ} (g : Fin a → Fin b) {X Y : MME.TensorObj F a}
    (h : MME.TensorObj.Restrict X Y) :
    MME.TensorObj.Restrict (relabelObj F g X) (relabelObj F g Y) := by
  obtain ⟨φ, hφ⟩ := h
  let _ := X.acg; let _ := X.mod; let _ := Y.acg; let _ := Y.mod
  refine ⟨fun j => PiTensorProduct.map (fun i : { i : Fin a // g i = j } => φ i.1), ?_⟩
  show PiTensorProduct.map _ (PiTensorProduct.lift (relabelMultilinear F g Y) Y.t) =
    PiTensorProduct.lift (relabelMultilinear F g X) X.t
  rw [← hφ]
  have heq_lin : (PiTensorProduct.map (fun j => PiTensorProduct.map (fun i : { i : Fin a // g i = j } => φ i.1))).comp
      (PiTensorProduct.lift (relabelMultilinear F g Y)) =
    (PiTensorProduct.lift (relabelMultilinear F g X)).comp (PiTensorProduct.map φ) := by
    apply PiTensorProduct.ext; ext v
    simp [relabelMultilinear, PiTensorProduct.lift.tprod, PiTensorProduct.map_tprod]
  exact LinearMap.congr_fun heq_lin Y.t


private abbrev K0Sub := { z : FieldK F // z ∈ L.K0 }
private noncomputable def k0Zero : L.K0Sub := ⟨0, L.K0_zero⟩

private lemma ν_tPow_uVar (q : ℚ) (u : ℕ) : L.ν (tPowK F q * L.uVar u) = ↑q := by
  rw [L.ν_mul, L.ν_tPow, show L.ν (L.uVar u) = 0 from L.ν_varU (some u), add_zero]

private lemma tPow_uVar_mem_J (q : ℚ) (hq : 0 < q) (u : ℕ) : tPowK F q * L.uVar u ∈ L.J :=
  ⟨L.K0_mul (L.K0_tPow q) (L.K0_uVar u), by rw [L.ν_tPow_uVar]; exact WithTop.coe_lt_coe.mpr hq⟩

private lemma tPow_mem_J (q : ℚ) (hq : 0 < q) : tPowK F q ∈ L.J :=
  ⟨L.K0_tPow q, by rw [L.ν_tPow]; exact WithTop.coe_lt_coe.mpr hq⟩

private lemma O0_of_ge {x : FieldK F} (hx : x ∈ L.K0) (hν : (0 : WithTop ℚ) ≤ L.ν x) : x ∈ L.O0 :=
  ⟨hx, hν⟩

end LaurentCtx

/-! ## Section 4: Theorem 4.1 Step 1 (Ultrametric tree zoom-in) -/

/-! ### Section 4A: Spectral-space utilities -/

private lemma edgeObj_t_ne_zero {F : Type} [Field F] {r : ℕ} (a b : Fin r) {q : ℕ} (hq : 0 < q) :
    (edgeObj F r a b q).t ≠ 0 := by
  intro h0
  obtain ⟨g, hg⟩ := (edgeObj_iso_coordTensor (F := F) a b q).2
  rw [h0, map_zero] at hg
  exact (coordTensor_ne_zero_iff _ _).mpr (edge_neZero_any (K := F) a b hq) hg.symm

/-- Every `SpectralSpace F` is a `SquaredMidpointSpace` via `spectral_space_squared_midpoint`. -/
@[instance_reducible]
private noncomputable def spectralSpace_squaredMidpoint {F : Type} [Field F]
    (hBusProp : BusPropType F) (X : SpectralSpace F) : SquaredMidpointSpace X.carrier where
  complete := X.complete
  seg := X.seg
  seg_dist_left := X.seg_dist_left
  seg_dist_right := X.seg_dist_right
  squared_midpoint := spectral_space_squared_midpoint F X (hBusProp.2.2.2.1 X)

/-- `Price.scale` on `r ≥ 2` sites is bounded by the star sum `∑ i, P.dist 0 i`. -/
private lemma price_scale_le_sum_dist {F : Type} [Field F] {r : ℕ} (hr : 1 < r)
    (P : Price F r hr) :
    P.scale ≤ ∑ i : Fin r, P.dist ⟨0, by omega⟩ i := by
  let i0 : Fin r := ⟨0, by omega⟩
  let Dk (k : ℕ) : CoordObj F r :=
    { dims := fun s => if s.1 < k then 2 else 1
      entry := fun idx => if ∀ s : Fin r, s.1 < k → (idx s).1 = (idx i0).1 then 1 else 0 }
  have hDk_ne : ∀ k : ℕ, (Dk k).NeZero := fun k => by
    refine ⟨fun s => ⟨0, by dsimp only [Dk]; split_ifs <;> omega⟩, ?_⟩
    dsimp only [Dk]; simp
  have hD1_le : P.eval (coordTensor F (Dk 1).dims (Dk 1).entry) ≤ 0 := by
    have hOR : CoordObj.ORestrict (K := F) Set.univ (Dk 1) CoordObj.one := by
      let M : ∀ s : Fin r, Fin ((Dk 1).dims s) → Fin ((CoordObj.one (K := F) (d := r)).dims s) → F :=
        fun _ _ _ => 1
      refine ⟨M, fun _ _ _ => trivial, fun idx₁ => ?_⟩
      dsimp only [Dk, CoordObj.one]
      have hcond : ∀ s : Fin r, s.1 < 1 → (idx₁ s).1 = (idx₁ i0).1 := fun s hs => by
        have hs0 : s = i0 := Fin.ext (by dsimp only [i0]; omega)
        rw [hs0]
      rw [if_pos hcond, Finset.sum_eq_single (fun _ : Fin r => (0 : Fin 1))]
      · simp [M]
      · intro idx₂ _ hne; exfalso; exact hne (funext fun s => Fin.eq_zero (idx₂ s))
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR := (coordTensor_restrict_iff _ _).mpr ⟨hOR.choose, hOR.choose_spec.2⟩
    have h1 := (price_basics.1 F hr P).2.2.1 _ _ hR ((coordTensor_ne_zero_iff _ _).mpr (hDk_ne 1))
    have h2 : P.eval (coordTensor F (CoordObj.one (K := F) (d := r)).dims (CoordObj.one (K := F) (d := r)).entry) = 0 := by
      have hd1 : MME.TensorObj.Isomorphic (MME.TensorObj.diagObj F r 1)
          (coordTensor F (CoordObj.one (K := F) (d := r)).dims (CoordObj.one (K := F) (d := r)).entry) := by
        have hEq : MME.TensorObj.diagObj F r 1 = coordTensor F (fun _ => 1) (fun _ => (1 : F)) := by
          dsimp only [MME.TensorObj.diagObj, coordTensor, mkFinObj]
          congr 1; symm
          rw [Finset.sum_eq_single (fun _ : Fin r => (0 : Fin 1))]
          · simp
          · intro idx _ hne; exfalso; exact hne (funext fun s => Fin.eq_zero (idx s))
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hEq]; exact ⟨MME.TensorObj.Restrict.refl _, MME.TensorObj.Restrict.refl _⟩
      rw [← price_eval_congr_iso P hd1, (price_basics.1 F hr P).2.2.2.2.2.1 1 Nat.one_pos]
      simp
    linarith
  have hstep : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkr : k < r),
      P.eval (coordTensor F (Dk (k + 1)).dims (Dk (k + 1)).entry) ≤
        P.eval (coordTensor F (Dk k).dims (Dk k).entry) + P.dist i0 ⟨k, hkr⟩ * Real.log 2 := by
    intro k hk1 hkr
    let ik : Fin r := ⟨k, hkr⟩
    have hne : i0 ≠ ik := fun h => by have := congrArg Fin.val h; dsimp only [i0, ik] at this; omega
    let Ek : CoordObj F r := CoordObj.edge i0 ik 2
    have hEk_dims : ∀ s : Fin r, Ek.dims s = if s = i0 ∨ s = ik then 2 else 1 := fun s => by
      dsimp only [Ek]; unfold CoordObj.edge; rw [if_neg hne]
    have hEk_entry : ∀ idx, Ek.entry idx = if (idx i0).1 = (idx ik).1 then 1 else 0 := by
      have hEk_eq : Ek = ({ dims := fun s => if s = i0 ∨ s = ik then 2 else 1
                            entry := fun idx => if (idx i0).1 = (idx ik).1 then 1 else 0 } : CoordObj F r) := by
        dsimp only [Ek, CoordObj.edge]; rw [if_neg hne]
      have haux : ∀ (C : CoordObj F r),
          C = ({ dims := fun s => if s = i0 ∨ s = ik then 2 else 1
                 entry := fun idx => if (idx i0).1 = (idx ik).1 then 1 else 0 } : CoordObj F r) →
          ∀ idx, C.entry idx = if (idx i0).1 = (idx ik).1 then 1 else 0 := by
        rintro C rfl idx; rfl
      exact haux Ek hEk_eq
    have hOR : CoordObj.ORestrict (K := F) Set.univ (Dk (k + 1)) (CoordObj.kron (Dk k) Ek) := by
      let hmap : ∀ (s : Fin r) (a : Fin ((Dk (k + 1)).dims s)),
          Fin ((Dk k).dims s) × Fin (Ek.dims s) := fun s a =>
        let av : ℕ := a.1
        have hav : av < if s.1 < k + 1 then 2 else 1 := a.2
        if hs0 : s = i0 then
          have hlt1 : s.1 < k + 1 := by rw [hs0]; dsimp only [i0]; omega
          have hlt0 : s.1 < k := by rw [hs0]; dsimp only [i0]; omega
          have ha2 : av < 2 := by rwa [if_pos hlt1] at hav
          (⟨av, by dsimp only [Dk]; rw [if_pos hlt0]; exact ha2⟩,
           ⟨av, by rw [hEk_dims, if_pos (Or.inl hs0)]; exact ha2⟩)
        else if hsk : s = ik then
          have hlt1 : s.1 < k + 1 := by rw [hsk]; dsimp only [ik]; omega
          have hnot0 : ¬ s.1 < k := by rw [hsk]; dsimp only [ik]; omega
          have ha2 : av < 2 := by rwa [if_pos hlt1] at hav
          (⟨0, by dsimp only [Dk]; rw [if_neg hnot0]; omega⟩,
           ⟨av, by rw [hEk_dims, if_pos (Or.inr hsk)]; exact ha2⟩)
        else
          (⟨av, by have hne' : s.1 ≠ k := fun h => hsk (Fin.ext h)
                   dsimp only [Dk]
                   by_cases hlt : s.1 < k
                   · rw [if_pos hlt]; rwa [if_pos (by omega : s.1 < k + 1)] at hav
                   · rw [if_neg hlt]; rwa [if_neg (by omega : ¬ s.1 < k + 1)] at hav⟩,
           ⟨0, by rw [hEk_dims, if_neg (by push Not; exact ⟨hs0, hsk⟩)]; omega⟩)
      let M : ∀ s : Fin r, Fin ((Dk (k + 1)).dims s) → Fin ((CoordObj.kron (Dk k) Ek).dims s) → F :=
        fun s a b => if b = finProdFinEquiv (hmap s a) then 1 else 0
      refine ⟨M, fun _ _ _ => trivial, fun idx₁ => ?_⟩
      let idx₂_0 : ∀ s : Fin r, Fin ((CoordObj.kron (Dk k) Ek).dims s) :=
        fun s => finProdFinEquiv (hmap s (idx₁ s))
      rw [Finset.sum_eq_single idx₂_0]
      · rw [Finset.prod_eq_one (fun s _ => by dsimp only [M, idx₂_0]; rw [if_pos rfl]), mul_one]
        dsimp only [CoordObj.kron, CoordObj.kronCoord, idx₂_0]
        simp only [Equiv.symm_apply_apply]
        have he1 : (Dk k).entry (fun s => (hmap s (idx₁ s)).1) =
            if ∀ s : Fin r, s.1 < k → (idx₁ s).1 = (idx₁ i0).1 then 1 else 0 := by
          dsimp only [Dk]
          have hval : ∀ s : Fin r, s.1 < k → ((hmap s (idx₁ s)).1).1 = (idx₁ s).1 := fun s hs => by
            dsimp only [hmap]; split_ifs with h1 h2
            · rfl
            · exfalso; rw [h2] at hs; dsimp only [ik] at hs; omega
            · rfl
          have hval0 : ((hmap i0 (idx₁ i0)).1).1 = (idx₁ i0).1 := by
            dsimp only [hmap]; rw [dif_pos rfl]
          have hiff : (∀ s : Fin r, s.1 < k → ((hmap s (idx₁ s)).1).1 = ((hmap i0 (idx₁ i0)).1).1) ↔
              (∀ s : Fin r, s.1 < k → (idx₁ s).1 = (idx₁ i0).1) := by
            constructor <;> intro h s hs
            · rw [← hval s hs, ← hval0]; exact h s hs
            · rw [hval s hs, hval0]; exact h s hs
          by_cases hc : ∀ s : Fin r, s.1 < k → (idx₁ s).1 = (idx₁ i0).1
          · rw [if_pos (hiff.mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
        have he2 : Ek.entry (fun s => (hmap s (idx₁ s)).2) =
            if (idx₁ i0).1 = (idx₁ ik).1 then 1 else 0 := by
          rw [hEk_entry]
          have h0 : ((hmap i0 (idx₁ i0)).2).1 = (idx₁ i0).1 := by dsimp only [hmap]; rw [dif_pos rfl]
          have hk' : ((hmap ik (idx₁ ik)).2).1 = (idx₁ ik).1 := by
            dsimp only [hmap]; rw [dif_neg hne.symm, dif_pos rfl]
          rw [h0, hk']
        rw [he1, he2]
        dsimp only [Dk]
        by_cases hfull : ∀ s : Fin r, s.1 < k + 1 → (idx₁ s).1 = (idx₁ i0).1
        · rw [if_pos hfull, if_pos (fun s hs => hfull s (by omega)),
            if_pos (hfull ik (by dsimp only [ik]; omega)).symm, mul_one]
        · rw [if_neg hfull]
          by_cases hc1 : ∀ s : Fin r, s.1 < k → (idx₁ s).1 = (idx₁ i0).1
          · have hneq : (idx₁ i0).1 ≠ (idx₁ ik).1 := fun heq => hfull fun s hs => by
              by_cases hsk : s.1 < k
              · exact hc1 s hsk
              · have hsik : s = ik := Fin.ext (by dsimp only [ik]; omega)
                rw [hsik, heq]
            rw [if_pos hc1, if_neg hneq, mul_zero]
          · rw [if_neg hc1, zero_mul]
      · intro idx₂ _ hne₂
        have hex : ∃ s : Fin r, idx₂ s ≠ idx₂_0 s := by
          by_contra hall; push Not at hall; exact hne₂ (funext hall)
        obtain ⟨s, hs⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ s) (by dsimp only [M]; exact if_neg hs), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : MME.TensorObj.Restrict (coordTensor F (Dk (k + 1)).dims (Dk (k + 1)).entry)
        (coordTensor F (CoordObj.kron (Dk k) Ek).dims (CoordObj.kron (Dk k) Ek).entry) :=
      (coordTensor_restrict_iff (Dk (k + 1)).entry (CoordObj.kron (Dk k) Ek).entry).mpr ⟨hOR.choose, hOR.choose_spec.2⟩
    have hR' := MME.TensorObj.Restrict.trans hR (ValuedPrice.coordTensor_kron_iso (Dk k).entry Ek.entry).2
    have h1 := (price_basics.1 F hr P).2.2.1 _ _ hR' ((coordTensor_ne_zero_iff _ _).mpr (hDk_ne (k + 1)))
    have hEk_ne : (coordTensor F Ek.dims Ek.entry).t ≠ 0 :=
      (coordTensor_ne_zero_iff _ _).mpr (edge_neZero_any (K := F) i0 ik (by omega : 0 < 2))
    rw [(price_basics.1 F hr P).2.2.2.1 _ _ ((coordTensor_ne_zero_iff _ _).mpr (hDk_ne k)) hEk_ne] at h1
    have hEk_eval : P.eval (coordTensor F Ek.dims Ek.entry) = P.dist i0 ik * Real.log 2 := by
      dsimp only [Ek]
      rw [← price_eval_congr_iso P (edgeObj_iso_coordTensor (F := F) i0 ik 2)]
      exact (price_basics.2.2.1 F hr P).2.2.2.2.2 i0 ik 2 (by omega)
    linarith
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ r →
      P.eval (coordTensor F (Dk k).dims (Dk k).entry) ≤
        (∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k), P.dist i0 i) * Real.log 2 := by
    intro k hk1 hkr
    induction k with
    | zero => omega
    | succ k ihk =>
      by_cases hk0 : k = 0
      · subst hk0
        have hfilt : Finset.univ.filter (fun i : Fin r => i.1 < 1) = {i0} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, i0]
          omega
        rw [hfilt, Finset.sum_singleton, (price_basics.2.2.1 F hr P).1 i0, zero_mul]
        exact hD1_le
      · have hk1' : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have h1 := hstep k hk1' (by omega)
        have h2 := ihk hk1' (by omega)
        have hfilt : Finset.univ.filter (fun i : Fin r => i.1 < k + 1) =
            insert ⟨k, by omega⟩ (Finset.univ.filter (fun i : Fin r => i.1 < k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : (⟨k, by omega⟩ : Fin r) ∉ Finset.univ.filter (fun i : Fin r => i.1 < k) := by simp
        rw [hfilt, Finset.sum_insert hnot, add_mul]
        linarith
  have hDr_eq : MME.TensorObj.diagObj F r 2 = coordTensor F (Dk r).dims (Dk r).entry := by
    have hdims : (Dk r).dims = fun _ => 2 := funext fun s => by dsimp only [Dk]; exact if_pos s.2
    -- Use `hdims` to align `dims` cleanly
    have hEq : coordTensor F (Dk r).dims (Dk r).entry =
        coordTensor F (fun _ => 2) (fun idx => if ∀ s : Fin r, idx s = idx i0 then 1 else 0) := by
      have haux : ∀ (n : Fin r → ℕ) (hn : n = fun _ => 2) (e : (∀ s, Fin (n s)) → F),
          (∀ idx, e idx = if ∀ s : Fin r, (idx s).1 = (idx i0).1 then 1 else 0) →
          coordTensor F n e = coordTensor F (fun _ => 2) (fun idx => if ∀ s : Fin r, idx s = idx i0 then 1 else 0) := by
        rintro n rfl e he
        dsimp only [coordTensor, mkFinObj]; congr 1
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [he idx]; congr 1
        have hiff : (∀ s : Fin r, (idx s).1 = (idx i0).1) ↔ (∀ s : Fin r, idx s = idx i0) :=
          ⟨fun h s => Fin.ext (h s), fun h s => congrArg Fin.val (h s)⟩
        by_cases hc : ∀ s : Fin r, idx s = idx i0
        · rw [if_pos (hiff.mpr hc), if_pos hc]
        · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
      exact haux (Dk r).dims hdims (Dk r).entry (fun idx => by
        dsimp only [Dk]
        have hiff : (∀ s : Fin r, s.1 < r → (idx s).1 = (idx i0).1) ↔ (∀ s : Fin r, (idx s).1 = (idx i0).1) :=
          ⟨fun h s => h s s.2, fun h s _ => h s⟩
        by_cases hc : ∀ s : Fin r, (idx s).1 = (idx i0).1
        · rw [if_pos (hiff.mpr hc), if_pos hc]
        · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc])
    rw [hEq]
    dsimp only [MME.TensorObj.diagObj, coordTensor, mkFinObj]; congr 1
    let emb : Fin 2 → (∀ _ : Fin r, Fin 2) := fun k _ => k
    have hemb_inj : Function.Injective emb := fun a b h => congrFun h i0
    have hsum : (∑ idx : ∀ _ : Fin r, Fin 2,
        (if ∀ s : Fin r, idx s = idx i0 then (1 : F) else 0) •
          tprod F (s := finSpace F (fun _ => 2)) (fun s => Pi.single (idx s) (1 : F))) =
      ∑ k : Fin 2, tprod F (s := finSpace F (fun _ => 2)) (fun _ => Pi.single k (1 : F)) := by
      rw [← Finset.sum_filter_of_ne (p := fun idx => ∀ s : Fin r, idx s = idx i0)]
      · have hfilt : Finset.univ.filter (fun idx : ∀ _ : Fin r, Fin 2 => ∀ s : Fin r, idx s = idx i0) =
            Finset.univ.image emb := by
          ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro h; exact ⟨idx i0, funext fun s => (h s).symm⟩
          · rintro ⟨k, rfl⟩ s; rfl
        rw [hfilt, Finset.sum_image (fun a _ b _ h => hemb_inj h)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [if_pos (fun _ => rfl), one_smul]
      · intro idx _ hne; by_contra h; exact hne (by simp [h])
    exact hsum.symm
  have hbound := hind r (by omega) (le_refl r)
  have hfilt_univ : Finset.univ.filter (fun i : Fin r => i.1 < r) = Finset.univ := by
    ext i; simp
  rw [hfilt_univ, ← hDr_eq, (price_basics.1 F hr P).2.2.2.2.2.1 2 (by omega)] at hbound
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num at hbound
  exact le_of_mul_le_mul_right hbound hlog2

/-- Lipschitz continuity of `(X.price hr p).eval T` in `p : Fin r → X.carrier`. -/
private lemma price_lipschitz_spectralSpace {F : Type} [Field F] (X : SpectralSpace F)
    {r : ℕ} (hr : 1 < r) (T : MME.TensorObj F r) (hT : T.t ≠ 0) :
    ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ p q : Fin r → X.carrier,
      |(X.price hr p).eval T - (X.price hr q).eval T| ≤ C_T * ∑ i : Fin r, dist (p i) (q i) := by
  obtain ⟨nT, cT, _, hT_iso⟩ := exists_coordTensor_iso T
  have hcT : (⟨nT, cT⟩ : CoordObj F r).NeZero := (coordTensor_ne_zero_iff nT cT).mp (by
    intro h0; apply hT; obtain ⟨g, hg⟩ := hT_iso.1; rw [h0, map_zero] at hg; exact hg.symm)
  let T_c : CoordObj F r := ⟨nT, cT⟩
  have hnT_pos : ∀ i : Fin r, 0 < nT i := fun i => by obtain ⟨idx, _⟩ := hcT; exact Fin.pos (idx i)
  have hone_dir : ∀ p q : Fin r → X.carrier,
      (X.price hr p).eval T ≤ (X.price hr q).eval T + ∑ i : Fin r, dist (p i) (q i) * Real.log (nT i : ℝ) := by
    intro p q
    let pq : Fin (r + r) → X.carrier := Fin.append p q
    let P : Price F (r + r) (by omega) := X.price (by omega) pq
    let emb (k : ℕ) : Fin r → Fin (r + r) := fun i => if i.1 < k then Fin.natAdd r i else Fin.castAdd r i
    have hemb_inj : ∀ k : ℕ, Function.Injective (emb k) := fun k a b hab => by
      dsimp only [emb] at hab
      split_ifs at hab with ha hb hb
      · exact Fin.ext (by have := congrArg Fin.val hab; simp at this; omega)
      · exfalso; have := congrArg Fin.val hab; simp at this; omega
      · exfalso; have := congrArg Fin.val hab; simp at this; omega
      · exact Fin.ext (by have := congrArg Fin.val hab; simp at this; exact this)
    have hstep : ∀ (k : ℕ) (hk : k < r),
        P.eval (coordTensor F (CoordObj.relabel (emb k) T_c).dims (CoordObj.relabel (emb k) T_c).entry) ≤
          P.eval (coordTensor F (CoordObj.relabel (emb (k + 1)) T_c).dims (CoordObj.relabel (emb (k + 1)) T_c).entry) +
            dist (p ⟨k, hk⟩) (q ⟨k, hk⟩) * Real.log (nT ⟨k, hk⟩ : ℝ) := by
      intro k hk
      let i0 : Fin r := ⟨k, hk⟩
      let a : Fin (r + r) := Fin.castAdd r i0
      let b : Fin (r + r) := Fin.natAdd r i0
      have hab : a ≠ b := fun h => by have := congrArg Fin.val h; simp [a, b] at this; omega
      have hswap : (Equiv.swap a b : Fin (r + r) → Fin (r + r)) ∘ emb (k + 1) = emb k := funext fun i => by
        dsimp only [Function.comp_apply, emb]
        by_cases hi : i = i0
        · subst hi; rw [if_pos (by dsimp only [i0]; omega), if_neg (by dsimp only [i0]; omega)]
          exact Equiv.swap_apply_right a b
        · have hne1 : i.1 ≠ k := fun h => hi (Fin.ext h)
          have hiff : i.1 < k + 1 ↔ i.1 < k := by omega
          by_cases hlt : i.1 < k
          · rw [if_pos (hiff.mpr hlt), if_pos hlt]
            have h1 : Fin.natAdd r i ≠ a := fun h => by have := congrArg Fin.val h; simp [a] at this; omega
            have h2 : Fin.natAdd r i ≠ b := fun h => hne1 (by have := congrArg Fin.val h; simp [b, i0] at this; omega)
            exact Equiv.swap_apply_of_ne_of_ne h1 h2
          · rw [if_neg (fun h => hlt (hiff.mp h)), if_neg hlt]
            have h1 : Fin.castAdd r i ≠ a := fun h => hne1 (by have := congrArg Fin.val h; simp [a, i0] at this; exact this)
            have h2 : Fin.castAdd r i ≠ b := fun h => by have := congrArg Fin.val h; simp [b] at this; omega
            exact Equiv.swap_apply_of_ne_of_ne h1 h2
      have hdim_a : (CoordObj.relabel (emb (k + 1)) T_c).dims a = 1 := by
        change ∏ s : { s : Fin r // emb (k + 1) s = a }, nT s.1 = 1
        have hemp : IsEmpty { s : Fin r // emb (k + 1) s = a } := ⟨fun ⟨s, hs⟩ => by
          dsimp only [emb] at hs; split_ifs at hs with hlt
          · have := congrArg Fin.val hs; simp [a] at this; omega
          · have := congrArg Fin.val hs; simp [a, i0] at this; omega⟩
        exact Fintype.prod_empty _
      have hdim_b : (CoordObj.relabel (emb (k + 1)) T_c).dims b = nT i0 := by
        change ∏ s : { s : Fin r // emb (k + 1) s = b }, nT s.1 = nT i0
        have hb_eq : emb (k + 1) i0 = b := by dsimp only [emb, b]; rw [if_pos (by dsimp only [i0]; omega)]
        rw [Finset.prod_eq_single ⟨i0, hb_eq⟩]
        · intro s _ hne; exfalso; apply hne
          exact Subtype.ext (hemb_inj (k + 1) (s.2.trans hb_eq.symm))
        · intro h; exact absurd (Finset.mem_univ _) h
      have hcomp := CoordObj.oIso_relabel_comp (K := F) (O := Set.univ) trivial trivial (emb (k + 1)) (Equiv.swap a b) T_c
      rw [hswap] at hcomp
      have hmove := CoordObj.oRestrict_move_one_leg (K := F) (O := Set.univ) trivial trivial hab
        (CoordObj.relabel (emb (k + 1)) T_c) hdim_a
      have hOR := CoordObj.oRestrict_trans (K := F) (O := Set.univ) trivial (fun _ _ _ _ => trivial)
        (fun _ _ _ _ => trivial) hcomp.2 hmove
      have hR := (coordTensor_restrict_iff _ _).mpr ⟨hOR.choose, hOR.choose_spec.2⟩
      have hR' := MME.TensorObj.Restrict.trans hR (ValuedPrice.coordTensor_kron_iso _ _).2
      have h1 := (price_basics.1 F (by omega) P).2.2.1 _ _ hR'
        ((coordTensor_ne_zero_iff _ _).mpr (CoordObj.relabel_neZero (emb k) hcT))
      have hne_rel : (coordTensor F (CoordObj.relabel (emb (k + 1)) T_c).dims
          (CoordObj.relabel (emb (k + 1)) T_c).entry).t ≠ 0 :=
        (coordTensor_ne_zero_iff _ _).mpr (CoordObj.relabel_neZero (emb (k + 1)) hcT)
      have hne_ed : (coordTensor F (CoordObj.edge (K := F) a b ((CoordObj.relabel (emb (k + 1)) T_c).dims b)).dims
          (CoordObj.edge (K := F) a b ((CoordObj.relabel (emb (k + 1)) T_c).dims b)).entry).t ≠ 0 :=
        (coordTensor_ne_zero_iff _ _).mpr (edge_neZero_any a b (by rw [hdim_b]; exact hnT_pos i0))
      rw [(price_basics.1 F (by omega) P).2.2.2.1 _ _ hne_rel hne_ed] at h1
      have hed_val : P.eval (coordTensor F (CoordObj.edge (K := F) a b ((CoordObj.relabel (emb (k + 1)) T_c).dims b)).dims
            (CoordObj.edge (K := F) a b ((CoordObj.relabel (emb (k + 1)) T_c).dims b)).entry) =
          dist (p i0) (q i0) * Real.log (nT i0 : ℝ) := by
        rw [← price_eval_congr_iso P (edgeObj_iso_coordTensor (F := F) a b _),
          (price_basics.2.2.1 F (by omega) P).2.2.2.2.2 a b _ (by rw [hdim_b]; exact hnT_pos i0),
          hdim_b]
        have hdist : P.dist a b = dist (p i0) (q i0) := by
          dsimp only [P]; rw [X.price_edge]
          dsimp only [pq, a, b]
          rw [Fin.append_left, Fin.append_right]
        rw [hdist]
      linarith
    have hind : ∀ k : ℕ, k ≤ r →
        P.eval (coordTensor F (CoordObj.relabel (emb 0) T_c).dims (CoordObj.relabel (emb 0) T_c).entry) ≤
          P.eval (coordTensor F (CoordObj.relabel (emb k) T_c).dims (CoordObj.relabel (emb k) T_c).entry) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k), dist (p i) (q i) * Real.log (nT i : ℝ) := by
      intro k hk; induction k with
      | zero => simp
      | succ k ihk =>
        have h1 := ihk (by omega)
        have h2 := hstep k (by omega)
        have hfilt : Finset.univ.filter (fun i : Fin r => i.1 < k + 1) =
            insert ⟨k, by omega⟩ (Finset.univ.filter (fun i : Fin r => i.1 < k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnot : (⟨k, by omega⟩ : Fin r) ∉ Finset.univ.filter (fun i : Fin r => i.1 < k) := by simp
        rw [hfilt, Finset.sum_insert hnot]
        linarith
    have h0_eq : P.eval (coordTensor F (CoordObj.relabel (emb 0) T_c).dims (CoordObj.relabel (emb 0) T_c).entry) =
        (X.price hr p).eval T := by
      have he0 : emb 0 = Fin.castAdd r := funext fun i => by dsimp only [emb]; rw [if_neg (Nat.not_lt_zero _)]
      have hp0 : pq ∘ Fin.castAdd r = p := funext fun i => by simp [pq, Fin.append_left]
      rw [he0]
      have hiso : MME.TensorObj.Isomorphic (coordTensor F (CoordObj.relabel (Fin.castAdd r) T_c).dims
            (CoordObj.relabel (Fin.castAdd r) T_c).entry) (relabelObj F (Fin.castAdd r) T) :=
        ⟨MME.TensorObj.Restrict.trans (coordTensor_relabel_iso _ T_c).2 (LaurentCtx.relabelObj_map_restrict _ hT_iso.2),
         MME.TensorObj.Restrict.trans (LaurentCtx.relabelObj_map_restrict _ hT_iso.1) (coordTensor_relabel_iso _ T_c).1⟩
      rw [price_eval_congr_iso P hiso, ← X.price_relabel hr (by omega) (Fin.castAdd r) pq T hT, hp0]
    have hr_eq : P.eval (coordTensor F (CoordObj.relabel (emb r) T_c).dims (CoordObj.relabel (emb r) T_c).entry) =
        (X.price hr q).eval T := by
      have her : emb r = Fin.natAdd r := funext fun i => by dsimp only [emb]; rw [if_pos i.2]
      have hpr : pq ∘ Fin.natAdd r = q := funext fun i => by dsimp only [Function.comp_apply, pq]; exact Fin.append_right p q i
      rw [her]
      have hiso : MME.TensorObj.Isomorphic (coordTensor F (CoordObj.relabel (Fin.natAdd r) T_c).dims
            (CoordObj.relabel (Fin.natAdd r) T_c).entry) (relabelObj F (Fin.natAdd r) T) :=
        ⟨MME.TensorObj.Restrict.trans (coordTensor_relabel_iso _ T_c).2 (LaurentCtx.relabelObj_map_restrict _ hT_iso.2),
         MME.TensorObj.Restrict.trans (LaurentCtx.relabelObj_map_restrict _ hT_iso.1) (coordTensor_relabel_iso _ T_c).1⟩
      rw [price_eval_congr_iso P hiso, ← X.price_relabel hr (by omega) (Fin.natAdd r) pq T hT, hpr]
    have hfinal := hind r (le_refl r)
    have hfilt_u : Finset.univ.filter (fun i : Fin r => i.1 < r) = Finset.univ := by ext i; simp
    rw [h0_eq, hr_eq, hfilt_u] at hfinal
    exact hfinal
  let C_T : ℝ := ∑ i : Fin r, Real.log (nT i : ℝ)
  have hlog_nn : ∀ i : Fin r, 0 ≤ Real.log (nT i : ℝ) := fun i =>
    Real.log_nonneg (by exact_mod_cast hnT_pos i)
  have hC_nn : 0 ≤ C_T := Finset.sum_nonneg fun i _ => hlog_nn i
  refine ⟨C_T, hC_nn, fun p q => ?_⟩
  have hsum_le : ∀ p' q' : Fin r → X.carrier,
      ∑ i : Fin r, dist (p' i) (q' i) * Real.log (nT i : ℝ) ≤ C_T * ∑ i : Fin r, dist (p' i) (q' i) := fun p' q' => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle : Real.log (nT i : ℝ) ≤ C_T := Finset.single_le_sum (fun j _ => hlog_nn j) (Finset.mem_univ i)
    rw [mul_comm C_T]
    exact mul_le_mul_of_nonneg_left hle dist_nonneg
  have h1 := hone_dir p q
  have h2 := hone_dir q p
  have hdist_symm : (∑ i : Fin r, dist (q i) (p i)) = ∑ i : Fin r, dist (p i) (q i) :=
    Finset.sum_congr rfl fun i _ => dist_comm _ _
  have h1' : (X.price hr p).eval T ≤ (X.price hr q).eval T + C_T * ∑ i : Fin r, dist (p i) (q i) := by
    linarith [hsum_le p q]
  have h2' : (X.price hr q).eval T ≤ (X.price hr p).eval T + C_T * ∑ i : Fin r, dist (p i) (q i) := by
    have := hsum_le q p; rw [hdist_symm] at this; linarith
  rw [abs_le]; constructor <;> linarith

/-- Segment-point persistence (Proposition 3.2(1)) formulated directly in a `SpectralSpace F`. -/
private lemma seg_persist_spectral {F : Type} [Field F] (hBusProp : BusPropType F) (X : SpectralSpace F)
    {d k : ℕ} (hd : 1 < d) (w : Fin k → ℝ) (hw : ∀ e, 0 ≤ w e)
    (p₀ : Fin d → X.carrier) (p_e : Fin k → Fin d → X.carrier)
    (hbase : ∀ T : MME.TensorObj F d, T.t ≠ 0 →
      (X.price hd p₀).eval T ≤ ∑ e : Fin k, w e * (X.price hd (p_e e)).eval T)
    (a b : Fin d) (y₀ : X.carrier) (y_e : Fin k → X.carrier)
    (hseg₀ : dist (p₀ a) y₀ + dist y₀ (p₀ b) = dist (p₀ a) (p₀ b))
    (hdistL : ∑ e : Fin k, w e * dist (p_e e a) (y_e e) ≤ dist (p₀ a) y₀)
    (hdistR : ∑ e : Fin k, w e * dist (y_e e) (p_e e b) ≤ dist y₀ (p₀ b)) :
    ∀ T : MME.TensorObj F (d + 1), T.t ≠ 0 →
      (X.price (by omega) (Fin.snoc p₀ y₀)).eval T ≤
        ∑ e : Fin k, w e * (X.price (by omega) (Fin.snoc (p_e e) (y_e e))).eval T := by
  have hbase' : ∀ T : MME.TensorObj F d, T.t ≠ 0 →
      (X.price (by omega) (Fin.snoc p₀ y₀)).eval (relabelObj F (Fin.castAdd 1) T) ≤
        ∑ e : Fin k, w e * (X.price (by omega) (Fin.snoc (p_e e) (y_e e))).eval (relabelObj F (Fin.castAdd 1) T) := by
    intro T hT
    have hsnoc : ∀ (p : Fin d → X.carrier) (y : X.carrier),
        (Fin.snoc (α := fun _ => X.carrier) p y) ∘ Fin.castAdd 1 = p := fun p y =>
      funext fun i => Fin.snoc_castSucc (α := fun _ => X.carrier) y p i
    rw [← X.price_relabel hd (by omega) (Fin.castAdd 1) (Fin.snoc p₀ y₀) T hT, hsnoc]
    have hR : (∑ e : Fin k, w e * (X.price (by omega) (Fin.snoc (p_e e) (y_e e))).eval (relabelObj F (Fin.castAdd 1) T)) =
        ∑ e : Fin k, w e * (X.price hd (p_e e)).eval T :=
      Finset.sum_congr rfl fun e _ => by
        rw [← X.price_relabel hd (by omega) (Fin.castAdd 1) (Fin.snoc (p_e e) (y_e e)) T hT, hsnoc]
    rw [hR]; exact hbase T hT
  have hcast : ∀ (p : Fin d → X.carrier) (y : X.carrier) (i : Fin d),
      Fin.snoc (α := fun _ => X.carrier) p y (Fin.castAdd 1 i) = p i := fun p y i =>
    Fin.snoc_castSucc (α := fun _ => X.carrier) y p i
  refine hBusProp.2.1 hd w (X.price (by omega) (Fin.snoc p₀ y₀))
    (fun e => X.price (by omega) (Fin.snoc (p_e e) (y_e e))) hw hbase' ⟨a, b, ?_, ?_, ?_⟩
  · simp only [X.price_edge, hcast, Fin.snoc_last]; exact hseg₀
  · simp only [X.price_edge, hcast, Fin.snoc_last]; exact hdistL
  · simp only [X.price_edge, hcast, Fin.snoc_last]; exact hdistR

/-! ### Section 4B: `HullExpr`, `X_hull`, `g_w`, `γ_π`, and transfer of `(eq:star)` -/

/-- Formal segment expressions over a base set `α`. -/
private inductive HullExpr (α : Type) : Type
  | leaf : α → HullExpr α
  | seg : HullExpr α → HullExpr α → (t : ℝ) → 0 ≤ t → t ≤ 1 → HullExpr α

namespace HullExpr

private def size {α : Type} : HullExpr α → ℕ
  | leaf _ => 0
  | seg a b _ _ _ => a.size + b.size + 1

private noncomputable def eval {F α : Type} [Field F] (X : SpectralSpace F) (f : α → X.carrier) :
    HullExpr α → X.carrier
  | leaf a => f a
  | seg a b t _ _ => X.seg (a.eval X f) (b.eval X f) t

private def map {α β : Type} (φ : α → β) : HullExpr α → HullExpr β
  | leaf a => leaf (φ a)
  | seg a b t h0 h1 => seg (a.map φ) (b.map φ) t h0 h1

private lemma eval_map {F α β : Type} [Field F] (X : SpectralSpace F) (f : β → X.carrier) (φ : α → β)
    (e : HullExpr α) : (e.map φ).eval X f = e.eval X (f ∘ φ) := by
  induction e with
  | leaf a => rfl
  | seg a b t h0 h1 iha ihb => dsimp only [map, eval]; rw [iha, ihb]

private def leaves {α : Type} : HullExpr α → List α
  | leaf a => [a]
  | seg a b _ _ _ => a.leaves ++ b.leaves

/-- Recursive segment-distance predicate for transferring weighted price inequalities through `HullExpr`. -/
private def IsSegGood {F α : Type} [Field F] (X : SpectralSpace F) {k : ℕ} (w : Fin k → ℝ)
    (f₀ : α → X.carrier) (f_e : Fin k → α → X.carrier) : HullExpr α → Prop
  | leaf _ => True
  | seg a b _ _ _ =>
      IsSegGood X w f₀ f_e a ∧ IsSegGood X w f₀ f_e b ∧
      ∑ e : Fin k, w e * dist (a.eval X (f_e e)) (b.eval X (f_e e)) ≤ dist (a.eval X f₀) (b.eval X f₀)

/-- Transfer a weighted price inequality from leaves `α` to arbitrary `HullExpr α` tuples satisfying `IsSegGood`. -/
private lemma price_ineq {F α : Type} [Field F] (hBusProp : BusPropType F) (X : SpectralSpace F)
    {k : ℕ} (w : Fin k → ℝ) (hw : ∀ e, 0 ≤ w e)
    (f₀ : α → X.carrier) (f_e : Fin k → α → X.carrier)
    (hbase : ∀ {d : ℕ} (hd : 1 < d) (as : Fin d → α) (T : MME.TensorObj F d), T.t ≠ 0 →
      (X.price hd (f₀ ∘ as)).eval T ≤ ∑ e : Fin k, w e * (X.price hd (f_e e ∘ as)).eval T) :
    ∀ (N : ℕ) {r : ℕ} (hr : 1 < r) (es : Fin r → HullExpr α),
      (∑ i : Fin r, (es i).size) ≤ N →
      (∀ i, IsSegGood X w f₀ f_e (es i)) →
      ∀ T : MME.TensorObj F r, T.t ≠ 0 →
        (X.price hr (fun i => (es i).eval X f₀)).eval T ≤
          ∑ e : Fin k, w e * (X.price hr (fun i => (es i).eval X (f_e e))).eval T := by
  intro N
  induction N with
  | zero =>
    intro r hr es hsz _ T hT
    have hleaf : ∀ i : Fin r, ∃ a : α, es i = leaf a := fun i => by
      have hi : (es i).size = 0 := Nat.eq_zero_of_le_zero
        (le_trans (Finset.single_le_sum (f := fun j => (es j).size) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)) hsz)
      cases h : es i with
      | leaf a => exact ⟨a, rfl⟩
      | seg a b t h0 h1 => rw [h] at hi; simp [size] at hi
    choose as has using hleaf
    have h0 : (fun i => (es i).eval X f₀) = f₀ ∘ as := funext fun i => by rw [has i]; rfl
    have he : ∀ e, (fun i => (es i).eval X (f_e e)) = f_e e ∘ as := fun e => funext fun i => by rw [has i]; rfl
    rw [h0]
    simp only [he]
    exact hbase hr as T hT
  | succ N ihN =>
    intro r hr es hsz hgood T hT
    by_cases hall : ∀ i : Fin r, (es i).size = 0
    · exact ihN hr es (by simp [hall]) hgood T hT
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      cases h_eq : es i₀ with
      | leaf a => rw [h_eq] at hi₀; exact absurd rfl hi₀
      | seg a b t h0 h1 =>
        let es' : Fin (r + 1) → HullExpr α :=
          Fin.snoc (Function.update es i₀ a) b
        have hsz' : (∑ j : Fin (r + 1), (es' j).size) ≤ N := by
          rw [Fin.sum_univ_castSucc]
          have hlast : (es' (Fin.last r)).size = b.size := congrArg size (Fin.snoc_last _ _)
          have hhead : (∑ i : Fin r, (es' i.castSucc).size) + (es i₀).size =
              (∑ i : Fin r, (es i).size) + a.size := by
            have h1 : ∀ i : Fin r, (es' i.castSucc).size =
                if i = i₀ then a.size else (es i).size := fun i => by
              dsimp only [es']; rw [Fin.snoc_castSucc]; by_cases hi : i = i₀ <;> simp [hi]
            simp only [h1]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ (fun i => (es i).size) (Finset.mem_univ i₀), if_pos rfl]
            have hrest : ∑ i ∈ Finset.univ.erase i₀, (if i = i₀ then a.size else (es i).size) =
                ∑ i ∈ Finset.univ.erase i₀, (es i).size :=
              Finset.sum_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)
            rw [hrest]; ring
          have hsi₀ : (es i₀).size = a.size + b.size + 1 := by rw [h_eq]; rfl
          omega
        have hgood₀ := hgood i₀
        rw [h_eq] at hgood₀
        have hgood' : ∀ j : Fin (r + 1), IsSegGood X w f₀ f_e (es' j) := fun j => by
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simp only [es', Fin.snoc_last]; exact hgood₀.2.1
          · simp only [es', Fin.snoc_castSucc]
            by_cases hi : i = i₀
            · subst hi; simp [hgood₀.1]
            · simp [hi, hgood i]
        have hbase' := ihN (by omega : 1 < r + 1) es' hsz' hgood'
        let p₀ : Fin (r + 1) → X.carrier := fun j => (es' j).eval X f₀
        let p_e : Fin k → Fin (r + 1) → X.carrier := fun e j => (es' j).eval X (f_e e)
        have hpa : p₀ i₀.castSucc = a.eval X f₀ := by simp [p₀, es']
        have hpb : p₀ (Fin.last r) = b.eval X f₀ := congrArg (eval X f₀) (Fin.snoc_last _ _)
        have hpa_e : ∀ e, p_e e i₀.castSucc = a.eval X (f_e e) := fun e => by simp [p_e, es']
        have hpb_e : ∀ e, p_e e (Fin.last r) = b.eval X (f_e e) := fun e => congrArg (eval X (f_e e)) (Fin.snoc_last _ _)
        have hpers := seg_persist_spectral hBusProp X (by omega : 1 < r + 1) w hw p₀ p_e hbase'
          i₀.castSucc (Fin.last r) (X.seg (a.eval X f₀) (b.eval X f₀) t)
          (fun e => X.seg (a.eval X (f_e e)) (b.eval X (f_e e)) t)
          (by rw [hpa, hpb, X.seg_dist_left _ _ t h0 h1, X.seg_dist_right _ _ t h0 h1]; ring)
          (by
            simp only [hpa_e, hpa, X.seg_dist_left _ _ t h0 h1]
            have hmul : (∑ e : Fin k, w e * (t * dist (a.eval X (f_e e)) (b.eval X (f_e e)))) =
                t * ∑ e : Fin k, w e * dist (a.eval X (f_e e)) (b.eval X (f_e e)) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
            rw [hmul]; exact mul_le_mul_of_nonneg_left hgood₀.2.2 h0)
          (by
            simp only [hpb_e, hpb, X.seg_dist_right _ _ t h0 h1]
            have hmul : (∑ e : Fin k, w e * ((1 - t) * dist (a.eval X (f_e e)) (b.eval X (f_e e)))) =
                (1 - t) * ∑ e : Fin k, w e * dist (a.eval X (f_e e)) (b.eval X (f_e e)) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
            rw [hmul]; exact mul_le_mul_of_nonneg_left hgood₀.2.2 (by linarith))
        let g : Fin r → Fin (r + 1 + 1) := fun i =>
          if i = i₀ then Fin.last (r + 1) else i.castSucc.castSucc
        have hg₀ : Fin.snoc p₀ (X.seg (a.eval X f₀) (b.eval X f₀) t) ∘ g = fun i => (es i).eval X f₀ :=
          funext fun i => by
            dsimp only [Function.comp_apply, g]
            by_cases hi : i = i₀
            · subst hi; simp [h_eq, eval]
            · rw [if_neg hi]; simp [p₀, es', hi]
        have hge : ∀ e, Fin.snoc (p_e e) (X.seg (a.eval X (f_e e)) (b.eval X (f_e e)) t) ∘ g =
            fun i => (es i).eval X (f_e e) := fun e => funext fun i => by
          dsimp only [Function.comp_apply, g]
          by_cases hi : i = i₀
          · subst hi; simp [h_eq, eval]
          · rw [if_neg hi]; simp [p_e, es', hi]
        have hrel_ne : (relabelObj F g T).t ≠ 0 := by
          obtain ⟨nT, cT, _, hT_iso⟩ := exists_coordTensor_iso T
          have hcT : (⟨nT, cT⟩ : CoordObj F r).NeZero := (coordTensor_ne_zero_iff nT cT).mp (by
            intro h0; apply hT; obtain ⟨φ, hφ⟩ := hT_iso.1; rw [h0, map_zero] at hφ; exact hφ.symm)
          intro h0; apply (coordTensor_ne_zero_iff _ _).mpr (CoordObj.relabel_neZero g hcT)
          obtain ⟨ψ, hψ⟩ := MME.TensorObj.Restrict.trans (coordTensor_relabel_iso g ⟨nT, cT⟩).2
            (LaurentCtx.relabelObj_map_restrict g hT_iso.2)
          rw [h0, map_zero] at hψ; exact hψ.symm
        have hfin := hpers (relabelObj F g T) hrel_ne
        rw [← X.price_relabel hr (by omega) g _ T hT, hg₀] at hfin
        have hR : (∑ e : Fin k, w e * (X.price (by omega) (Fin.snoc (p_e e) _)).eval (relabelObj F g T)) =
            ∑ e : Fin k, w e * (X.price hr (fun i => (es i).eval X (f_e e))).eval T :=
          Finset.sum_congr rfl fun e _ => by
            rw [← X.price_relabel hr (by omega) g _ T hT, hge e]
        rwa [hR] at hfin

/-- Equal prices on leaves `α` extend to equal prices on all `HullExpr α` tuples! -/
private lemma price_eq_of_base_eq {F α : Type} [Field F] (hBusProp : BusPropType F) (X : SpectralSpace F)
    (f₀ f₁ : α → X.carrier)
    (hbase : ∀ {d : ℕ} (hd : 1 < d) (as : Fin d → α) (T : MME.TensorObj F d), T.t ≠ 0 →
      (X.price hd (f₁ ∘ as)).eval T = (X.price hd (f₀ ∘ as)).eval T) :
    ∀ (N : ℕ) {r : ℕ} (hr : 1 < r) (es : Fin r → HullExpr α),
      (∑ i : Fin r, (es i).size) ≤ N →
      ∀ T : MME.TensorObj F r, T.t ≠ 0 →
        (X.price hr (fun i => (es i).eval X f₁)).eval T =
          (X.price hr (fun i => (es i).eval X f₀)).eval T := by
  intro N; induction N with
  | zero =>
    intro r hr es hsz T hT
    have hleaf : ∀ i : Fin r, ∃ a : α, es i = leaf a := fun i => by
      have hi : (es i).size = 0 := Nat.eq_zero_of_le_zero
        (le_trans (Finset.single_le_sum (f := fun j => (es j).size) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)) hsz)
      cases h : es i with
      | leaf a => exact ⟨a, rfl⟩
      | seg a b t h0 h1 => rw [h] at hi; simp [size] at hi
    choose as has using hleaf
    have h0 : (fun i => (es i).eval X f₀) = f₀ ∘ as := funext fun i => by rw [has i]; rfl
    have h1 : (fun i => (es i).eval X f₁) = f₁ ∘ as := funext fun i => by rw [has i]; rfl
    rw [h0, h1]; exact hbase hr as T hT
  | succ N ihN =>
    intro r hr es hsz T hT
    have hdist_sub : ∀ e₁ e₂ : HullExpr α, e₁.size + e₂.size ≤ N →
        dist (e₁.eval X f₁) (e₂.eval X f₁) = dist (e₁.eval X f₀) (e₂.eval X f₀) := fun e₁ e₂ hle => by
      have heq := ihN (by omega : 1 < 2) ![e₁, e₂] (by simpa [Fin.sum_univ_two] using hle)
        (edgeObj F 2 0 1 2) (edgeObj_t_ne_zero (0 : Fin 2) 1 (by omega))
      rw [(price_basics.2.2.1 F (by omega) _).2.2.2.2.2 0 1 2 (by omega),
          (price_basics.2.2.1 F (by omega) _).2.2.2.2.2 0 1 2 (by omega),
          X.price_edge, X.price_edge] at heq
      have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      simpa using mul_right_cancel₀ hlog2 heq
    have hgood10 : ∀ e : HullExpr α, e.size ≤ N + 1 → IsSegGood X ![1] f₀ ![f₁] e := by
      intro e; induction e with
      | leaf _ => intro _; trivial
      | seg a b t h0 h1 iha ihb =>
        intro hs; dsimp only [size] at hs
        refine ⟨iha (by omega), ihb (by omega), ?_⟩
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]
        exact le_of_eq (hdist_sub a b (by omega))
    have hgood01 : ∀ e : HullExpr α, e.size ≤ N + 1 → IsSegGood X ![1] f₁ ![f₀] e := by
      intro e; induction e with
      | leaf _ => intro _; trivial
      | seg a b t h0 h1 iha ihb =>
        intro hs; dsimp only [size] at hs
        refine ⟨iha (by omega), ihb (by omega), ?_⟩
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]
        exact le_of_eq (hdist_sub a b (by omega)).symm
    have hle1 := price_ineq hBusProp X ![1] (fun i => by fin_cases i; exact zero_le_one) f₁ ![f₀]
      (fun hd as T' hT' => by simp [hbase hd as T' hT']) (N + 1) hr es hsz
      (fun i => hgood01 (es i) (le_trans (Finset.single_le_sum (f := fun j => (es j).size) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)) hsz)) T hT
    have hle2 := price_ineq hBusProp X ![1] (fun i => by fin_cases i; exact zero_le_one) f₀ ![f₁]
      (fun hd as T' hT' => by simp [hbase hd as T' hT']) (N + 1) hr es hsz
      (fun i => hgood10 (es i) (le_trans (Finset.single_le_sum (f := fun j => (es j).size) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)) hsz)) T hT
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul] at hle1 hle2
    exact le_antisymm hle1 hle2

end HullExpr

/-- Packaged ultrametric leaf space output from Step 1 zoom-in. -/
private structure TreeSpace {F : Type} [Field F] [Infinite F] (L : LaurentCtx F) where
  X : SpectralSpace F
  Λ : L.K0Sub → X.carrier
  hshift : ∀ (w : L.K0Sub) {r : ℕ} (hr : 1 < r) (zs : Fin r → L.K0Sub) (T : MME.TensorObj F r), T.t ≠ 0 →
    (X.price hr (fun i => Λ ⟨(zs i).1 + w.1, L.K0_add (zs i).2 w.2⟩)).eval T =
      (X.price hr (Λ ∘ zs)).eval T
  hperm : ∀ (π : Equiv.Perm ℕ) {r : ℕ} (hr : 1 < r) (zs : Fin r → L.K0Sub) (T : MME.TensorObj F r), T.t ≠ 0 →
    (X.price hr (fun i => Λ ⟨L.σ_K (LaurentCtx.liftPerm π) (zs i).1, L.K0_perm π (zs i).2⟩)).eval T =
      (X.price hr (Λ ∘ zs)).eval T
  hdist_uVar : ∀ (q : ℚ) (u : ℕ),
    dist (Λ L.k0Zero) (Λ ⟨tPowK F q * L.uVar u, L.K0_mul (L.K0_tPow q) (L.K0_uVar u)⟩) =
      2 * max 0 (1 - (q : ℝ))
  hdist_le : ∀ (z₁ z₂ : L.K0Sub) (q : ℚ), (q : WithTop ℚ) ≤ L.ν (z₁.1 - z₂.1) →
    dist (Λ z₁) (Λ z₂) ≤ 2 * max 0 (1 - (q : ℝ))
  hstar : ∀ {r : ℕ} (hr : 1 < r) (T : MME.TensorObj F r), T.t ≠ 0 →
    ∀ (a b_dir : Fin r → FieldK F) (S_var : Finset ℕ) (r_inf : ℚ)
      (hab : ∀ i, a i ∈ L.K0 ∧ b_dir i ∈ L.K0),
      (∀ i, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
        L.σ_K π (a i) = a i ∧ L.σ_K π (b_dir i) = b_dir i) →
      0 < r_inf →
      ∀ (u : ℕ), u ∉ S_var →
      let evalΛ (c : FieldK F) (hc : c ∈ L.K0) : ℝ :=
        (X.price hr (fun i => Λ ⟨a i + b_dir i * c, L.K0_add (hab i).1 (L.K0_mul (hab i).2 hc)⟩)).eval T
      (∀ c : FieldK F, ∀ hcO : c ∈ L.O0, evalΛ c hcO.1 ≤ evalΛ (L.uVar u) (L.K0_uVar u)) ∧
      evalΛ (L.uVar u) (L.K0_uVar u) ≤
        evalΛ (tPowK F (-r_inf) * L.uVar u) (L.K0_mul (L.K0_tPow (-r_inf)) (L.K0_uVar u)) ∧
      (∀ (k : ℕ) (c : Fin k → FieldK F) (r_j : Fin k → ℚ) (hc_O : ∀ j, c j ∈ L.O0),
        (∀ j, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) → L.σ_K π (c j) = c j) →
        (∀ i j, i ≠ j → L.ν (c i - c j) = 0) →
        (∀ j, 0 < r_j j) →
          ∑ j : Fin k, (evalΛ (L.uVar u) (L.K0_uVar u) -
              evalΛ (c j + tPowK F (r_j j) * L.uVar u)
                (L.K0_add (hc_O j).1 (L.K0_mul (L.K0_tPow (r_j j)) (L.K0_uVar u)))) / (r_j j : ℝ) ≤
            (evalΛ (tPowK F (-r_inf) * L.uVar u) (L.K0_mul (L.K0_tPow (-r_inf)) (L.K0_uVar u)) -
              evalΛ (L.uVar u) (L.K0_uVar u)) / (r_inf : ℝ))


/-! ### Section 4D: Exact leaf metric, ultrametric tree `Θ`, and harmonic-depth star inequality -/

namespace LaurentCtx

variable {F : Type} [Field F] [Infinite F] 
variable (L : LaurentCtx F)

private lemma ν_one : L.ν (1 : FieldK F) = 0 := by
  rw [← tPowK_zero F, L.ν_tPow]; rfl

private lemma ν_add_eq_left_of_lt {x y : FieldK F} {q : ℚ} (hx : L.ν x = ↑q)
    (hxy : (q : WithTop ℚ) < L.ν y) : L.ν (x + y) = ↑q := by
  have hge : (q : WithTop ℚ) ≤ L.ν (x + y) := by
    have h1 := L.ν_add x y
    rw [hx, min_eq_left (le_of_lt hxy)] at h1; exact h1
  apply le_antisymm _ hge
  by_contra hgt; push Not at hgt
  have h1 := L.ν_add (x + y) (-y)
  rw [add_neg_cancel_right, hx, L.ν_neg] at h1
  exact not_lt_of_ge h1 (lt_min hgt hxy)

private lemma ν_sub_eq_left_of_lt {x y : FieldK F} {q : ℚ} (hx : L.ν x = ↑q)
    (hxy : (q : WithTop ℚ) < L.ν y) : L.ν (x - y) = ↑q := by
  rw [sub_eq_add_neg]; exact L.ν_add_eq_left_of_lt hx (by rw [L.ν_neg]; exact hxy)

private lemma exists_neg_anchor (S : Finset L.K0Sub) (Ls : Finset ℚ) :
    ∃ N : ℚ, (∀ z ∈ S, ((-N : ℚ) : WithTop ℚ) < L.ν z.1) ∧ (∀ ℓ ∈ Ls, -N < ℓ) := by
  let q_of (z : L.K0Sub) : ℚ :=
    if h : z.1 = 0 then 0 else (L.V.ν_eq_coe_of_ne_zero h).choose
  let Q : Finset ℚ := S.image q_of ∪ Ls
  let M : ℚ := ∑ q ∈ Q, |q|
  refine ⟨M + 1, fun z hz => ?_, fun ℓ hℓ => ?_⟩
  · rcases eq_or_ne z.1 0 with h0 | hne
    · rw [h0, L.ν_zero]; exact WithTop.coe_lt_top _
    · have hq : L.ν z.1 = ↑(q_of z) := by
        dsimp only [q_of]; rw [dif_neg hne]; exact (L.V.ν_eq_coe_of_ne_zero hne).choose_spec
      rw [hq]; apply WithTop.coe_lt_coe.mpr
      have hle : |q_of z| ≤ M := Finset.single_le_sum (f := fun q : ℚ => |q|) (fun _ _ => abs_nonneg _)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem q_of hz))
      linarith [neg_abs_le (q_of z)]
  · have hle : |ℓ| ≤ M := Finset.single_le_sum (f := fun q : ℚ => |q|) (fun _ _ => abs_nonneg _)
      (Finset.mem_union_right _ hℓ)
    linarith [neg_abs_le ℓ]

end LaurentCtx

namespace TreeSpace

variable {F : Type} [Field F] [Infinite F] 
variable {L : LaurentCtx F} (TS : TreeSpace L)

private lemma shift_dist (w z₁ z₂ : L.K0Sub) :
    dist (TS.Λ ⟨z₁.1 + w.1, L.K0_add z₁.2 w.2⟩) (TS.Λ ⟨z₂.1 + w.1, L.K0_add z₂.2 w.2⟩) =
      dist (TS.Λ z₁) (TS.Λ z₂) := by
  have h := TS.hshift w (by omega : 1 < 2) ![z₁, z₂] (edgeObj F 2 0 1 2) (edgeObj_t_ne_zero (0 : Fin 2) 1 (by omega))
  rw [(price_basics.2.2.1 F (by omega) _).2.2.2.2.2 0 1 2 (by omega),
      (price_basics.2.2.1 F (by omega) _).2.2.2.2.2 0 1 2 (by omega),
      TS.X.price_edge, TS.X.price_edge] at h
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  simpa using mul_right_cancel₀ hlog2 h

private lemma leaf_eq_of_ge_one (z₁ z₂ : L.K0Sub) (h : (1 : WithTop ℚ) ≤ L.ν (z₁.1 - z₂.1)) :
    TS.Λ z₁ = TS.Λ z₂ := by
  have hle := TS.hdist_le z₁ z₂ 1 h
  norm_num at hle
  exact hle

/-- Exact leaf metric `d(Λ_z, Λ_{z'}) = 2 * max 0 (1 - ν(z - z'))`. -/
private lemma leaf_dist (z₁ z₂ : L.K0Sub) (q : ℚ) (hq : L.ν (z₁.1 - z₂.1) = ↑q) :
    dist (TS.Λ z₁) (TS.Λ z₂) = 2 * max 0 (1 - (q : ℝ)) := by
  apply le_antisymm (TS.hdist_le z₁ z₂ q (le_of_eq hq.symm))
  rcases le_or_gt (1 : ℝ) (q : ℝ) with hq1 | hq1
  · rw [max_eq_left (by linarith : 1 - (q : ℝ) ≤ 0), mul_zero]; exact dist_nonneg
  · rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - (q : ℝ))]
    have hq_lt : q < 1 := by exact_mod_cast hq1
    let v : FieldK F := tPowK F (-q) * (z₂.1 - z₁.1)
    have hv_K0 : v ∈ L.K0 := L.K0_mul (L.K0_tPow (-q)) (L.K0_sub z₂.2 z₁.2)
    have hν_21 : L.ν (z₂.1 - z₁.1) = ↑q := by rw [← neg_sub, L.ν_neg, hq]
    have hv_ν : L.ν v = 0 := by
      dsimp only [v]; rw [L.ν_mul, L.ν_tPow, hν_21, ← WithTop.coe_add, neg_add_cancel]; rfl
    have hv_O0 : v ∈ L.O0 := ⟨hv_K0, by rw [hv_ν]⟩
    have ⟨S₁, hS₁⟩ := z₁.2
    have ⟨Sv, hSv⟩ := hv_K0
    let S_var : Finset ℕ := S₁ ∪ Sv
    let u : ℕ := S_var.sup id + 1
    have hu_not : u ∉ S_var := fun h => by
      have hle : u ≤ S_var.sup id := Finset.le_sup (f := id) h
      omega
    let a : Fin 2 → FieldK F := ![z₁.1, z₁.1]
    let b_dir : Fin 2 → FieldK F := ![0, tPowK F q]
    have hab : ∀ i : Fin 2, a i ∈ L.K0 ∧ b_dir i ∈ L.K0 := fun i => by
      fin_cases i
      · exact ⟨z₁.2, L.K0_zero⟩
      · exact ⟨z₁.2, L.K0_tPow q⟩
    have hab_supp : ∀ i : Fin 2, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
        L.σ_K π (a i) = a i ∧ L.σ_K π (b_dir i) = b_dir i := fun i π hπ => by
      have h1 := hS₁ π fun n hn => hπ n (Finset.mem_union_left _ hn)
      fin_cases i
      · exact ⟨h1, map_zero _⟩
      · exact ⟨h1, L.σ_tPow π q⟩
    have hst := (TS.hstar (by omega : 1 < 2) (edgeObj F 2 0 1 2)
      (edgeObj_t_ne_zero (0 : Fin 2) 1 (by omega)) a b_dir S_var 1 hab hab_supp zero_lt_one u hu_not).2.2
      2 ![0, v] ![1 - q, 1 - q]
      (fun j => by
        fin_cases j
        · change (0 : FieldK F) ∈ L.O0; exact ⟨L.K0_zero, by rw [L.ν_zero]; exact le_top⟩
        · change v ∈ L.O0; exact hv_O0)
      (fun j π hπ => by
        fin_cases j
        · change L.σ_K π 0 = 0; exact map_zero _
        · change L.σ_K π v = v; exact hSv π fun n hn => hπ n (Finset.mem_union_right _ hn))
      (fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · change L.ν (0 - v) = 0; rw [zero_sub, L.ν_neg, hv_ν]
        · change L.ν (v - 0) = 0; rw [sub_zero, hv_ν]
        · exact absurd rfl hij)
      (fun j => by fin_cases j <;> exact sub_pos.mpr hq_lt)
    dsimp only at hst
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hst
    have heval : ∀ (c : FieldK F) (hc : c ∈ L.K0),
        (TS.X.price (by omega : 1 < 2) (fun i => TS.Λ ⟨a i + b_dir i * c, L.K0_add (hab i).1 (L.K0_mul (hab i).2 hc)⟩)).eval (edgeObj F 2 0 1 2) =
          dist (TS.Λ z₁) (TS.Λ ⟨z₁.1 + tPowK F q * c, L.K0_add z₁.2 (L.K0_mul (L.K0_tPow q) hc)⟩) * Real.log 2 := fun c hc => by
      rw [(price_basics.2.2.1 F (by omega) _).2.2.2.2.2 0 1 2 (by omega), TS.X.price_edge, Nat.cast_ofNat]
      congr 1
      exact congrArg₂ dist (congrArg TS.Λ (Subtype.ext (by simp [a, b_dir])))
        (congrArg TS.Λ (Subtype.ext (by simp [a, b_dir])))
    have hPu : dist (TS.Λ z₁) (TS.Λ ⟨z₁.1 + tPowK F q * L.uVar u, L.K0_add z₁.2 (L.K0_mul (L.K0_tPow q) (L.K0_uVar u))⟩) =
        2 * (1 - (q : ℝ)) := by
      have hsh := TS.shift_dist z₁ L.k0Zero ⟨tPowK F q * L.uVar u, L.K0_mul (L.K0_tPow q) (L.K0_uVar u)⟩
      have h1 : (⟨L.k0Zero.1 + z₁.1, L.K0_add L.k0Zero.2 z₁.2⟩ : L.K0Sub) = z₁ := Subtype.ext (zero_add z₁.1)
      have h2 : (⟨tPowK F q * L.uVar u + z₁.1, L.K0_add (L.K0_mul (L.K0_tPow q) (L.K0_uVar u)) z₁.2⟩ : L.K0Sub) =
          ⟨z₁.1 + tPowK F q * L.uVar u, L.K0_add z₁.2 (L.K0_mul (L.K0_tPow q) (L.K0_uVar u))⟩ := Subtype.ext (add_comm _ _)
      rw [h1, h2, TS.hdist_uVar q u, max_eq_right (by linarith : (0 : ℝ) ≤ 1 - (q : ℝ))] at hsh
      exact hsh
    have hP0 : dist (TS.Λ z₁) (TS.Λ ⟨z₁.1 + tPowK F q * (0 + tPowK F (1 - q) * L.uVar u),
        L.K0_add z₁.2 (L.K0_mul (L.K0_tPow q) (L.K0_add L.K0_zero (L.K0_mul (L.K0_tPow _) (L.K0_uVar u))))⟩) = 0 := by
      have heq := TS.leaf_eq_of_ge_one z₁ ⟨z₁.1 + tPowK F q * (0 + tPowK F (1 - q) * L.uVar u),
        L.K0_add z₁.2 (L.K0_mul (L.K0_tPow q) (L.K0_add L.K0_zero (L.K0_mul (L.K0_tPow _) (L.K0_uVar u))))⟩ (by
        have hsub : z₁.1 - (z₁.1 + tPowK F q * (0 + tPowK F (1 - q) * L.uVar u)) = -(tPowK F 1 * L.uVar u) := by
          rw [zero_add, ← mul_assoc, ← tPowK_add, show q + (1 - q) = 1 by ring]; ring
        change (1 : WithTop ℚ) ≤ L.ν (z₁.1 - (z₁.1 + tPowK F q * (0 + tPowK F (1 - q) * L.uVar u)))
        rw [hsub, L.ν_neg, L.ν_tPow_uVar]; exact le_refl _)
      rw [heq, dist_self]
    have hP1 : dist (TS.Λ z₁) (TS.Λ ⟨z₁.1 + tPowK F q * (v + tPowK F (1 - q) * L.uVar u),
        L.K0_add z₁.2 (L.K0_mul (L.K0_tPow q) (L.K0_add hv_K0 (L.K0_mul (L.K0_tPow _) (L.K0_uVar u))))⟩) =
        dist (TS.Λ z₁) (TS.Λ z₂) := by
      have heq := TS.leaf_eq_of_ge_one z₂ ⟨z₁.1 + tPowK F q * (v + tPowK F (1 - q) * L.uVar u),
        L.K0_add z₁.2 (L.K0_mul (L.K0_tPow q) (L.K0_add hv_K0 (L.K0_mul (L.K0_tPow _) (L.K0_uVar u))))⟩ (by
        have hzv : z₁.1 + tPowK F q * v = z₂.1 := by dsimp only [v]; rw [← mul_assoc, tPowK_mul_neg, one_mul]; ring
        have hsub : z₂.1 - (z₁.1 + tPowK F q * (v + tPowK F (1 - q) * L.uVar u)) = -(tPowK F 1 * L.uVar u) := by
          rw [mul_add, ← add_assoc, hzv, ← mul_assoc, ← tPowK_add, show q + (1 - q) = 1 by ring]; ring
        change (1 : WithTop ℚ) ≤ L.ν (z₂.1 - (z₁.1 + tPowK F q * (v + tPowK F (1 - q) * L.uVar u)))
        rw [hsub, L.ν_neg, L.ν_tPow_uVar]; exact le_refl _)
      rw [heq]
    have hPinf : dist (TS.Λ z₁) (TS.Λ ⟨z₁.1 + tPowK F q * (tPowK F (-1) * L.uVar u),
        L.K0_add z₁.2 (L.K0_mul (L.K0_tPow q) (L.K0_mul (L.K0_tPow (-1)) (L.K0_uVar u)))⟩) =
        2 * (1 - (q : ℝ)) + 2 := by
      have hsh := TS.shift_dist z₁ L.k0Zero ⟨tPowK F (q + -1) * L.uVar u, L.K0_mul (L.K0_tPow _) (L.K0_uVar u)⟩
      have h1 : (⟨L.k0Zero.1 + z₁.1, L.K0_add L.k0Zero.2 z₁.2⟩ : L.K0Sub) = z₁ := Subtype.ext (zero_add z₁.1)
      have h2 : (⟨tPowK F (q + -1) * L.uVar u + z₁.1,
          L.K0_add (L.K0_mul (L.K0_tPow _) (L.K0_uVar u)) z₁.2⟩ : L.K0Sub) =
          ⟨z₁.1 + tPowK F q * (tPowK F (-1) * L.uVar u),
          L.K0_add z₁.2 (L.K0_mul (L.K0_tPow q) (L.K0_mul (L.K0_tPow (-1)) (L.K0_uVar u)))⟩ :=
        Subtype.ext (by dsimp only; rw [tPowK_add]; ring)
      rw [h1, h2, TS.hdist_uVar (q + -1) u] at hsh
      rw [hsh]; push_cast; rw [max_eq_right (by linarith)]; ring
    rw [heval (L.uVar u) (L.K0_uVar u),
      heval (0 + tPowK F (1 - q) * L.uVar u) (L.K0_add L.K0_zero (L.K0_mul (L.K0_tPow _) (L.K0_uVar u))),
      heval (v + tPowK F (1 - q) * L.uVar u) (L.K0_add hv_K0 (L.K0_mul (L.K0_tPow _) (L.K0_uVar u))),
      heval (tPowK F (-1) * L.uVar u) (L.K0_mul (L.K0_tPow (-1)) (L.K0_uVar u)),
      hPu, hP0, hP1, hPinf] at hst
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hcast1q : ((1 - q : ℚ) : ℝ) = 1 - (q : ℝ) := by push_cast; ring
    have hcast1 : ((1 : ℚ) : ℝ) = 1 := by norm_num
    rw [hcast1q, hcast1] at hst
    have hsimp : (2 * (1 - (q : ℝ)) * Real.log 2 - 0 * Real.log 2) / (1 - (q : ℝ)) +
        (2 * (1 - (q : ℝ)) * Real.log 2 - dist (TS.Λ z₁) (TS.Λ z₂) * Real.log 2) / (1 - (q : ℝ)) =
        (4 * (1 - (q : ℝ)) - dist (TS.Λ z₁) (TS.Λ z₂)) / (1 - (q : ℝ)) * Real.log 2 := by
      field_simp [ne_of_gt (sub_pos.mpr hq1)]; ring
    have hsimpR : ((2 * (1 - (q : ℝ)) + 2) * Real.log 2 - 2 * (1 - (q : ℝ)) * Real.log 2) / 1 = 2 * Real.log 2 := by ring
    rw [hsimp, hsimpR] at hst
    have hdiv := le_of_mul_le_mul_right hst hlog2
    have hmul := (div_le_iff₀ (sub_pos.mpr hq1)).mp hdiv
    linarith

/-- Midpoint bound `d(μ, Λ_{b₀ + v u}) ≤ 1 - q` via Proposition 3.2(1) (`seg_persist_spectral`). -/
private lemma midpoint_dist_uVar (hBusProp : BusPropType F) (b₀ v : FieldK F)
    (hb₀ : b₀ ∈ L.K0) (hv : v ∈ L.K0) (q : ℚ) (hq : L.ν v = ↑q) (hq1 : q < 1)
    (S_var : Finset ℕ)
    (hsupp : ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
      L.σ_K π b₀ = b₀ ∧ L.σ_K π v = v)
    (u : ℕ) (hu : u ∉ S_var) :
    let μ := TS.X.seg (TS.Λ ⟨b₀, hb₀⟩) (TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩) (1 / 2)
    dist μ (TS.Λ ⟨b₀ + v * L.uVar u, L.K0_add hb₀ (L.K0_mul hv (L.K0_uVar u))⟩) ≤ 1 - (q : ℝ) := by
  intro μ
  let η : ℚ := 1 - q
  have hη_pos : (0 : ℚ) < η := sub_pos.mpr hq1
  have hη_r : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη_pos
  have hη_eq : (η : ℝ) = 1 - (q : ℝ) := by dsimp only [η]; push_cast; ring
  have hd_01 : dist (TS.Λ ⟨b₀, hb₀⟩) (TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩) = 2 * (η : ℝ) := by
    rw [TS.leaf_dist ⟨b₀, hb₀⟩ ⟨b₀ + v, L.K0_add hb₀ hv⟩ q (by
      have : b₀ - (b₀ + v) = -v := by ring
      rw [this, L.ν_neg, hq]), max_eq_right (by linarith), hη_eq]
  have hd_0μ : dist (TS.Λ ⟨b₀, hb₀⟩) μ = (η : ℝ) := by
    dsimp only [μ]; rw [TS.X.seg_dist_left _ _ (1 / 2) (by norm_num) (by norm_num), hd_01]; ring
  have hd_μ1 : dist μ (TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩) = (η : ℝ) := by
    dsimp only [μ]; rw [TS.X.seg_dist_right _ _ (1 / 2) (by norm_num) (by norm_num), hd_01]; ring
  have hbound_rinf : ∀ r_inf : ℚ, 0 < r_inf →
      dist μ (TS.Λ ⟨b₀ + v * L.uVar u, L.K0_add hb₀ (L.K0_mul hv (L.K0_uVar u))⟩) ≤
        (η : ℝ) + 3 * (η : ℝ) ^ 2 / (2 * (r_inf : ℝ)) := by
    intro r_inf hr_inf
    have hrinf_r : (0 : ℝ) < (r_inf : ℝ) := by exact_mod_cast hr_inf
    let W : ℝ := 2 / (η : ℝ) + 1 / (r_inf : ℝ)
    have hW_pos : 0 < W := by positivity
    let w_wt : Fin 3 → ℝ := ![1 / (W * (η : ℝ)), 1 / (W * (η : ℝ)), 1 / (W * (r_inf : ℝ))]
    have hw_nn : ∀ e : Fin 3, 0 ≤ w_wt e := fun e => by
      fin_cases e
      · change 0 ≤ 1 / (W * (η : ℝ)); positivity
      · change 0 ≤ 1 / (W * (η : ℝ)); positivity
      · change 0 ≤ 1 / (W * (r_inf : ℝ)); positivity
    let a : Fin 3 → FieldK F := ![b₀, b₀ + v, b₀]
    let b_dir : Fin 3 → FieldK F := ![0, 0, v]
    have hab : ∀ i : Fin 3, a i ∈ L.K0 ∧ b_dir i ∈ L.K0 := fun i => by
      fin_cases i
      · exact ⟨hb₀, L.K0_zero⟩
      · exact ⟨L.K0_add hb₀ hv, L.K0_zero⟩
      · exact ⟨hb₀, hv⟩
    have hab_supp : ∀ i : Fin 3, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
        L.σ_K π (a i) = a i ∧ L.σ_K π (b_dir i) = b_dir i := fun i π hπ => by
      have hs := hsupp π hπ
      fin_cases i
      · exact ⟨hs.1, map_zero _⟩
      · exact ⟨by change L.σ_K π (b₀ + v) = b₀ + v; rw [map_add, hs.1, hs.2], map_zero _⟩
      · exact ⟨hs.1, hs.2⟩
    let p₀ : Fin 3 → TS.X.carrier := ![TS.Λ ⟨b₀, hb₀⟩, TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩,
      TS.Λ ⟨b₀ + v * L.uVar u, L.K0_add hb₀ (L.K0_mul hv (L.K0_uVar u))⟩]
    let p_e : Fin 3 → Fin 3 → TS.X.carrier :=
      ![![TS.Λ ⟨b₀, hb₀⟩, TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩, TS.Λ ⟨b₀, hb₀⟩],
        ![TS.Λ ⟨b₀, hb₀⟩, TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩, TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩],
        ![TS.Λ ⟨b₀, hb₀⟩, TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩,
          TS.Λ ⟨b₀ + v * (tPowK F (-r_inf) * L.uVar u), L.K0_add hb₀ (L.K0_mul hv (L.K0_mul (L.K0_tPow _) (L.K0_uVar u)))⟩]]
    have hbase : ∀ T₀ : MME.TensorObj F 3, T₀.t ≠ 0 →
        (TS.X.price (by omega : 1 < 3) p₀).eval T₀ ≤
          ∑ e : Fin 3, w_wt e * (TS.X.price (by omega : 1 < 3) (p_e e)).eval T₀ := by
      intro T₀ hT₀
      have hst := (TS.hstar (by omega : 1 < 3) T₀ hT₀ a b_dir S_var r_inf hab hab_supp hr_inf u hu).2.2
        2 ![0, 1] ![η, η]
        (fun j => by
          fin_cases j
          · change (0 : FieldK F) ∈ L.O0; exact ⟨L.K0_zero, by rw [L.ν_zero]; exact le_top⟩
          · change (1 : FieldK F) ∈ L.O0; exact ⟨L.K0_one, by rw [L.ν_one]⟩)
        (fun j π _ => by
          fin_cases j
          · change L.σ_K π 0 = 0; exact map_zero _
          · change L.σ_K π 1 = 1; exact map_one _)
        (fun i j hij => by
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · change L.ν (0 - 1) = 0; rw [zero_sub, L.ν_neg, L.ν_one]
          · change L.ν (1 - 0) = 0; rw [sub_zero, L.ν_one]
          · exact absurd rfl hij)
        (fun j => by fin_cases j <;> exact hη_pos)
      dsimp only at hst
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one] at hst ⊢
      have hp0_eq : (fun i : Fin 3 => TS.Λ ⟨a i + b_dir i * L.uVar u, L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_uVar u))⟩) = p₀ :=
        funext fun i => by fin_cases i <;> congr 1 <;> exact Subtype.ext (by simp [a, b_dir])
      have hpe0_eq : (fun i : Fin 3 => TS.Λ ⟨a i + b_dir i * (0 + tPowK F η * L.uVar u),
            L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_add L.K0_zero (L.K0_mul (L.K0_tPow η) (L.K0_uVar u))))⟩) = p_e 0 :=
        funext fun i => by
          fin_cases i
          · congr 1; exact Subtype.ext (by simp [a, b_dir])
          · congr 1; exact Subtype.ext (by simp [a, b_dir])
          · apply TS.leaf_eq_of_ge_one
            have hsub : (a 2 + b_dir 2 * (0 + tPowK F η * L.uVar u)) - b₀ = v * (tPowK F η * L.uVar u) := by simp [a, b_dir]
            change (1 : WithTop ℚ) ≤ L.ν ((a 2 + b_dir 2 * (0 + tPowK F η * L.uVar u)) - b₀)
            rw [hsub, L.ν_mul, hq, L.ν_tPow_uVar, ← WithTop.coe_add, show q + η = 1 by dsimp only [η]; ring]; exact le_refl _
      have hpe1_eq : (fun i : Fin 3 => TS.Λ ⟨a i + b_dir i * (1 + tPowK F η * L.uVar u),
            L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_add L.K0_one (L.K0_mul (L.K0_tPow η) (L.K0_uVar u))))⟩) = p_e 1 :=
        funext fun i => by
          fin_cases i
          · congr 1; exact Subtype.ext (by simp [a, b_dir])
          · congr 1; exact Subtype.ext (by simp [a, b_dir])
          · apply TS.leaf_eq_of_ge_one
            have hsub : (a 2 + b_dir 2 * (1 + tPowK F η * L.uVar u)) - (b₀ + v) = v * (tPowK F η * L.uVar u) := by
              simp [a, b_dir]; ring
            change (1 : WithTop ℚ) ≤ L.ν ((a 2 + b_dir 2 * (1 + tPowK F η * L.uVar u)) - (b₀ + v))
            rw [hsub, L.ν_mul, hq, L.ν_tPow_uVar, ← WithTop.coe_add, show q + η = 1 by dsimp only [η]; ring]; exact le_refl _
      have hpe2_eq : (fun i : Fin 3 => TS.Λ ⟨a i + b_dir i * (tPowK F (-r_inf) * L.uVar u),
            L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_mul (L.K0_tPow (-r_inf)) (L.K0_uVar u)))⟩) = p_e 2 :=
        funext fun i => by fin_cases i <;> congr 1 <;> exact Subtype.ext (by simp [a, b_dir])
      rw [hp0_eq, hpe0_eq, hpe1_eq, hpe2_eq] at hst
      set Pu := (TS.X.price (by omega : 1 < 3) p₀).eval T₀
      set P0 := (TS.X.price (by omega : 1 < 3) (p_e 0)).eval T₀
      set P1 := (TS.X.price (by omega : 1 < 3) (p_e 1)).eval T₀
      set P2 := (TS.X.price (by omega : 1 < 3) (p_e 2)).eval T₀
      have hrearr : W * Pu ≤ P0 / (η : ℝ) + P1 / (η : ℝ) + P2 / (r_inf : ℝ) := by
        have h1 : (Pu - P0) / (η : ℝ) + (Pu - P1) / (η : ℝ) = Pu * (2 / (η : ℝ)) - P0 / (η : ℝ) - P1 / (η : ℝ) := by ring
        have h2 : (P2 - Pu) / (r_inf : ℝ) = P2 / (r_inf : ℝ) - Pu * (1 / (r_inf : ℝ)) := by ring
        rw [h1, h2] at hst; dsimp only [W]; linarith
      have hdiv := div_le_div_of_nonneg_right hrearr (le_of_lt hW_pos)
      rw [mul_div_cancel_left₀ _ (ne_of_gt hW_pos)] at hdiv
      have hR : (P0 / (η : ℝ) + P1 / (η : ℝ) + P2 / (r_inf : ℝ)) / W =
          w_wt 0 * P0 + w_wt 1 * P1 + w_wt 2 * P2 := by
        dsimp only [w_wt]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        field_simp [ne_of_gt hW_pos, ne_of_gt hη_r, ne_of_gt hrinf_r]
      rw [← hR]; exact hdiv
    let y_e : Fin 3 → TS.X.carrier := ![TS.Λ ⟨b₀, hb₀⟩, TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩, μ]
    have hpers := seg_persist_spectral hBusProp TS.X (by omega : 1 < 3) w_wt hw_nn p₀ p_e hbase
      (0 : Fin 3) (1 : Fin 3) μ y_e
      (by
        simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hd_0μ, hd_μ1, hd_01]; ring)
      (by
        simp only [Fin.sum_univ_three, w_wt, p_e, y_e, p₀, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, dist_self, mul_zero, zero_add]
        rw [hd_01, hd_0μ]
        have heq : 1 / (W * (η : ℝ)) * (2 * (η : ℝ)) + 1 / (W * (r_inf : ℝ)) * (η : ℝ) = (η : ℝ) := by
          dsimp only [W]; field_simp [ne_of_gt hW_pos, ne_of_gt hη_r, ne_of_gt hrinf_r]
        exact le_of_eq heq)
      (by
        simp only [Fin.sum_univ_three, w_wt, p_e, y_e, p₀, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, dist_self, mul_zero, add_zero]
        rw [hd_01, hd_μ1]
        have heq : 1 / (W * (η : ℝ)) * (2 * (η : ℝ)) + 1 / (W * (r_inf : ℝ)) * (η : ℝ) = (η : ℝ) := by
          dsimp only [W]; field_simp [ne_of_gt hW_pos, ne_of_gt hη_r, ne_of_gt hrinf_r]
        exact le_of_eq heq)
      (edgeObj F 4 2 3 2) (edgeObj_t_ne_zero (2 : Fin 4) 3 (by omega))
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [Fin.sum_univ_three, (price_basics.2.2.1 F (d := 4) (by omega) _).2.2.2.2.2 2 3 2 (by omega),
      TS.X.price_edge, Nat.cast_ofNat] at hpers
    have hsnoc2 : ∀ (p : Fin 3 → TS.X.carrier) (y : TS.X.carrier), Fin.snoc (α := fun _ => TS.X.carrier) p y 2 = p 2 :=
      fun p y => Fin.snoc_castSucc (α := fun _ => TS.X.carrier) y p 2
    have hsnoc3 : ∀ (p : Fin 3 → TS.X.carrier) (y : TS.X.carrier), Fin.snoc (α := fun _ => TS.X.carrier) p y 3 = y :=
      fun p y => Fin.snoc_last (α := fun _ => TS.X.carrier) y p
    simp only [hsnoc2, hsnoc3, p₀, p_e, y_e, w_wt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, dist_self, zero_mul, mul_zero, zero_add] at hpers
    let z_u : L.K0Sub := ⟨b₀ + v * L.uVar u, L.K0_add hb₀ (L.K0_mul hv (L.K0_uVar u))⟩
    let z_inf : L.K0Sub := ⟨b₀ + v * (tPowK F (-r_inf) * L.uVar u),
      L.K0_add hb₀ (L.K0_mul hv (L.K0_mul (L.K0_tPow (-r_inf)) (L.K0_uVar u)))⟩
    have hdiv_log : dist (TS.Λ z_u) μ ≤ 1 / (W * (r_inf : ℝ)) * dist (TS.Λ z_inf) μ := by
      have : 1 / (W * (r_inf : ℝ)) * (dist (TS.Λ z_inf) μ * Real.log 2) =
          (1 / (W * (r_inf : ℝ)) * dist (TS.Λ z_inf) μ) * Real.log 2 := by ring
      change dist (TS.Λ z_u) μ * Real.log 2 ≤ 1 / (W * (r_inf : ℝ)) * (dist (TS.Λ z_inf) μ * Real.log 2) at hpers
      rw [this] at hpers; exact le_of_mul_le_mul_right hpers hlog2
    have hinf_bd : dist (TS.Λ z_inf) μ ≤ 3 * (η : ℝ) + 2 * (r_inf : ℝ) := by
      have hd_inf : dist (TS.Λ z_inf) (TS.Λ ⟨b₀, hb₀⟩) = 2 * (η : ℝ) + 2 * (r_inf : ℝ) := by
        rw [TS.leaf_dist z_inf ⟨b₀, hb₀⟩ (q + -r_inf) (by
          have : z_inf.1 - b₀ = v * (tPowK F (-r_inf) * L.uVar u) := by dsimp only [z_inf]; ring
          rw [this, L.ν_mul, hq, L.ν_tPow_uVar, ← WithTop.coe_add])]
        push_cast; rw [max_eq_right (by linarith)]; linarith [hη_eq]
      linarith [dist_triangle (TS.Λ z_inf) (TS.Λ ⟨b₀, hb₀⟩) μ, hd_0μ]
    have hW_mul : W * dist μ (TS.Λ z_u) ≤ (3 * (η : ℝ) + 2 * (r_inf : ℝ)) / (r_inf : ℝ) := by
      rw [dist_comm]
      have h1 := mul_le_mul_of_nonneg_left hdiv_log (le_of_lt hW_pos)
      have h2 : W * (1 / (W * (r_inf : ℝ)) * dist (TS.Λ z_inf) μ) = dist (TS.Λ z_inf) μ / (r_inf : ℝ) := by
        field_simp [ne_of_gt hW_pos, ne_of_gt hrinf_r]
      rw [h2] at h1
      exact le_trans h1 (div_le_div_of_nonneg_right hinf_bd (le_of_lt hrinf_r))
    have h2η : (2 / (η : ℝ)) * dist μ (TS.Λ z_u) ≤ 2 + 3 * (η : ℝ) / (r_inf : ℝ) := by
      have h1 : (2 / (η : ℝ)) * dist μ (TS.Λ z_u) ≤ W * dist μ (TS.Λ z_u) :=
        mul_le_mul_of_nonneg_right (by dsimp only [W]; linarith [div_pos zero_lt_one hrinf_r]) dist_nonneg
      have h2 : (3 * (η : ℝ) + 2 * (r_inf : ℝ)) / (r_inf : ℝ) = 2 + 3 * (η : ℝ) / (r_inf : ℝ) := by
        field_simp [ne_of_gt hrinf_r]; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left h2η (by positivity : 0 ≤ (η : ℝ) / 2)
    have hL : (η : ℝ) / 2 * (2 / (η : ℝ) * dist μ (TS.Λ z_u)) = dist μ (TS.Λ z_u) := by field_simp [ne_of_gt hη_r]
    have hR : (η : ℝ) / 2 * (2 + 3 * (η : ℝ) / (r_inf : ℝ)) = (η : ℝ) + 3 * (η : ℝ) ^ 2 / (2 * (r_inf : ℝ)) := by
      field_simp [ne_of_gt hrinf_r]
    rw [hL, hR] at hmul; exact hmul
  rw [← hη_eq]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * (η : ℝ) ^ 2 / (2 * ε))
  let r_inf : ℚ := (N : ℚ) + 1
  have hr_inf : 0 < r_inf := by dsimp only [r_inf]; positivity
  have h1 := hbound_rinf r_inf hr_inf
  have h2 : 3 * (η : ℝ) ^ 2 / (2 * (r_inf : ℝ)) ≤ ε := by
    have hlt : 3 * (η : ℝ) ^ 2 / (2 * ε) < (r_inf : ℝ) := by
      dsimp only [r_inf]; push_cast; linarith
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hlt
    exact le_of_lt ((div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (r_inf : ℝ))).mpr (by linarith))
  linarith

/-- Ray convexity from midpoint `μ`: `d(μ, Λ_{b₀ + v t^{-s} u}) ≤ (1 - q) + 2 s` for `s ≥ 0`. -/
private lemma midpoint_dist_neg_tPow (hBusProp : BusPropType F) (b₀ v : FieldK F)
    (hb₀ : b₀ ∈ L.K0) (hv : v ∈ L.K0) (q : ℚ) (hq : L.ν v = ↑q) (hq1 : q < 1)
    (S_var : Finset ℕ)
    (hsupp : ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
      L.σ_K π b₀ = b₀ ∧ L.σ_K π v = v)
    (u : ℕ) (hu : u ∉ S_var) (s : ℚ) (hs : 0 ≤ s) :
    let μ := TS.X.seg (TS.Λ ⟨b₀, hb₀⟩) (TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩) (1 / 2)
    dist μ (TS.Λ ⟨b₀ + v * (tPowK F (-s) * L.uVar u),
      L.K0_add hb₀ (L.K0_mul hv (L.K0_mul (L.K0_tPow (-s)) (L.K0_uVar u)))⟩) ≤
      (1 - (q : ℝ)) + 2 * (s : ℝ) := by
  intro μ
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp only [neg_zero, tPowK_zero, one_mul, Rat.cast_zero, mul_zero, add_zero]
    exact TS.midpoint_dist_uVar hBusProp b₀ v hb₀ hv q hq hq1 S_var hsupp u hu
  have hη_pos : (0 : ℝ) < 1 - (q : ℝ) := by
    have hqr : (q : ℝ) < 1 := by exact_mod_cast hq1
    linarith
  have hd_01 : dist (TS.Λ ⟨b₀, hb₀⟩) (TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩) = 2 * (1 - (q : ℝ)) := by
    rw [TS.leaf_dist ⟨b₀, hb₀⟩ ⟨b₀ + v, L.K0_add hb₀ hv⟩ q (by
      have : b₀ - (b₀ + v) = -v := by ring
      rw [this, L.ν_neg, hq]), max_eq_right (le_of_lt hη_pos)]
  have hd_0μ : dist (TS.Λ ⟨b₀, hb₀⟩) μ = 1 - (q : ℝ) := by
    dsimp only [μ]; rw [TS.X.seg_dist_left _ _ (1 / 2) (by norm_num) (by norm_num), hd_01]; ring
  have hd_μ1 : dist μ (TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩) = 1 - (q : ℝ) := by
    dsimp only [μ]; rw [TS.X.seg_dist_right _ _ (1 / 2) (by norm_num) (by norm_num), hd_01]; ring
  have h0_bd := TS.midpoint_dist_uVar hBusProp b₀ v hb₀ hv q hq hq1 S_var hsupp u hu
  have hbound_R : ∀ R : ℚ, s < R →
      dist μ (TS.Λ ⟨b₀ + v * (tPowK F (-s) * L.uVar u), L.K0_add hb₀ (L.K0_mul hv (L.K0_mul (L.K0_tPow (-s)) (L.K0_uVar u)))⟩) ≤
        (1 - (q : ℝ)) + 2 * (s : ℝ) + 2 * (1 - (q : ℝ)) * (s : ℝ) / (R : ℝ) := by
    intro R hR
    have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hRs_q : 0 < R - s := sub_pos.mpr hR
    have hRs_r : (0 : ℝ) < (R : ℝ) - (s : ℝ) := by exact_mod_cast hRs_q
    have hR_r : (0 : ℝ) < (R : ℝ) := by linarith
    let w_wt : Fin 2 → ℝ := ![((R : ℝ) - (s : ℝ)) / (R : ℝ), (s : ℝ) / (R : ℝ)]
    have hw_nn : ∀ e : Fin 2, 0 ≤ w_wt e := fun e => by
      fin_cases e
      · change 0 ≤ ((R : ℝ) - (s : ℝ)) / (R : ℝ); positivity
      · change 0 ≤ (s : ℝ) / (R : ℝ); positivity
    have hw_sum : w_wt 0 + w_wt 1 = 1 := by
      dsimp only [w_wt]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [ne_of_gt hR_r]; ring
    let a : Fin 3 → FieldK F := ![b₀, b₀ + v, b₀]
    let b_dir : Fin 3 → FieldK F := ![0, 0, v * tPowK F (-s)]
    have hab : ∀ i : Fin 3, a i ∈ L.K0 ∧ b_dir i ∈ L.K0 := fun i => by
      fin_cases i
      · exact ⟨hb₀, L.K0_zero⟩
      · exact ⟨L.K0_add hb₀ hv, L.K0_zero⟩
      · exact ⟨hb₀, L.K0_mul hv (L.K0_tPow (-s))⟩
    have hab_supp : ∀ i : Fin 3, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
        L.σ_K π (a i) = a i ∧ L.σ_K π (b_dir i) = b_dir i := fun i π hπ => by
      have hs' := hsupp π hπ
      fin_cases i
      · exact ⟨hs'.1, map_zero _⟩
      · exact ⟨by change L.σ_K π (b₀ + v) = b₀ + v; rw [map_add, hs'.1, hs'.2], map_zero _⟩
      · exact ⟨hs'.1, by change L.σ_K π (v * tPowK F (-s)) = v * tPowK F (-s); rw [map_mul, hs'.2, L.σ_tPow]⟩
    let p₀ : Fin 3 → TS.X.carrier := ![TS.Λ ⟨b₀, hb₀⟩, TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩,
      TS.Λ ⟨b₀ + v * (tPowK F (-s) * L.uVar u), L.K0_add hb₀ (L.K0_mul hv (L.K0_mul (L.K0_tPow (-s)) (L.K0_uVar u)))⟩]
    let p_e : Fin 2 → Fin 3 → TS.X.carrier :=
      ![![TS.Λ ⟨b₀, hb₀⟩, TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩,
          TS.Λ ⟨b₀ + v * L.uVar u, L.K0_add hb₀ (L.K0_mul hv (L.K0_uVar u))⟩],
        ![TS.Λ ⟨b₀, hb₀⟩, TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩,
          TS.Λ ⟨b₀ + v * (tPowK F (-R) * L.uVar u), L.K0_add hb₀ (L.K0_mul hv (L.K0_mul (L.K0_tPow (-R)) (L.K0_uVar u)))⟩]]
    have hbase : ∀ T₀ : MME.TensorObj F 3, T₀.t ≠ 0 →
        (TS.X.price (by omega : 1 < 3) p₀).eval T₀ ≤
          ∑ e : Fin 2, w_wt e * (TS.X.price (by omega : 1 < 3) (p_e e)).eval T₀ := by
      intro T₀ hT₀
      have hst := (TS.hstar (by omega : 1 < 3) T₀ hT₀ a b_dir S_var (R - s) hab hab_supp hRs_q u hu).2.2
        1 ![0] ![s]
        (fun j => by fin_cases j; change (0 : FieldK F) ∈ L.O0; exact ⟨L.K0_zero, by rw [L.ν_zero]; exact le_top⟩)
        (fun j π _ => by fin_cases j; exact map_zero _)
        (fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij)
        (fun j => by fin_cases j; exact hs_pos)
      dsimp only at hst
      simp only [Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero] at hst ⊢
      have hp0_eq : (fun i : Fin 3 => TS.Λ ⟨a i + b_dir i * L.uVar u,
            L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_uVar u))⟩) = p₀ := funext fun i => by
        fin_cases i <;> congr 1 <;> exact Subtype.ext (by simp [a, b_dir, mul_assoc])
      have hpe0_eq : (fun i : Fin 3 => TS.Λ ⟨a i + b_dir i * (0 + tPowK F s * L.uVar u),
            L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_add L.K0_zero (L.K0_mul (L.K0_tPow s) (L.K0_uVar u))))⟩) = p_e 0 := funext fun i => by
        fin_cases i
        · congr 1; exact Subtype.ext (by simp [a, b_dir])
        · congr 1; exact Subtype.ext (by simp [a, b_dir])
        · congr 1; exact Subtype.ext (by
            change b₀ + v * tPowK F (-s) * (0 + tPowK F s * L.uVar u) = b₀ + v * L.uVar u
            rw [zero_add, mul_assoc v, ← mul_assoc (tPowK F (-s)), ← tPowK_add, neg_add_cancel, tPowK_zero, one_mul])
      have hpe1_eq : (fun i : Fin 3 => TS.Λ ⟨a i + b_dir i * (tPowK F (-(R - s)) * L.uVar u),
            L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_mul (L.K0_tPow (-(R - s))) (L.K0_uVar u)))⟩) = p_e 1 := funext fun i => by
        fin_cases i
        · congr 1; exact Subtype.ext (by simp [a, b_dir])
        · congr 1; exact Subtype.ext (by simp [a, b_dir])
        · congr 1; exact Subtype.ext (by
            change b₀ + v * tPowK F (-s) * (tPowK F (-(R - s)) * L.uVar u) = b₀ + v * (tPowK F (-R) * L.uVar u)
            rw [mul_assoc v, ← mul_assoc (tPowK F (-s)), ← tPowK_add, show -s + -(R - s) = -R by ring])
      rw [hp0_eq, hpe0_eq, hpe1_eq] at hst
      have hcast : ((R - s : ℚ) : ℝ) = (R : ℝ) - (s : ℝ) := by push_cast; ring
      rw [hcast] at hst
      set Pu := (TS.X.price (by omega : 1 < 3) p₀).eval T₀
      set P0 := (TS.X.price (by omega : 1 < 3) (p_e 0)).eval T₀
      set P1 := (TS.X.price (by omega : 1 < 3) (p_e 1)).eval T₀
      have hmul := (div_le_div_iff₀ hs_r hRs_r).mp hst
      have hR_le : (R : ℝ) * Pu ≤ ((R : ℝ) - (s : ℝ)) * P0 + (s : ℝ) * P1 := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hR_le (le_of_lt hR_r)
      rw [mul_div_cancel_left₀ _ (ne_of_gt hR_r), add_div, mul_div_right_comm, mul_div_right_comm] at hdiv
      exact hdiv
    have hpers := seg_persist_spectral hBusProp TS.X (by omega : 1 < 3) w_wt hw_nn p₀ p_e hbase
      (0 : Fin 3) (1 : Fin 3) μ ![μ, μ]
      (by simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hd_0μ, hd_μ1, hd_01]; ring)
      (by simp only [Fin.sum_univ_two, p_e, p₀, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [← add_mul, hw_sum, one_mul])
      (by simp only [Fin.sum_univ_two, p_e, p₀, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [← add_mul, hw_sum, one_mul])
      (edgeObj F 4 2 3 2) (edgeObj_t_ne_zero (2 : Fin 4) 3 (by omega))
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [Fin.sum_univ_two, (price_basics.2.2.1 F (d := 4) (by omega) _).2.2.2.2.2 2 3 2 (by omega),
      TS.X.price_edge, Nat.cast_ofNat] at hpers
    have hsnoc2 : ∀ (p : Fin 3 → TS.X.carrier) (y : TS.X.carrier), Fin.snoc (α := fun _ => TS.X.carrier) p y 2 = p 2 :=
      fun p y => Fin.snoc_castSucc (α := fun _ => TS.X.carrier) y p 2
    have hsnoc3 : ∀ (p : Fin 3 → TS.X.carrier) (y : TS.X.carrier), Fin.snoc (α := fun _ => TS.X.carrier) p y 3 = y :=
      fun p y => Fin.snoc_last (α := fun _ => TS.X.carrier) y p
    simp only [hsnoc2, hsnoc3, p₀, p_e, w_wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hpers
    let z_s : L.K0Sub := ⟨b₀ + v * (tPowK F (-s) * L.uVar u), L.K0_add hb₀ (L.K0_mul hv (L.K0_mul (L.K0_tPow (-s)) (L.K0_uVar u)))⟩
    let z_u : L.K0Sub := ⟨b₀ + v * L.uVar u, L.K0_add hb₀ (L.K0_mul hv (L.K0_uVar u))⟩
    let z_R : L.K0Sub := ⟨b₀ + v * (tPowK F (-R) * L.uVar u), L.K0_add hb₀ (L.K0_mul hv (L.K0_mul (L.K0_tPow (-R)) (L.K0_uVar u)))⟩
    have hdiv_log : dist (TS.Λ z_s) μ ≤
        ((R : ℝ) - (s : ℝ)) / (R : ℝ) * dist (TS.Λ z_u) μ + (s : ℝ) / (R : ℝ) * dist (TS.Λ z_R) μ := by
      have : ((R : ℝ) - (s : ℝ)) / (R : ℝ) * (dist (TS.Λ z_u) μ * Real.log 2) +
          (s : ℝ) / (R : ℝ) * (dist (TS.Λ z_R) μ * Real.log 2) =
          (((R : ℝ) - (s : ℝ)) / (R : ℝ) * dist (TS.Λ z_u) μ + (s : ℝ) / (R : ℝ) * dist (TS.Λ z_R) μ) * Real.log 2 := by ring
      change dist (TS.Λ z_s) μ * Real.log 2 ≤
        ((R : ℝ) - (s : ℝ)) / (R : ℝ) * (dist (TS.Λ z_u) μ * Real.log 2) +
        (s : ℝ) / (R : ℝ) * (dist (TS.Λ z_R) μ * Real.log 2) at hpers
      rw [this] at hpers; exact le_of_mul_le_mul_right hpers hlog2
    have hR_bd : dist (TS.Λ z_R) μ ≤ 3 * (1 - (q : ℝ)) + 2 * (R : ℝ) := by
      have hd_R : dist (TS.Λ z_R) (TS.Λ ⟨b₀, hb₀⟩) = 2 * (1 - (q : ℝ)) + 2 * (R : ℝ) := by
        rw [TS.leaf_dist z_R ⟨b₀, hb₀⟩ (q + -R) (by
          have : z_R.1 - b₀ = v * (tPowK F (-R) * L.uVar u) := by dsimp only [z_R]; ring
          rw [this, L.ν_mul, hq, L.ν_tPow_uVar, ← WithTop.coe_add])]
        push_cast; rw [max_eq_right (by linarith)]; ring
      linarith [dist_triangle (TS.Λ z_R) (TS.Λ ⟨b₀, hb₀⟩) μ, hd_0μ]
    have hcomb : ((R : ℝ) - (s : ℝ)) / (R : ℝ) * (1 - (q : ℝ)) + (s : ℝ) / (R : ℝ) * (3 * (1 - (q : ℝ)) + 2 * (R : ℝ)) =
        (1 - (q : ℝ)) + 2 * (s : ℝ) + 2 * (1 - (q : ℝ)) * (s : ℝ) / (R : ℝ) := by
      field_simp [ne_of_gt hR_r]; ring
    rw [dist_comm]
    dsimp only at h0_bd
    rw [dist_comm] at h0_bd
    have hstep1 := mul_le_mul_of_nonneg_left h0_bd (by positivity : 0 ≤ ((R : ℝ) - (s : ℝ)) / (R : ℝ))
    have hstep2 := mul_le_mul_of_nonneg_left hR_bd (by positivity : 0 ≤ (s : ℝ) / (R : ℝ))
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max (s : ℝ) (2 * (1 - (q : ℝ)) * (s : ℝ) / ε))
  let R : ℚ := (N : ℚ) + 1
  have hR_gt_s : s < R := by
    have : (s : ℝ) < (R : ℝ) := by dsimp only [R]; push_cast; linarith [le_max_left (s : ℝ) (2 * (1 - (q : ℝ)) * (s : ℝ) / ε)]
    exact_mod_cast this
  have h1 := hbound_R R hR_gt_s
  have h2 : 2 * (1 - (q : ℝ)) * (s : ℝ) / (R : ℝ) ≤ ε := by
    have hlt : 2 * (1 - (q : ℝ)) * (s : ℝ) / ε < (R : ℝ) := by
      dsimp only [R]; push_cast; linarith [le_max_right (s : ℝ) (2 * (1 - (q : ℝ)) * (s : ℝ) / ε)]
    have hmul := (div_lt_iff₀ hε).mp hlt
    exact le_of_lt ((div_lt_iff₀ (by dsimp only [R]; positivity : (0 : ℝ) < (R : ℝ))).mpr (by linarith))
  linarith

/-- Scaled `O_0` midpoint bound: `d(μ, Λ_{b₀ + v c}) ≤ (1 - q) + 2 s` whenever `ν(c) ≥ -s` (`s ≥ 0`). -/
private lemma midpoint_dist_O0_scaled (hBusProp : BusPropType F) (b₀ v : FieldK F)
    (hb₀ : b₀ ∈ L.K0) (hv : v ∈ L.K0) (q : ℚ) (hq : L.ν v = ↑q) (hq1 : q < 1)
    (s : ℚ) (hs : 0 ≤ s) (c : FieldK F) (hc : c ∈ L.K0) (hνc : ((-s : ℚ) : WithTop ℚ) ≤ L.ν c) :
    let μ := TS.X.seg (TS.Λ ⟨b₀, hb₀⟩) (TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩) (1 / 2)
    dist μ (TS.Λ ⟨b₀ + v * c, L.K0_add hb₀ (L.K0_mul hv hc)⟩) ≤ (1 - (q : ℝ)) + 2 * (s : ℝ) := by
  intro μ
  have ⟨Sb, hSb⟩ := hb₀
  have ⟨Sv, hSv⟩ := hv
  let S_var : Finset ℕ := Sb ∪ Sv
  let u : ℕ := S_var.sup id + 1
  have hu : u ∉ S_var := fun h => by
    have hle : u ≤ S_var.sup id := Finset.le_sup (f := id) h
    omega
  have hsupp : ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
      L.σ_K π b₀ = b₀ ∧ L.σ_K π v = v := fun π hπ =>
    ⟨hSb π fun n hn => hπ n (Finset.mem_union_left _ hn),
     hSv π fun n hn => hπ n (Finset.mem_union_right _ hn)⟩
  let c' : FieldK F := tPowK F s * c
  have hc'O : c' ∈ L.O0 := by
    refine ⟨L.K0_mul (L.K0_tPow s) hc, ?_⟩
    dsimp only [c']; rw [L.ν_mul, L.ν_tPow]
    rcases eq_or_ne c 0 with rfl | hne
    · rw [L.ν_zero, WithTop.add_top]; exact le_top
    · obtain ⟨qc, hqc⟩ := L.V.ν_eq_coe_of_ne_zero hne
      change L.ν c = ↑qc at hqc; rw [hqc, ← WithTop.coe_add]
      have hle : -s ≤ qc := WithTop.coe_le_coe.mp (hqc ▸ hνc)
      exact WithTop.coe_le_coe.mpr (by linarith)
  have hη_pos : (0 : ℝ) < 1 - (q : ℝ) := by
    have hqr : (q : ℝ) < 1 := by exact_mod_cast hq1
    linarith
  have hd_01 : dist (TS.Λ ⟨b₀, hb₀⟩) (TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩) = 2 * (1 - (q : ℝ)) := by
    rw [TS.leaf_dist ⟨b₀, hb₀⟩ ⟨b₀ + v, L.K0_add hb₀ hv⟩ q (by
      have : b₀ - (b₀ + v) = -v := by ring
      rw [this, L.ν_neg, hq]), max_eq_right (le_of_lt hη_pos)]
  have hd_0μ : dist (TS.Λ ⟨b₀, hb₀⟩) μ = 1 - (q : ℝ) := by
    dsimp only [μ]; rw [TS.X.seg_dist_left _ _ (1 / 2) (by norm_num) (by norm_num), hd_01]; ring
  have hd_μ1 : dist μ (TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩) = 1 - (q : ℝ) := by
    dsimp only [μ]; rw [TS.X.seg_dist_right _ _ (1 / 2) (by norm_num) (by norm_num), hd_01]; ring
  let a : Fin 3 → FieldK F := ![b₀, b₀ + v, b₀]
  let b_dir : Fin 3 → FieldK F := ![0, 0, v * tPowK F (-s)]
  have hab : ∀ i : Fin 3, a i ∈ L.K0 ∧ b_dir i ∈ L.K0 := fun i => by
    fin_cases i
    · exact ⟨hb₀, L.K0_zero⟩
    · exact ⟨L.K0_add hb₀ hv, L.K0_zero⟩
    · exact ⟨hb₀, L.K0_mul hv (L.K0_tPow (-s))⟩
  have hab_supp : ∀ i : Fin 3, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
      L.σ_K π (a i) = a i ∧ L.σ_K π (b_dir i) = b_dir i := fun i π hπ => by
    have hs' := hsupp π hπ
    fin_cases i
    · exact ⟨hs'.1, map_zero _⟩
    · exact ⟨by change L.σ_K π (b₀ + v) = b₀ + v; rw [map_add, hs'.1, hs'.2], map_zero _⟩
    · exact ⟨hs'.1, by change L.σ_K π (v * tPowK F (-s)) = v * tPowK F (-s); rw [map_mul, hs'.2, L.σ_tPow]⟩
  let p₀ : Fin 3 → TS.X.carrier := ![TS.Λ ⟨b₀, hb₀⟩, TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩,
    TS.Λ ⟨b₀ + v * c, L.K0_add hb₀ (L.K0_mul hv hc)⟩]
  let p₁ : Fin 3 → TS.X.carrier := ![TS.Λ ⟨b₀, hb₀⟩, TS.Λ ⟨b₀ + v, L.K0_add hb₀ hv⟩,
    TS.Λ ⟨b₀ + v * (tPowK F (-s) * L.uVar u), L.K0_add hb₀ (L.K0_mul hv (L.K0_mul (L.K0_tPow (-s)) (L.K0_uVar u)))⟩]
  have hbase : ∀ T₀ : MME.TensorObj F 3, T₀.t ≠ 0 →
      (TS.X.price (by omega : 1 < 3) p₀).eval T₀ ≤
        ∑ e : Fin 1, ![1] e * (TS.X.price (by omega : 1 < 3) (![p₁] e)).eval T₀ := by
    intro T₀ hT₀
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]
    have hst := (TS.hstar (by omega : 1 < 3) T₀ hT₀ a b_dir S_var 1 hab hab_supp zero_lt_one u hu).1 c' hc'O
    dsimp only at hst
    have hp0_eq : (fun i : Fin 3 => TS.Λ ⟨a i + b_dir i * c', L.K0_add (hab i).1 (L.K0_mul (hab i).2 hc'O.1)⟩) = p₀ := funext fun i => by
      fin_cases i
      · congr 1; exact Subtype.ext (by simp [a, b_dir])
      · congr 1; exact Subtype.ext (by simp [a, b_dir])
      · congr 1; exact Subtype.ext (by
          change b₀ + v * tPowK F (-s) * (tPowK F s * c) = b₀ + v * c
          rw [mul_assoc v, ← mul_assoc (tPowK F (-s)), ← tPowK_add, neg_add_cancel, tPowK_zero, one_mul])
    have hp1_eq : (fun i : Fin 3 => TS.Λ ⟨a i + b_dir i * L.uVar u, L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_uVar u))⟩) = p₁ := funext fun i => by
      fin_cases i <;> congr 1 <;> exact Subtype.ext (by simp [a, b_dir, mul_assoc])
    rw [hp0_eq, hp1_eq] at hst; exact hst
  have hpers := seg_persist_spectral hBusProp TS.X (by omega : 1 < 3) ![1]
    (fun e => by fin_cases e; exact zero_le_one) p₀ ![p₁] hbase
    (0 : Fin 3) (1 : Fin 3) μ ![μ]
    (by simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hd_0μ, hd_μ1, hd_01]; ring)
    (by simp [p₀, p₁])
    (by simp [p₀, p₁])
    (edgeObj F 4 2 3 2) (edgeObj_t_ne_zero (2 : Fin 4) 3 (by omega))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul,
    (price_basics.2.2.1 F (d := 4) (by omega) _).2.2.2.2.2 2 3 2 (by omega), TS.X.price_edge, Nat.cast_ofNat] at hpers
  have hsnoc2 : ∀ (p : Fin 3 → TS.X.carrier) (y : TS.X.carrier), Fin.snoc (α := fun _ => TS.X.carrier) p y 2 = p 2 :=
    fun p y => Fin.snoc_castSucc (α := fun _ => TS.X.carrier) y p 2
  have hsnoc3 : ∀ (p : Fin 3 → TS.X.carrier) (y : TS.X.carrier), Fin.snoc (α := fun _ => TS.X.carrier) p y 3 = y :=
    fun p y => Fin.snoc_last (α := fun _ => TS.X.carrier) y p
  simp only [hsnoc2, hsnoc3, p₀, p₁, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hpers
  have hle := le_of_mul_le_mul_right hpers hlog2
  rw [dist_comm] at hle
  rw [dist_comm _ μ] at hle
  exact le_trans hle (TS.midpoint_dist_neg_tPow hBusProp b₀ v hb₀ hv q hq hq1 S_var hsupp u hu s hs)

/-- Ultrametric tree point `Θ(z, ℓ)` for `z ∈ K_0` and rational depth `ℓ ≤ 1`. -/
private noncomputable def Θ (z : L.K0Sub) (ℓ : ℚ) (_hℓ : ℓ ≤ 1) : TS.X.carrier :=
  if ℓ = 1 then TS.Λ z
  else TS.X.seg (TS.Λ z) (TS.Λ ⟨z.1 + tPowK F ℓ, L.K0_add z.2 (L.K0_tPow ℓ)⟩) (1 / 2)

/-- `Θ(z, ℓ)` lies on `[Λ_z, Λ_{z'}]` at distance `1 - ℓ` from `Λ_z` whenever `ν(z' - z) ≤ ℓ ≤ 1`. -/
private lemma Θ_on_seg (hBusProp : BusPropType F) (z z' : L.K0Sub) (ℓ : ℚ) (hℓ : ℓ ≤ 1)
    (hν : L.ν (z'.1 - z.1) ≤ ↑ℓ) :
    dist (TS.Λ z) (TS.Θ z ℓ hℓ) = 1 - (ℓ : ℝ) ∧
    dist (TS.Θ z ℓ hℓ) (TS.Λ z') = dist (TS.Λ z) (TS.Λ z') - (1 - (ℓ : ℝ)) := by
  rcases eq_or_lt_of_le hℓ with rfl | hℓ_lt
  · simp [Θ]
  have hne : z'.1 - z.1 ≠ 0 := fun h0 => by
    rw [h0, L.ν_zero] at hν; exact WithTop.not_top_le_coe ℓ hν
  obtain ⟨q, hq⟩ := L.V.ν_eq_coe_of_ne_zero hne
  change L.ν (z'.1 - z.1) = ↑q at hq
  have hq_le : q ≤ ℓ := WithTop.coe_le_coe.mp (hq ▸ hν)
  have hq_lt1 : q < 1 := lt_of_le_of_lt hq_le hℓ_lt
  have hℓ_r : (ℓ : ℝ) < 1 := by exact_mod_cast hℓ_lt
  have hq_r : (q : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hq_le
  have hd_zz' : dist (TS.Λ z) (TS.Λ z') = 2 * (1 - (q : ℝ)) := by
    rw [TS.leaf_dist z z' q (by rw [← neg_sub, L.ν_neg, hq]), max_eq_right (by linarith)]
  have hΘ_eq : TS.Θ z ℓ hℓ = TS.X.seg (TS.Λ z) (TS.Λ ⟨z.1 + tPowK F ℓ, L.K0_add z.2 (L.K0_tPow ℓ)⟩) (1 / 2) := by
    dsimp only [Θ]; exact if_neg (ne_of_lt hℓ_lt)
  have hd_L : dist (TS.Λ z) (TS.Θ z ℓ hℓ) = 1 - (ℓ : ℝ) := by
    rw [hΘ_eq, TS.X.seg_dist_left _ _ (1 / 2) (by norm_num) (by norm_num),
      TS.leaf_dist z ⟨z.1 + tPowK F ℓ, L.K0_add z.2 (L.K0_tPow ℓ)⟩ ℓ (by
        have : z.1 - (z.1 + tPowK F ℓ) = -tPowK F ℓ := by ring
        rw [this, L.ν_neg, L.ν_tPow]),
      max_eq_right (by linarith)]
    ring
  refine ⟨hd_L, ?_⟩
  let c : FieldK F := tPowK F (-ℓ) * (z'.1 - z.1)
  have hc_K0 : c ∈ L.K0 := L.K0_mul (L.K0_tPow (-ℓ)) (L.K0_sub z'.2 z.2)
  have hν_c : L.ν c = ↑(-(ℓ - q)) := by
    dsimp only [c]; rw [L.ν_mul, L.ν_tPow, hq, ← WithTop.coe_add, show -ℓ + q = -(ℓ - q) by ring]
  have hmid := TS.midpoint_dist_O0_scaled hBusProp z.1 (tPowK F ℓ) z.2 (L.K0_tPow ℓ) ℓ (L.ν_tPow ℓ) hℓ_lt
    (ℓ - q) (sub_nonneg.mpr hq_le) c hc_K0 (le_of_eq hν_c.symm)
  have hzc : (⟨z.1 + tPowK F ℓ * c, L.K0_add z.2 (L.K0_mul (L.K0_tPow ℓ) hc_K0)⟩ : L.K0Sub) = z' :=
    Subtype.ext (by dsimp only [c]; rw [← mul_assoc, tPowK_mul_neg, one_mul]; ring)
  rw [← hΘ_eq, hzc] at hmid
  have hcast : ((ℓ - q : ℚ) : ℝ) = (ℓ : ℝ) - (q : ℝ) := by push_cast; ring
  rw [hcast] at hmid
  have htri := dist_triangle (TS.Λ z) (TS.Θ z ℓ hℓ) (TS.Λ z')
  linarith

/-- `Θ(z₁, ℓ) = Θ(z₂, ℓ)` whenever `ν(z₁ - z₂) ≥ ℓ`. -/
private lemma Θ_eq_of_ge (hBusProp : BusPropType F) (z₁ z₂ : L.K0Sub) (ℓ : ℚ) (hℓ : ℓ ≤ 1)
    (hν : (ℓ : WithTop ℚ) ≤ L.ν (z₁.1 - z₂.1)) : TS.Θ z₁ ℓ hℓ = TS.Θ z₂ ℓ hℓ := by
  rcases eq_or_lt_of_le hℓ with rfl | hℓ_lt
  · simp only [Θ, ite_true]; exact TS.leaf_eq_of_ge_one z₁ z₂ hν
  have hΘ₁ : TS.Θ z₁ ℓ hℓ = TS.X.seg (TS.Λ z₁) (TS.Λ ⟨z₁.1 + tPowK F ℓ, L.K0_add z₁.2 (L.K0_tPow ℓ)⟩) (1 / 2) := by
    dsimp only [Θ]; exact if_neg (ne_of_lt hℓ_lt)
  have hΘ₂ : TS.Θ z₂ ℓ hℓ = TS.X.seg (TS.Λ z₂) (TS.Λ ⟨z₂.1 + tPowK F ℓ, L.K0_add z₂.2 (L.K0_tPow ℓ)⟩) (1 / 2) := by
    dsimp only [Θ]; exact if_neg (ne_of_lt hℓ_lt)
  let c : FieldK F := tPowK F (-ℓ) * (z₂.1 - z₁.1)
  have hc_K0 : c ∈ L.K0 := L.K0_mul (L.K0_tPow (-ℓ)) (L.K0_sub z₂.2 z₁.2)
  have hc_O0 : (0 : WithTop ℚ) ≤ L.ν c := by
    dsimp only [c]; rw [L.ν_mul, L.ν_tPow, ← neg_sub, L.ν_neg]
    rcases eq_or_ne (z₁.1 - z₂.1) 0 with h0 | hne
    · rw [h0, L.ν_zero, WithTop.add_top]; exact le_top
    · obtain ⟨qd, hqd⟩ := L.V.ν_eq_coe_of_ne_zero hne
      change L.ν (z₁.1 - z₂.1) = ↑qd at hqd; rw [hqd, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp (hqd ▸ hν)])
  have hd1 : dist (TS.Θ z₁ ℓ hℓ) (TS.Λ z₂) ≤ 1 - (ℓ : ℝ) := by
    have h := TS.midpoint_dist_O0_scaled hBusProp z₁.1 (tPowK F ℓ) z₁.2 (L.K0_tPow ℓ) ℓ (L.ν_tPow ℓ) hℓ_lt
      0 (le_refl 0) c hc_K0 (by simpa using hc_O0)
    have heq : (⟨z₁.1 + tPowK F ℓ * c, L.K0_add z₁.2 (L.K0_mul (L.K0_tPow ℓ) hc_K0)⟩ : L.K0Sub) = z₂ :=
      Subtype.ext (by dsimp only [c]; rw [← mul_assoc, tPowK_mul_neg, one_mul]; ring)
    rw [← hΘ₁, heq] at h; simpa using h
  have hd2 : dist (TS.Θ z₁ ℓ hℓ) (TS.Λ ⟨z₂.1 + tPowK F ℓ, L.K0_add z₂.2 (L.K0_tPow ℓ)⟩) ≤ 1 - (ℓ : ℝ) := by
    have h1_O0 : (0 : WithTop ℚ) ≤ L.ν (c + 1) := le_trans (le_min hc_O0 (by rw [L.ν_one])) (L.ν_add c 1)
    have h := TS.midpoint_dist_O0_scaled hBusProp z₁.1 (tPowK F ℓ) z₁.2 (L.K0_tPow ℓ) ℓ (L.ν_tPow ℓ) hℓ_lt
      0 (le_refl 0) (c + 1) (L.K0_add hc_K0 L.K0_one) (by simpa using h1_O0)
    have heq : (⟨z₁.1 + tPowK F ℓ * (c + 1), L.K0_add z₁.2 (L.K0_mul (L.K0_tPow ℓ) (L.K0_add hc_K0 L.K0_one))⟩ : L.K0Sub) =
        ⟨z₂.1 + tPowK F ℓ, L.K0_add z₂.2 (L.K0_tPow ℓ)⟩ :=
      Subtype.ext (by dsimp only [c]; rw [mul_add, mul_one, ← mul_assoc, tPowK_mul_neg, one_mul]; ring)
    rw [← hΘ₁, heq] at h; simpa using h
  have hd_base : dist (TS.Λ z₂) (TS.Λ ⟨z₂.1 + tPowK F ℓ, L.K0_add z₂.2 (L.K0_tPow ℓ)⟩) = 2 * (1 - (ℓ : ℝ)) := by
    have hℓ_r : (ℓ : ℝ) < 1 := by exact_mod_cast hℓ_lt
    rw [TS.leaf_dist z₂ _ ℓ (by
      have : z₂.1 - (z₂.1 + tPowK F ℓ) = -tPowK F ℓ := by ring
      rw [this, L.ν_neg, L.ν_tPow]),
      max_eq_right (by linarith)]
  have htri := dist_triangle (TS.Λ z₂) (TS.Θ z₁ ℓ hℓ) (TS.Λ ⟨z₂.1 + tPowK F ℓ, L.K0_add z₂.2 (L.K0_tPow ℓ)⟩)
  rw [dist_comm (TS.Λ z₂) (TS.Θ z₁ ℓ hℓ)] at htri
  rw [hΘ₂]
  exact TS.X.seg_unique _ _ (TS.Θ z₁ ℓ hℓ) (1 / 2) (by norm_num) (by norm_num)
    (by rw [dist_comm, hd_base]; linarith) (by rw [hd_base]; linarith)

/-- Exact tree metric when `min ℓ₁ ℓ₂ ≤ ν(z₁ - z₂)`: `d(Θ(z₁, ℓ₁), Θ(z₂, ℓ₂)) = |ℓ₁ - ℓ₂|`. -/
private lemma Θ_dist_of_ge (hBusProp : BusPropType F) (z₁ z₂ : L.K0Sub) (ℓ₁ ℓ₂ : ℚ)
    (hℓ₁ : ℓ₁ ≤ 1) (hℓ₂ : ℓ₂ ≤ 1) (hν : ((min ℓ₁ ℓ₂ : ℚ) : WithTop ℚ) ≤ L.ν (z₁.1 - z₂.1)) :
    dist (TS.Θ z₁ ℓ₁ hℓ₁) (TS.Θ z₂ ℓ₂ hℓ₂) = |(ℓ₁ : ℝ) - (ℓ₂ : ℝ)| := by
  have hsame : ∀ (z : L.K0Sub) (a b : ℚ) (ha : a ≤ 1) (hb : b ≤ 1),
      dist (TS.Θ z a ha) (TS.Θ z b hb) = |(a : ℝ) - (b : ℝ)| := by
    intro z a b ha hb
    let : SquaredMidpointSpace TS.X.carrier := spectralSpace_squaredMidpoint hBusProp TS.X
    let m : ℚ := min a b - 1
    let w : L.K0Sub := ⟨z.1 + tPowK F m, L.K0_add z.2 (L.K0_tPow m)⟩
    have hν_w : L.ν (w.1 - z.1) = ↑m := by
      have : w.1 - z.1 = tPowK F m := by dsimp only [w]; ring
      rw [this, L.ν_tPow]
    have hm_lt_a : m < a := by dsimp only [m]; linarith [min_le_left a b]
    have hm_lt_b : m < b := by dsimp only [m]; linarith [min_le_right a b]
    have hm_lt1 : m < 1 := lt_of_lt_of_le hm_lt_a ha
    have hseg_a := TS.Θ_on_seg hBusProp z w a ha (by rw [hν_w]; exact WithTop.coe_le_coe.mpr (le_of_lt hm_lt_a))
    have hseg_b := TS.Θ_on_seg hBusProp z w b hb (by rw [hν_w]; exact WithTop.coe_le_coe.mpr (le_of_lt hm_lt_b))
    have hm_r1 : (m : ℝ) < 1 := by exact_mod_cast hm_lt1
    have hm_ra : (m : ℝ) < (a : ℝ) := by exact_mod_cast hm_lt_a
    have hm_rb : (m : ℝ) < (b : ℝ) := by exact_mod_cast hm_lt_b
    have ha_r1 : (a : ℝ) ≤ 1 := by exact_mod_cast ha
    have hb_r1 : (b : ℝ) ≤ 1 := by exact_mod_cast hb
    have hd_zw : dist (TS.Λ z) (TS.Λ w) = 2 * (1 - (m : ℝ)) := by
      rw [TS.leaf_dist z w m (by rw [← neg_sub, L.ν_neg, hν_w]), max_eq_right (by linarith)]
    have hd_pos : 0 < dist (TS.Λ z) (TS.Λ w) := by rw [hd_zw]; linarith
    let ta : ℝ := (1 - (a : ℝ)) / dist (TS.Λ z) (TS.Λ w)
    let tb : ℝ := (1 - (b : ℝ)) / dist (TS.Λ z) (TS.Λ w)
    have hta0 : 0 ≤ ta := div_nonneg (by linarith) (le_of_lt hd_pos)
    have hta1 : ta ≤ 1 := (div_le_one hd_pos).mpr (by rw [hd_zw]; linarith)
    have htb0 : 0 ≤ tb := div_nonneg (by linarith) (le_of_lt hd_pos)
    have htb1 : tb ≤ 1 := (div_le_one hd_pos).mpr (by rw [hd_zw]; linarith)
    have heq_a : TS.Θ z a ha = TS.X.seg (TS.Λ z) (TS.Λ w) ta :=
      TS.X.seg_unique _ _ _ ta hta0 hta1
        (by rw [hseg_a.1]; dsimp only [ta]; rw [div_mul_cancel₀ _ (ne_of_gt hd_pos)])
        (by rw [hseg_a.2]; dsimp only [ta]; field_simp [ne_of_gt hd_pos])
    have heq_b : TS.Θ z b hb = TS.X.seg (TS.Λ z) (TS.Λ w) tb :=
      TS.X.seg_unique _ _ _ tb htb0 htb1
        (by rw [hseg_b.1]; dsimp only [tb]; rw [div_mul_cancel₀ _ (ne_of_gt hd_pos)])
        (by rw [hseg_b.2]; dsimp only [tb]; field_simp [ne_of_gt hd_pos])
    rw [heq_a, heq_b]
    have hspeed := (squared_midpoint_consequences.1 TS.X.carrier).2.2.2.1 (TS.Λ z) (TS.Λ w) ta tb hta0 hta1 htb0 htb1
    change dist (TS.X.seg (TS.Λ z) (TS.Λ w) ta) (TS.X.seg (TS.Λ z) (TS.Λ w) tb) = |tb - ta| * dist (TS.Λ z) (TS.Λ w) at hspeed
    rw [hspeed]
    dsimp only [ta, tb]
    rw [← sub_div, abs_div, abs_of_pos hd_pos, div_mul_cancel₀ _ (ne_of_gt hd_pos)]
    have : 1 - (b : ℝ) - (1 - (a : ℝ)) = (a : ℝ) - (b : ℝ) := by ring
    rw [this]
  rcases le_total ℓ₁ ℓ₂ with h12 | h21
  · rw [min_eq_left h12] at hν
    rw [TS.Θ_eq_of_ge hBusProp z₁ z₂ ℓ₁ hℓ₁ hν, hsame z₂ ℓ₁ ℓ₂ hℓ₁ hℓ₂]
  · rw [min_eq_right h21] at hν
    have hν' : (ℓ₂ : WithTop ℚ) ≤ L.ν (z₂.1 - z₁.1) := by rw [← neg_sub, L.ν_neg]; exact hν
    rw [TS.Θ_eq_of_ge hBusProp z₂ z₁ ℓ₂ hℓ₂ hν', hsame z₁ ℓ₁ ℓ₂ hℓ₁ hℓ₂]

/-- Exact ultrametric tree metric: `d(Θ(z₁, ℓ₁), Θ(z₂, ℓ₂)) = ℓ₁ + ℓ₂ - 2 min(ℓ₁, ℓ₂, ν(z₁ - z₂))`. -/
private lemma Θ_dist_of_val (hBusProp : BusPropType F) (z₁ z₂ : L.K0Sub) (ℓ₁ ℓ₂ q : ℚ)
    (hℓ₁ : ℓ₁ ≤ 1) (hℓ₂ : ℓ₂ ≤ 1) (hq : L.ν (z₁.1 - z₂.1) = ↑q) :
    dist (TS.Θ z₁ ℓ₁ hℓ₁) (TS.Θ z₂ ℓ₂ hℓ₂) =
      (ℓ₁ : ℝ) + (ℓ₂ : ℝ) - 2 * min (min (ℓ₁ : ℝ) (ℓ₂ : ℝ)) (q : ℝ) := by
  rcases le_or_gt (min ℓ₁ ℓ₂) q with hle | hlt
  · have h1 := TS.Θ_dist_of_ge hBusProp z₁ z₂ ℓ₁ ℓ₂ hℓ₁ hℓ₂ (by rw [hq]; exact WithTop.coe_le_coe.mpr hle)
    rw [h1]
    have hmin_r : min (ℓ₁ : ℝ) (ℓ₂ : ℝ) ≤ (q : ℝ) := by
      have : ((min ℓ₁ ℓ₂ : ℚ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
      simpa using this
    rw [min_eq_left hmin_r]
    rcases le_total (ℓ₁ : ℝ) (ℓ₂ : ℝ) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  · let : SquaredMidpointSpace TS.X.carrier := spectralSpace_squaredMidpoint hBusProp TS.X
    have hq_lt1 : q < ℓ₁ := lt_of_lt_of_le hlt (min_le_left _ _)
    have hq_lt2 : q < ℓ₂ := lt_of_lt_of_le hlt (min_le_right _ _)
    have hq_lt_one : q < 1 := lt_of_lt_of_le hq_lt1 hℓ₁
    have hq_r_one : (q : ℝ) < 1 := by exact_mod_cast hq_lt_one
    have hq_r1 : (q : ℝ) < (ℓ₁ : ℝ) := by exact_mod_cast hq_lt1
    have hq_r2 : (q : ℝ) < (ℓ₂ : ℝ) := by exact_mod_cast hq_lt2
    have hℓ1_r : (ℓ₁ : ℝ) ≤ 1 := by exact_mod_cast hℓ₁
    have hℓ2_r : (ℓ₂ : ℝ) ≤ 1 := by exact_mod_cast hℓ₂
    have hseg1 := TS.Θ_on_seg hBusProp z₁ z₂ ℓ₁ hℓ₁ (by rw [← neg_sub, L.ν_neg, hq]; exact WithTop.coe_le_coe.mpr (le_of_lt hq_lt1))
    have hseg2 := TS.Θ_on_seg hBusProp z₂ z₁ ℓ₂ hℓ₂ (by rw [hq]; exact WithTop.coe_le_coe.mpr (le_of_lt hq_lt2))
    have hd_12 : dist (TS.Λ z₁) (TS.Λ z₂) = 2 * (1 - (q : ℝ)) := by
      rw [TS.leaf_dist z₁ z₂ q hq, max_eq_right (by linarith)]
    have hd_pos : 0 < dist (TS.Λ z₁) (TS.Λ z₂) := by rw [hd_12]; linarith
    let t₁ : ℝ := (1 - (ℓ₁ : ℝ)) / dist (TS.Λ z₁) (TS.Λ z₂)
    let t₂ : ℝ := (dist (TS.Λ z₁) (TS.Λ z₂) - (1 - (ℓ₂ : ℝ))) / dist (TS.Λ z₁) (TS.Λ z₂)
    have ht10 : 0 ≤ t₁ := div_nonneg (by linarith) (le_of_lt hd_pos)
    have ht11 : t₁ ≤ 1 := (div_le_one hd_pos).mpr (by rw [hd_12]; linarith)
    have ht20 : 0 ≤ t₂ := div_nonneg (by rw [hd_12]; linarith) (le_of_lt hd_pos)
    have ht21 : t₂ ≤ 1 := (div_le_one hd_pos).mpr (by linarith)
    have heq1 : TS.Θ z₁ ℓ₁ hℓ₁ = TS.X.seg (TS.Λ z₁) (TS.Λ z₂) t₁ :=
      TS.X.seg_unique _ _ _ t₁ ht10 ht11
        (by rw [hseg1.1]; dsimp only [t₁]; rw [div_mul_cancel₀ _ (ne_of_gt hd_pos)])
        (by rw [hseg1.2]; dsimp only [t₁]; field_simp [ne_of_gt hd_pos])
    have heq2 : TS.Θ z₂ ℓ₂ hℓ₂ = TS.X.seg (TS.Λ z₁) (TS.Λ z₂) t₂ :=
      TS.X.seg_unique _ _ _ t₂ ht20 ht21
        (by rw [dist_comm (TS.Λ z₁) (TS.Θ z₂ ℓ₂ hℓ₂), hseg2.2, dist_comm (TS.Λ z₂) (TS.Λ z₁)]
            dsimp only [t₂]; rw [div_mul_cancel₀ _ (ne_of_gt hd_pos)])
        (by rw [dist_comm (TS.Θ z₂ ℓ₂ hℓ₂) (TS.Λ z₂), hseg2.1]
            dsimp only [t₂]; field_simp [ne_of_gt hd_pos]; ring)
    rw [heq1, heq2]
    have hspeed := (squared_midpoint_consequences.1 TS.X.carrier).2.2.2.1 (TS.Λ z₁) (TS.Λ z₂) t₁ t₂ ht10 ht11 ht20 ht21
    change dist (TS.X.seg (TS.Λ z₁) (TS.Λ z₂) t₁) (TS.X.seg (TS.Λ z₁) (TS.Λ z₂) t₂) = |t₂ - t₁| * dist (TS.Λ z₁) (TS.Λ z₂) at hspeed
    rw [hspeed]
    dsimp only [t₁, t₂]
    rw [← sub_div, abs_div, abs_of_pos hd_pos, div_mul_cancel₀ _ (ne_of_gt hd_pos)]
    have hmin_r : min (min (ℓ₁ : ℝ) (ℓ₂ : ℝ)) (q : ℝ) = (q : ℝ) := min_eq_right (le_of_lt (lt_min hq_r1 hq_r2))
    rw [hmin_r, hd_12, abs_of_pos (by linarith)]; ring

private lemma Θ_dist_same_z (hBusProp : BusPropType F) (z : L.K0Sub) (ℓ₁ ℓ₂ : ℚ)
    (hℓ₁ : ℓ₁ ≤ 1) (hℓ₂ : ℓ₂ ≤ 1) :
    dist (TS.Θ z ℓ₁ hℓ₁) (TS.Θ z ℓ₂ hℓ₂) = |(ℓ₁ : ℝ) - (ℓ₂ : ℝ)| :=
  TS.Θ_dist_of_ge hBusProp z z ℓ₁ ℓ₂ hℓ₁ hℓ₂ (by rw [sub_self, L.ν_zero]; exact le_top)

/-- Permutation invariance of prices on `Θ(z_i, ℓ_i)`. -/
private lemma Θ_perm (hBusProp : BusPropType F) (π : Equiv.Perm ℕ) {r : ℕ} (hr : 1 < r)
    (zs : Fin r → L.K0Sub) (ℓs : Fin r → ℚ) (hℓs : ∀ i, ℓs i ≤ 1)
    (T : MME.TensorObj F r) (hT : T.t ≠ 0) :
    (TS.X.price hr (fun i => TS.Θ ⟨L.σ_K (LaurentCtx.liftPerm π) (zs i).1, L.K0_perm π (zs i).2⟩ (ℓs i) (hℓs i))).eval T =
      (TS.X.price hr (fun i => TS.Θ (zs i) (ℓs i) (hℓs i))).eval T := by
  let exprOf (i : Fin r) : HullExpr L.K0Sub :=
    if ℓs i = 1 then HullExpr.leaf (zs i)
    else HullExpr.seg (HullExpr.leaf (zs i)) (HullExpr.leaf ⟨(zs i).1 + tPowK F (ℓs i), L.K0_add (zs i).2 (L.K0_tPow (ℓs i))⟩) (1 / 2) (by norm_num) (by norm_num)
  let f₀ : L.K0Sub → TS.X.carrier := TS.Λ
  let f₁ : L.K0Sub → TS.X.carrier := fun z => TS.Λ ⟨L.σ_K (LaurentCtx.liftPerm π) z.1, L.K0_perm π z.2⟩
  have heq := HullExpr.price_eq_of_base_eq hBusProp TS.X f₀ f₁
    (fun hd as T' hT' => TS.hperm π hd as T' hT') (∑ i, (exprOf i).size) hr exprOf (le_refl _) T hT
  have h1 : (fun i => (exprOf i).eval TS.X f₁) =
      fun i => TS.Θ ⟨L.σ_K (LaurentCtx.liftPerm π) (zs i).1, L.K0_perm π (zs i).2⟩ (ℓs i) (hℓs i) := funext fun i => by
    dsimp only [exprOf, Θ]; split_ifs with h
    · rfl
    · dsimp only [HullExpr.eval, f₁]; congr 1; congr 1
      exact Subtype.ext (by change L.σ_K (LaurentCtx.liftPerm π) ((zs i).1 + tPowK F (ℓs i)) = _; rw [map_add, L.σ_tPow])
  have h0 : (fun i => (exprOf i).eval TS.X f₀) = fun i => TS.Θ (zs i) (ℓs i) (hℓs i) := funext fun i => by
    dsimp only [exprOf, Θ]; split_ifs <;> rfl
  rwa [h1, h0] at heq

/-- Transfer a weighted leaf price inequality with anchor `Λ(t^{-N})` to rational depths `Θ(z_i, ℓ_i)`
under exact harmonic balance `∑ e, w e * ℓ_e e i = ℓ₀ i` (Proposition 3.2(1)). -/
private lemma Θ_transfer_from_leaves (hBusProp : BusPropType F) {r k : ℕ} (hr : 1 < r)
    (w : Fin k → ℝ) (hw : ∀ e, 0 ≤ w e) (hw_sum : ∑ e : Fin k, w e = 1)
    (z₀ : Fin r → L.K0Sub) (z_e : Fin k → Fin r → L.K0Sub)
    (ℓ₀ : Fin r → ℚ) (hℓ₀ : ∀ i, ℓ₀ i ≤ 1)
    (ℓ_e : Fin k → Fin r → ℚ) (hℓ_e : ∀ e i, ℓ_e e i ≤ 1)
    (hbal : ∀ i : Fin r, ∑ e : Fin k, w e * (ℓ_e e i : ℝ) = (ℓ₀ i : ℝ))
    (N : ℚ) (hN_z0 : ∀ i, ((-N : ℚ) : WithTop ℚ) < L.ν (z₀ i).1)
    (hN_ze : ∀ e i, ((-N : ℚ) : WithTop ℚ) < L.ν (z_e e i).1)
    (hN_ℓ0 : ∀ i, -N < ℓ₀ i) (hN_ℓe : ∀ e i, -N < ℓ_e e i)
    (hbase : let zN : L.K0Sub := ⟨tPowK F (-N), L.K0_tPow (-N)⟩
      ∀ T' : MME.TensorObj F (r + 1), T'.t ≠ 0 →
        (TS.X.price (by omega : 1 < r + 1) (Fin.snoc (TS.Λ ∘ z₀) (TS.Λ zN))).eval T' ≤
          ∑ e : Fin k, w e * (TS.X.price (by omega : 1 < r + 1) (Fin.snoc (TS.Λ ∘ z_e e) (TS.Λ zN))).eval T') :
    ∀ T : MME.TensorObj F r, T.t ≠ 0 →
      (TS.X.price hr (fun i => TS.Θ (z₀ i) (ℓ₀ i) (hℓ₀ i))).eval T ≤
        ∑ e : Fin k, w e * (TS.X.price hr (fun i => TS.Θ (z_e e i) (ℓ_e e i) (hℓ_e e i))).eval T := by
  let zN : L.K0Sub := ⟨tPowK F (-N), L.K0_tPow (-N)⟩
  have hseg_anchor : ∀ (z : L.K0Sub) (ℓ : ℚ) (hℓ : ℓ ≤ 1),
      ((-N : ℚ) : WithTop ℚ) < L.ν z.1 → -N < ℓ →
      dist (TS.Λ z) (TS.Λ zN) = 2 * (1 + (N : ℝ)) ∧
      dist (TS.Λ z) (TS.Θ z ℓ hℓ) = 1 - (ℓ : ℝ) ∧
      dist (TS.Θ z ℓ hℓ) (TS.Λ zN) = 1 + 2 * (N : ℝ) + (ℓ : ℝ) := by
    intro z ℓ hℓ hNz hNℓ
    have hν : L.ν (zN.1 - z.1) = ↑(-N) := L.ν_sub_eq_left_of_lt (L.ν_tPow (-N)) hNz
    have hN_lt1 : -N < 1 := lt_of_lt_of_le hNℓ hℓ
    have hd : dist (TS.Λ z) (TS.Λ zN) = 2 * (1 + (N : ℝ)) := by
      have hNr : ((-N : ℚ) : ℝ) < 1 := by exact_mod_cast hN_lt1
      rw [TS.leaf_dist z zN (-N) (by rw [← neg_sub, L.ν_neg, hν])]
      push_cast at hNr ⊢; rw [max_eq_right (by linarith)]; ring
    have hseg := TS.Θ_on_seg hBusProp z zN ℓ hℓ (by rw [hν]; exact WithTop.coe_le_coe.mpr (le_of_lt hNℓ))
    exact ⟨hd, hseg.1, by rw [hseg.2, hd]; ring⟩
  -- Inductively adjoin `Θ(z₀ j, ℓ₀ j)` for `j = 0, ..., m - 1`
  have hind : ∀ (m : ℕ) (hm : m ≤ r),
      let p₀ : Fin (r + 1 + m) → TS.X.carrier :=
        Fin.addCases (Fin.snoc (TS.Λ ∘ z₀) (TS.Λ zN)) (fun j => TS.Θ (z₀ ⟨j.1, by omega⟩) (ℓ₀ ⟨j.1, by omega⟩) (hℓ₀ _))
      let p_e (e : Fin k) : Fin (r + 1 + m) → TS.X.carrier :=
        Fin.addCases (Fin.snoc (TS.Λ ∘ z_e e) (TS.Λ zN)) (fun j => TS.Θ (z_e e ⟨j.1, by omega⟩) (ℓ_e e ⟨j.1, by omega⟩) (hℓ_e e _))
      ∀ T' : MME.TensorObj F (r + 1 + m), T'.t ≠ 0 →
        (TS.X.price (by omega : 1 < r + 1 + m) p₀).eval T' ≤
          ∑ e : Fin k, w e * (TS.X.price (by omega : 1 < r + 1 + m) (p_e e)).eval T' := by
    intro m; induction m with
    | zero =>
      intro _ p₀ p_e T' hT'
      have h0 : p₀ = Fin.snoc (TS.Λ ∘ z₀) (TS.Λ zN) := funext fun i => by
        dsimp only [p₀]; exact Fin.addCases_left i
      have he : ∀ e, p_e e = Fin.snoc (TS.Λ ∘ z_e e) (TS.Λ zN) := fun e => funext fun i => by
        dsimp only [p_e]; exact Fin.addCases_left i
      rw [h0]; simp only [he]; exact hbase T' hT'
    | succ m ihm =>
      intro hm p₀ p_e T' hT'
      let idx : Fin r := ⟨m, by omega⟩
      let q₀ : Fin (r + 1 + m) → TS.X.carrier :=
        Fin.addCases (Fin.snoc (TS.Λ ∘ z₀) (TS.Λ zN)) (fun j => TS.Θ (z₀ ⟨j.1, by omega⟩) (ℓ₀ ⟨j.1, by omega⟩) (hℓ₀ _))
      let q_e (e : Fin k) : Fin (r + 1 + m) → TS.X.carrier :=
        Fin.addCases (Fin.snoc (TS.Λ ∘ z_e e) (TS.Λ zN)) (fun j => TS.Θ (z_e e ⟨j.1, by omega⟩) (ℓ_e e ⟨j.1, by omega⟩) (hℓ_e e _))
      let a_pt : Fin (r + 1 + m) := Fin.castAdd m idx.castSucc
      let b_pt : Fin (r + 1 + m) := Fin.castAdd m (Fin.last r)
      have hqa₀ : q₀ a_pt = TS.Λ (z₀ idx) := by
        dsimp only [q₀, a_pt]; rw [Fin.addCases_left, Fin.snoc_castSucc]; rfl
      have hqb₀ : q₀ b_pt = TS.Λ zN := by
        dsimp only [q₀, b_pt]; rw [Fin.addCases_left, Fin.snoc_last]
      have hqa_e : ∀ e, q_e e a_pt = TS.Λ (z_e e idx) := fun e => by
        dsimp only [q_e, a_pt]; rw [Fin.addCases_left, Fin.snoc_castSucc]; rfl
      have hqb_e : ∀ e, q_e e b_pt = TS.Λ zN := fun e => by
        dsimp only [q_e, b_pt]; rw [Fin.addCases_left, Fin.snoc_last]
      have hs0 := hseg_anchor (z₀ idx) (ℓ₀ idx) (hℓ₀ idx) (hN_z0 idx) (hN_ℓ0 idx)
      have hse := fun e => hseg_anchor (z_e e idx) (ℓ_e e idx) (hℓ_e e idx) (hN_ze e idx) (hN_ℓe e idx)
      have hpers := seg_persist_spectral hBusProp TS.X (by omega : 1 < r + 1 + m) w hw q₀ q_e (ihm (by omega))
        a_pt b_pt (TS.Θ (z₀ idx) (ℓ₀ idx) (hℓ₀ idx)) (fun e => TS.Θ (z_e e idx) (ℓ_e e idx) (hℓ_e e idx))
        (by rw [hqa₀, hqb₀, hs0.1, hs0.2.1, hs0.2.2]; ring)
        (by
          rw [hqa₀, hs0.2.1]
          have hsum : (∑ e : Fin k, w e * dist (q_e e a_pt) (TS.Θ (z_e e idx) (ℓ_e e idx) (hℓ_e e idx))) =
              ∑ e : Fin k, (w e - w e * (ℓ_e e idx : ℝ)) :=
            Finset.sum_congr rfl fun e _ => by rw [hqa_e e, (hse e).2.1]; ring
          rw [hsum, Finset.sum_sub_distrib, hw_sum, hbal idx])
        (by
          rw [hqb₀, hs0.2.2]
          have hsum : (∑ e : Fin k, w e * dist (TS.Θ (z_e e idx) (ℓ_e e idx) (hℓ_e e idx)) (q_e e b_pt)) =
              ∑ e : Fin k, (w e * (1 + 2 * (N : ℝ)) + w e * (ℓ_e e idx : ℝ)) :=
            Finset.sum_congr rfl fun e _ => by rw [hqb_e e, (hse e).2.2]; ring
          rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul, hbal idx])
        T' hT'
      have hp0_eq : Fin.snoc q₀ (TS.Θ (z₀ idx) (ℓ₀ idx) (hℓ₀ idx)) = p₀ := funext fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]; dsimp only [p₀]
          have hlast : Fin.last ((r + 1).add m) = Fin.natAdd (r + 1) (Fin.last m) := Fin.ext (by simp [Nat.add_eq])
          rw [hlast, Fin.addCases_right]; rfl
        · rw [Fin.snoc_castSucc]; dsimp only [q₀, p₀]
          refine Fin.addCases (fun a => ?_) (fun b => ?_) j
          · have hca : (Fin.castAdd m a).castSucc = Fin.castAdd (m + 1) a := Fin.ext rfl
            rw [hca, Fin.addCases_left, Fin.addCases_left]
          · have hna : (Fin.natAdd (r + 1) b).castSucc = Fin.natAdd (r + 1) b.castSucc := Fin.ext rfl
            rw [hna, Fin.addCases_right, Fin.addCases_right]; rfl
      have hpe_eq : ∀ e, Fin.snoc (q_e e) (TS.Θ (z_e e idx) (ℓ_e e idx) (hℓ_e e idx)) = p_e e := fun e => funext fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]; dsimp only [p_e]
          have hlast : Fin.last ((r + 1).add m) = Fin.natAdd (r + 1) (Fin.last m) := Fin.ext (by simp [Nat.add_eq])
          rw [hlast, Fin.addCases_right]; rfl
        · rw [Fin.snoc_castSucc]; dsimp only [q_e, p_e]
          refine Fin.addCases (fun a => ?_) (fun b => ?_) j
          · have hca : (Fin.castAdd m a).castSucc = Fin.castAdd (m + 1) a := Fin.ext rfl
            rw [hca, Fin.addCases_left, Fin.addCases_left]
          · have hna : (Fin.natAdd (r + 1) b).castSucc = Fin.natAdd (r + 1) b.castSucc := Fin.ext rfl
            rw [hna, Fin.addCases_right, Fin.addCases_right]; rfl
      rw [hp0_eq] at hpers; simp only [hpe_eq] at hpers; exact hpers
  intro T hT
  have hrel_ne : (relabelObj F (Fin.natAdd (r + 1)) T).t ≠ 0 := by
    obtain ⟨nT, cT, _, hT_iso⟩ := exists_coordTensor_iso T
    have hcT : (⟨nT, cT⟩ : CoordObj F r).NeZero := (coordTensor_ne_zero_iff nT cT).mp (by
      intro h0; apply hT; obtain ⟨g, hg⟩ := hT_iso.1; rw [h0, map_zero] at hg; exact hg.symm)
    intro h0; apply (coordTensor_ne_zero_iff _ _).mpr (CoordObj.relabel_neZero (Fin.natAdd (r + 1)) hcT)
    obtain ⟨ψ, hψ⟩ := MME.TensorObj.Restrict.trans (coordTensor_relabel_iso (Fin.natAdd (r + 1)) ⟨nT, cT⟩).2
      (LaurentCtx.relabelObj_map_restrict (Fin.natAdd (r + 1)) hT_iso.2)
    rw [h0, map_zero] at hψ; exact hψ.symm
  have hfin := hind r (le_refl r) (relabelObj F (Fin.natAdd (r + 1)) T) hrel_ne
  rw [← TS.X.price_relabel hr (by omega) (Fin.natAdd (r + 1)) _ T hT] at hfin
  have hL_eq : (Fin.addCases (Fin.snoc (TS.Λ ∘ z₀) (TS.Λ zN))
      (fun j : Fin r => TS.Θ (z₀ ⟨j.1, j.2⟩) (ℓ₀ ⟨j.1, j.2⟩) (hℓ₀ _))) ∘ Fin.natAdd (r + 1) =
      fun i => TS.Θ (z₀ i) (ℓ₀ i) (hℓ₀ i) := funext fun i => by
    dsimp only [Function.comp_apply]; rw [Fin.addCases_right]
  have hR_eq : ∀ e : Fin k,
      (TS.X.price (by omega : 1 < r + 1 + r)
        (Fin.addCases (Fin.snoc (TS.Λ ∘ z_e e) (TS.Λ zN))
          (fun j : Fin r => TS.Θ (z_e e ⟨j.1, j.2⟩) (ℓ_e e ⟨j.1, j.2⟩) (hℓ_e e _)))).eval
        (relabelObj F (Fin.natAdd (r + 1)) T) =
      (TS.X.price hr (fun i => TS.Θ (z_e e i) (ℓ_e e i) (hℓ_e e i))).eval T := fun e => by
    rw [← TS.X.price_relabel hr (by omega) (Fin.natAdd (r + 1)) _ T hT]
    congr 1; congr 1; funext i; dsimp only [Function.comp_apply]; rw [Fin.addCases_right]
  rw [hL_eq] at hfin; simp only [hR_eq] at hfin; exact hfin

/-- `O_0`-maximum principle at arbitrary rational depths `ℓ : Fin r → ℚ` (`≤ 1`). -/
private lemma Θ_O0_max (hBusProp : BusPropType F) {r : ℕ} (hr : 1 < r)
    (T : MME.TensorObj F r) (hT : T.t ≠ 0)
    (a b_dir : Fin r → FieldK F) (S_var : Finset ℕ) (hab : ∀ i, a i ∈ L.K0 ∧ b_dir i ∈ L.K0)
    (hab_supp : ∀ i, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
      L.σ_K π (a i) = a i ∧ L.σ_K π (b_dir i) = b_dir i)
    (u : ℕ) (hu : u ∉ S_var) (c : FieldK F) (hcO : c ∈ L.O0)
    (ℓ : Fin r → ℚ) (hℓ : ∀ i, ℓ i ≤ 1) :
    (TS.X.price hr (fun i => TS.Θ ⟨a i + b_dir i * c, L.K0_add (hab i).1 (L.K0_mul (hab i).2 hcO.1)⟩ (ℓ i) (hℓ i))).eval T ≤
      (TS.X.price hr (fun i => TS.Θ ⟨a i + b_dir i * L.uVar u, L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_uVar u))⟩ (ℓ i) (hℓ i))).eval T := by
  let z₀ : Fin r → L.K0Sub := fun i => ⟨a i + b_dir i * c, L.K0_add (hab i).1 (L.K0_mul (hab i).2 hcO.1)⟩
  let z₁ : Fin r → L.K0Sub := fun i => ⟨a i + b_dir i * L.uVar u, L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_uVar u))⟩
  obtain ⟨N, hNz, hNℓ⟩ := L.exists_neg_anchor (Finset.univ.image z₀ ∪ Finset.univ.image z₁) (Finset.univ.image ℓ)
  have hbase : ∀ T' : MME.TensorObj F (r + 1), T'.t ≠ 0 →
      (TS.X.price (by omega : 1 < r + 1) (Fin.snoc (TS.Λ ∘ z₀) (TS.Λ ⟨tPowK F (-N), L.K0_tPow (-N)⟩))).eval T' ≤
        ∑ e : Fin 1, ![1] e * (TS.X.price (by omega : 1 < r + 1) (Fin.snoc (TS.Λ ∘ ![z₁] e) (TS.Λ ⟨tPowK F (-N), L.K0_tPow (-N)⟩))).eval T' := by
    intro T' hT'
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]
    let a' : Fin (r + 1) → FieldK F := Fin.snoc a (tPowK F (-N))
    let b' : Fin (r + 1) → FieldK F := Fin.snoc b_dir 0
    have hab' : ∀ i : Fin (r + 1), a' i ∈ L.K0 ∧ b' i ∈ L.K0 := Fin.lastCases
      ⟨by simp [a', L.K0_tPow], by simp [b', L.K0_zero]⟩
      (fun i => by simp only [a', b', Fin.snoc_castSucc]; exact hab i)
    have hab'_supp : ∀ i : Fin (r + 1), ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
        L.σ_K π (a' i) = a' i ∧ L.σ_K π (b' i) = b' i := fun i π hπ =>
      Fin.lastCases ⟨by simp [a', L.σ_tPow], by simp [b']⟩
        (fun j => by simp only [a', b', Fin.snoc_castSucc]; exact hab_supp j π hπ) i
    have hst := (TS.hstar (by omega : 1 < r + 1) T' hT' a' b' S_var 1 hab' hab'_supp zero_lt_one u hu).1 c hcO
    dsimp only at hst
    have hL : (fun i : Fin (r + 1) => TS.Λ ⟨a' i + b' i * c, L.K0_add (hab' i).1 (L.K0_mul (hab' i).2 hcO.1)⟩) =
        Fin.snoc (TS.Λ ∘ z₀) (TS.Λ ⟨tPowK F (-N), L.K0_tPow (-N)⟩) :=
      funext (Fin.lastCases (by simp [a', b']) (fun j => by simp [a', b', z₀]))
    have hR : (fun i : Fin (r + 1) => TS.Λ ⟨a' i + b' i * L.uVar u, L.K0_add (hab' i).1 (L.K0_mul (hab' i).2 (L.K0_uVar u))⟩) =
        Fin.snoc (TS.Λ ∘ z₁) (TS.Λ ⟨tPowK F (-N), L.K0_tPow (-N)⟩) :=
      funext (Fin.lastCases (by simp [a', b']) (fun j => by simp [a', b', z₁]))
    rwa [hL, hR] at hst
  have htr := TS.Θ_transfer_from_leaves hBusProp hr ![1] (fun e => by fin_cases e; exact zero_le_one) (by simp)
    z₀ ![z₁] ℓ hℓ ![ℓ] (fun e i => by fin_cases e; exact hℓ i) (fun i => by simp)
    N (fun i => hNz (z₀ i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    (fun e i => by fin_cases e; exact hNz (z₁ i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    (fun i => hNℓ (ℓ i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (fun e i => by fin_cases e; exact hNℓ (ℓ i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    hbase T hT
  simpa only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul] using htr

/-- Harmonic-depth star inequality on the ultrametric tree `Θ`. -/
private lemma Θ_harmonic_star (hBusProp : BusPropType F) {r k_e : ℕ} (hr : 1 < r)
    (T : MME.TensorObj F r) (hT : T.t ≠ 0)
    (a b_dir : Fin r → FieldK F) (S_var : Finset ℕ) (r_inf : ℚ)
    (hab : ∀ i, a i ∈ L.K0 ∧ b_dir i ∈ L.K0)
    (hab_supp : ∀ i, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
      L.σ_K π (a i) = a i ∧ L.σ_K π (b_dir i) = b_dir i)
    (hr_inf : 0 < r_inf) (u : ℕ) (hu : u ∉ S_var)
    (c : Fin k_e → FieldK F) (r_j : Fin k_e → ℚ) (hc_O : ∀ j, c j ∈ L.O0)
    (hc_supp : ∀ j, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) → L.σ_K π (c j) = c j)
    (hc_sep : ∀ i j, i ≠ j → L.ν (c i - c j) = 0)
    (hr_j : ∀ j, 0 < r_j j)
    (ℓ_u : Fin r → ℚ) (hℓ_u : ∀ i, ℓ_u i ≤ 1)
    (ℓ_j : Fin k_e → Fin r → ℚ) (hℓ_j : ∀ j i, ℓ_j j i ≤ 1)
    (ℓ_inf : Fin r → ℚ) (hℓ_inf : ∀ i, ℓ_inf i ≤ 1)
    (hbal : ∀ i : Fin r,
      ∑ j : Fin k_e, ((ℓ_u i : ℝ) - (ℓ_j j i : ℝ)) / (r_j j : ℝ) =
        ((ℓ_inf i : ℝ) - (ℓ_u i : ℝ)) / (r_inf : ℝ)) :
    let evalΘ (cv : FieldK F) (hcv : cv ∈ L.K0) (ℓ : Fin r → ℚ) (hℓ : ∀ i, ℓ i ≤ 1) : ℝ :=
      (TS.X.price hr (fun i => TS.Θ ⟨a i + b_dir i * cv, L.K0_add (hab i).1 (L.K0_mul (hab i).2 hcv)⟩ (ℓ i) (hℓ i))).eval T
    ∑ j : Fin k_e, (evalΘ (L.uVar u) (L.K0_uVar u) ℓ_u hℓ_u -
        evalΘ (c j + tPowK F (r_j j) * L.uVar u) (L.K0_add (hc_O j).1 (L.K0_mul (L.K0_tPow _) (L.K0_uVar u))) (ℓ_j j) (hℓ_j j)) / (r_j j : ℝ) ≤
      (evalΘ (tPowK F (-r_inf) * L.uVar u) (L.K0_mul (L.K0_tPow _) (L.K0_uVar u)) ℓ_inf hℓ_inf -
        evalΘ (L.uVar u) (L.K0_uVar u) ℓ_u hℓ_u) / (r_inf : ℝ) := by
  intro evalΘ
  have hrj_pos : ∀ j : Fin k_e, (0 : ℝ) < (r_j j : ℝ) := fun j => by exact_mod_cast hr_j j
  have hrinf_pos : (0 : ℝ) < (r_inf : ℝ) := by exact_mod_cast hr_inf
  let W : ℝ := (∑ j : Fin k_e, (1 : ℝ) / (r_j j : ℝ)) + 1 / (r_inf : ℝ)
  have hW_pos : 0 < W := by
    have h1 : 0 ≤ ∑ j : Fin k_e, (1 : ℝ) / (r_j j : ℝ) := Finset.sum_nonneg fun j _ => by have := hrj_pos j; positivity
    have h2 : 0 < 1 / (r_inf : ℝ) := by positivity
    dsimp only [W]; linarith
  let w : Fin (k_e + 1) → ℝ := Fin.snoc (fun j => 1 / (W * (r_j j : ℝ))) (1 / (W * (r_inf : ℝ)))
  have hw_nn : ∀ e : Fin (k_e + 1), 0 ≤ w e := Fin.lastCases (by simp only [w, Fin.snoc_last]; positivity)
    (fun j => by simp only [w, Fin.snoc_castSucc]; have := hrj_pos j; positivity)
  have hw_sum : ∑ e : Fin (k_e + 1), w e = 1 := by
    rw [Fin.sum_univ_castSucc]; simp only [w, Fin.snoc_castSucc, Fin.snoc_last]
    have h1 : (∑ j : Fin k_e, 1 / (W * (r_j j : ℝ))) = (1 / W) * ∑ j : Fin k_e, 1 / (r_j j : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, show 1 / (W * (r_inf : ℝ)) = (1 / W) * (1 / (r_inf : ℝ)) by ring, ← mul_add]
    exact one_div_mul_cancel (ne_of_gt hW_pos)
  let z₀ : Fin r → L.K0Sub := fun i => ⟨a i + b_dir i * L.uVar u, L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_uVar u))⟩
  let z_j (j : Fin k_e) : Fin r → L.K0Sub := fun i =>
    ⟨a i + b_dir i * (c j + tPowK F (r_j j) * L.uVar u),
      L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_add (hc_O j).1 (L.K0_mul (L.K0_tPow _) (L.K0_uVar u))))⟩
  let z_inf : Fin r → L.K0Sub := fun i =>
    ⟨a i + b_dir i * (tPowK F (-r_inf) * L.uVar u),
      L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_mul (L.K0_tPow _) (L.K0_uVar u)))⟩
  let z_e : Fin (k_e + 1) → Fin r → L.K0Sub := Fin.snoc z_j z_inf
  let ℓ_e : Fin (k_e + 1) → Fin r → ℚ := Fin.snoc ℓ_j ℓ_inf
  have hℓ_e : ∀ e i, ℓ_e e i ≤ 1 := Fin.lastCases (by simp only [ℓ_e, Fin.snoc_last]; exact hℓ_inf)
    (fun j => by simp only [ℓ_e, Fin.snoc_castSucc]; exact hℓ_j j)
  have hbal_w : ∀ i : Fin r, ∑ e : Fin (k_e + 1), w e * (ℓ_e e i : ℝ) = (ℓ_u i : ℝ) := fun i => by
    rw [Fin.sum_univ_castSucc]; simp only [w, ℓ_e, Fin.snoc_castSucc, Fin.snoc_last]
    have hb := hbal i
    have hsub1 : (∑ j : Fin k_e, ((ℓ_u i : ℝ) - (ℓ_j j i : ℝ)) / (r_j j : ℝ)) =
        (ℓ_u i : ℝ) * (∑ j : Fin k_e, 1 / (r_j j : ℝ)) - ∑ j : Fin k_e, (ℓ_j j i : ℝ) / (r_j j : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    have hsub2 : ((ℓ_inf i : ℝ) - (ℓ_u i : ℝ)) / (r_inf : ℝ) =
        (ℓ_inf i : ℝ) / (r_inf : ℝ) - (ℓ_u i : ℝ) * (1 / (r_inf : ℝ)) := by ring
    rw [hsub1, hsub2] at hb
    have hW_eq : (∑ j : Fin k_e, (ℓ_j j i : ℝ) / (r_j j : ℝ)) + (ℓ_inf i : ℝ) / (r_inf : ℝ) = W * (ℓ_u i : ℝ) := by
      dsimp only [W]; linarith
    have hdiv := congrArg (· / W) hW_eq
    rw [mul_div_cancel_left₀ _ (ne_of_gt hW_pos), add_div, div_eq_mul_inv (∑ _ : Fin k_e, _), Finset.sum_mul] at hdiv
    have hs : (∑ j : Fin k_e, (ℓ_j j i : ℝ) / (r_j j : ℝ) * W⁻¹) =
        ∑ j : Fin k_e, 1 / (W * (r_j j : ℝ)) * (ℓ_j j i : ℝ) := Finset.sum_congr rfl fun j _ => by ring
    rw [hs, show (ℓ_inf i : ℝ) / (r_inf : ℝ) / W = 1 / (W * (r_inf : ℝ)) * (ℓ_inf i : ℝ) by ring] at hdiv
    exact hdiv
  let S_z : Finset L.K0Sub := Finset.univ.image z₀ ∪ Finset.univ.biUnion fun e => Finset.univ.image (z_e e)
  let S_ℓ : Finset ℚ := Finset.univ.image ℓ_u ∪ Finset.univ.biUnion fun e => Finset.univ.image (ℓ_e e)
  obtain ⟨N, hNz, hNℓ⟩ := L.exists_neg_anchor S_z S_ℓ
  have hbase : ∀ T' : MME.TensorObj F (r + 1), T'.t ≠ 0 →
      (TS.X.price (by omega : 1 < r + 1) (Fin.snoc (TS.Λ ∘ z₀) (TS.Λ ⟨tPowK F (-N), L.K0_tPow (-N)⟩))).eval T' ≤
        ∑ e : Fin (k_e + 1), w e *
          (TS.X.price (by omega : 1 < r + 1) (Fin.snoc (TS.Λ ∘ z_e e) (TS.Λ ⟨tPowK F (-N), L.K0_tPow (-N)⟩))).eval T' := by
    intro T' hT'
    let a' : Fin (r + 1) → FieldK F := Fin.snoc a (tPowK F (-N))
    let b' : Fin (r + 1) → FieldK F := Fin.snoc b_dir 0
    have hab' : ∀ i : Fin (r + 1), a' i ∈ L.K0 ∧ b' i ∈ L.K0 := Fin.lastCases
      ⟨by simp [a', L.K0_tPow], by simp [b', L.K0_zero]⟩
      (fun i => by simp only [a', b', Fin.snoc_castSucc]; exact hab i)
    have hab'_supp : ∀ i : Fin (r + 1), ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
        L.σ_K π (a' i) = a' i ∧ L.σ_K π (b' i) = b' i := fun i π hπ =>
      Fin.lastCases ⟨by simp [a', L.σ_tPow], by simp [b']⟩
        (fun j => by simp only [a', b', Fin.snoc_castSucc]; exact hab_supp j π hπ) i
    have hst := (TS.hstar (by omega : 1 < r + 1) T' hT' a' b' S_var r_inf hab' hab'_supp hr_inf u hu).2.2
      k_e c r_j hc_O hc_supp hc_sep hr_j
    dsimp only at hst
    have h0 : (fun i : Fin (r + 1) => TS.Λ ⟨a' i + b' i * L.uVar u, L.K0_add (hab' i).1 (L.K0_mul (hab' i).2 (L.K0_uVar u))⟩) =
        Fin.snoc (TS.Λ ∘ z₀) (TS.Λ ⟨tPowK F (-N), L.K0_tPow (-N)⟩) :=
      funext (Fin.lastCases (by simp [a', b']) (fun j => by simp [a', b', z₀]))
    have hinf : (fun i : Fin (r + 1) => TS.Λ ⟨a' i + b' i * (tPowK F (-r_inf) * L.uVar u),
          L.K0_add (hab' i).1 (L.K0_mul (hab' i).2 (L.K0_mul (L.K0_tPow (-r_inf)) (L.K0_uVar u)))⟩) =
        Fin.snoc (TS.Λ ∘ z_inf) (TS.Λ ⟨tPowK F (-N), L.K0_tPow (-N)⟩) :=
      funext (Fin.lastCases (by simp [a', b']) (fun j => by simp [a', b', z_inf]))
    have hj : ∀ j : Fin k_e, (fun i : Fin (r + 1) => TS.Λ ⟨a' i + b' i * (c j + tPowK F (r_j j) * L.uVar u),
          L.K0_add (hab' i).1 (L.K0_mul (hab' i).2 (L.K0_add (hc_O j).1 (L.K0_mul (L.K0_tPow (r_j j)) (L.K0_uVar u))))⟩) =
        Fin.snoc (TS.Λ ∘ z_j j) (TS.Λ ⟨tPowK F (-N), L.K0_tPow (-N)⟩) := fun j =>
      funext (Fin.lastCases (by simp [a', b']) (fun i => by simp [a', b', z_j]))
    rw [h0, hinf] at hst; simp only [hj] at hst
    rw [Fin.sum_univ_castSucc]; simp only [w, z_e, Fin.snoc_castSucc, Fin.snoc_last]
    set Pu := (TS.X.price (by omega : 1 < r + 1) (Fin.snoc (TS.Λ ∘ z₀) (TS.Λ ⟨tPowK F (-N), L.K0_tPow (-N)⟩))).eval T'
    set Pinf := (TS.X.price (by omega : 1 < r + 1) (Fin.snoc (TS.Λ ∘ z_inf) (TS.Λ ⟨tPowK F (-N), L.K0_tPow (-N)⟩))).eval T'
    let Pj (j : Fin k_e) := (TS.X.price (by omega : 1 < r + 1) (Fin.snoc (TS.Λ ∘ z_j j) (TS.Λ ⟨tPowK F (-N), L.K0_tPow (-N)⟩))).eval T'
    have hrearr : W * Pu ≤ (∑ j : Fin k_e, Pj j / (r_j j : ℝ)) + Pinf / (r_inf : ℝ) := by
      have hs1 : (∑ j : Fin k_e, (Pu - Pj j) / (r_j j : ℝ)) =
          Pu * (∑ j : Fin k_e, 1 / (r_j j : ℝ)) - ∑ j : Fin k_e, Pj j / (r_j j : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      have hs2 : (Pinf - Pu) / (r_inf : ℝ) = Pinf / (r_inf : ℝ) - Pu * (1 / (r_inf : ℝ)) := by ring
      rw [hs1, hs2] at hst; dsimp only [W]; linarith
    have hdiv := div_le_div_of_nonneg_right hrearr (le_of_lt hW_pos)
    rw [mul_div_cancel_left₀ _ (ne_of_gt hW_pos), add_div, div_eq_mul_inv (∑ _ : Fin k_e, _), Finset.sum_mul] at hdiv
    have hs : (∑ j : Fin k_e, Pj j / (r_j j : ℝ) * W⁻¹) = ∑ j : Fin k_e, 1 / (W * (r_j j : ℝ)) * Pj j :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hs, show Pinf / (r_inf : ℝ) / W = 1 / (W * (r_inf : ℝ)) * Pinf by ring] at hdiv
    exact hdiv
  have htr := TS.Θ_transfer_from_leaves hBusProp hr w hw_nn hw_sum z₀ z_e ℓ_u hℓ_u ℓ_e hℓ_e hbal_w N
    (fun i => hNz (z₀ i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    (fun e i => hNz (z_e e i) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)))
    (fun i => hNℓ (ℓ_u i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    (fun e i => hNℓ (ℓ_e e i) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)))
    hbase T hT
  rw [Fin.sum_univ_castSucc] at htr
  simp only [w, z_e, ℓ_e, Fin.snoc_castSucc, Fin.snoc_last] at htr
  have hmul := mul_le_mul_of_nonneg_left htr (le_of_lt hW_pos)
  rw [mul_add, Finset.mul_sum] at hmul
  set Qu := evalΘ (L.uVar u) (L.K0_uVar u) ℓ_u hℓ_u
  set Qinf := evalΘ (tPowK F (-r_inf) * L.uVar u) (L.K0_mul (L.K0_tPow _) (L.K0_uVar u)) ℓ_inf hℓ_inf
  let Qj (j : Fin k_e) := evalΘ (c j + tPowK F (r_j j) * L.uVar u)
    (L.K0_add (hc_O j).1 (L.K0_mul (L.K0_tPow _) (L.K0_uVar u))) (ℓ_j j) (hℓ_j j)
  have hcancel_W : ∀ (r₀ x : ℝ), r₀ ≠ 0 → W * (1 / (W * r₀) * x) = x / r₀ := fun r₀ x hr₀ => by
    field_simp [ne_of_gt hW_pos, hr₀]
  have hsum_eq : (∑ j : Fin k_e, W * (1 / (W * (r_j j : ℝ)) * Qj j)) = ∑ j : Fin k_e, Qj j / (r_j j : ℝ) :=
    Finset.sum_congr rfl fun j _ => hcancel_W (r_j j : ℝ) (Qj j) (ne_of_gt (hrj_pos j))
  have hinf_eq : W * (1 / (W * (r_inf : ℝ)) * Qinf) = Qinf / (r_inf : ℝ) :=
    hcancel_W (r_inf : ℝ) Qinf (ne_of_gt hrinf_pos)
  change W * Qu ≤ (∑ j : Fin k_e, W * (1 / (W * (r_j j : ℝ)) * Qj j)) + W * (1 / (W * (r_inf : ℝ)) * Qinf) at hmul
  rw [hsum_eq, hinf_eq] at hmul
  have hs1 : (∑ j : Fin k_e, (Qu - Qj j) / (r_j j : ℝ)) =
      Qu * (∑ j : Fin k_e, 1 / (r_j j : ℝ)) - ∑ j : Fin k_e, Qj j / (r_j j : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have hs2 : (Qinf - Qu) / (r_inf : ℝ) = Qinf / (r_inf : ℝ) - Qu * (1 / (r_inf : ℝ)) := by ring
  rw [hs1, hs2]; dsimp only [W] at hmul; linarith

end TreeSpace

/-! ## Section 5: Theorem 4.1 Step 2 (Symmetric 4-star & contradiction) -/

private lemma LaurentCtx.ν_uVar_sub {F : Type} [Field F] [Infinite F] (L : LaurentCtx F) {m n : ℕ} (hmn : m ≠ n) :
    L.ν (L.uVar m - L.uVar n) = 0 := by
  let p_mv : MvPolynomial (Option ℕ) F := MvPolynomial.X (some m) - MvPolynomial.X (some n)
  have hp_ne : p_mv ≠ 0 := fun h0 => by
    let ev : Option ℕ → F := fun x => if x = some m then 1 else 0
    have h1 := congrArg (MvPolynomial.eval ev) h0
    simp only [p_mv, map_sub, MvPolynomial.eval_X, map_zero, ev, ite_true] at h1
    have hneq : (some n : Option ℕ) ≠ some m := fun h => hmn (Option.some.inj h).symm
    rw [if_neg hneq, sub_zero] at h1
    exact one_ne_zero h1
  have he_ne : algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) p_mv ≠ 0 :=
    fun h => hp_ne (IsFractionRing.injective (MvPolynomial (Option ℕ) F) (FieldE F) (h.trans (map_zero _).symm))
  have hEq : L.uVar m - L.uVar n =
      algebraMap (FieldE F) (FieldK F) (algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) p_mv) := by
    dsimp only [LaurentCtx.uVar, varUK, p_mv]; rw [map_sub, map_sub]
  rw [hEq]; exact L.ν_E _ he_ne

private lemma price_eval_zero_of_scale_eq_zero {F : Type} [Field F] {r : ℕ} (hr : 1 < r)
    (P : Price F r hr) (hP : P.scale = 0) (T : MME.TensorObj F r) : P.eval T = 0 := by
  cases P with
  | none => rfl
  | some H => exfalso; exact ne_of_gt H.scale_pos hP

/-- Coupled radial contraction (from Proposition 3.2(2a) with the perfectly coupled law):
if `p i` lies at fraction `t ∈ [0, 1]` along `[O, q i]` for every `i`, then `H(T; p) ≤ t * H(T; q)`. -/
private lemma coupled_ray_contraction {F : Type} [Field F] (hBusProp : BusPropType F)
    (X : SpectralSpace F) (O : X.carrier) {m : ℕ} (hm : 1 < m)
    (p q : Fin m → X.carrier) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hseg : ∀ i : Fin m, dist O (p i) = t * dist O (q i) ∧ dist (p i) (q i) = (1 - t) * dist O (q i))
    (T : MME.TensorObj F m) (hT : T.t ≠ 0) :
    (X.price hm p).eval T ≤ t * (X.price hm q).eval T := by
  let x : Fin (1 + m + m) → X.carrier := Fin.addCases (Fin.addCases (fun _ => O) p) q
  let a_idx : Fin m → Fin (1 + m + m) := fun _ => Fin.castAdd m (Fin.castAdd m (0 : Fin 1))
  let z_idx : Fin m → Fin (1 + m + m) := fun i => Fin.castAdd m (Fin.natAdd 1 i)
  let b_idx : Fin m → Fin (1 + m + m) := fun i => Fin.natAdd (1 + m) i
  have hxa : ∀ i : Fin m, x (a_idx i) = O := fun _ => by
    dsimp only [x, a_idx]; rw [Fin.addCases_left, Fin.addCases_left]
  have hxz : ∀ i : Fin m, x (z_idx i) = p i := fun i => by
    dsimp only [x, z_idx]; rw [Fin.addCases_left, Fin.addCases_right]
  have hxb : ∀ i : Fin m, x (b_idx i) = q i := fun i => by
    dsimp only [x, b_idx]; rw [Fin.addCases_right]
  let vT : Fin m → Bool := fun _ => true
  let vF : Fin m → Bool := fun _ => false
  have hv_ne : vT ≠ vF := fun h => by
    have := congrFun h ⟨0, by omega⟩; simp [vT, vF] at this
  let μ : (Fin m → Bool) → ℝ := fun v => if v = vT then t else if v = vF then 1 - t else 0
  have hμ_nn : ∀ v, 0 ≤ μ v := fun v => by dsimp only [μ]; split_ifs <;> linarith
  have hμ_sum : ∑ v : Fin m → Bool, μ v = 1 := by
    have hsub : ∀ v ∈ (Finset.univ : Finset (Fin m → Bool)), v ∉ ({vT, vF} : Finset (Fin m → Bool)) → μ v = 0 := by
      intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      dsimp only [μ]; rw [if_neg hv.1, if_neg hv.2]
    rw [← Finset.sum_subset (Finset.subset_univ {vT, vF}) hsub,
      Finset.sum_pair hv_ne]
    dsimp only [μ]; rw [if_pos rfl, if_neg hv_ne.symm, if_pos rfl]; ring
  have hμ_marg : ∀ r : Fin m, (∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => v r = true), μ v) = t := fun r => by
    rw [Finset.sum_eq_single vT]
    · dsimp only [μ]; rw [if_pos rfl]
    · intro v hv hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hneF : v ≠ vF := fun h => by rw [h] at hv; simp [vF] at hv
      dsimp only [μ]; rw [if_neg hne, if_neg hneF]
    · intro h; exfalso; apply h; simp [vT]
  have hc := hBusProp.2.2.1 (by omega : 1 < 1 + m + m) (X.price (by omega : 1 < 1 + m + m) x)
    a_idx b_idx z_idx (fun _ => t) μ (fun _ => ⟨ht0, ht1⟩)
    (fun i => by simp only [X.price_edge, hxa, hxz, hxb]; exact hseg i)
    hμ_nn hμ_sum hμ_marg T hT
  have hL : (X.price (by omega : 1 < 1 + m + m) x).eval (relabelObj F z_idx T) = (X.price hm p).eval T := by
    rw [← X.price_relabel hm (by omega) z_idx x T hT]
    congr 1; congr 1; exact funext hxz
  have hsubR : ∀ v ∈ (Finset.univ : Finset (Fin m → Bool)), v ∉ ({vT, vF} : Finset (Fin m → Bool)) →
      μ v * (X.price (by omega : 1 < 1 + m + m) x).eval (relabelObj F (fun r => if v r then b_idx r else a_idx r) T) = 0 := by
    intro v _ hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    dsimp only [μ]; rw [if_neg hv.1, if_neg hv.2, zero_mul]
  rw [hL, ← Finset.sum_subset (Finset.subset_univ {vT, vF}) hsubR, Finset.sum_pair hv_ne] at hc
  have hμT : μ vT = t := by dsimp only [μ]; rw [if_pos rfl]
  have hμF : μ vF = 1 - t := by dsimp only [μ]; rw [if_neg hv_ne.symm, if_pos rfl]
  have hvalT : (X.price (by omega : 1 < 1 + m + m) x).eval (relabelObj F (fun r => if vT r then b_idx r else a_idx r) T) =
      (X.price hm q).eval T := by
    rw [← X.price_relabel hm (by omega) (fun r => if vT r then b_idx r else a_idx r) x T hT]
    congr 1; congr 1; funext i; dsimp only [Function.comp_apply, vT]; simp only [ite_true, hxb]
  have hvalF : (X.price (by omega : 1 < 1 + m + m) x).eval (relabelObj F (fun r => if vF r then b_idx r else a_idx r) T) = 0 := by
    rw [← X.price_relabel hm (by omega) (fun r => if vF r then b_idx r else a_idx r) x T hT]
    have hconst : x ∘ (fun r => if vF r then b_idx r else a_idx r) = fun _ => O :=
      funext fun i => by dsimp only [Function.comp_apply, vF]; simp only [Bool.false_eq_true, ite_false, hxa]
    rw [hconst]
    apply price_eval_zero_of_scale_eq_zero hm
    apply le_antisymm _ (price_basics.1 F hm _).1
    have hle := price_scale_le_sum_dist hm (X.price hm (fun _ => O))
    simp only [X.price_edge, dist_self, Finset.sum_const_zero] at hle
    exact hle
  rw [hμT, hμF, hvalT, hvalF, mul_zero, add_zero] at hc
  exact hc

/-- Any 4-site tuple taking values in `{A, B}` has `diagObj F 4 2` price `≤ dist A B * log 2`. -/
private lemma two_point_diag4_le {F : Type} [Field F] (X : SpectralSpace F)
    (A B : X.carrier) (f : Fin 4 → Fin 2) :
    (X.price (by omega : 1 < 4) (![A, B] ∘ f)).eval (MME.TensorObj.diagObj F 4 2) ≤
      dist A B * Real.log 2 := by
  have hdiag_ne : (MME.TensorObj.diagObj F 4 2).t ≠ 0 :=
    diagObj_t_ne_zero (K := F) (d := 4) (q := 2) (by omega) (by omega)
  obtain ⟨P', hP'_sc, hP'_ev⟩ := price_basics.2.2.2.1 F (by omega : 1 < 2) (by omega : 1 < 4) f
    (X.price (by omega : 1 < 2) ![A, B])
  have h2_sc : (X.price (by omega : 1 < 2) ![A, B]).scale ≤ dist A B := by
    have h := price_scale_le_sum_dist (by omega : 1 < 2) (X.price (by omega : 1 < 2) ![A, B])
    simp only [Fin.sum_univ_two, X.price_edge] at h
    have h0 : (![A, B] ⟨0, by omega⟩) = A := rfl
    rw [h0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, dist_self, zero_add] at h
    exact h
  rw [X.price_relabel (by omega : 1 < 4) (by omega : 1 < 2) f ![A, B] _ hdiag_ne,
    ← hP'_ev _ hdiag_ne, (price_basics.1 F (by omega : 1 < 4) P').2.2.2.2.2.1 2 (by omega), Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (le_trans hP'_sc h2_sc) (le_of_lt (Real.log_pos (by norm_num)))

namespace TreeSpace

variable {F : Type} [Field F] [Infinite F] 
variable {L : LaurentCtx F} (TS : TreeSpace L)

private noncomputable def uPt (L : LaurentCtx F) (j : ℕ) : L.K0Sub := ⟨L.uVar j, L.K0_uVar j⟩
private noncomputable def uStar (L : LaurentCtx F) : Fin 4 → L.K0Sub :=
  ![uPt L 0, uPt L 1, uPt L 2, uPt L 4]
private noncomputable def O_pt : TS.X.carrier := TS.Θ L.k0Zero 0 (by norm_num)

private lemma uStar_ne_val {i j : Fin 4} (hij : i ≠ j) :
    L.ν ((uStar L i).1 - (uStar L j).1) = 0 := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact L.ν_uVar_sub (by decide)

private noncomputable def δ₄ (ℓ : ℚ) (hℓ : ℓ ≤ 1) : ℝ :=
  (TS.X.price (by omega : 1 < 4) (fun i : Fin 4 => TS.Θ (uStar L i) ℓ hℓ)).scale

private noncomputable def δ₄_neg (ℓ : ℚ) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1) : ℝ :=
  (TS.X.price (by omega : 1 < 4)
    ![TS.Θ (uPt L 0) ℓ hℓ1, TS.Θ (uPt L 1) ℓ hℓ1, TS.Θ (uPt L 2) ℓ hℓ1,
      TS.Θ ⟨tPowK F (-ℓ) * L.uVar 4, L.K0_mul (L.K0_tPow (-ℓ)) (L.K0_uVar 4)⟩ (-ℓ) (by linarith)]).scale

private lemma δ₄_ratio_ge_one (hBusProp : BusPropType F) {ℓ : ℚ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    1 ≤ TS.δ₄ ℓ hℓ1 / (2 * (ℓ : ℝ)) := by
  have hℓ_r : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ0
  have hd01 : dist (TS.Θ (uStar L 0) ℓ hℓ1) (TS.Θ (uStar L 1) ℓ hℓ1) = 2 * (ℓ : ℝ) := by
    rw [TS.Θ_dist_of_val hBusProp _ _ ℓ ℓ 0 hℓ1 hℓ1 (uStar_ne_val (L := L) (by decide))]
    simp only [min_self, Rat.cast_zero, min_eq_right (le_of_lt hℓ_r)]; ring
  have hle : (TS.X.price (by omega : 1 < 4) (fun i : Fin 4 => TS.Θ (uStar L i) ℓ hℓ1)).dist 0 1 ≤ TS.δ₄ ℓ hℓ1 :=
    (price_basics.2.2.1 F (by omega : 1 < 4) _).2.2.2.2.1 0 1
  rw [TS.X.price_edge, hd01] at hle
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

private lemma δ₄_ratio_mono (hBusProp : BusPropType F) {ℓ₁ ℓ₂ : ℚ}
    (h1 : 0 < ℓ₁) (h12 : ℓ₁ ≤ ℓ₂) (h2 : ℓ₂ ≤ 1) :
    TS.δ₄ ℓ₁ (le_trans h12 h2) / (2 * (ℓ₁ : ℝ)) ≤ TS.δ₄ ℓ₂ h2 / (2 * (ℓ₂ : ℝ)) := by
  have h1_r : (0 : ℝ) < (ℓ₁ : ℝ) := by exact_mod_cast h1
  have h12_r : (ℓ₁ : ℝ) ≤ (ℓ₂ : ℝ) := by exact_mod_cast h12
  have h2_r : (0 : ℝ) < (ℓ₂ : ℝ) := lt_of_lt_of_le h1_r h12_r
  have hseg : ∀ i : Fin 4,
      dist TS.O_pt (TS.Θ (uStar L i) ℓ₁ (le_trans h12 h2)) =
        ((ℓ₁ : ℝ) / (ℓ₂ : ℝ)) * dist TS.O_pt (TS.Θ (uStar L i) ℓ₂ h2) ∧
      dist (TS.Θ (uStar L i) ℓ₁ (le_trans h12 h2)) (TS.Θ (uStar L i) ℓ₂ h2) =
        (1 - (ℓ₁ : ℝ) / (ℓ₂ : ℝ)) * dist TS.O_pt (TS.Θ (uStar L i) ℓ₂ h2) := fun i => by
    have hν0 : L.ν (L.k0Zero.1 - (uStar L i).1) = 0 := by
      change L.ν (0 - (uStar L i).1) = 0; rw [zero_sub, L.ν_neg]
      fin_cases i <;> exact L.ν_varU _
    have hd1 : dist TS.O_pt (TS.Θ (uStar L i) ℓ₁ (le_trans h12 h2)) = (ℓ₁ : ℝ) := by
      dsimp only [O_pt]; rw [TS.Θ_dist_of_val hBusProp _ _ 0 ℓ₁ 0 (by norm_num) _ hν0]
      simp only [Rat.cast_zero, min_eq_left (le_of_lt h1_r), min_self]; ring
    have hd2 : dist TS.O_pt (TS.Θ (uStar L i) ℓ₂ h2) = (ℓ₂ : ℝ) := by
      dsimp only [O_pt]; rw [TS.Θ_dist_of_val hBusProp _ _ 0 ℓ₂ 0 (by norm_num) _ hν0]
      simp only [Rat.cast_zero, min_eq_left (le_of_lt h2_r), min_self]; ring
    have hd12 : dist (TS.Θ (uStar L i) ℓ₁ (le_trans h12 h2)) (TS.Θ (uStar L i) ℓ₂ h2) = (ℓ₂ : ℝ) - (ℓ₁ : ℝ) := by
      rw [TS.Θ_dist_same_z hBusProp, abs_of_nonpos (by linarith)]; ring
    rw [hd1, hd2, hd12]
    exact ⟨by field_simp [ne_of_gt h2_r], by field_simp [ne_of_gt h2_r]⟩
  have hc := coupled_ray_contraction hBusProp TS.X TS.O_pt (by omega : 1 < 4)
    (fun i => TS.Θ (uStar L i) ℓ₁ (le_trans h12 h2)) (fun i => TS.Θ (uStar L i) ℓ₂ h2)
    ((ℓ₁ : ℝ) / (ℓ₂ : ℝ)) (by positivity) ((div_le_one h2_r).mpr h12_r) hseg
    (MME.TensorObj.diagObj F 4 2) (diagObj_t_ne_zero (K := F) (d := 4) (q := 2) (by omega) (by omega))
  rw [(price_basics.1 F (by omega : 1 < 4) _).2.2.2.2.2.1 2 (by omega),
      (price_basics.1 F (by omega : 1 < 4) _).2.2.2.2.2.1 2 (by omega), Nat.cast_ofNat] at hc
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsc : TS.δ₄ ℓ₁ (le_trans h12 h2) ≤ ((ℓ₁ : ℝ) / (ℓ₂ : ℝ)) * TS.δ₄ ℓ₂ h2 := by
    have : (ℓ₁ : ℝ) / (ℓ₂ : ℝ) * (TS.δ₄ ℓ₂ h2 * Real.log 2) = ((ℓ₁ : ℝ) / (ℓ₂ : ℝ) * TS.δ₄ ℓ₂ h2) * Real.log 2 := by ring
    dsimp only [δ₄] at this ⊢; rw [this] at hc; exact le_of_mul_le_mul_right hc hlog2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left hsc (le_of_lt h2_r)
  have hmul : (ℓ₂ : ℝ) * ((ℓ₁ : ℝ) / (ℓ₂ : ℝ) * TS.δ₄ ℓ₂ h2) = (ℓ₁ : ℝ) * TS.δ₄ ℓ₂ h2 := by
    field_simp [ne_of_gt h2_r]
  linarith

/-- Step 2 equation (581) via the harmonic-depth star inequality on `diagObj F 4 2`. -/
private lemma δ₄_eq_581 (hBusProp : BusPropType F) {ℓ : ℚ} (hℓ0 : 0 < ℓ) (h2ℓ : 2 * ℓ ≤ 1) :
    0 ≤ 3 * (2 * (ℓ : ℝ) - TS.δ₄ ℓ (by linarith)) / (2 * (ℓ : ℝ)) +
      (TS.δ₄ ((3 : ℚ) / 2 * ℓ) (by linarith) - TS.δ₄ ℓ (by linarith)) / (ℓ : ℝ) +
      (TS.δ₄_neg ℓ hℓ0 (by linarith) - TS.δ₄ ℓ (by linarith)) / (ℓ : ℝ) := by
  have hℓ1 : ℓ ≤ 1 := by linarith
  have h32ℓ : (3 : ℚ) / 2 * ℓ ≤ 1 := by linarith
  have hℓ_r : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ0
  let S_var : Finset ℕ := {0, 1, 2, 3}
  have h4_not : (4 : ℕ) ∉ S_var := by decide
  let a : Fin 4 → FieldK F := fun i => if i.1 < 3 then L.uVar i.1 else 0
  let b_dir : Fin 4 → FieldK F := fun i => if i.1 < 3 then 0 else 1
  have hab : ∀ i : Fin 4, a i ∈ L.K0 ∧ b_dir i ∈ L.K0 := fun i => by
    dsimp only [a, b_dir]; split_ifs
    · exact ⟨L.K0_uVar i.1, L.K0_zero⟩
    · exact ⟨L.K0_zero, L.K0_one⟩
  have hab_supp : ∀ i : Fin 4, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
      L.σ_K π (a i) = a i ∧ L.σ_K π (b_dir i) = b_dir i := fun i π hπ => by
    dsimp only [a, b_dir]; split_ifs with hi
    · refine ⟨?_, map_zero _⟩
      have hmem : i.1 ∈ S_var := by
        fin_cases i <;> simp_all [S_var]
      dsimp only [LaurentCtx.uVar]; rw [L.σ_varU, hπ i.1 hmem]
    · exact ⟨map_zero _, map_one _⟩
  let c : Fin 4 → FieldK F := fun j => L.uVar j.1
  let r_j : Fin 4 → ℚ := fun j => if j.1 < 3 then 2 * ℓ else ℓ
  let ℓ_u : Fin 4 → ℚ := fun _ => ℓ
  let ℓ_j : Fin 4 → Fin 4 → ℚ := fun j i =>
    if j.1 = 3 then (3 : ℚ) / 2 * ℓ
    else if i.1 = j.1 ∨ i.1 = 3 then 2 * ℓ else 0
  let ℓ_inf : Fin 4 → ℚ := fun i => if i.1 < 3 then ℓ else -ℓ
  have hℓ_u : ∀ i, ℓ_u i ≤ 1 := fun _ => hℓ1
  have hℓ_j : ∀ j i, ℓ_j j i ≤ 1 := fun j i => by dsimp only [ℓ_j]; split_ifs <;> linarith
  have hℓ_inf : ∀ i, ℓ_inf i ≤ 1 := fun i => by dsimp only [ℓ_inf]; split_ifs <;> linarith
  have hbal : ∀ i : Fin 4, ∑ j : Fin 4, ((ℓ_u i : ℝ) - (ℓ_j j i : ℝ)) / (r_j j : ℝ) =
      ((ℓ_inf i : ℝ) - (ℓ_u i : ℝ)) / (ℓ : ℝ) := fun i => by
    rw [Fin.sum_univ_four]
    fin_cases i <;>
      (dsimp only [ℓ_u, ℓ_j, ℓ_inf, r_j]; norm_num; field_simp [ne_of_gt hℓ_r]; ring)
  have hc_K0 : ∀ j : Fin 4, c j ∈ L.K0 := fun j => L.K0_uVar j.1
  have hst := TS.Θ_harmonic_star hBusProp (by omega : 1 < 4) (MME.TensorObj.diagObj F 4 2)
    (diagObj_t_ne_zero (K := F) (d := 4) (q := 2) (by omega) (by omega)) a b_dir S_var ℓ hab hab_supp hℓ0 4 h4_not
    c r_j
    (fun j => ⟨L.K0_uVar j.1, by dsimp only [c]; rw [show L.ν (L.uVar j.1) = 0 from L.ν_varU _]⟩)
    (fun j π hπ => by
      dsimp only [c, LaurentCtx.uVar]
      have hmem : j.1 ∈ S_var := by fin_cases j <;> decide
      rw [L.σ_varU, hπ j.1 hmem])
    (fun i j hij => L.ν_uVar_sub (Fin.val_ne_of_ne hij))
    (fun j => by dsimp only [r_j]; split_ifs <;> linarith)
    ℓ_u hℓ_u ℓ_j hℓ_j ℓ_inf hℓ_inf hbal
  dsimp only at hst
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hPu : (TS.X.price (by omega : 1 < 4) (fun i => TS.Θ ⟨a i + b_dir i * L.uVar 4,
        L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_uVar 4))⟩ (ℓ_u i) (hℓ_u i))).eval (MME.TensorObj.diagObj F 4 2) =
      TS.δ₄ ℓ hℓ1 * Real.log 2 := by
    have hfun : (fun i : Fin 4 => TS.Θ ⟨a i + b_dir i * L.uVar 4, L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_uVar 4))⟩ (ℓ_u i) (hℓ_u i)) =
        fun i : Fin 4 => TS.Θ (uStar L i) ℓ hℓ1 := funext fun i => by
      fin_cases i <;> congr 1 <;> exact Subtype.ext (by simp [a, b_dir, uStar, uPt])
    rw [hfun, (price_basics.1 F (by omega : 1 < 4) _).2.2.2.2.2.1 2 (by omega), Nat.cast_ofNat]; rfl
  have hPinf : (TS.X.price (by omega : 1 < 4) (fun i => TS.Θ ⟨a i + b_dir i * (tPowK F (-ℓ) * L.uVar 4),
        L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_mul (L.K0_tPow (-ℓ)) (L.K0_uVar 4)))⟩ (ℓ_inf i) (hℓ_inf i))).eval (MME.TensorObj.diagObj F 4 2) =
      TS.δ₄_neg ℓ hℓ0 hℓ1 * Real.log 2 := by
    have hfun : (fun i : Fin 4 => TS.Θ ⟨a i + b_dir i * (tPowK F (-ℓ) * L.uVar 4),
          L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_mul (L.K0_tPow (-ℓ)) (L.K0_uVar 4)))⟩ (ℓ_inf i) (hℓ_inf i)) =
        ![TS.Θ (uPt L 0) ℓ hℓ1, TS.Θ (uPt L 1) ℓ hℓ1, TS.Θ (uPt L 2) ℓ hℓ1,
          TS.Θ ⟨tPowK F (-ℓ) * L.uVar 4, L.K0_mul (L.K0_tPow (-ℓ)) (L.K0_uVar 4)⟩ (-ℓ) (by linarith)] := funext fun i => by
      fin_cases i <;> (congr 1; exact Subtype.ext (by simp [a, b_dir, uPt]))
    rw [hfun, (price_basics.1 F (by omega : 1 < 4) _).2.2.2.2.2.1 2 (by omega), Nat.cast_ofNat]; rfl
  -- Bound ends `j = 0, 1, 2` by `2 * ℓ * log 2` via `two_point_diag4_le`
  have hPj_le : ∀ (j : Fin 3),
      (TS.X.price (by omega : 1 < 4) (fun i => TS.Θ ⟨a i + b_dir i * (c j.castSucc + tPowK F (r_j j.castSucc) * L.uVar 4),
        L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_add (hc_K0 j.castSucc) (L.K0_mul (L.K0_tPow _) (L.K0_uVar 4))))⟩
        (ℓ_j j.castSucc i) (hℓ_j j.castSucc i))).eval (MME.TensorObj.diagObj F 4 2) ≤
      2 * (ℓ : ℝ) * Real.log 2 := fun j => by
    let f_j : Fin 4 → Fin 2 := fun i => if i = j.castSucc ∨ i = 3 then 0 else 1
    let A_j : TS.X.carrier := TS.Θ (uPt L j.1) (2 * ℓ) h2ℓ
    have hj_lt : j.castSucc.1 < 3 := j.2
    have hrj_eq : r_j j.castSucc = 2 * ℓ := by dsimp only [r_j]; rw [if_pos hj_lt]
    have hfun : (fun i : Fin 4 => TS.Θ ⟨a i + b_dir i * (c j.castSucc + tPowK F (r_j j.castSucc) * L.uVar 4),
          L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_add (hc_K0 j.castSucc) (L.K0_mul (L.K0_tPow _) (L.K0_uVar 4))))⟩
          (ℓ_j j.castSucc i) (hℓ_j j.castSucc i)) = ![A_j, TS.O_pt] ∘ f_j := funext fun i => by
      dsimp only [Function.comp_apply]
      by_cases hi3 : i = 3
      · subst hi3
        have hf0 : f_j 3 = 0 := by simp [f_j]
        rw [hf0, Matrix.cons_val_zero]
        have hℓ_eq : ℓ_j j.castSucc 3 = 2 * ℓ := by
          dsimp only [ℓ_j]; rw [if_neg (by omega), if_pos (Or.inr (by decide : (3 : Fin 4).1 = 3))]
        have hΘ_eq : TS.Θ ⟨a 3 + b_dir 3 * (c j.castSucc + tPowK F (r_j j.castSucc) * L.uVar 4),
              L.K0_add (hab 3).1 (L.K0_mul (hab 3).2 (L.K0_add (hc_K0 j.castSucc) (L.K0_mul (L.K0_tPow _) (L.K0_uVar 4))))⟩
              (ℓ_j j.castSucc 3) (hℓ_j j.castSucc 3) =
            TS.Θ ⟨a 3 + b_dir 3 * (c j.castSucc + tPowK F (r_j j.castSucc) * L.uVar 4),
              L.K0_add (hab 3).1 (L.K0_mul (hab 3).2 (L.K0_add (hc_K0 j.castSucc) (L.K0_mul (L.K0_tPow _) (L.K0_uVar 4))))⟩
              (2 * ℓ) h2ℓ := by congr 1
        rw [hΘ_eq]; dsimp only [A_j]
        apply TS.Θ_eq_of_ge hBusProp
        change ((2 * ℓ : ℚ) : WithTop ℚ) ≤ L.ν ((a 3 + b_dir 3 * (c j.castSucc + tPowK F (r_j j.castSucc) * L.uVar 4)) - L.uVar j.1)
        have ha3 : a 3 = 0 := by simp [a]
        have hb3 : b_dir 3 = 1 := by simp [b_dir]
        have hcj : c j.castSucc = L.uVar j.1 := rfl
        rw [ha3, hb3, hcj, hrj_eq, zero_add, one_mul, add_sub_cancel_left, L.ν_tPow_uVar]
      · have hi_lt : i.1 < 3 := by omega
        have hai : a i = L.uVar i.1 := by dsimp only [a]; rw [if_pos hi_lt]
        have hbi : b_dir i = 0 := by dsimp only [b_dir]; rw [if_pos hi_lt]
        by_cases hij : i = j.castSucc
        · subst hij
          have hf0 : f_j j.castSucc = 0 := by simp [f_j]
          rw [hf0, Matrix.cons_val_zero]
          dsimp only [A_j]
          congr 1
          · exact Subtype.ext (by change a j.castSucc + b_dir j.castSucc * _ = L.uVar j.1; rw [hai, hbi, zero_mul, add_zero]; rfl)
          · dsimp only [ℓ_j]; rw [if_neg (by omega), if_pos (Or.inl rfl)]
        · have hf1 : f_j i = 1 := by simp [f_j, hij, hi3]
          rw [hf1, Matrix.cons_val_one, Matrix.cons_val_zero]
          have hℓ_eq : ℓ_j j.castSucc i = 0 := by
            dsimp only [ℓ_j]; rw [if_neg (by omega), if_neg]
            rintro (h1 | h2)
            · exact hij (Fin.ext h1)
            · exact hi3 (Fin.ext h2)
          have hΘ_eq : TS.Θ ⟨a i + b_dir i * (c j.castSucc + tPowK F (r_j j.castSucc) * L.uVar 4),
                L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_add (hc_K0 j.castSucc) (L.K0_mul (L.K0_tPow _) (L.K0_uVar 4))))⟩
                (ℓ_j j.castSucc i) (hℓ_j j.castSucc i) =
              TS.Θ ⟨a i + b_dir i * (c j.castSucc + tPowK F (r_j j.castSucc) * L.uVar 4),
                L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_add (hc_K0 j.castSucc) (L.K0_mul (L.K0_tPow _) (L.K0_uVar 4))))⟩
                0 (by norm_num) := by congr 1
          rw [hΘ_eq]; dsimp only [O_pt]
          apply TS.Θ_eq_of_ge hBusProp
          change (0 : WithTop ℚ) ≤ L.ν ((a i + b_dir i * _) - 0)
          rw [hai, hbi, zero_mul, add_zero, sub_zero, show L.ν (L.uVar i.1) = 0 from L.ν_varU _]
    have hd_AO : dist A_j TS.O_pt = 2 * (ℓ : ℝ) := by
      dsimp only [A_j, O_pt]
      have hν : L.ν ((uPt L j.1).1 - L.k0Zero.1) = 0 := by
        change L.ν (L.uVar j.1 - 0) = 0; rw [sub_zero]; exact L.ν_varU _
      rw [TS.Θ_dist_of_val hBusProp _ _ (2 * ℓ) 0 0 h2ℓ (by norm_num) hν]
      push_cast; simp only [min_eq_right (by linarith : (0 : ℝ) ≤ 2 * (ℓ : ℝ)), min_self]; ring
    rw [hfun, ← hd_AO]
    exact two_point_diag4_le TS.X A_j TS.O_pt f_j
  -- Bound end `j = 3` by `δ₄ (3/2 * ℓ) * log 2` via `TS.Θ_O0_max`
  have hP3_le : (TS.X.price (by omega : 1 < 4) (fun i => TS.Θ ⟨a i + b_dir i * (c 3 + tPowK F (r_j 3) * L.uVar 4),
        L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_add (hc_K0 3) (L.K0_mul (L.K0_tPow _) (L.K0_uVar 4))))⟩
        (ℓ_j 3 i) (hℓ_j 3 i))).eval (MME.TensorObj.diagObj F 4 2) ≤
      TS.δ₄ ((3 : ℚ) / 2 * ℓ) h32ℓ * Real.log 2 := by
    have hc3_O0 : c 3 + tPowK F (r_j 3) * L.uVar 4 ∈ L.O0 := by
      refine ⟨L.K0_add (hc_K0 3) (L.K0_mul (L.K0_tPow _) (L.K0_uVar 4)), ?_⟩
      refine le_trans ?_ (L.ν_add _ _)
      have h1 : (0 : WithTop ℚ) ≤ L.ν (c 3) := by change (0 : WithTop ℚ) ≤ L.ν (L.uVar 3); rw [show L.ν (L.uVar 3) = 0 from L.ν_varU _]
      have h2 : (0 : WithTop ℚ) ≤ L.ν (tPowK F (r_j 3) * L.uVar 4) := by
        rw [L.ν_tPow_uVar]; dsimp only [r_j]; norm_num; exact le_of_lt hℓ0
      exact le_min h1 h2
    have hmax := TS.Θ_O0_max hBusProp (by omega : 1 < 4) (MME.TensorObj.diagObj F 4 2)
      (diagObj_t_ne_zero (K := F) (d := 4) (q := 2) (by omega) (by omega)) a b_dir S_var hab hab_supp 4 h4_not
      (c 3 + tPowK F (r_j 3) * L.uVar 4) hc3_O0 (ℓ_j 3) (hℓ_j 3)
    have hR : (TS.X.price (by omega : 1 < 4) (fun i => TS.Θ ⟨a i + b_dir i * L.uVar 4,
          L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_uVar 4))⟩ (ℓ_j 3 i) (hℓ_j 3 i))).eval (MME.TensorObj.diagObj F 4 2) =
        TS.δ₄ ((3 : ℚ) / 2 * ℓ) h32ℓ * Real.log 2 := by
      have hfun : (fun i : Fin 4 => TS.Θ ⟨a i + b_dir i * L.uVar 4, L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_uVar 4))⟩ (ℓ_j 3 i) (hℓ_j 3 i)) =
          fun i : Fin 4 => TS.Θ (uStar L i) ((3 : ℚ) / 2 * ℓ) h32ℓ := funext fun i => by
        fin_cases i <;> (congr 1; exact Subtype.ext (by simp [a, b_dir, uStar, uPt]))
      rw [hfun, (price_basics.1 F (by omega : 1 < 4) _).2.2.2.2.2.1 2 (by omega), Nat.cast_ofNat]; rfl
    rwa [hR] at hmax
  rw [Fin.sum_univ_four] at hst
  have h0 : (TS.X.price (by omega : 1 < 4) (fun i => TS.Θ ⟨a i + b_dir i * (c 0 + tPowK F (r_j 0) * L.uVar 4),
        L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_add (hc_K0 0) (L.K0_mul (L.K0_tPow _) (L.K0_uVar 4))))⟩
        (ℓ_j 0 i) (hℓ_j 0 i))).eval (MME.TensorObj.diagObj F 4 2) ≤ 2 * (ℓ : ℝ) * Real.log 2 := hPj_le 0
  have h1 : (TS.X.price (by omega : 1 < 4) (fun i => TS.Θ ⟨a i + b_dir i * (c 1 + tPowK F (r_j 1) * L.uVar 4),
        L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_add (hc_K0 1) (L.K0_mul (L.K0_tPow _) (L.K0_uVar 4))))⟩
        (ℓ_j 1 i) (hℓ_j 1 i))).eval (MME.TensorObj.diagObj F 4 2) ≤ 2 * (ℓ : ℝ) * Real.log 2 := hPj_le 1
  have h2 : (TS.X.price (by omega : 1 < 4) (fun i => TS.Θ ⟨a i + b_dir i * (c 2 + tPowK F (r_j 2) * L.uVar 4),
        L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_add (hc_K0 2) (L.K0_mul (L.K0_tPow _) (L.K0_uVar 4))))⟩
        (ℓ_j 2 i) (hℓ_j 2 i))).eval (MME.TensorObj.diagObj F 4 2) ≤ 2 * (ℓ : ℝ) * Real.log 2 := hPj_le 2
  have hr0 : r_j 0 = 2 * ℓ := by simp [r_j]
  have hr1 : r_j 1 = 2 * ℓ := by simp [r_j]
  have hr2 : r_j 2 = 2 * ℓ := by simp [r_j]
  have hr3 : r_j 3 = ℓ := by simp [r_j]
  rw [hPu, hPinf] at hst
  have hcast2 : ((2 * ℓ : ℚ) : ℝ) = 2 * (ℓ : ℝ) := by push_cast; ring
  have hst' : (TS.δ₄ ℓ hℓ1 * Real.log 2 - (TS.X.price (by omega : 1 < 4) (fun i => TS.Θ ⟨a i + b_dir i * (c 0 + tPowK F (r_j 0) * L.uVar 4),
        L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_add (hc_K0 0) (L.K0_mul (L.K0_tPow _) (L.K0_uVar 4))))⟩ (ℓ_j 0 i) (hℓ_j 0 i))).eval (MME.TensorObj.diagObj F 4 2)) / (2 * (ℓ : ℝ)) +
      (TS.δ₄ ℓ hℓ1 * Real.log 2 - (TS.X.price (by omega : 1 < 4) (fun i => TS.Θ ⟨a i + b_dir i * (c 1 + tPowK F (r_j 1) * L.uVar 4),
        L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_add (hc_K0 1) (L.K0_mul (L.K0_tPow _) (L.K0_uVar 4))))⟩ (ℓ_j 1 i) (hℓ_j 1 i))).eval (MME.TensorObj.diagObj F 4 2)) / (2 * (ℓ : ℝ)) +
      (TS.δ₄ ℓ hℓ1 * Real.log 2 - (TS.X.price (by omega : 1 < 4) (fun i => TS.Θ ⟨a i + b_dir i * (c 2 + tPowK F (r_j 2) * L.uVar 4),
        L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_add (hc_K0 2) (L.K0_mul (L.K0_tPow _) (L.K0_uVar 4))))⟩ (ℓ_j 2 i) (hℓ_j 2 i))).eval (MME.TensorObj.diagObj F 4 2)) / (2 * (ℓ : ℝ)) +
      (TS.δ₄ ℓ hℓ1 * Real.log 2 - (TS.X.price (by omega : 1 < 4) (fun i => TS.Θ ⟨a i + b_dir i * (c 3 + tPowK F (r_j 3) * L.uVar 4),
        L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_add (hc_K0 3) (L.K0_mul (L.K0_tPow _) (L.K0_uVar 4))))⟩ (ℓ_j 3 i) (hℓ_j 3 i))).eval (MME.TensorObj.diagObj F 4 2)) / (ℓ : ℝ) ≤
      (TS.δ₄_neg ℓ hℓ0 hℓ1 * Real.log 2 - TS.δ₄ ℓ hℓ1 * Real.log 2) / (ℓ : ℝ) := by
    have h0r : (r_j 0 : ℝ) = 2 * (ℓ : ℝ) := by rw [hr0, hcast2]
    have h1r : (r_j 1 : ℝ) = 2 * (ℓ : ℝ) := by rw [hr1, hcast2]
    have h2r : (r_j 2 : ℝ) = 2 * (ℓ : ℝ) := by rw [hr2, hcast2]
    have h3r : (r_j 3 : ℝ) = (ℓ : ℝ) := by rw [hr3]
    rw [h0r, h1r, h2r, h3r] at hst; exact hst
  have hcomb : 3 * ((TS.δ₄ ℓ hℓ1 - 2 * (ℓ : ℝ)) * Real.log 2) / (2 * (ℓ : ℝ)) +
      ((TS.δ₄ ℓ hℓ1 - TS.δ₄ ((3 : ℚ) / 2 * ℓ) h32ℓ) * Real.log 2) / (ℓ : ℝ) ≤
      ((TS.δ₄_neg ℓ hℓ0 hℓ1 - TS.δ₄ ℓ hℓ1) * Real.log 2) / (ℓ : ℝ) := by
    have ha0 := div_le_div_of_nonneg_right (sub_le_sub_left h0 (TS.δ₄ ℓ hℓ1 * Real.log 2)) (by positivity : 0 ≤ 2 * (ℓ : ℝ))
    have ha1 := div_le_div_of_nonneg_right (sub_le_sub_left h1 (TS.δ₄ ℓ hℓ1 * Real.log 2)) (by positivity : 0 ≤ 2 * (ℓ : ℝ))
    have ha2 := div_le_div_of_nonneg_right (sub_le_sub_left h2 (TS.δ₄ ℓ hℓ1 * Real.log 2)) (by positivity : 0 ≤ 2 * (ℓ : ℝ))
    have ha3 := div_le_div_of_nonneg_right (sub_le_sub_left hP3_le (TS.δ₄ ℓ hℓ1 * Real.log 2)) (le_of_lt hℓ_r)
    have hl : 3 * ((TS.δ₄ ℓ hℓ1 - 2 * (ℓ : ℝ)) * Real.log 2) / (2 * (ℓ : ℝ)) =
        (TS.δ₄ ℓ hℓ1 * Real.log 2 - 2 * (ℓ : ℝ) * Real.log 2) / (2 * (ℓ : ℝ)) +
        (TS.δ₄ ℓ hℓ1 * Real.log 2 - 2 * (ℓ : ℝ) * Real.log 2) / (2 * (ℓ : ℝ)) +
        (TS.δ₄ ℓ hℓ1 * Real.log 2 - 2 * (ℓ : ℝ) * Real.log 2) / (2 * (ℓ : ℝ)) := by ring
    have hl3 : ((TS.δ₄ ℓ hℓ1 - TS.δ₄ ((3 : ℚ) / 2 * ℓ) h32ℓ) * Real.log 2) / (ℓ : ℝ) =
        (TS.δ₄ ℓ hℓ1 * Real.log 2 - TS.δ₄ ((3 : ℚ) / 2 * ℓ) h32ℓ * Real.log 2) / (ℓ : ℝ) := by ring
    have hr' : ((TS.δ₄_neg ℓ hℓ0 hℓ1 - TS.δ₄ ℓ hℓ1) * Real.log 2) / (ℓ : ℝ) =
        (TS.δ₄_neg ℓ hℓ0 hℓ1 * Real.log 2 - TS.δ₄ ℓ hℓ1 * Real.log 2) / (ℓ : ℝ) := by ring
    rw [hl, hl3, hr']; linarith
  have hfac : 0 ≤ (3 * (2 * (ℓ : ℝ) - TS.δ₄ ℓ hℓ1) / (2 * (ℓ : ℝ)) +
      (TS.δ₄ ((3 : ℚ) / 2 * ℓ) h32ℓ - TS.δ₄ ℓ hℓ1) / (ℓ : ℝ) +
      (TS.δ₄_neg ℓ hℓ0 hℓ1 - TS.δ₄ ℓ hℓ1) / (ℓ : ℝ)) * Real.log 2 := by
    have heq : (3 * (2 * (ℓ : ℝ) - TS.δ₄ ℓ hℓ1) / (2 * (ℓ : ℝ)) +
        (TS.δ₄ ((3 : ℚ) / 2 * ℓ) h32ℓ - TS.δ₄ ℓ hℓ1) / (ℓ : ℝ) +
        (TS.δ₄_neg ℓ hℓ0 hℓ1 - TS.δ₄ ℓ hℓ1) / (ℓ : ℝ)) * Real.log 2 =
        ((TS.δ₄_neg ℓ hℓ0 hℓ1 - TS.δ₄ ℓ hℓ1) * Real.log 2) / (ℓ : ℝ) -
        (3 * ((TS.δ₄ ℓ hℓ1 - 2 * (ℓ : ℝ)) * Real.log 2) / (2 * (ℓ : ℝ)) +
         ((TS.δ₄ ℓ hℓ1 - TS.δ₄ ((3 : ℚ) / 2 * ℓ) h32ℓ) * Real.log 2) / (ℓ : ℝ)) := by ring
    rw [heq]; linarith
  exact nonneg_of_mul_nonneg_left hfac hlog2

/-- Contraction bound `δ₄⁻(ℓ)/(2ℓ) ≤ δ₄(λ)/(2λ) + 6ℓ/λ` for `0 < ℓ`, `2ℓ < λ ≤ 1`. -/
private lemma δ₄_neg_ratio_le (hBusProp : BusPropType F) {ℓ lam : ℚ}
    (hℓ0 : 0 < ℓ) (h2ℓ : 2 * ℓ < lam) (hlam1 : lam ≤ 1) :
    TS.δ₄_neg ℓ hℓ0 (by linarith) / (2 * (ℓ : ℝ)) ≤
      TS.δ₄ lam hlam1 / (2 * (lam : ℝ)) + 6 * (ℓ : ℝ) / (lam : ℝ) := by
  have hℓ1 : ℓ ≤ 1 := by linarith
  have hlam0 : 0 < lam := by linarith
  have hℓ_r : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ0
  have hlam_r : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam0
  have h2ℓ_r : 2 * (ℓ : ℝ) < (lam : ℝ) := by exact_mod_cast h2ℓ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let p_s (s : ℚ) (hs0 : 0 ≤ s) (hs : 2 * s ≤ lam) : Fin 4 → TS.X.carrier := fun i =>
    if i.1 < 3 then TS.Θ (uPt L i.1) lam hlam1
    else TS.Θ ⟨tPowK F (-s) * L.uVar 4, L.K0_mul (L.K0_tPow (-s)) (L.K0_uVar 4)⟩ (lam - 2 * s) (by linarith)
  let f (s : ℚ) (hs0 : 0 ≤ s) (hs : 2 * s ≤ lam) : ℝ :=
    (TS.X.price (by omega : 1 < 4) (p_s s hs0 hs)).scale
  -- Step 1: Contract `p_s ℓ` by `ℓ / lam` toward `O` to get `δ₄_neg ℓ ≤ (ℓ / lam) * f ℓ`
  have hcontr : TS.δ₄_neg ℓ hℓ0 hℓ1 ≤ ((ℓ : ℝ) / (lam : ℝ)) * f ℓ (le_of_lt hℓ0) (le_of_lt h2ℓ) := by
    let p_neg : Fin 4 → TS.X.carrier := fun i =>
      if i.1 < 3 then TS.Θ (uPt L i.1) ℓ hℓ1
      else TS.Θ ⟨tPowK F (-ℓ) * L.uVar 4, L.K0_mul (L.K0_tPow (-ℓ)) (L.K0_uVar 4)⟩ (-ℓ) (by linarith)
    have hseg : ∀ i : Fin 4,
        dist TS.O_pt (p_neg i) = ((ℓ : ℝ) / (lam : ℝ)) * dist TS.O_pt (p_s ℓ (le_of_lt hℓ0) (le_of_lt h2ℓ) i) ∧
        dist (p_neg i) (p_s ℓ (le_of_lt hℓ0) (le_of_lt h2ℓ) i) =
          (1 - (ℓ : ℝ) / (lam : ℝ)) * dist TS.O_pt (p_s ℓ (le_of_lt hℓ0) (le_of_lt h2ℓ) i) := fun i => by
      dsimp only [p_neg, p_s]
      by_cases hi : i.1 < 3
      · rw [if_pos hi, if_pos hi]
        have hν : L.ν (L.k0Zero.1 - (uPt L i.1).1) = 0 := by
          change L.ν (0 - L.uVar i.1) = 0; rw [zero_sub, L.ν_neg]; exact L.ν_varU _
        have d1 : dist TS.O_pt (TS.Θ (uPt L i.1) ℓ hℓ1) = (ℓ : ℝ) := by
          dsimp only [O_pt]; rw [TS.Θ_dist_of_val hBusProp _ _ 0 ℓ 0 (by norm_num) _ hν]; simp [min_eq_left (le_of_lt hℓ_r)]
        have d2 : dist TS.O_pt (TS.Θ (uPt L i.1) lam hlam1) = (lam : ℝ) := by
          dsimp only [O_pt]; rw [TS.Θ_dist_of_val hBusProp _ _ 0 lam 0 (by norm_num) _ hν]; simp [min_eq_left (le_of_lt hlam_r)]
        have d12 : dist (TS.Θ (uPt L i.1) ℓ hℓ1) (TS.Θ (uPt L i.1) lam hlam1) = (lam : ℝ) - (ℓ : ℝ) := by
          rw [TS.Θ_dist_same_z hBusProp, abs_of_nonpos (by linarith)]; ring
        rw [d1, d2, d12]; exact ⟨by field_simp [ne_of_gt hlam_r], by field_simp [ne_of_gt hlam_r]⟩
      · rw [if_neg hi, if_neg hi]
        let z4 : L.K0Sub := ⟨tPowK F (-ℓ) * L.uVar 4, L.K0_mul (L.K0_tPow (-ℓ)) (L.K0_uVar 4)⟩
        have hν : L.ν (L.k0Zero.1 - z4.1) = ↑(-ℓ) := by
          change L.ν (0 - tPowK F (-ℓ) * L.uVar 4) = _; rw [zero_sub, L.ν_neg, L.ν_tPow_uVar]
        have d1 : dist TS.O_pt (TS.Θ z4 (-ℓ) (by linarith)) = (ℓ : ℝ) := by
          dsimp only [O_pt]; rw [TS.Θ_dist_of_val hBusProp _ _ 0 (-ℓ) (-ℓ) (by norm_num) _ hν]
          push_cast; simp only [min_eq_right (by linarith : -(ℓ : ℝ) ≤ 0), min_self]; ring
        have d2 : dist TS.O_pt (TS.Θ z4 (lam - 2 * ℓ) (by linarith)) = (lam : ℝ) := by
          dsimp only [O_pt]; rw [TS.Θ_dist_of_val hBusProp _ _ 0 (lam - 2 * ℓ) (-ℓ) (by norm_num) _ hν]
          push_cast
          have hmin1 : min (0 : ℝ) ((lam : ℝ) - 2 * (ℓ : ℝ)) = 0 := min_eq_left (by linarith)
          rw [hmin1, min_eq_right (by linarith : -(ℓ : ℝ) ≤ 0)]; ring
        have d12 : dist (TS.Θ z4 (-ℓ) (by linarith)) (TS.Θ z4 (lam - 2 * ℓ) (by linarith)) = (lam : ℝ) - (ℓ : ℝ) := by
          rw [TS.Θ_dist_same_z hBusProp]; push_cast; rw [abs_of_nonpos (by linarith)]; ring
        change dist TS.O_pt (TS.Θ z4 (-ℓ) _) = _ ∧ dist (TS.Θ z4 (-ℓ) _) (TS.Θ z4 (lam - 2 * ℓ) _) = _
        rw [d1, d2, d12]; exact ⟨by field_simp [ne_of_gt hlam_r], by field_simp [ne_of_gt hlam_r]⟩
    have hc := coupled_ray_contraction hBusProp TS.X TS.O_pt (by omega : 1 < 4)
      p_neg (p_s ℓ (le_of_lt hℓ0) (le_of_lt h2ℓ)) ((ℓ : ℝ) / (lam : ℝ)) (by positivity)
      ((div_le_one hlam_r).mpr (by linarith)) hseg
      (MME.TensorObj.diagObj F 4 2) (diagObj_t_ne_zero (K := F) (d := 4) (q := 2) (by omega) (by omega))
    have hp_neg_eq : p_neg =
        ![TS.Θ (uPt L 0) ℓ hℓ1, TS.Θ (uPt L 1) ℓ hℓ1, TS.Θ (uPt L 2) ℓ hℓ1,
          TS.Θ ⟨tPowK F (-ℓ) * L.uVar 4, L.K0_mul (L.K0_tPow (-ℓ)) (L.K0_uVar 4)⟩ (-ℓ) (by linarith)] :=
      funext fun i => by fin_cases i <;> simp [p_neg]
    rw [hp_neg_eq, (price_basics.1 F (by omega : 1 < 4) _).2.2.2.2.2.1 2 (by omega),
        (price_basics.1 F (by omega : 1 < 4) _).2.2.2.2.2.1 2 (by omega), Nat.cast_ofNat] at hc
    have hfac : (ℓ : ℝ) / (lam : ℝ) * (f ℓ (le_of_lt hℓ0) (le_of_lt h2ℓ) * Real.log 2) =
        ((ℓ : ℝ) / (lam : ℝ) * f ℓ (le_of_lt hℓ0) (le_of_lt h2ℓ)) * Real.log 2 := by ring
    change TS.δ₄_neg ℓ hℓ0 hℓ1 * Real.log 2 ≤ (ℓ : ℝ) / (lam : ℝ) * (f ℓ (le_of_lt hℓ0) (le_of_lt h2ℓ) * Real.log 2) at hc
    rw [hfac] at hc; exact le_of_mul_le_mul_right hc hlog2
  -- Step 2: Convexity of `s ↦ f s` via 1-end `Θ_harmonic_star`
  have hconv : f ℓ (le_of_lt hℓ0) (le_of_lt h2ℓ) ≤
      (1 - 2 * (ℓ : ℝ) / (lam : ℝ)) * TS.δ₄ lam hlam1 +
      (2 * (ℓ : ℝ) / (lam : ℝ)) * f (lam / 2) (by linarith) (by linarith) := by
    let S_var : Finset ℕ := {0, 1, 2}
    have h4_not : (4 : ℕ) ∉ S_var := by decide
    let a : Fin 4 → FieldK F := fun i => if i.1 < 3 then L.uVar i.1 else 0
    let b_dir : Fin 4 → FieldK F := fun i => if i.1 < 3 then 0 else tPowK F (-ℓ)
    have hab : ∀ i : Fin 4, a i ∈ L.K0 ∧ b_dir i ∈ L.K0 := fun i => by
      dsimp only [a, b_dir]; split_ifs
      · exact ⟨L.K0_uVar i.1, L.K0_zero⟩
      · exact ⟨L.K0_zero, L.K0_tPow (-ℓ)⟩
    have hab_supp : ∀ i : Fin 4, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
        L.σ_K π (a i) = a i ∧ L.σ_K π (b_dir i) = b_dir i := fun i π hπ => by
      dsimp only [a, b_dir]; split_ifs with hi
      · refine ⟨?_, map_zero _⟩
        have hmem : i.1 ∈ S_var := by simp only [S_var, Finset.mem_insert, Finset.mem_singleton]; omega
        dsimp only [LaurentCtx.uVar]; rw [L.σ_varU, hπ i.1 hmem]
      · exact ⟨map_zero _, L.σ_tPow π (-ℓ)⟩
    have hinf_pos : 0 < lam / 2 - ℓ := by linarith
    let ℓ_u : Fin 4 → ℚ := fun i => if i.1 < 3 then lam else lam - 2 * ℓ
    let ℓ_j : Fin 1 → Fin 4 → ℚ := fun _ _ => lam
    let ℓ_inf : Fin 4 → ℚ := fun i => if i.1 < 3 then lam else 0
    have hℓ_u : ∀ i, ℓ_u i ≤ 1 := fun i => by dsimp only [ℓ_u]; split_ifs <;> linarith
    have hℓ_j : ∀ j i, ℓ_j j i ≤ 1 := fun _ _ => hlam1
    have hℓ_inf : ∀ i, ℓ_inf i ≤ 1 := fun i => by dsimp only [ℓ_inf]; split_ifs <;> linarith
    have hbal : ∀ i : Fin 4, ∑ j : Fin 1, ((ℓ_u i : ℝ) - (ℓ_j j i : ℝ)) / ((![ℓ] j : ℚ) : ℝ) =
        ((ℓ_inf i : ℝ) - (ℓ_u i : ℝ)) / ((lam / 2 - ℓ : ℚ) : ℝ) := fun i => by
      rw [Fin.sum_univ_one]
      dsimp only [ℓ_u, ℓ_j, ℓ_inf]
      simp only [Matrix.cons_val_zero]
      split_ifs
      · simp
      · push_cast
        have hne1 : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓ_r
        have hne2 : (lam : ℝ) / 2 - (ℓ : ℝ) ≠ 0 := by linarith
        have hne3 : (lam : ℝ) - 2 * (ℓ : ℝ) ≠ 0 := by linarith
        field_simp [hne1, hne2, hne3]; ring
    have hst := TS.Θ_harmonic_star hBusProp (by omega : 1 < 4) (MME.TensorObj.diagObj F 4 2)
      (diagObj_t_ne_zero (K := F) (d := 4) (q := 2) (by omega) (by omega)) a b_dir S_var (lam / 2 - ℓ) hab hab_supp
      hinf_pos 4 h4_not ![0] ![ℓ]
      (fun j => by fin_cases j; change (0 : FieldK F) ∈ L.O0; exact ⟨L.K0_zero, by rw [L.ν_zero]; exact le_top⟩)
      (fun j π _ => by fin_cases j; change L.σ_K π 0 = 0; exact map_zero _)
      (fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij)
      (fun j => by fin_cases j; exact hℓ0)
      ℓ_u hℓ_u ℓ_j hℓ_j ℓ_inf hℓ_inf hbal
    dsimp only at hst
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hst
    have hPu : (TS.X.price (by omega : 1 < 4) (fun i => TS.Θ ⟨a i + b_dir i * L.uVar 4,
          L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_uVar 4))⟩ (ℓ_u i) (hℓ_u i))).eval (MME.TensorObj.diagObj F 4 2) =
        f ℓ (le_of_lt hℓ0) (le_of_lt h2ℓ) * Real.log 2 := by
      have hfun : (fun i : Fin 4 => TS.Θ ⟨a i + b_dir i * L.uVar 4, L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_uVar 4))⟩ (ℓ_u i) (hℓ_u i)) =
          p_s ℓ (le_of_lt hℓ0) (le_of_lt h2ℓ) := funext fun i => by
        dsimp only [a, b_dir, ℓ_u, p_s]; split_ifs
        · congr 1; exact Subtype.ext (by simp [uPt])
        · congr 1; exact Subtype.ext (by simp)
      rw [hfun, (price_basics.1 F (by omega : 1 < 4) _).2.2.2.2.2.1 2 (by omega), Nat.cast_ofNat]
    have hP0 : (TS.X.price (by omega : 1 < 4) (fun i => TS.Θ ⟨a i + b_dir i * (0 + tPowK F ℓ * L.uVar 4),
          L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_add L.K0_zero (L.K0_mul (L.K0_tPow ℓ) (L.K0_uVar 4))))⟩ (ℓ_j 0 i) (hℓ_j 0 i))).eval (MME.TensorObj.diagObj F 4 2) =
        TS.δ₄ lam hlam1 * Real.log 2 := by
      have hfun : (fun i : Fin 4 => TS.Θ ⟨a i + b_dir i * (0 + tPowK F ℓ * L.uVar 4),
            L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_add L.K0_zero (L.K0_mul (L.K0_tPow ℓ) (L.K0_uVar 4))))⟩ (ℓ_j 0 i) (hℓ_j 0 i)) =
          fun i : Fin 4 => TS.Θ (uStar L i) lam hlam1 := funext fun i => by
        fin_cases i
        · congr 1; exact Subtype.ext (by simp [a, b_dir, uStar, uPt])
        · congr 1; exact Subtype.ext (by simp [a, b_dir, uStar, uPt])
        · congr 1; exact Subtype.ext (by simp [a, b_dir, uStar, uPt])
        · congr 1; exact Subtype.ext (by
            change (if (3 : Fin 4).1 < 3 then L.uVar 3 else 0) + (if (3 : Fin 4).1 < 3 then 0 else tPowK F (-ℓ)) * (0 + tPowK F ℓ * L.uVar 4) = L.uVar 4
            norm_num; rw [← mul_assoc, ← tPowK_add, neg_add_cancel, tPowK_zero, one_mul])
      rw [hfun, (price_basics.1 F (by omega : 1 < 4) _).2.2.2.2.2.1 2 (by omega), Nat.cast_ofNat]; rfl
    have hPinf : (TS.X.price (by omega : 1 < 4) (fun i => TS.Θ ⟨a i + b_dir i * (tPowK F (-(lam / 2 - ℓ)) * L.uVar 4),
          L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_mul (L.K0_tPow _) (L.K0_uVar 4)))⟩ (ℓ_inf i) (hℓ_inf i))).eval (MME.TensorObj.diagObj F 4 2) =
        f (lam / 2) (by linarith) (by linarith) * Real.log 2 := by
      have hfun : (fun i : Fin 4 => TS.Θ ⟨a i + b_dir i * (tPowK F (-(lam / 2 - ℓ)) * L.uVar 4),
            L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_mul (L.K0_tPow _) (L.K0_uVar 4)))⟩ (ℓ_inf i) (hℓ_inf i)) =
          p_s (lam / 2) (by linarith) (by linarith) := funext fun i => by
        dsimp only [a, b_dir, ℓ_inf, p_s]; split_ifs
        · congr 1; exact Subtype.ext (by simp [uPt])
        · congr 1
          · exact Subtype.ext (by
              change 0 + tPowK F (-ℓ) * (tPowK F (-(lam / 2 - ℓ)) * L.uVar 4) = tPowK F (-(lam / 2)) * L.uVar 4
              rw [zero_add, ← mul_assoc, ← tPowK_add, show -ℓ + -(lam / 2 - ℓ) = -(lam / 2) by ring])
          · ring
      rw [hfun, (price_basics.1 F (by omega : 1 < 4) _).2.2.2.2.2.1 2 (by omega), Nat.cast_ofNat]
    rw [hPu, hP0, hPinf] at hst
    have hcast : ((lam / 2 - ℓ : ℚ) : ℝ) = (lam : ℝ) / 2 - (ℓ : ℝ) := by push_cast; ring
    rw [hcast, ← sub_mul, ← sub_mul, mul_div_right_comm, mul_div_right_comm] at hst
    have hdiv := le_of_mul_le_mul_right hst hlog2
    have hmul := (div_le_div_iff₀ hℓ_r (by linarith : 0 < (lam : ℝ) / 2 - (ℓ : ℝ))).mp hdiv
    have hlam2 : (lam : ℝ) / 2 * f ℓ (le_of_lt hℓ0) (le_of_lt h2ℓ) ≤
        ((lam : ℝ) / 2 - (ℓ : ℝ)) * TS.δ₄ lam hlam1 + (ℓ : ℝ) * f (lam / 2) (by linarith) (by linarith) := by linarith
    have hres := div_le_div_of_nonneg_right hlam2 (by linarith : 0 ≤ (lam : ℝ) / 2)
    rw [mul_div_cancel_left₀ _ (by linarith : (lam : ℝ) / 2 ≠ 0)] at hres
    have heqR : (((lam : ℝ) / 2 - (ℓ : ℝ)) * TS.δ₄ lam hlam1 + (ℓ : ℝ) * f (lam / 2) (by linarith) (by linarith)) / ((lam : ℝ) / 2) =
        (1 - 2 * (ℓ : ℝ) / (lam : ℝ)) * TS.δ₄ lam hlam1 + (2 * (ℓ : ℝ) / (lam : ℝ)) * f (lam / 2) (by linarith) (by linarith) := by
      field_simp [ne_of_gt hlam_r]
    rwa [heqR] at hres
  -- Step 3: `f (lam / 2) ≤ 6 * lam` via `price_scale_le_sum_dist`
  have hf_half : f (lam / 2) (by linarith) (by linarith) ≤ 6 * (lam : ℝ) := by
    have hle := price_scale_le_sum_dist (by omega : 1 < 4)
      (TS.X.price (by omega : 1 < 4) (p_s (lam / 2) (by linarith) (by linarith)))
    simp only [Fin.sum_univ_four, TS.X.price_edge] at hle
    have hp0 : p_s (lam / 2) (by linarith) (by linarith) ⟨0, by omega⟩ = TS.Θ (uPt L 0) lam hlam1 := by simp [p_s]
    have hp0' : p_s (lam / 2) (by linarith) (by linarith) 0 = TS.Θ (uPt L 0) lam hlam1 := by simp [p_s]
    have hp1 : p_s (lam / 2) (by linarith) (by linarith) 1 = TS.Θ (uPt L 1) lam hlam1 := by simp [p_s]
    have hp2 : p_s (lam / 2) (by linarith) (by linarith) 2 = TS.Θ (uPt L 2) lam hlam1 := by simp [p_s]
    have hp3 : p_s (lam / 2) (by linarith) (by linarith) 3 =
        TS.Θ ⟨tPowK F (-(lam / 2)) * L.uVar 4, L.K0_mul (L.K0_tPow _) (L.K0_uVar 4)⟩ (lam - 2 * (lam / 2)) (by linarith) := by
      simp [p_s]
    rw [hp0, hp0', hp1, hp2, hp3, dist_self, zero_add] at hle
    have hd01 : dist (TS.Θ (uPt L 0) lam hlam1) (TS.Θ (uPt L 1) lam hlam1) = 2 * (lam : ℝ) := by
      rw [TS.Θ_dist_of_val hBusProp _ _ lam lam 0 hlam1 hlam1 (L.ν_uVar_sub (by decide))]
      simp only [min_self, Rat.cast_zero, min_eq_right (le_of_lt hlam_r)]; ring
    have hd02 : dist (TS.Θ (uPt L 0) lam hlam1) (TS.Θ (uPt L 2) lam hlam1) = 2 * (lam : ℝ) := by
      rw [TS.Θ_dist_of_val hBusProp _ _ lam lam 0 hlam1 hlam1 (L.ν_uVar_sub (by decide))]
      simp only [min_self, Rat.cast_zero, min_eq_right (le_of_lt hlam_r)]; ring
    have hd03 : dist (TS.Θ (uPt L 0) lam hlam1)
        (TS.Θ ⟨tPowK F (-(lam / 2)) * L.uVar 4, L.K0_mul (L.K0_tPow _) (L.K0_uVar 4)⟩ (lam - 2 * (lam / 2)) (by linarith)) =
        2 * (lam : ℝ) := by
      have hν : L.ν ((uPt L 0).1 - tPowK F (-(lam / 2)) * L.uVar 4) = ↑(-(lam / 2)) := by
        rw [← neg_sub, L.ν_neg]
        exact L.ν_sub_eq_left_of_lt (L.ν_tPow_uVar (-(lam / 2)) 4) (by
          change ((-(lam / 2) : ℚ) : WithTop ℚ) < L.ν (L.uVar 0)
          rw [show L.ν (L.uVar 0) = 0 from L.ν_varU _]
          exact WithTop.coe_lt_coe.mpr (by linarith))
      rw [TS.Θ_dist_of_val hBusProp _ _ lam (lam - 2 * (lam / 2)) (-(lam / 2)) hlam1 (by linarith) hν]
      push_cast
      have h0 : (lam : ℝ) - 2 * ((lam : ℝ) / 2) = 0 := by ring
      rw [h0, min_eq_right (le_of_lt hlam_r), min_eq_right (by linarith : -((lam : ℝ) / 2) ≤ 0)]; ring
    dsimp only [f]; rw [hd01, hd02, hd03] at hle; linarith
  -- Combine Steps 1–3!
  have hδ_nn : 0 ≤ TS.δ₄ lam hlam1 := (price_basics.1 F (by omega : 1 < 4) _).1
  have hcomb : f ℓ (le_of_lt hℓ0) (le_of_lt h2ℓ) ≤ TS.δ₄ lam hlam1 + 12 * (ℓ : ℝ) := by
    have h1 : (1 - 2 * (ℓ : ℝ) / (lam : ℝ)) * TS.δ₄ lam hlam1 ≤ TS.δ₄ lam hlam1 := by
      have : 0 ≤ 2 * (ℓ : ℝ) / (lam : ℝ) * TS.δ₄ lam hlam1 := by positivity
      linarith
    have h2 : (2 * (ℓ : ℝ) / (lam : ℝ)) * f (lam / 2) (by linarith) (by linarith) ≤ 12 * (ℓ : ℝ) := by
      calc _ ≤ (2 * (ℓ : ℝ) / (lam : ℝ)) * (6 * (lam : ℝ)) := mul_le_mul_of_nonneg_left hf_half (by positivity)
        _ = 12 * (ℓ : ℝ) := by field_simp [ne_of_gt hlam_r]; ring
    linarith
  have hfinal := le_trans hcontr (mul_le_mul_of_nonneg_left hcomb (by positivity))
  have hdiv := div_le_div_of_nonneg_right hfinal (by positivity : 0 ≤ 2 * (ℓ : ℝ))
  have hR_eq : ((ℓ : ℝ) / (lam : ℝ) * (TS.δ₄ lam hlam1 + 12 * (ℓ : ℝ))) / (2 * (ℓ : ℝ)) =
      TS.δ₄ lam hlam1 / (2 * (lam : ℝ)) + 6 * (ℓ : ℝ) / (lam : ℝ) := by
    field_simp [ne_of_gt hℓ_r, ne_of_gt hlam_r]; ring
  rwa [hR_eq] at hdiv

/-- Limiting normalized 4-star scale `δ = lim_{ℓ ↓ 0} δ₄(ℓ)/(2ℓ) ∈ [1, 3/2]`. -/
private lemma exists_delta_le_three_halves (hBusProp : BusPropType F) :
    ∃ δ : ℝ, 1 ≤ δ ∧ δ ≤ 3 / 2 ∧
      (∀ (ℓ : ℚ) (_ : 0 < ℓ) (hℓ1 : ℓ ≤ 1), δ ≤ TS.δ₄ ℓ hℓ1 / (2 * (ℓ : ℝ))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ (lam : ℚ) (_ : 0 < lam) (_ : lam ≤ 1),
        ∀ (ℓ : ℚ) (_ : 0 < ℓ) (hℓ1 : ℓ ≤ 1), ℓ ≤ lam →
          TS.δ₄ ℓ hℓ1 / (2 * (ℓ : ℝ)) < δ + ε) := by
  let S : Set ℝ := { y | ∃ (ℓ : ℚ) (_ : 0 < ℓ) (hℓ1 : ℓ ≤ 1), y = TS.δ₄ ℓ hℓ1 / (2 * (ℓ : ℝ)) }
  have hS_ne : S.Nonempty := ⟨_, 1, zero_lt_one, le_refl 1, rfl⟩
  have hS_bdd : BddBelow S := ⟨1, by rintro _ ⟨ℓ, hℓ0, hℓ1, rfl⟩; exact TS.δ₄_ratio_ge_one hBusProp hℓ0 hℓ1⟩
  let δ : ℝ := sInf S
  have hδ1 : 1 ≤ δ := le_csInf hS_ne (by rintro _ ⟨ℓ, hℓ0, hℓ1, rfl⟩; exact TS.δ₄_ratio_ge_one hBusProp hℓ0 hℓ1)
  have hδ_le : ∀ (ℓ : ℚ) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1), δ ≤ TS.δ₄ ℓ hℓ1 / (2 * (ℓ : ℝ)) :=
    fun ℓ hℓ0 hℓ1 => csInf_le hS_bdd ⟨ℓ, hℓ0, hℓ1, rfl⟩
  have hδ_lim : ∀ ε : ℝ, 0 < ε → ∃ (lam : ℚ) (_ : 0 < lam) (_ : lam ≤ 1),
      ∀ (ℓ : ℚ) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1), ℓ ≤ lam →
        TS.δ₄ ℓ hℓ1 / (2 * (ℓ : ℝ)) < δ + ε := fun ε hε => by
    obtain ⟨y, ⟨lam, hlam0, hlam1, rfl⟩, hy_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (by linarith : δ < δ + ε)
    exact ⟨lam, hlam0, hlam1, fun ℓ hℓ0 _ hle => lt_of_le_of_lt (TS.δ₄_ratio_mono hBusProp hℓ0 hle hlam1) hy_lt⟩
  have hδ_ub : δ ≤ 3 / 2 := by
    have h2δ : 2 * δ ≤ 3 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨lam, hlam0, hlam1, hlam_lt⟩ := hδ_lim (ε / 7) (by linarith)
      have hlam_r : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam0
      obtain ⟨N, hN⟩ := exists_nat_gt (max (4 : ℝ) (42 / ε))
      let ℓ : ℚ := lam / ((N : ℚ) + 1)
      have hN1_q : (0 : ℚ) < (N : ℚ) + 1 := by positivity
      have hℓ0 : 0 < ℓ := div_pos hlam0 hN1_q
      have h4_lt : (4 : ℝ) < (N : ℝ) + 1 := by linarith [le_max_left (4 : ℝ) (42 / ε)]
      have h2ℓ_lt : 2 * ℓ < lam := by
        have h1 : ((2 * ℓ : ℚ) : ℝ) < (lam : ℝ) := by
          dsimp only [ℓ]; push_cast
          have : 2 * ((lam : ℝ) / ((N : ℝ) + 1)) = (lam : ℝ) * (2 / ((N : ℝ) + 1)) := by ring
          rw [this]; nlinarith [div_lt_one (by linarith : (0 : ℝ) < (N : ℝ) + 1) |>.mpr (by linarith : (2 : ℝ) < (N : ℝ) + 1)]
        exact_mod_cast h1
      have h32ℓ_le : (3 : ℚ) / 2 * ℓ ≤ lam := by linarith
      have h2ℓ1 : 2 * ℓ ≤ 1 := le_trans (le_of_lt h2ℓ_lt) hlam1
      have h581 := TS.δ₄_eq_581 hBusProp hℓ0 h2ℓ1
      have hneg := TS.δ₄_neg_ratio_le hBusProp hℓ0 h2ℓ_lt hlam1
      have hg_ℓ : δ ≤ TS.δ₄ ℓ (by linarith) / (2 * (ℓ : ℝ)) := hδ_le ℓ hℓ0 (by linarith)
      have hg_32 : TS.δ₄ ((3 : ℚ) / 2 * ℓ) (by linarith) / (2 * (((3 : ℚ) / 2 * ℓ : ℚ) : ℝ)) < δ + ε / 7 :=
        hlam_lt ((3 : ℚ) / 2 * ℓ) (by linarith) (by linarith) h32ℓ_le
      have hg_lam : TS.δ₄ lam hlam1 / (2 * (lam : ℝ)) < δ + ε / 7 := hlam_lt lam hlam0 hlam1 (le_refl lam)
      have h6_lt : 6 * (ℓ : ℝ) / (lam : ℝ) < ε / 7 := by
        have heq : 6 * (ℓ : ℝ) / (lam : ℝ) = 6 / ((N : ℝ) + 1) := by
          dsimp only [ℓ]; push_cast; field_simp [ne_of_gt hlam_r, ne_of_gt (by linarith : (0 : ℝ) < (N : ℝ) + 1)]
        rw [heq]
        have hlt : 42 / ε < (N : ℝ) + 1 := by linarith [le_max_right (4 : ℝ) (42 / ε)]
        have hmul := (div_lt_iff₀ hε).mp hlt
        rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < (N : ℝ) + 1) (by norm_num : (0 : ℝ) < 7)]
        linarith
      have hℓ_r : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ0
      have halg : 3 * (2 * (ℓ : ℝ) - TS.δ₄ ℓ (by linarith)) / (2 * (ℓ : ℝ)) +
          (TS.δ₄ ((3 : ℚ) / 2 * ℓ) (by linarith) - TS.δ₄ ℓ (by linarith)) / (ℓ : ℝ) +
          (TS.δ₄_neg ℓ hℓ0 (by linarith) - TS.δ₄ ℓ (by linarith)) / (ℓ : ℝ) =
          3 + 3 * (TS.δ₄ ((3 : ℚ) / 2 * ℓ) (by linarith) / (2 * (((3 : ℚ) / 2 * ℓ : ℚ) : ℝ))) +
            2 * (TS.δ₄_neg ℓ hℓ0 (by linarith) / (2 * (ℓ : ℝ))) -
            7 * (TS.δ₄ ℓ (by linarith) / (2 * (ℓ : ℝ))) := by
        push_cast; field_simp [ne_of_gt hℓ_r]; ring
      rw [halg] at h581; linarith
    linarith
  exact ⟨δ, hδ1, hδ_ub, hδ_le, hδ_lim⟩

/-- Real rays `ray0 i r = [O, Θ(uStar i, 1)]_r` (`r ∈ [0, 1]`). -/
private noncomputable def ray0 (i : Fin 4) (r : ℝ) : TS.X.carrier :=
  TS.X.seg TS.O_pt (TS.Θ (uStar L i) 1 (le_refl 1)) r

private lemma ray0_rat (hBusProp : BusPropType F) (i : Fin 4) {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    TS.ray0 i (q : ℝ) = TS.Θ (uStar L i) q hq1 := by
  have hν0 : L.ν (L.k0Zero.1 - (uStar L i).1) = 0 := by
    change L.ν (0 - (uStar L i).1) = 0; rw [zero_sub, L.ν_neg]; fin_cases i <;> exact L.ν_varU _
  have hq0_r : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
  have hq1_r : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  have hdO1 : dist TS.O_pt (TS.Θ (uStar L i) 1 (le_refl 1)) = 1 := by
    dsimp only [O_pt]; rw [TS.Θ_dist_of_val hBusProp _ _ 0 1 0 (by norm_num) (le_refl 1) hν0]
    simp only [Rat.cast_zero, Rat.cast_one, min_eq_left zero_le_one, min_self]; ring
  have hdOq : dist TS.O_pt (TS.Θ (uStar L i) q hq1) = (q : ℝ) := by
    dsimp only [O_pt]; rw [TS.Θ_dist_of_val hBusProp _ _ 0 q 0 (by norm_num) hq1 hν0]
    simp only [Rat.cast_zero, min_eq_left hq0_r, min_self]; ring
  have hdq1 : dist (TS.Θ (uStar L i) q hq1) (TS.Θ (uStar L i) 1 (le_refl 1)) = 1 - (q : ℝ) := by
    rw [TS.Θ_dist_same_z hBusProp, Rat.cast_one, abs_of_nonpos (by linarith)]; ring
  exact (TS.X.seg_unique _ _ _ (q : ℝ) hq0_r hq1_r (by rw [hdOq, hdO1, mul_one]) (by rw [hdq1, hdO1, mul_one])).symm

private lemma ray0_dist_O (hBusProp : BusPropType F) (i : Fin 4) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    dist TS.O_pt (TS.ray0 i r) = r := by
  have hν0 : L.ν (L.k0Zero.1 - (uStar L i).1) = 0 := by
    change L.ν (0 - (uStar L i).1) = 0; rw [zero_sub, L.ν_neg]; fin_cases i <;> exact L.ν_varU _
  have hdO1 : dist TS.O_pt (TS.Θ (uStar L i) 1 (le_refl 1)) = 1 := by
    dsimp only [O_pt]; rw [TS.Θ_dist_of_val hBusProp _ _ 0 1 0 (by norm_num) (le_refl 1) hν0]
    simp only [Rat.cast_zero, Rat.cast_one, min_eq_left zero_le_one, min_self]; ring
  dsimp only [ray0]; rw [TS.X.seg_dist_left _ _ r h0 h1, hdO1, mul_one]

private lemma ray0_dist_eq (hBusProp : BusPropType F) (i : Fin 4) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    dist (TS.ray0 i a) (TS.ray0 i b) = |a - b| := by
  let : SquaredMidpointSpace TS.X.carrier := spectralSpace_squaredMidpoint hBusProp TS.X
  have hν0 : L.ν (L.k0Zero.1 - (uStar L i).1) = 0 := by
    change L.ν (0 - (uStar L i).1) = 0; rw [zero_sub, L.ν_neg]; fin_cases i <;> exact L.ν_varU _
  have hdO1 : dist TS.O_pt (TS.Θ (uStar L i) 1 (le_refl 1)) = 1 := by
    dsimp only [O_pt]; rw [TS.Θ_dist_of_val hBusProp _ _ 0 1 0 (by norm_num) (le_refl 1) hν0]
    simp only [Rat.cast_zero, Rat.cast_one, min_eq_left zero_le_one, min_self]; ring
  have hsp := (squared_midpoint_consequences.1 TS.X.carrier).2.2.2.1
    TS.O_pt (TS.Θ (uStar L i) 1 (le_refl 1)) a b ha0 ha1 hb0 hb1
  change dist (TS.ray0 i a) (TS.ray0 i b) = |b - a| * dist TS.O_pt (TS.Θ (uStar L i) 1 (le_refl 1)) at hsp
  rw [hsp, hdO1, mul_one, abs_sub_comm]

private lemma ray0_dist_ne (hBusProp : BusPropType F) {i j : Fin 4} (hij : i ≠ j) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    dist (TS.ray0 i a) (TS.ray0 j b) = a + b := by
  apply le_antisymm
  · have htri := dist_triangle (TS.ray0 i a) TS.O_pt (TS.ray0 j b)
    rw [dist_comm (TS.ray0 i a) TS.O_pt, TS.ray0_dist_O hBusProp i ha0 ha1, TS.ray0_dist_O hBusProp j hb0 hb1] at htri
    exact htri
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hex_q : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ |(q : ℝ) - x| ≤ ε / 4 := fun x hx0 hx1 => by
      rcases eq_or_lt_of_le hx0 with rfl | hpos
      · exact ⟨0, le_refl 0, zero_le_one, by simp; positivity⟩
      · obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show max 0 (x - ε / 4) < x by exact max_lt hpos (by linarith))
        have hq0 : 0 ≤ q := by exact_mod_cast le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq_lo)
        have hq1 : q ≤ 1 := by exact_mod_cast le_of_lt (lt_of_lt_of_le hq_hi hx1)
        exact ⟨q, hq0, hq1, abs_le.mpr ⟨by linarith [le_max_right (0 : ℝ) (x - ε / 4)], by linarith⟩⟩
    obtain ⟨qa, hqa0, hqa1, hqa_cl⟩ := hex_q a ha0 ha1
    obtain ⟨qb, hqb0, hqb1, hqb_cl⟩ := hex_q b hb0 hb1
    have hqa0_r : (0 : ℝ) ≤ (qa : ℝ) := by exact_mod_cast hqa0
    have hqa1_r : (qa : ℝ) ≤ 1 := by exact_mod_cast hqa1
    have hqb0_r : (0 : ℝ) ≤ (qb : ℝ) := by exact_mod_cast hqb0
    have hqb1_r : (qb : ℝ) ≤ 1 := by exact_mod_cast hqb1
    have hd_q : dist (TS.ray0 i (qa : ℝ)) (TS.ray0 j (qb : ℝ)) = (qa : ℝ) + (qb : ℝ) := by
      rw [TS.ray0_rat hBusProp i hqa0 hqa1, TS.ray0_rat hBusProp j hqb0 hqb1,
        TS.Θ_dist_of_val hBusProp _ _ qa qb 0 hqa1 hqb1 (uStar_ne_val (L := L) hij)]
      simp only [Rat.cast_zero, min_eq_right (le_min hqa0_r hqb0_r)]; ring
    have hd_a : dist (TS.ray0 i a) (TS.ray0 i (qa : ℝ)) ≤ ε / 4 := by
      rw [TS.ray0_dist_eq hBusProp i ha0 ha1 hqa0_r hqa1_r, abs_sub_comm]; exact hqa_cl
    have hd_b : dist (TS.ray0 j (qb : ℝ)) (TS.ray0 j b) ≤ ε / 4 := by
      rw [TS.ray0_dist_eq hBusProp j hqb0_r hqb1_r hb0 hb1]; exact hqb_cl
    have htri1 := dist_triangle (TS.ray0 i (qa : ℝ)) (TS.ray0 i a) (TS.ray0 j b)
    have htri2 := dist_triangle (TS.ray0 i (qa : ℝ)) (TS.ray0 j b) (TS.ray0 j (qb : ℝ))
    rw [dist_comm (TS.ray0 i (qa : ℝ)) (TS.ray0 i a)] at htri1
    rw [dist_comm (TS.ray0 j b) (TS.ray0 j (qb : ℝ))] at htri2
    linarith [(abs_le.mp hqa_cl).1, (abs_le.mp hqb_cl).1]

private lemma ray0_symm (hBusProp : BusPropType F) {r : ℕ} (hr : 1 < r)
    (σ : Equiv.Perm (Fin 4)) (idx : Fin r → Fin 4) (t : Fin r → ℝ)
    (ht : ∀ s, 0 ≤ t s ∧ t s ≤ 1) (T : MME.TensorObj F r) (hT : T.t ≠ 0) :
    (TS.X.price hr (fun s => TS.ray0 (σ (idx s)) (t s))).eval T =
      (TS.X.price hr (fun s => TS.ray0 (idx s) (t s))).eval T := by
  let e4 : ℕ → Option (Fin 4) := fun n =>
    match n with | 0 => some 0 | 1 => some 1 | 2 => some 2 | 4 => some 3 | _ => none
  let uIdx : Fin 4 → ℕ := ![0, 1, 2, 4]
  have he4_u : ∀ i : Fin 4, e4 (uIdx i) = some i := fun i => by fin_cases i <;> rfl
  have he4_some : ∀ n i, e4 n = some i → n = uIdx i := fun n i h => by
    rcases n with _ | _ | _ | _ | _ | n <;> simp only [e4, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl
  let π : Equiv.Perm ℕ :=
    { toFun := fun n => match e4 n with | some i => uIdx (σ i) | none => n
      invFun := fun n => match e4 n with | some i => uIdx (σ.symm i) | none => n
      left_inv := fun n => by
        cases h : e4 n with
        | none => simp [h]
        | some i => dsimp only; rw [h]; dsimp only; rw [he4_u (σ i)]; dsimp only; rw [Equiv.symm_apply_apply, ← he4_some n i h]
      right_inv := fun n => by
        cases h : e4 n with
        | none => simp [h]
        | some i => dsimp only; rw [h]; dsimp only; rw [he4_u (σ.symm i)]; dsimp only; rw [Equiv.apply_symm_apply, ← he4_some n i h] }
  have hπ_uStar : ∀ i : Fin 4,
      (⟨L.σ_K (LaurentCtx.liftPerm π) (uStar L i).1, L.K0_perm π (uStar L i).2⟩ : L.K0Sub) = uStar L (σ i) := fun i => by
    apply Subtype.ext
    have h1 : (uStar L i).1 = L.uVar (uIdx i) := by fin_cases i <;> rfl
    have h2 : (uStar L (σ i)).1 = L.uVar (uIdx (σ i)) := by generalize σ i = j; fin_cases j <;> rfl
    change L.σ_K (LaurentCtx.liftPerm π) (uStar L i).1 = (uStar L (σ i)).1
    rw [h1, h2]; dsimp only [LaurentCtx.uVar]
    rw [L.σ_varU, LaurentCtx.liftPerm_some]
    congr 2
    change (match e4 (uIdx i) with | some i => uIdx (σ i) | none => uIdx i) = uIdx (σ i)
    rw [he4_u i]
  obtain ⟨C_T, hC_nn, hLip⟩ := price_lipschitz_spectralSpace TS.X hr T hT
  have hdiff : ∀ ε : ℝ, 0 < ε →
      |(TS.X.price hr (fun s => TS.ray0 (σ (idx s)) (t s))).eval T -
        (TS.X.price hr (fun s => TS.ray0 (idx s) (t s))).eval T| ≤ ε := fun ε hε => by
    let δ : ℝ := ε / (2 * (C_T + 1) * (r : ℝ))
    have hδ : 0 < δ := by positivity
    have hex_q : ∀ s : Fin r, ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ |(q : ℝ) - t s| ≤ δ := fun s => by
      rcases eq_or_lt_of_le (ht s).1 with h0 | hpos
      · exact ⟨0, le_refl 0, zero_le_one, by rw [← h0]; simp; positivity⟩
      · obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show max 0 (t s - δ) < t s from max_lt hpos (by linarith))
        have hq0 : 0 ≤ q := by exact_mod_cast le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq_lo)
        have hq1 : q ≤ 1 := by exact_mod_cast le_of_lt (lt_of_lt_of_le hq_hi (ht s).2)
        exact ⟨q, hq0, hq1, abs_le.mpr ⟨by linarith [le_max_right (0 : ℝ) (t s - δ)], by linarith⟩⟩
    choose qs hq0 hq1 hq_cl using hex_q
    have heq_q : (TS.X.price hr (fun s => TS.ray0 (σ (idx s)) (qs s : ℝ))).eval T =
        (TS.X.price hr (fun s => TS.ray0 (idx s) (qs s : ℝ))).eval T := by
      have hL : (fun s => TS.ray0 (σ (idx s)) (qs s : ℝ)) =
          fun s => TS.Θ ⟨L.σ_K (LaurentCtx.liftPerm π) (uStar L (idx s)).1, L.K0_perm π (uStar L (idx s)).2⟩ (qs s) (hq1 s) :=
        funext fun s => by rw [TS.ray0_rat hBusProp _ (hq0 s) (hq1 s), hπ_uStar (idx s)]
      have hR : (fun s => TS.ray0 (idx s) (qs s : ℝ)) = fun s => TS.Θ (uStar L (idx s)) (qs s) (hq1 s) :=
        funext fun s => TS.ray0_rat hBusProp _ (hq0 s) (hq1 s)
      rw [hL, hR]; exact TS.Θ_perm hBusProp π hr (fun s => uStar L (idx s)) qs hq1 T hT
    have hL1 := hLip (fun s => TS.ray0 (σ (idx s)) (t s)) (fun s => TS.ray0 (σ (idx s)) (qs s : ℝ))
    have hL2 := hLip (fun s => TS.ray0 (idx s) (qs s : ℝ)) (fun s => TS.ray0 (idx s) (t s))
    have hsum1 : ∑ s : Fin r, dist (TS.ray0 (σ (idx s)) (t s)) (TS.ray0 (σ (idx s)) (qs s : ℝ)) ≤ (r : ℝ) * δ := by
      calc _ ≤ ∑ _s : Fin r, δ := Finset.sum_le_sum fun s _ => by
            have hq0r : (0 : ℝ) ≤ (qs s : ℝ) := by exact_mod_cast hq0 s
            have hq1r : (qs s : ℝ) ≤ 1 := by exact_mod_cast hq1 s
            rw [TS.ray0_dist_eq hBusProp _ (ht s).1 (ht s).2 hq0r hq1r, abs_sub_comm]; exact hq_cl s
        _ = (r : ℝ) * δ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum2 : ∑ s : Fin r, dist (TS.ray0 (idx s) (qs s : ℝ)) (TS.ray0 (idx s) (t s)) ≤ (r : ℝ) * δ := by
      calc _ ≤ ∑ _s : Fin r, δ := Finset.sum_le_sum fun s _ => by
            have hq0r : (0 : ℝ) ≤ (qs s : ℝ) := by exact_mod_cast hq0 s
            have hq1r : (qs s : ℝ) ≤ 1 := by exact_mod_cast hq1 s
            rw [TS.ray0_dist_eq hBusProp _ hq0r hq1r (ht s).1 (ht s).2]; exact hq_cl s
        _ = (r : ℝ) * δ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hCδ : C_T * ((r : ℝ) * δ) ≤ ε / 2 := by
      have h1 : (C_T + 1) * ((r : ℝ) * δ) = ε / 2 := by
        dsimp only [δ]; field_simp [ne_of_gt (by linarith : 0 < C_T + 1), ne_of_gt (by positivity : (0 : ℝ) < (r : ℝ))]
      nlinarith
    have htri : |(TS.X.price hr (fun s => TS.ray0 (σ (idx s)) (t s))).eval T -
          (TS.X.price hr (fun s => TS.ray0 (idx s) (t s))).eval T| ≤
        |(TS.X.price hr (fun s => TS.ray0 (σ (idx s)) (t s))).eval T -
          (TS.X.price hr (fun s => TS.ray0 (σ (idx s)) (qs s : ℝ))).eval T| +
        |(TS.X.price hr (fun s => TS.ray0 (idx s) (qs s : ℝ))).eval T -
          (TS.X.price hr (fun s => TS.ray0 (idx s) (t s))).eval T| := by
      rw [← heq_q]; exact abs_sub_le _ _ _
    have h1 := le_trans hL1 (mul_le_mul_of_nonneg_left hsum1 hC_nn)
    have h2 := le_trans hL2 (mul_le_mul_of_nonneg_left hsum2 hC_nn)
    linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => by linarith [hdiff ε hε]) (abs_nonneg _)))

/-- Homogeneity of the radial blow-up limit `X_inf` in Step 2. -/
private lemma blowup_homog (hBusProp : BusPropType F)
    (X_inf : SpectralSpace F) (ι_inf : (Fin 4 × { r : ℝ // 0 ≤ r }) → X_inf.carrier)
    (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (htend : ∀ {r : ℕ} (hr : 1 < r) (pts : Fin r → Fin 4 × { r : ℝ // 0 ≤ r }) (T : MME.TensorObj F r), T.t ≠ 0 →
      Tendsto (fun m : ℕ => ((m : ℝ) + 1) * (TS.X.price hr (fun s => TS.ray0 (pts s).1 (min ((pts s).2.1 / ((m : ℝ) + 1)) 1))).eval T)
        𝒰 (𝓝 ((X_inf.price hr (ι_inf ∘ pts)).eval T)))
    {d' : ℕ} (hd' : 1 < d') (idx : Fin d' → Fin 4) (r : Fin d' → ℝ)
    (hr : ∀ s, 0 ≤ r s) (lam : ℝ) (hlam : 0 < lam) (T : MME.TensorObj F d') (hT : T.t ≠ 0) :
    (X_inf.price hd' (fun s => ι_inf (idx s, ⟨max (lam * r s) 0, le_max_right _ 0⟩))).eval T =
      lam * (X_inf.price hd' (fun s => ι_inf (idx s, ⟨max (r s) 0, le_max_right _ 0⟩))).eval T := by
  let S₀ := Fin 4 × { r : ℝ // 0 ≤ r }
  let rayC (i : Fin 4) (x : ℝ) : TS.X.carrier := TS.ray0 i (min x 1)
  let ray_inf (i : Fin 4) (x : ℝ) : X_inf.carrier := ι_inf (i, ⟨max x 0, le_max_right x 0⟩)
  have hray_at_nn : ∀ (i : Fin 4) (x : ℝ) (hx : 0 ≤ x), ray_inf i x = ι_inf (i, ⟨x, hx⟩) := fun i x hx => by
    dsimp only [ray_inf]; congr 1; exact Prod.ext rfl (Subtype.ext (max_eq_left hx))
  let R_max : ℝ := 1 + ∑ s : Fin d', r s
  have hR_pos : 0 < R_max := by
    have : 0 ≤ ∑ s : Fin d', r s := Finset.sum_nonneg fun s _ => hr s
    dsimp only [R_max]; linarith
  have hr_le_R : ∀ s : Fin d', r s ≤ R_max := fun s => by
    have h1 : r s ≤ ∑ j : Fin d', r j := Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ s)
    dsimp only [R_max]; linarith
  let g (t : ℝ) : ℝ := t⁻¹ * (TS.X.price hd' (fun s => TS.ray0 (idx s) (t * r s))).eval T
  have hg_nn : ∀ t : ℝ, 0 < t → 0 ≤ g t := fun t ht =>
    mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) ((price_basics.1 F hd' _).2.1 T hT)
  have hg_mono : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → t₂ ≤ 1 / R_max → g t₁ ≤ g t₂ := fun t₁ t₂ ht1 h12 h2R => by
    have ht2 : 0 < t₂ := lt_of_lt_of_le ht1 h12
    have hseg : ∀ s : Fin d',
        dist TS.O_pt (TS.ray0 (idx s) (t₁ * r s)) = (t₁ / t₂) * dist TS.O_pt (TS.ray0 (idx s) (t₂ * r s)) ∧
        dist (TS.ray0 (idx s) (t₁ * r s)) (TS.ray0 (idx s) (t₂ * r s)) =
          (1 - t₁ / t₂) * dist TS.O_pt (TS.ray0 (idx s) (t₂ * r s)) := fun s => by
      have h2_le1 : t₂ * r s ≤ 1 := by
        have : t₂ * R_max ≤ 1 := (le_div_iff₀ hR_pos).mp h2R
        nlinarith [hr_le_R s]
      have h1_le1 : t₁ * r s ≤ 1 := le_trans (mul_le_mul_of_nonneg_right h12 (hr s)) h2_le1
      rw [TS.ray0_dist_O hBusProp (idx s) (mul_nonneg (le_of_lt ht1) (hr s)) h1_le1,
          TS.ray0_dist_O hBusProp (idx s) (mul_nonneg (le_of_lt ht2) (hr s)) h2_le1,
          TS.ray0_dist_eq hBusProp (idx s) (mul_nonneg (le_of_lt ht1) (hr s)) h1_le1 (mul_nonneg (le_of_lt ht2) (hr s)) h2_le1,
          abs_of_nonpos (by nlinarith [hr s])]
      exact ⟨by field_simp [ne_of_gt ht2], by field_simp [ne_of_gt ht2]; ring⟩
    have hc := coupled_ray_contraction hBusProp TS.X TS.O_pt hd'
      (fun s => TS.ray0 (idx s) (t₁ * r s)) (fun s => TS.ray0 (idx s) (t₂ * r s))
      (t₁ / t₂) (by positivity) ((div_le_one ht2).mpr h12) hseg T hT
    have hmul := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr (le_of_lt ht1))
    have hR : t₁⁻¹ * (t₁ / t₂ * (TS.X.price hd' (fun s => TS.ray0 (idx s) (t₂ * r s))).eval T) = g t₂ := by
      dsimp only [g]; field_simp [ne_of_gt ht1, ne_of_gt ht2]
    rwa [hR] at hmul
  let Gset : Set ℝ := { y | ∃ t : ℝ, 0 < t ∧ t ≤ 1 / R_max ∧ y = g t }
  have hG_ne : Gset.Nonempty := ⟨g (1 / R_max), 1 / R_max, by positivity, le_refl _, rfl⟩
  have hG_bdd : BddBelow Gset := ⟨0, by rintro _ ⟨t, ht, _, rfl⟩; exact hg_nn t ht⟩
  let L_T : ℝ := sInf Gset
  have hscaled : ∀ c : ℝ, 0 < c →
      (X_inf.price hd' (fun s => ray_inf (idx s) (c * r s))).eval T = c * L_T := fun c hc => by
    let pts : Fin d' → S₀ := fun s => (idx s, ⟨c * r s, mul_nonneg (le_of_lt hc) (hr s)⟩)
    have hfun : (fun s => ray_inf (idx s) (c * r s)) = ι_inf ∘ pts :=
      funext fun s => hray_at_nn (idx s) (c * r s) (mul_nonneg (le_of_lt hc) (hr s))
    rw [hfun]
    have ht1 := htend hd' pts T hT
    have ht2 : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * (TS.X.price hd' (fun s => rayC (pts s).1 ((pts s).2.1 / ((m : ℝ) + 1)))).eval T)
        atTop (𝓝 (c * L_T)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨y, ⟨t₀, ht0_pos, ht0_le, rfl⟩, hy_lt⟩ := (csInf_lt_iff hG_bdd hG_ne).mp (by linarith [div_pos hε hc] : L_T < L_T + ε / c)
      obtain ⟨M, hM⟩ := exists_nat_gt (c / t₀)
      refine ⟨M, fun m hm => ?_⟩
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      let t : ℝ := c / ((m : ℝ) + 1)
      have ht_pos : 0 < t := div_pos hc hm1
      have ht_le : t ≤ t₀ := by
        have hlt : c / t₀ < (m : ℝ) + 1 := by
          have hMm : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        exact le_of_lt ((div_lt_iff₀ hm1).mpr (by linarith [(div_lt_iff₀ ht0_pos).mp hlt]))
      have hray_eq : (fun s => rayC (pts s).1 ((pts s).2.1 / ((m : ℝ) + 1))) = fun s => TS.ray0 (idx s) (t * r s) := funext fun s => by
        dsimp only [rayC, pts, t]
        have hmul : c * r s / ((m : ℝ) + 1) = c / ((m : ℝ) + 1) * r s := by ring
        have hle1 : c / ((m : ℝ) + 1) * r s ≤ 1 := by
          have h1 : t * R_max ≤ 1 := (le_div_iff₀ hR_pos).mp (le_trans ht_le ht0_le)
          nlinarith [hr_le_R s]
        rw [hmul, min_eq_left hle1]
      have hval_eq : ((m : ℝ) + 1) * (TS.X.price hd' (fun s => rayC (pts s).1 ((pts s).2.1 / ((m : ℝ) + 1)))).eval T = c * g t := by
        rw [hray_eq]; dsimp only [g, t]; field_simp [ne_of_gt hc, ne_of_gt hm1]
      rw [hval_eq, Real.dist_eq]
      have hlo : L_T ≤ g t := csInf_le hG_bdd ⟨t, ht_pos, le_trans ht_le ht0_le, rfl⟩
      have hhi : g t < L_T + ε / c := lt_of_le_of_lt (hg_mono t t₀ ht_pos ht_le ht0_le) hy_lt
      have h1 : c * L_T ≤ c * g t := mul_le_mul_of_nonneg_left hlo (le_of_lt hc)
      have h2 : c * g t < c * L_T + ε := by
        have := mul_lt_mul_of_pos_left hhi hc
        rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hc)] at this; exact this
      rw [abs_of_nonneg (by linarith)]; linarith
    exact tendsto_nhds_unique ht1 (ht2.mono_left h𝒰)
  change (X_inf.price hd' (fun s => ray_inf (idx s) (lam * r s))).eval T =
    lam * (X_inf.price hd' (fun s => ray_inf (idx s) (r s))).eval T
  rw [hscaled lam hlam]
  have h1 := hscaled 1 zero_lt_one
  simp only [one_mul] at h1
  rw [h1]

include TS in
/-- **Step 2 contradiction:** radial blow-up yields an `S_4`-symmetric homogeneous `4`-star with
`D_4(1, 1, 1, 1) = 2 δ ≤ 3`, contradicting `MME.matMulExp F < 9 / 4` via `hProp4Star`. -/
private lemma blowup_contradiction (hOmega : MME.matMulExp F < (9 : ℝ) / 4)
    (hBusProp : BusPropType F) (hProp4Star : Prop4StarType F) : False := by
  obtain ⟨δ, _, hδ_ub, hδ_le, hδ_lim⟩ := TS.exists_delta_le_three_halves hBusProp
  let S₀ := Fin 4 × { r : ℝ // 0 ≤ r }
  let rayC (i : Fin 4) (r : ℝ) : TS.X.carrier := TS.ray0 i (min r 1)
  have hdist_rayC_le : ∀ (i j : Fin 4) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      dist (rayC i a) (rayC j b) ≤ a + b := fun i j a b ha hb => by
    have htri := dist_triangle (rayC i a) TS.O_pt (rayC j b)
    rw [dist_comm (rayC i a) TS.O_pt,
      TS.ray0_dist_O hBusProp i (le_min ha zero_le_one) (min_le_right a 1),
      TS.ray0_dist_O hBusProp j (le_min hb zero_le_one) (min_le_right b 1)] at htri
    linarith [min_le_left a 1, min_le_left b 1]
  let P_seq {r : ℕ} (hr : 1 < r) (pts : Fin r → S₀) (m : ℕ) : Price F r hr :=
    (TS.X.price hr (fun s => rayC (pts s).1 ((pts s).2.1 / ((m : ℝ) + 1)))).rescale ((m : ℝ) + 1) (by positivity)
  have hscale_bdd : ∀ {r : ℕ} (hr : 1 < r) (pts : Fin r → S₀),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, (P_seq hr pts m).scale ≤ M := by
    intro r hr pts
    refine ⟨∑ s : Fin r, ((pts ⟨0, by omega⟩).2.1 + (pts s).2.1),
      Finset.sum_nonneg fun s _ => add_nonneg (pts _).2.2 (pts s).2.2, fun m => ?_⟩
    have hle := price_scale_le_sum_dist hr (P_seq hr pts m)
    refine le_trans hle (Finset.sum_le_sum fun s _ => ?_)
    have h1 := (price_basics.2.2.1 F hr (P_seq hr pts m)).2.2.2.2.2 ⟨0, by omega⟩ s 2 (by omega)
    have h2 := (price_basics.2.2.2.2.2.2.2.1 F hr
      (TS.X.price hr (fun j => rayC (pts j).1 ((pts j).2.1 / ((m : ℝ) + 1))))
      ((m : ℝ) + 1) (by positivity) (edgeObj F r ⟨0, by omega⟩ s 2)).2
    have h3 := (price_basics.2.2.1 F hr (TS.X.price hr (fun j => rayC (pts j).1 ((pts j).2.1 / ((m : ℝ) + 1))))).2.2.2.2.2 ⟨0, by omega⟩ s 2 (by omega)
    rw [TS.X.price_edge] at h3
    change (P_seq hr pts m).eval _ = ((m : ℝ) + 1) * _ at h2
    rw [h1, h3, Nat.cast_ofNat] at h2
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hd_eq : (P_seq hr pts m).dist ⟨0, by omega⟩ s =
        ((m : ℝ) + 1) * dist (rayC (pts ⟨0, by omega⟩).1 ((pts ⟨0, by omega⟩).2.1 / ((m : ℝ) + 1)))
          (rayC (pts s).1 ((pts s).2.1 / ((m : ℝ) + 1))) :=
      mul_right_cancel₀ hlog2 (by rw [mul_assoc]; exact h2)
    rw [hd_eq]
    have hbd := hdist_rayC_le (pts ⟨0, by omega⟩).1 (pts s).1
      ((pts ⟨0, by omega⟩).2.1 / ((m : ℝ) + 1)) ((pts s).2.1 / ((m : ℝ) + 1))
      (div_nonneg (pts _).2.2 (by positivity)) (div_nonneg (pts s).2.2 (by positivity))
    calc ((m : ℝ) + 1) * dist _ _ ≤ ((m : ℝ) + 1) * ((pts ⟨0, by omega⟩).2.1 / ((m : ℝ) + 1) + (pts s).2.1 / ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (pts ⟨0, by omega⟩).2.1 + (pts s).2.1 := by field_simp [ne_of_gt (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hex_lim : ∀ {r : ℕ} (hr : 1 < r) (pts : Fin r → S₀),
      ∃ P_lim : Price F r hr, ∀ T : MME.TensorObj F r, T.t ≠ 0 →
        Tendsto (fun m : ℕ => ((m : ℝ) + 1) * (TS.X.price hr (fun s => rayC (pts s).1 ((pts s).2.1 / ((m : ℝ) + 1)))).eval T)
          𝒰 (𝓝 (P_lim.eval T)) := fun {r} hr pts => by
    obtain ⟨M, hM_nn, hM_bd⟩ := hscale_bdd hr pts
    obtain ⟨P_lim, _, _, hPtend⟩ := price_basics.2.2.2.2.2.2.2.2 F hr 𝒰 (P_seq hr pts) M hM_nn hM_bd
    refine ⟨P_lim, fun T hT => ?_⟩
    have hfun : (fun m : ℕ => (P_seq hr pts m).eval T) =
        fun m : ℕ => ((m : ℝ) + 1) * (TS.X.price hr (fun s => rayC (pts s).1 ((pts s).2.1 / ((m : ℝ) + 1)))).eval T :=
      funext fun m => (price_basics.2.2.2.2.2.2.2.1 F hr
        (TS.X.price hr (fun s => rayC (pts s).1 ((pts s).2.1 / ((m : ℝ) + 1)))) ((m : ℝ) + 1) (by positivity) T).2
    rw [← hfun]; exact hPtend T hT
  let P_lim {r : ℕ} (hr : 1 < r) (pts : Fin r → S₀) : Price F r hr := (hex_lim hr pts).choose
  have hP_tend : ∀ {r : ℕ} (hr : 1 < r) (pts : Fin r → S₀) (T : MME.TensorObj F r), T.t ≠ 0 →
      Tendsto (fun m : ℕ => ((m : ℝ) + 1) * (TS.X.price hr (fun s => rayC (pts s).1 ((pts s).2.1 / ((m : ℝ) + 1)))).eval T)
        𝒰 (𝓝 ((P_lim hr pts).eval T)) := fun hr pts T hT => (hex_lim hr pts).choose_spec T hT
  have hP_compat : ∀ {d₁ d₂ : ℕ} (hd₁ : 1 < d₁) (hd₂ : 1 < d₂) (f : Fin d₁ → Fin d₂)
      (pts : Fin d₂ → S₀) (T : MME.TensorObj F d₁), T.t ≠ 0 →
      (P_lim hd₁ (pts ∘ f)).eval T = (P_lim hd₂ pts).eval (relabelObj F f T) := by
    intro d₁ d₂ hd₁ hd₂ f pts T hT
    have ht1 := hP_tend hd₁ (pts ∘ f) T hT
    have hrel_ne : (relabelObj F f T).t ≠ 0 := by
      obtain ⟨nT, cT, _, hT_iso⟩ := exists_coordTensor_iso T
      have hcT : (⟨nT, cT⟩ : CoordObj F d₁).NeZero := (coordTensor_ne_zero_iff nT cT).mp (by
        intro h0; apply hT; obtain ⟨g, hg⟩ := hT_iso.1; rw [h0, map_zero] at hg; exact hg.symm)
      intro h0; apply (coordTensor_ne_zero_iff _ _).mpr (CoordObj.relabel_neZero f hcT)
      obtain ⟨ψ, hψ⟩ := MME.TensorObj.Restrict.trans (coordTensor_relabel_iso f ⟨nT, cT⟩).2
        (LaurentCtx.relabelObj_map_restrict f hT_iso.2)
      rw [h0, map_zero] at hψ; exact hψ.symm
    have ht2 := hP_tend hd₂ pts (relabelObj F f T) hrel_ne
    have hfn : (fun m : ℕ => ((m : ℝ) + 1) * (TS.X.price hd₁ (fun s => rayC ((pts ∘ f) s).1 (((pts ∘ f) s).2.1 / ((m : ℝ) + 1)))).eval T) =
        fun m : ℕ => ((m : ℝ) + 1) * (TS.X.price hd₂ (fun s => rayC (pts s).1 ((pts s).2.1 / ((m : ℝ) + 1)))).eval (relabelObj F f T) :=
      funext fun m => by rw [← TS.X.price_relabel hd₁ hd₂ f _ T hT]; rfl
    rw [hfn] at ht1; exact tendsto_nhds_unique ht1 ht2
  obtain ⟨X_inf, ι_inf, hEmbed⟩ := hBusProp.2.2.2.2.1 S₀ (@P_lim) (@hP_compat)
  have htend : ∀ {r : ℕ} (hr : 1 < r) (pts : Fin r → S₀) (T : MME.TensorObj F r), T.t ≠ 0 →
      Tendsto (fun m : ℕ => ((m : ℝ) + 1) * (TS.X.price hr (fun s => rayC (pts s).1 ((pts s).2.1 / ((m : ℝ) + 1)))).eval T)
        𝒰 (𝓝 ((X_inf.price hr (ι_inf ∘ pts)).eval T)) := fun hr pts T hT => by
    rw [hEmbed hr pts T hT]; exact hP_tend hr pts T hT
  have hdist_tend : ∀ p q : S₀,
      Tendsto (fun m : ℕ => ((m : ℝ) + 1) * dist (rayC p.1 (p.2.1 / ((m : ℝ) + 1))) (rayC q.1 (q.2.1 / ((m : ℝ) + 1))))
        𝒰 (𝓝 (dist (ι_inf p) (ι_inf q))) := fun p q => by
    have h1 := (htend (by omega : 1 < 2) ![p, q] (edgeObj F 2 0 1 2) (edgeObj_t_ne_zero (0 : Fin 2) 1 (by omega))).div_const (Real.log 2)
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hfn : (fun m : ℕ => ((m : ℝ) + 1) * (TS.X.price (by omega : 1 < 2) (fun s => rayC ((![p, q] s).1) ((![p, q] s).2.1 / ((m : ℝ) + 1)))).eval (edgeObj F 2 0 1 2) / Real.log 2) =
        fun m : ℕ => ((m : ℝ) + 1) * dist (rayC p.1 (p.2.1 / ((m : ℝ) + 1))) (rayC q.1 (q.2.1 / ((m : ℝ) + 1))) := funext fun m => by
      rw [(price_basics.2.2.1 F (by omega) _).2.2.2.2.2 0 1 2 (by omega), TS.X.price_edge]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Nat.cast_ofNat, ← mul_assoc, mul_div_cancel_right₀ _ hlog2]
    have hlim : (X_inf.price (by omega : 1 < 2) (ι_inf ∘ ![p, q])).eval (edgeObj F 2 0 1 2) / Real.log 2 =
        dist (ι_inf p) (ι_inf q) := by
      rw [(price_basics.2.2.1 F (by omega) _).2.2.2.2.2 0 1 2 (by omega), X_inf.price_edge]
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Nat.cast_ofNat]; exact mul_div_cancel_right₀ _ hlog2
    rw [hfn, hlim] at h1; exact h1
  let O_inf : X_inf.carrier := ι_inf (0, ⟨0, le_refl 0⟩)
  let ray_inf (i : Fin 4) (r : ℝ) : X_inf.carrier := ι_inf (i, ⟨max r 0, le_max_right r 0⟩)
  have hray_at_nn : ∀ (i : Fin 4) (r : ℝ) (hr : 0 ≤ r), ray_inf i r = ι_inf (i, ⟨r, hr⟩) := fun i r hr => by
    dsimp only [ray_inf]; congr 1; exact Prod.ext rfl (Subtype.ext (max_eq_left hr))
  -- Check all hypotheses of `hProp4Star`
  have hray0 : ∀ i : Fin 4, ray_inf i 0 = O_inf := fun i => by
    rw [hray_at_nn i 0 (le_refl 0)]
    apply dist_eq_zero.mp
    have ht := hdist_tend (i, ⟨0, le_refl 0⟩) (0, ⟨0, le_refl 0⟩)
    have hzero : (fun m : ℕ => ((m : ℝ) + 1) * dist (rayC i (0 / ((m : ℝ) + 1))) (rayC 0 (0 / ((m : ℝ) + 1)))) = fun _ => 0 := funext fun m => by
      simp only [zero_div, min_eq_left zero_le_one, rayC]
      have hray0_eq : ∀ j : Fin 4, TS.ray0 j 0 = TS.O_pt := fun j => by
        rw [← Rat.cast_zero]
        refine (TS.ray0_rat hBusProp j (le_refl 0) zero_le_one).trans ?_
        dsimp only [O_pt]
        refine TS.Θ_eq_of_ge hBusProp _ _ 0 (by norm_num) ?_
        have hν0 : L.ν (uStar L j).1 = 0 := by fin_cases j <;> exact L.ν_varU _
        change (0 : WithTop ℚ) ≤ L.ν ((uStar L j).1 - 0)
        rw [sub_zero, hν0]
      rw [hray0_eq i, hray0_eq 0, dist_self, mul_zero]
    rw [hzero] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds
  have hdist_eq : ∀ (i : Fin 4) (a b : ℝ), 0 ≤ a → 0 ≤ b → dist (ray_inf i a) (ray_inf i b) = |a - b| := fun i a b ha hb => by
    rw [hray_at_nn i a ha, hray_at_nn i b hb]
    have ht := hdist_tend (i, ⟨a, ha⟩) (i, ⟨b, hb⟩)
    obtain ⟨M, hM⟩ := exists_nat_gt (max a b)
    have hev : ∀ᶠ (m : ℕ) in atTop,
        ((m : ℝ) + 1) * dist (rayC i (a / ((m : ℝ) + 1))) (rayC i (b / ((m : ℝ) + 1))) = |a - b| := by
      rw [Filter.eventually_atTop]; refine ⟨M, fun m hm => ?_⟩
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have ha_le : a / ((m : ℝ) + 1) ≤ 1 := (div_le_one hm1).mpr (by
        have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith [le_max_left a b])
      have hb_le : b / ((m : ℝ) + 1) ≤ 1 := (div_le_one hm1).mpr (by
        have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith [le_max_right a b])
      dsimp only [rayC]
      rw [min_eq_left ha_le, min_eq_left hb_le,
        TS.ray0_dist_eq hBusProp i (div_nonneg ha (le_of_lt hm1)) ha_le (div_nonneg hb (le_of_lt hm1)) hb_le,
        ← sub_div, abs_div, abs_of_pos hm1, mul_div_cancel₀ _ (ne_of_gt hm1)]
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (h𝒰 (hev.mono fun _ h => h.symm)))
  have hdistO : ∀ (i : Fin 4) (r : ℝ), 0 ≤ r → dist O_inf (ray_inf i r) = r := fun i r hr => by
    rw [← hray0 i, hdist_eq i 0 r (le_refl 0) hr, zero_sub, abs_neg, abs_of_nonneg hr]
  have hdist_ne : ∀ (i j : Fin 4) (a b : ℝ), i ≠ j → 0 ≤ a → 0 ≤ b → dist (ray_inf i a) (ray_inf j b) = a + b := fun i j a b hij ha hb => by
    rw [hray_at_nn i a ha, hray_at_nn j b hb]
    have ht := hdist_tend (i, ⟨a, ha⟩) (j, ⟨b, hb⟩)
    obtain ⟨M, hM⟩ := exists_nat_gt (max a b)
    have hev : ∀ᶠ (m : ℕ) in atTop,
        ((m : ℝ) + 1) * dist (rayC i (a / ((m : ℝ) + 1))) (rayC j (b / ((m : ℝ) + 1))) = a + b := by
      rw [Filter.eventually_atTop]; refine ⟨M, fun m hm => ?_⟩
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have ha_le : a / ((m : ℝ) + 1) ≤ 1 := (div_le_one hm1).mpr (by
        have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith [le_max_left a b])
      have hb_le : b / ((m : ℝ) + 1) ≤ 1 := (div_le_one hm1).mpr (by
        have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith [le_max_right a b])
      dsimp only [rayC]
      rw [min_eq_left ha_le, min_eq_left hb_le,
        TS.ray0_dist_ne hBusProp hij (div_nonneg ha (le_of_lt hm1)) ha_le (div_nonneg hb (le_of_lt hm1)) hb_le]
      field_simp [ne_of_gt hm1]
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (h𝒰 (hev.mono fun _ h => h.symm)))
  have hHomog : ∀ {d' : ℕ} (hd' : 1 < d') (idx : Fin d' → Fin 4) (r : Fin d' → ℝ),
      (∀ s, 0 ≤ r s) → ∀ lam : ℝ, 0 < lam → ∀ T : MME.TensorObj F d', T.t ≠ 0 →
        (X_inf.price hd' (fun s => ray_inf (idx s) (lam * r s))).eval T =
          lam * (X_inf.price hd' (fun s => ray_inf (idx s) (r s))).eval T :=
    fun hd' idx r hr lam hlam T hT =>
      TS.blowup_homog hBusProp X_inf ι_inf 𝒰 h𝒰 htend hd' idx r hr lam hlam T hT
  have hSymm : ∀ {d' : ℕ} (hd' : 1 < d') (σ : Equiv.Perm (Fin 4)) (idx : Fin d' → Fin 4) (r : Fin d' → ℝ),
      (∀ s, 0 ≤ r s) → ∀ T : MME.TensorObj F d', T.t ≠ 0 →
        (X_inf.price hd' (fun s => ray_inf (σ (idx s)) (r s))).eval T =
          (X_inf.price hd' (fun s => ray_inf (idx s) (r s))).eval T := by
    intro d' hd' σ idx r hr T hT
    let pts₁ : Fin d' → S₀ := fun s => (σ (idx s), ⟨r s, hr s⟩)
    let pts₂ : Fin d' → S₀ := fun s => (idx s, ⟨r s, hr s⟩)
    have hfun1 : (fun s => ray_inf (σ (idx s)) (r s)) = ι_inf ∘ pts₁ := funext fun s => hray_at_nn _ (r s) (hr s)
    have hfun2 : (fun s => ray_inf (idx s) (r s)) = ι_inf ∘ pts₂ := funext fun s => hray_at_nn _ (r s) (hr s)
    rw [hfun1, hfun2]
    have ht1 := htend hd' pts₁ T hT
    have ht2 := htend hd' pts₂ T hT
    have heq_fn : (fun m : ℕ => ((m : ℝ) + 1) * (TS.X.price hd' (fun s => rayC (pts₁ s).1 ((pts₁ s).2.1 / ((m : ℝ) + 1)))).eval T) =
        fun m : ℕ => ((m : ℝ) + 1) * (TS.X.price hd' (fun s => rayC (pts₂ s).1 ((pts₂ s).2.1 / ((m : ℝ) + 1)))).eval T :=
      funext fun m => by
        congr 1
        exact TS.ray0_symm hBusProp hd' σ idx (fun s => min (r s / ((m : ℝ) + 1)) 1)
          (fun s => ⟨le_min (div_nonneg (hr s) (by positivity)) zero_le_one, min_le_right _ 1⟩) T hT
    rw [heq_fn] at ht1; exact tendsto_nhds_unique ht1 ht2
  have hTight : (X_inf.price (by omega : 1 < 4) (fun i : Fin 4 => ray_inf i 1)).scale ≤ 3 := by
    let pts : Fin 4 → S₀ := fun i => (i, ⟨1, zero_le_one⟩)
    have hfun : (fun i : Fin 4 => ray_inf i 1) = ι_inf ∘ pts := funext fun i => hray_at_nn i 1 zero_le_one
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ht1 := htend (by omega : 1 < 4) pts (MME.TensorObj.diagObj F 4 2)
      (diagObj_t_ne_zero (K := F) (d := 4) (q := 2) (by omega) (by omega))
    rw [← hfun, (price_basics.1 F (by omega : 1 < 4) _).2.2.2.2.2.1 2 (by omega), Nat.cast_ofNat] at ht1
    have ht2 : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * (TS.X.price (by omega : 1 < 4) (fun s => rayC (pts s).1 ((pts s).2.1 / ((m : ℝ) + 1)))).eval (MME.TensorObj.diagObj F 4 2))
        atTop (𝓝 (2 * δ * Real.log 2)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨lam, hlam0, hlam1, hlam_lt⟩ := hδ_lim (ε / (2 * Real.log 2)) (by positivity)
      have hlam_r : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam0
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / (lam : ℝ))
      refine ⟨M, fun m hm => ?_⟩
      let qm : ℚ := 1 / ((m : ℚ) + 1)
      have hqm0 : 0 < qm := by dsimp only [qm]; positivity
      have hqm1 : qm ≤ 1 := by
        dsimp only [qm]; rw [div_le_one (by positivity : (0 : ℚ) < (m : ℚ) + 1)]
        exact_mod_cast (by omega : 1 ≤ m + 1)
      have hqm_le_lam : qm ≤ lam := by
        have h1 : (qm : ℝ) < (lam : ℝ) := by
          dsimp only [qm]; push_cast
          have hlt : 1 / (lam : ℝ) < (m : ℝ) + 1 := by
            have hMm : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith
          exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr (by linarith [(div_lt_iff₀ hlam_r).mp hlt])
        exact_mod_cast le_of_lt h1
      have hqm_r : (qm : ℝ) = 1 / ((m : ℝ) + 1) := by dsimp only [qm]; push_cast; rfl
      have hray_eq : (fun s : Fin 4 => rayC (pts s).1 ((pts s).2.1 / ((m : ℝ) + 1))) =
          fun s : Fin 4 => TS.Θ (uStar L s) qm hqm1 := funext fun s => by
        dsimp only [rayC, pts]
        rw [← hqm_r, min_eq_left (by exact_mod_cast hqm1), TS.ray0_rat hBusProp s (le_of_lt hqm0) hqm1]
      rw [hray_eq, (price_basics.1 F (by omega : 1 < 4) _).2.2.2.2.2.1 2 (by omega), Nat.cast_ofNat]
      have heq_m : ((m : ℝ) + 1) * (TS.δ₄ qm hqm1 * Real.log 2) =
          2 * (TS.δ₄ qm hqm1 / (2 * (qm : ℝ))) * Real.log 2 := by
        rw [hqm_r]; field_simp [ne_of_gt (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      change dist (((m : ℝ) + 1) * (TS.δ₄ qm hqm1 * Real.log 2)) (2 * δ * Real.log 2) < ε
      rw [heq_m, Real.dist_eq]
      have hlo := hδ_le qm hqm0 hqm1
      have hhi := hlam_lt qm hqm0 hqm1 hqm_le_lam
      rw [abs_of_nonneg (by nlinarith)]
      have hdiff : (TS.δ₄ qm hqm1 / (2 * (qm : ℝ)) - δ) * (2 * Real.log 2) < ε := by
        have := mul_lt_mul_of_pos_right (show TS.δ₄ qm hqm1 / (2 * (qm : ℝ)) - δ < ε / (2 * Real.log 2) by linarith) (by positivity : 0 < 2 * Real.log 2)
        rwa [div_mul_cancel₀ _ (ne_of_gt (by positivity : 0 < 2 * Real.log 2))] at this
      linarith
    have heq_sc := tendsto_nhds_unique ht1 (ht2.mono_left h𝒰)
    have hsc_eq : (X_inf.price (by omega : 1 < 4) (fun i : Fin 4 => ray_inf i 1)).scale = 2 * δ :=
      mul_right_cancel₀ (ne_of_gt hlog2) heq_sc
    linarith
  have hCoupled : ∀ {d' m : ℕ} (hd' : 1 < d') (_hm : 1 < m) (x : Fin d' → X_inf.carrier)
      (a b z : Fin m → Fin d') (t : Fin m → ℝ),
      (∀ r, 0 ≤ t r ∧ t r ≤ 1) →
      (∀ r, dist (x (a r)) (x (z r)) = t r * dist (x (a r)) (x (b r)) ∧
            dist (x (z r)) (x (b r)) = (1 - t r) * dist (x (a r)) (x (b r))) →
      ∀ (μ : (Fin m → Bool) → ℝ), (∀ v, 0 ≤ μ v) → (∑ v, μ v = 1) →
        (∀ r, (∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => v r = true), μ v) = t r) →
        ∀ (T : MME.TensorObj F m), T.t ≠ 0 →
          (X_inf.price hd' x).eval (relabelObj F z T) ≤
            ∑ v : Fin m → Bool, μ v * (X_inf.price hd' x).eval (relabelObj F (fun r => if v r then b r else a r) T) :=
    fun {d' m} hd' _ x a b z t ht hseg μ hμ_nn hμ_sum hμ_marg T hT =>
      hBusProp.2.2.1 hd' (X_inf.price hd' x) a b z t μ ht
        (fun r => by simp only [X_inf.price_edge]; exact hseg r) hμ_nn hμ_sum hμ_marg T hT
  have hprop := hProp4Star X_inf hCoupled O_inf ray_inf hray0 hdistO hdist_ne hdist_eq hHomog hSymm hTight
  linarith [hprop.2]

end TreeSpace


end SimpleOmega94.FrozenTreeBlowup

open SimpleOmega94 in
theorem solution :
    ∀ (F : Type) [Field F] [Infinite F]
      (_hOmega : MME.matMulExp F < (9 : ℝ) / 4),
      let E := FractionRing (MvPolynomial (Option ℕ) F)
      let R := AddMonoidAlgebra E ℚ
      let K := FractionRing R
      let tPow (q : ℚ) : K := algebraMap R K (AddMonoidAlgebra.single q (1 : E))
      let varU (u : Option ℕ) : K :=
        algebraMap E K (algebraMap (MvPolynomial (Option ℕ) F) E (MvPolynomial.X u))
      let uVar (n : ℕ) : K := varU (some n)
      ∀ (ν : K → WithTop ℚ)
        (_hν : ν 0 = ⊤ ∧
          (∀ x : K, ν x = ⊤ ↔ x = 0) ∧
          (∀ a : R, ν (algebraMap R K a) = a.coeff.support.min) ∧
          (∀ x y : K, ν (x * y) = ν x + ν y) ∧
          (∀ x y : K, min (ν x) (ν y) ≤ ν (x + y)) ∧
          (∀ x : K, ν (-x) = ν x) ∧
          (∀ q : ℚ, ν (tPow q) = ↑q) ∧
          (∀ e : E, e ≠ 0 → ν (algebraMap E K e) = 0) ∧
          (∀ u : Option ℕ, ν (varU u) = 0))
        (σ_K : Equiv.Perm (Option ℕ) → (K ≃+* K))
        (_hσ : (∀ π : Equiv.Perm (Option ℕ), ∀ a : F, σ_K π (algebraMap F K a) = algebraMap F K a) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ q : ℚ, σ_K π (tPow q) = tPow q) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ u : Option ℕ, σ_K π (varU u) = varU (π u)) ∧
          (∀ π : Equiv.Perm (Option ℕ), ∀ x : K, ν (σ_K π x) = ν x) ∧
          (σ_K 1 = RingEquiv.refl K) ∧
          (∀ π₁ π₂ : Equiv.Perm (Option ℕ), ∀ x : K, σ_K (π₁ * π₂) x = σ_K π₁ (σ_K π₂ x)) ∧
          (∀ x : K, ∃ S : Finset (Option ℕ),
            ∀ π : Equiv.Perm (Option ℕ), (∀ v ∈ S, π v = v) → σ_K π x = x))
        (_hBusProp :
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
              (∀ i j : Fin d, dist (ι i) (ι j) = P.dist i j)))
        (_hProp4Star :
          ∀ (X : SpectralSpace F),
            (∀ {d m : ℕ} (hd : 1 < d), 1 < m → ∀ (x : Fin d → X.carrier)
                (a b z : Fin m → Fin d) (t : Fin m → ℝ),
              (∀ r, 0 ≤ t r ∧ t r ≤ 1) →
              (∀ r, dist (x (a r)) (x (z r)) = t r * dist (x (a r)) (x (b r)) ∧
                    dist (x (z r)) (x (b r)) = (1 - t r) * dist (x (a r)) (x (b r))) →
              ∀ (μ : (Fin m → Bool) → ℝ),
                (∀ v, 0 ≤ μ v) → (∑ v, μ v = 1) →
                (∀ r, (∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => v r = true), μ v) = t r) →
                ∀ (T : MME.TensorObj F m), T.t ≠ 0 →
                  (X.price hd x).eval (relabelObj F z T) ≤
                    ∑ v : Fin m → Bool, μ v *
                      (X.price hd x).eval (relabelObj F (fun r => if v r then b r else a r) T)) →
            ∀ (O : X.carrier) (ray : Fin 4 → ℝ → X.carrier),
            (∀ i : Fin 4, ray i 0 = O) →
            (∀ (i : Fin 4) (r : ℝ), 0 ≤ r → dist O (ray i r) = r) →
            (∀ (i j : Fin 4) (a b : ℝ), i ≠ j → 0 ≤ a → 0 ≤ b →
              dist (ray i a) (ray j b) = a + b) →
            (∀ (i : Fin 4) (a b : ℝ), 0 ≤ a → 0 ≤ b →
              dist (ray i a) (ray i b) = |a - b|) →
            (∀ {d : ℕ} (hd : 1 < d) (idx : Fin d → Fin 4) (r : Fin d → ℝ),
              (∀ s, 0 ≤ r s) → ∀ lam : ℝ, 0 < lam → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
                (X.price hd (fun s => ray (idx s) (lam * r s))).eval T =
                  lam * (X.price hd (fun s => ray (idx s) (r s))).eval T) →
            (∀ {d : ℕ} (hd : 1 < d) (σ : Equiv.Perm (Fin 4))
              (idx : Fin d → Fin 4) (r : Fin d → ℝ),
              (∀ s, 0 ≤ r s) → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
                (X.price hd (fun s => ray (σ (idx s)) (r s))).eval T =
                  (X.price hd (fun s => ray (idx s) (r s))).eval T) →
            (X.price (by omega : 1 < 4) (fun i : Fin 4 => ray i 1)).scale ≤ 3 →
            (X.price (by omega : 1 < 3) (fun i : Fin 3 => ray i.castSucc 1)).scale = (8 : ℝ) / 3 ∧
              (9 : ℝ) / 4 ≤ MME.matMulExp F),
        let K0 : Set K :=
          { x | ∃ S : Finset ℕ, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S, π (some n) = some n) → σ_K π x = x }
        let O0 : Set K := { x | x ∈ K0 ∧ (0 : WithTop ℚ) ≤ ν x }
        ∀ (X : SpectralSpace F) (Λ : { z : K // z ∈ K0 } → X.carrier),
          (∀ (w : { z : K // z ∈ K0 }) {r : ℕ} (hr : 1 < r)
              (zs : Fin r → { z : K // z ∈ K0 }) (hz_add : ∀ i, (zs i).1 + w.1 ∈ K0)
              (T : MME.TensorObj F r), T.t ≠ 0 →
            (X.price hr (fun i => Λ ⟨(zs i).1 + w.1, hz_add i⟩)).eval T =
              (X.price hr (Λ ∘ zs)).eval T) →
          (∀ (π : Equiv.Perm ℕ) {r : ℕ} (hr : 1 < r)
              (zs : Fin r → { z : K // z ∈ K0 }) (hz_perm : ∀ i, σ_K (Equiv.optionCongr π) (zs i).1 ∈ K0)
              (T : MME.TensorObj F r), T.t ≠ 0 →
            (X.price hr (fun i => Λ ⟨σ_K (Equiv.optionCongr π) (zs i).1, hz_perm i⟩)).eval T =
              (X.price hr (Λ ∘ zs)).eval T) →
          (∀ (h0K : (0 : K) ∈ K0) (q : ℚ) (u : ℕ) (hqu : tPow q * uVar u ∈ K0),
            dist (Λ ⟨0, h0K⟩) (Λ ⟨tPow q * uVar u, hqu⟩) = 2 * max 0 (1 - (q : ℝ))) →
          (∀ (z₁ z₂ : { z : K // z ∈ K0 }) (q : ℚ), (q : WithTop ℚ) ≤ ν (z₁.1 - z₂.1) →
            dist (Λ z₁) (Λ z₂) ≤ 2 * max 0 (1 - (q : ℝ))) →
          (∀ {r : ℕ} (hr : 1 < r) (T : MME.TensorObj F r), T.t ≠ 0 →
            ∀ (a b_dir : Fin r → K) (S_var : Finset ℕ) (r_inf : ℚ),
              (∀ i, a i ∈ K0 ∧ b_dir i ∈ K0) →
              (∀ i, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) →
                σ_K π (a i) = a i ∧ σ_K π (b_dir i) = b_dir i) →
              0 < r_inf →
              ∀ (u : ℕ), u ∉ S_var →
              let evalΛ (c : K) (hc : ∀ i, a i + b_dir i * c ∈ K0) : ℝ :=
                (X.price hr (fun i => Λ ⟨a i + b_dir i * c, hc i⟩)).eval T
              ∀ (hu_K : ∀ i, a i + b_dir i * uVar u ∈ K0)
                (hinf_K : ∀ i, a i + b_dir i * (tPow (-r_inf) * uVar u) ∈ K0),
                (∀ c : K, c ∈ O0 → ∀ hc_K : ∀ i, a i + b_dir i * c ∈ K0,
                  evalΛ c hc_K ≤ evalΛ (uVar u) hu_K) ∧
                evalΛ (uVar u) hu_K ≤ evalΛ (tPow (-r_inf) * uVar u) hinf_K ∧
                (∀ (k : ℕ) (c : Fin k → K) (r_j : Fin k → ℚ),
                  (∀ j, c j ∈ O0) →
                  (∀ j, ∀ π : Equiv.Perm (Option ℕ), (∀ n ∈ S_var, π (some n) = some n) → σ_K π (c j) = c j) →
                  (∀ i j, i ≠ j → ν (c i - c j) = 0) →
                  (∀ j, 0 < r_j j) →
                  ∀ hc_j : ∀ j i, a i + b_dir i * (c j + tPow (r_j j) * uVar u) ∈ K0,
                    ∑ j : Fin k, (evalΛ (uVar u) hu_K - evalΛ (c j + tPow (r_j j) * uVar u) (hc_j j)) / (r_j j : ℝ) ≤
                      (evalΛ (tPow (-r_inf) * uVar u) hinf_K - evalΛ (uVar u) hu_K) / (r_inf : ℝ))) →
          False := by

  intro F _ _ hOmega E R K tPow varU uVar ν hν σ_K hσ hBusProp hProp4Star K0 O0 X Λ hshift hperm hdist_uVar hdist_le hstar
  let L : SimpleOmega94.FrozenTreeBlowup.LaurentCtx F := {
    ν := ν, σ_K := σ_K
    ν_zero := hν.1, ν_eq_top := hν.2.1, ν_R := hν.2.2.1, ν_mul := hν.2.2.2.1
    ν_add := hν.2.2.2.2.1, ν_neg := hν.2.2.2.2.2.1, ν_tPow := hν.2.2.2.2.2.2.1
    ν_E := hν.2.2.2.2.2.2.2.1, ν_varU := hν.2.2.2.2.2.2.2.2
    σ_F := hσ.1, σ_tPow := hσ.2.1, σ_varU := hσ.2.2.1, σ_ν := hσ.2.2.2.1
    σ_one := hσ.2.2.2.2.1, σ_mul := hσ.2.2.2.2.2.1, σ_fin_supp := hσ.2.2.2.2.2.2 }
  let TS : SimpleOmega94.FrozenTreeBlowup.TreeSpace L := {
    X := X, Λ := Λ
    hshift := fun w _ hr zs T hT => hshift w hr zs (fun i => L.K0_add (zs i).2 w.2) T hT
    hperm := fun π _ hr zs T hT => hperm π hr zs (fun i => L.K0_perm π (zs i).2) T hT
    hdist_uVar := fun q u => hdist_uVar L.K0_zero q u (L.K0_mul (L.K0_tPow q) (L.K0_uVar u))
    hdist_le := hdist_le
    hstar := fun hr T hT a b_dir S_var r_inf hab hfix hr_inf u hu => by
      have hst := hstar hr T hT a b_dir S_var r_inf hab hfix hr_inf u hu
        (fun i => L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_uVar u)))
        (fun i => L.K0_add (hab i).1 (L.K0_mul (hab i).2 (L.K0_mul (L.K0_tPow (-r_inf)) (L.K0_uVar u))))
      refine ⟨fun c hcO => hst.1 c hcO (fun i => L.K0_add (hab i).1 (L.K0_mul (hab i).2 hcO.1)), hst.2.1, ?_⟩
      intro k c r_j hc_O hc_fix hdiff hr_j
      exact hst.2.2 k c r_j hc_O hc_fix hdiff hr_j
        (fun j i => L.K0_add (hab i).1 (L.K0_mul (hab i).2
          (L.K0_add (hc_O j).1 (L.K0_mul (L.K0_tPow (r_j j)) (L.K0_uVar u))))) }
  exact TS.blowup_contradiction hOmega hBusProp hProp4Star
