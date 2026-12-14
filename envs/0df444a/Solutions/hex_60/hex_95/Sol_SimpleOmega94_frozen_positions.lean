-- Prove2me | solution 1 for SimpleOmega94.frozen_positions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T19:07:00.011049+00:00
-- url     : https://prove2.me/submissions/0733b250-b873-4e96-940b-8c1c6cd94319

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Definitions.hex_f6.hex_7f.Def_mme_omega
import Theorems.hex_72.hex_84.Thm_SimpleOmega94_price_basics
import Theorems.hex_03.hex_d2.Thm_SimpleOmega94_price_extension_amalgamation
import Theorems.hex_66.hex_9b.Thm_SimpleOmega94_laurent_lift_and_star
import Theorems.hex_1c.hex_5d.Thm_SimpleOmega94_frozen_valued_ext
import Theorems.hex_6f.hex_72.Thm_SimpleOmega94_frozen_pinning_core
import Theorems.hex_3b.hex_f9.Thm_SimpleOmega94_frozen_pinning_sites
import Theorems.hex_34.hex_83.Thm_SimpleOmega94_frozen_tree_zoom
import Theorems.hex_7a.hex_7c.Thm_SimpleOmega94_frozen_tree_blowup
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Rat.Defs
import Mathlib.Order.WithBot
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Filter.Ultrafilter.Basic

set_option autoImplicit false

open PiTensorProduct TensorProduct BigOperators Filter Topology
open scoped Classical

namespace SimpleOmega94.FrozenPositions

/-! ## Minimal Tensor / Coordinate / Valued-Price Preliminaries for Step 3 -/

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

private lemma kron_t_ne_zero {K : Type} [Field K] {d : ℕ} (hd : 1 < d)
    {X Y : MME.TensorObj K d} (hX : X.t ≠ 0) (hY : Y.t ≠ 0) :
    (MME.TensorObj.kron X Y).t ≠ 0 := by
  rw [← toQ_ne_zero_iff hd, ← MME.TensorQ.toQ_mul]
  let _ := (MME.TensorQ.tensorStrassen K d hd).toNoZeroDivisors
  exact mul_ne_zero ((toQ_ne_zero_iff hd X).mpr hX) ((toQ_ne_zero_iff hd Y).mpr hY)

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

private structure CoordObj (K : Type) (d : ℕ) where
  dims : Fin d → ℕ
  entry : (∀ s : Fin d, Fin (dims s)) → K

namespace CoordObj

variable {K : Type} {d : ℕ}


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

private lemma oIso_diag_add [CommSemiring K] {O : Set K}
    (h0 : (0 : K) ∈ O) (h1 : (1 : K) ∈ O) (hd : 0 < d) (q₁ q₂ : ℕ) :
    OIso O (diag (K := K) (d := d) (q₁ + q₂)) (add (diag q₁) (diag q₂)) := by
  refine oIso_of_modeEquivs h0 h1 (fun _ => Equiv.refl _) ?_
  intro idx
  change diagCoord (q₁ + q₂) idx = addCoord (diagCoord q₁) (diagCoord q₂) idx
  dsimp only [diagCoord, addCoord]
  by_cases h : ∀ s t : Fin d, idx s = idx t
  · rw [if_pos h]
    by_cases hlt : (idx ⟨0, hd⟩).1 < q₁
    · have h1' : ∀ s, (idx s).1 < q₁ := fun s => by rw [h s ⟨0, hd⟩]; exact hlt
      rw [dif_pos h1']
      exact (if_pos (fun s t => Fin.ext (by dsimp only []; exact congrArg Fin.val (h s t)))).symm
    · have h1' : ¬ ∀ s, (idx s).1 < q₁ := fun hall => hlt (hall ⟨0, hd⟩)
      have h2' : ∀ s, q₁ ≤ (idx s).1 := fun s => by rw [h s ⟨0, hd⟩]; omega
      rw [dif_neg h1', dif_pos h2']
      exact (if_pos (fun s t => Fin.ext (by dsimp only []; rw [congrArg Fin.val (h s t)]))).symm
  · rw [if_neg h]
    by_cases h1' : ∀ s, (idx s).1 < q₁
    · rw [dif_pos h1']
      symm; rw [if_neg]; intro hall; apply h; intro s t
      have hv := congrArg Fin.val (hall s t)
      exact Fin.ext (by simpa using hv)
    · by_cases h2' : ∀ s, q₁ ≤ (idx s).1
      · rw [dif_neg h1', dif_pos h2']
        symm; rw [if_neg]; intro hall; apply h; intro s t
        have hval := congrArg Fin.val (hall s t)
        have hs := h2' s; have ht := h2' t
        exact Fin.ext (by dsimp only [] at hval; omega)
      · rw [dif_neg h1', dif_neg h2']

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

@[reducible] private def bigAddSucc {K : Type} [Zero K] {d : ℕ} :
    ∀ {t : ℕ}, (Fin (t + 1) → CoordObj K d) → CoordObj K d
  | 0, A => A 0
  | _ + 1, A => add (bigAddSucc (fun i => A i.castSucc)) (A (Fin.last _))

/-- Finite Kronecker fold `1 ⊗ A 0 ⊗ ⋯ ⊗ A (q - 1)` of `CoordObj`s. -/
@[reducible] private def kronFold {K : Type} [CommSemiring K] {d : ℕ} (q : ℕ)
    (A : Fin q → CoordObj K d) : CoordObj K d :=
  Fin.foldl q (fun acc r => kron acc (A r)) one

end CoordObj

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

/-- After rescaling by `tPow (-νMin X)`, `X` has all entries in `O` and a unit entry,
so `one ≤_O tPow (-νMin X) • X ≤_O diag (∏ dims)`. -/
private lemma normalized_sandwiched {d : ℕ} (hd : 0 < d) {X : CoordObj K d} (hX : X.NeZero) :
    let X' := CoordObj.smul (V.tPow (-V.νMin hX)) X
    (∀ idx, X'.entry idx ∈ V.O) ∧
    CoordObj.ORestrict V.O CoordObj.one X' ∧
    CoordObj.ORestrict V.O X' (CoordObj.diag (∏ s : Fin d, X.dims s)) := by
  intro X'
  have hO : ∀ idx, X'.entry idx ∈ V.O := fun idx => by
    change (0 : WithTop ℚ) ≤ V.ν (V.tPow (-V.νMin hX) * X.entry idx)
    rw [V.ν_mul, V.ν_tPow]
    have hle := V.νMin_le hX idx
    cases h : V.ν (X.entry idx) with
    | top => simp
    | coe r =>
      rw [h] at hle
      have hqr : V.νMin hX ≤ r := WithTop.coe_le_coe.mp hle
      rw [← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by linarith)
  obtain ⟨idx₀, hidx₀⟩ := V.νMin_attained hX
  have hν0 : V.ν (X'.entry idx₀) = 0 := by
    change V.ν (V.tPow (-V.νMin hX) * X.entry idx₀) = 0
    rw [V.ν_mul, V.ν_tPow, hidx₀, ← WithTop.coe_add, neg_add_cancel]; rfl
  obtain ⟨hne, hinvO⟩ := V.inv_mem_O_of_ν_zero hν0
  refine ⟨hO, CoordObj.oRestrict_one_of_unit V.zero_mem_O V.one_mem_O hd hinvO (mul_inv_cancel₀ hne),
    CoordObj.oRestrict_le_diag_of_O V.zero_mem_O V.one_mem_O hd hO⟩

end VField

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

private lemma val_bounds (P : ValuedPrice V D d) (hd : 0 < d)
    {X : CoordObj K d} (hX : X.NeZero) :
    -(V.νMin hX : ℝ) ≤ P.val X ∧
      P.val X ≤ -(V.νMin hX : ℝ) + D * ∑ s : Fin d, Real.log (X.dims s : ℝ) := by
  obtain ⟨_, h1, h2⟩ := V.normalized_sandwiched hd hX
  let q := V.νMin hX
  have hX'_ne : (CoordObj.smul (V.tPow (-q)) X).NeZero := by
    obtain ⟨idx, hidx⟩ := hX
    have ht_ne : V.tPow (-q) ≠ 0 := fun h => by
      have := V.ν_tPow (-q); rw [h, V.ν_zero] at this; exact WithTop.top_ne_coe this
    exact ⟨idx, mul_ne_zero ht_ne hidx⟩
  have hval' : P.val (CoordObj.smul (V.tPow (-q)) X) = P.val X + (q : ℝ) := by
    rw [P.smul_val (V.tPow (-q)) (-q) (V.ν_tPow (-q)) hX]; push_cast; ring
  have hlow : 0 ≤ P.val (CoordObj.smul (V.tPow (-q)) X) := by
    rw [← P.val_one]
    exact P.mono ⟨fun _ => 0, one_ne_zero⟩ h1
  have hN_pos : 0 < ∏ s : Fin d, X.dims s := by
    obtain ⟨idx, _⟩ := hX
    exact Finset.prod_pos fun s _ => Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ idx s)
  have hhigh : P.val (CoordObj.smul (V.tPow (-q)) X) ≤
      D * Real.log ((∏ s : Fin d, X.dims s : ℕ) : ℝ) := by
    rw [← P.diag_val (∏ s : Fin d, X.dims s) hN_pos]
    exact P.mono hX'_ne h2
  have hlog : Real.log ((∏ s : Fin d, X.dims s : ℕ) : ℝ) = ∑ s : Fin d, Real.log (X.dims s : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro s _
    obtain ⟨idx, _⟩ := hX
    exact Nat.cast_ne_zero.mpr (fun h0 => Fin.elim0 (h0 ▸ idx s))
  rw [hlog] at hhigh
  constructor <;> linarith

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


private noncomputable def betaVal {m : ℕ} (P : ValuedPrice V D d) (X : CoordObj K (d + m)) : ℝ :=
  sSup { r : ℝ | ∃ (n : ℕ) (_ : 0 < n)
    (ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n) → K),
    (∀ j i, ξ j i ∈ V.O) ∧ (CoordObj.close (CoordObj.kronPow X n) ξ).NeZero ∧
    r = P.val (CoordObj.close (CoordObj.kronPow X n) ξ) / (n : ℝ) }

private lemma diag_neZero {q : ℕ} (hq : 0 < q) : (CoordObj.diag (K := K) (d := d) q).NeZero :=
  ⟨fun _ => ⟨0, hq⟩, by simp [CoordObj.diag, CoordObj.diagCoord]⟩

private lemma val_close_kronPow_le (P : ValuedPrice V D d) (_hD : 0 < D) (hd : 0 < d) {m : ℕ}
    {X : CoordObj K (d + m)} (hX : X.NeZero) {n : ℕ} (hn : 0 < n)
    (ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n) → K) (hξO : ∀ j i, ξ j i ∈ V.O)
    (hcl_ne : (CoordObj.close (CoordObj.kronPow X n) ξ).NeZero) :
    P.val (CoordObj.close (CoordObj.kronPow X n) ξ) / (n : ℝ) ≤
      -(V.νMin hX : ℝ) + D * ∑ i : Fin d, Real.log (X.dims (Fin.castAdd m i) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let q := V.νMin hX
  have hpow_ν : ∀ (k : ℕ) (idx : ∀ s : Fin (d + m), Fin (X.dims s ^ k)),
      ((k * q : ℚ) : WithTop ℚ) ≤ V.ν ((CoordObj.kronPow X k).entry idx) := by
    intro k; induction k with
    | zero =>
      intro idx
      change _ ≤ V.ν (1 : K)
      rw [V.ν_one]; simp
    | succ k ih =>
      intro idx
      change _ ≤ V.ν ((CoordObj.kronPow X k).entry _ * X.entry _)
      rw [V.ν_mul]
      have h1 := ih (fun s => (finProdFinEquiv.symm (idx s)).1)
      have h2 := V.νMin_le hX (fun s => (finProdFinEquiv.symm (idx s)).2)
      have hsum := add_le_add h1 h2
      rw [← WithTop.coe_add] at hsum
      have hqeq : ((k + 1 : ℕ) : ℚ) * q = (k : ℚ) * q + q := by push_cast; ring
      rwa [hqeq]
  have hcl_ν : ∀ idx_d, (((n : ℚ) * q : ℚ) : WithTop ℚ) ≤
      V.ν ((CoordObj.close (CoordObj.kronPow X n) ξ).entry idx_d) := by
    intro idx_d
    change _ ≤ V.ν (∑ idx_m : (∀ r : Fin m, Fin (X.dims (Fin.natAdd d r) ^ n)),
      (CoordObj.kronPow X n).entry (Fin.addCases (motive := fun s => Fin (X.dims s ^ n)) idx_d idx_m) *
        ∏ r, ξ r (idx_m r))
    have hsum_ge : ∀ {ι : Type} (t : Finset ι) (g : ι → K) (b : WithTop ℚ),
        (∀ i ∈ t, b ≤ V.ν (g i)) → b ≤ V.ν (∑ i ∈ t, g i) := by
      intro ι t g b hg
      induction t using Finset.induction_on with
      | empty => simp [V.ν_zero]
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        exact le_trans (le_min (hg a (Finset.mem_insert_self _ _))
          (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))) (V.ν_add _ _)
    refine hsum_ge Finset.univ _ _ fun idx_m _ => ?_
    rw [V.ν_mul]
    have hprod_O : (0 : WithTop ℚ) ≤ V.ν (∏ r : Fin m, ξ r (idx_m r)) := by
      have hprodO : ∀ {ι : Type} (t : Finset ι) (g : ι → K),
          (∀ i ∈ t, g i ∈ V.O) → (∏ i ∈ t, g i) ∈ V.O := by
        intro ι t g hg
        induction t using Finset.induction_on with
        | empty => simpa using V.one_mem_O
        | insert a t ha ih =>
          rw [Finset.prod_insert ha]
          exact V.mul_mem_O (hg a (Finset.mem_insert_self _ _))
            (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
      exact hprodO Finset.univ (fun r => ξ r (idx_m r)) (fun r _ => hξO r _)
    have h1 := hpow_ν n (Fin.addCases (motive := fun s => Fin (X.dims s ^ n)) idx_d idx_m)
    simpa only [add_zero] using add_le_add h1 hprod_O
  have hmin_ge : (n : ℚ) * q ≤ V.νMin hcl_ne := by
    obtain ⟨idx₀, hidx₀⟩ := V.νMin_attained hcl_ne
    have h := hcl_ν idx₀
    rw [hidx₀] at h
    exact WithTop.coe_le_coe.mp h
  have hbd := (P.val_bounds hd hcl_ne).2
  have hlog_eq : ∑ i : Fin d, Real.log ((CoordObj.close (CoordObj.kronPow X n) ξ).dims i : ℝ) =
      (n : ℝ) * ∑ i : Fin d, Real.log (X.dims (Fin.castAdd m i) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change Real.log ((X.dims (Fin.castAdd m i) ^ n : ℕ) : ℝ) = _
    rw [Nat.cast_pow, Real.log_pow]
  rw [hlog_eq] at hbd
  have hmin_r : (n : ℝ) * (q : ℝ) ≤ (V.νMin hcl_ne : ℝ) := by exact_mod_cast hmin_ge
  rw [div_le_iff₀ hn_pos]
  nlinarith

private lemma betaVal_set_bddAbove (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d) {m : ℕ}
    {X : CoordObj K (d + m)} (hX : X.NeZero) :
    BddAbove { r : ℝ | ∃ (n : ℕ) (_ : 0 < n)
      (ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n) → K),
      (∀ j i, ξ j i ∈ V.O) ∧ (CoordObj.close (CoordObj.kronPow X n) ξ).NeZero ∧
      r = P.val (CoordObj.close (CoordObj.kronPow X n) ξ) / (n : ℝ) } :=
  ⟨-(V.νMin hX : ℝ) + D * ∑ i : Fin d, Real.log (X.dims (Fin.castAdd m i) : ℝ), by
    rintro r ⟨n, hn, ξ, hξO, hcl_ne, rfl⟩
    exact P.val_close_kronPow_le hD hd hX hn ξ hξO hcl_ne⟩

private lemma le_betaVal (P : ValuedPrice V D d) (hD : 0 < D) (hd : 0 < d) {m : ℕ}
    {X : CoordObj K (d + m)} (hX : X.NeZero) {n : ℕ} (hn : 0 < n)
    (ξ : ∀ j : Fin m, Fin (X.dims (Fin.natAdd d j) ^ n) → K) (hξO : ∀ j i, ξ j i ∈ V.O)
    (hcl_ne : (CoordObj.close (CoordObj.kronPow X n) ξ).NeZero) :
    P.val (CoordObj.close (CoordObj.kronPow X n) ξ) / (n : ℝ) ≤ P.betaVal X :=
  le_csSup (P.betaVal_set_bddAbove hD hd hX) ⟨n, hn, ξ, hξO, hcl_ne, rfl⟩

end ValuedPrice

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

private abbrev FieldE (F : Type) [Field F] := FractionRing (MvPolynomial (Option ℕ) F)
private abbrev RingR (F : Type) [Field F] := AddMonoidAlgebra (FieldE F) ℚ
private abbrev FieldK (F : Type) [Field F] := FractionRing (RingR F)

private noncomputable def tPowK (F : Type) [Field F] (q : ℚ) : FieldK F :=
  algebraMap (RingR F) (FieldK F) (AddMonoidAlgebra.single q (1 : FieldE F))

private noncomputable def varUK (F : Type) [Field F] (u : Option ℕ) : FieldK F :=
  algebraMap (FieldE F) (FieldK F) (algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) (MvPolynomial.X u))

private structure PolyCoordObj (K : Type) [CommRing K] (m : ℕ) where
  dims : Fin m → ℕ
  poly : (∀ s : Fin m, Fin (dims s)) → Polynomial K

namespace PolyCoordObj

variable {K : Type} [CommRing K]

private noncomputable def eval {m : ℕ} (P : PolyCoordObj K m) (c : K) : CoordObj K m where
  dims := P.dims
  entry idx := (P.poly idx).eval c

private noncomputable def deg {m : ℕ} (P : PolyCoordObj K m) : ℕ :=
  Finset.univ.sup fun idx => (P.poly idx).natDegree

private noncomputable def const {m : ℕ} (X : CoordObj K m) : PolyCoordObj K m where
  dims := X.dims
  poly idx := Polynomial.C (X.entry idx)

private lemma eval_const {m : ℕ} (X : CoordObj K m) (c : K) :
    (const X).eval c = X := by
  dsimp only [const, eval]; congr 1; funext idx; exact Polynomial.eval_C

private noncomputable def kron {m : ℕ} (P Q : PolyCoordObj K m) : PolyCoordObj K m where
  dims s := P.dims s * Q.dims s
  poly idx :=
    P.poly (fun s => (finProdFinEquiv.symm (idx s)).1) *
    Q.poly (fun s => (finProdFinEquiv.symm (idx s)).2)

private lemma eval_kron {m : ℕ} (P Q : PolyCoordObj K m) (c : K) :
    (P.kron Q).eval c = CoordObj.kron (P.eval c) (Q.eval c) := by
  dsimp only [kron, eval, CoordObj.kron, CoordObj.kronCoord]
  congr 1; funext idx; exact Polynomial.eval_mul

private noncomputable def one {m : ℕ} : PolyCoordObj K m := const CoordObj.one

private noncomputable def kronPow {m : ℕ} (P : PolyCoordObj K m) : ℕ → PolyCoordObj K m
  | 0 => one
  | n + 1 => kron (kronPow P n) P

private lemma eval_kronPow {m : ℕ} (P : PolyCoordObj K m) (n : ℕ) (c : K) :
    (P.kronPow n).eval c = CoordObj.kronPow (P.eval c) n := by
  induction n with
  | zero =>
    have hzero : ∀ (d₀ : Fin m → ℕ) (hd : d₀ = fun _ => 1) (e : (∀ s, Fin (d₀ s)) → K),
        (∀ idx, e idx = 1) → ({ dims := fun _ => 1, entry := fun _ => (1 : K) } : CoordObj K m) = ⟨d₀, e⟩ := by
      rintro d₀ rfl e he; congr 1; funext idx; exact (he idx).symm
    have h1 : (P.kronPow 0).eval c = ({ dims := fun _ => 1, entry := fun _ => (1 : K) } : CoordObj K m) := by
      dsimp only [kronPow, one, const, eval, CoordObj.one]; congr 1; funext _; exact Polynomial.eval_C
    rw [h1]
    exact hzero (fun s => P.dims s ^ 0) (funext fun _ => pow_zero _) _ (fun _ => rfl)
  | succ n ihn =>
    change (kron (kronPow P n) P).eval c = CoordObj.kron (CoordObj.kronPow (P.eval c) n) (P.eval c)
    rw [eval_kron, ihn]

private noncomputable def kronFold {m : ℕ} (q : ℕ) (P : Fin q → PolyCoordObj K m) : PolyCoordObj K m :=
  Fin.foldl q (fun acc r => kron acc (P r)) one

private lemma eval_kronFold {m : ℕ} (q : ℕ) (P : Fin q → PolyCoordObj K m) (c : K) :
    (kronFold q P).eval c = CoordObj.kronFold q (fun r => (P r).eval c) := by
  induction q with
  | zero =>
    rw [kronFold, Fin.foldl_zero, CoordObj.kronFold, Fin.foldl_zero]
    exact eval_const CoordObj.one c
  | succ q ihq =>
    rw [kronFold, Fin.foldl_succ_last, CoordObj.kronFold, Fin.foldl_succ_last, eval_kron]
    exact congrArg (fun X => CoordObj.kron X _) (ihq fun r => P r.castSucc)

private noncomputable def relabel {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂) (P : PolyCoordObj K m₁) :
    PolyCoordObj K m₂ where
  dims j := ∏ i : { i : Fin m₁ // f i = j }, P.dims i.1
  poly idx₂ := P.poly ((CoordObj.relabelIdxEquiv f P.dims).symm idx₂)

end PolyCoordObj

private structure LaurentCtx (F : Type) [Field F] [Infinite F] {d : ℕ} (hd : 1 < d)
    (H : ScalePrice F d hd) where
  H_E : ScalePrice (FieldE F) d hd
  ν : FieldK F → WithTop ℚ
  σ_K : Equiv.Perm (Option ℕ) → (FieldK F ≃+* FieldK F)
  p : ∀ (n : Fin d → ℕ), ((∀ s : Fin d, Fin (n s)) → FieldK F) → ℝ
  H_E_scale : H_E.scale = H.scale
  H_E_on_F : ∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → F), (∃ idx, c idx ≠ 0) →
    Price.eval (some H_E) (coordTensor (FieldE F) n (fun idx => algebraMap F (FieldE F) (c idx))) =
      Price.eval (some H) (coordTensor F n c)
  H_E_on_mvPoly : ∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → MvPolynomial (Option ℕ) F),
    (∃ idx, c idx ≠ 0) →
    Price.eval (some H_E)
      (coordTensor (FieldE F) n (fun idx => algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) (c idx))) =
      sSup { r : ℝ | ∃ a : Option ℕ → F,
        (∃ idx, MvPolynomial.eval a (c idx) ≠ 0) ∧
        r = Price.eval (some H) (coordTensor F n (fun idx => MvPolynomial.eval a (c idx))) }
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
  p_perm : ∀ π (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → FieldK F),
    p n (fun idx => σ_K π (c idx)) = p n c
  σ_fin_supp : ∀ x : FieldK F, ∃ S : Finset (Option ℕ),
    ∀ π : Equiv.Perm (Option ℕ), (∀ v ∈ S, π v = v) → σ_K π x = x
  p_mono : ∀ (n₁ n₂ : Fin d → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → FieldK F) (c₂ : (∀ s, Fin (n₂ s)) → FieldK F),
    (∃ idx, c₁ idx ≠ 0) →
    (∃ M : ∀ s : Fin d, Fin (n₁ s) → Fin (n₂ s) → FieldK F,
      (∀ s i j, (0 : WithTop ℚ) ≤ ν (M s i j)) ∧
      ∀ idx₁, c₁ idx₁ = ∑ idx₂, c₂ idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)) →
    p n₁ c₁ ≤ p n₂ c₂
  p_kron : ∀ (n₁ n₂ : Fin d → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → FieldK F) (c₂ : (∀ s, Fin (n₂ s)) → FieldK F),
    (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
    p (fun s => n₁ s * n₂ s) (CoordObj.kronCoord c₁ c₂) = p n₁ c₁ + p n₂ c₂
  p_add : ∀ (n₁ n₂ : Fin d → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → FieldK F) (c₂ : (∀ s, Fin (n₂ s)) → FieldK F),
    (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
    p (fun s => n₁ s + n₂ s) (CoordObj.addCoord c₁ c₂) =
      H.scale * Real.log (Real.exp (p n₁ c₁ / H.scale) + Real.exp (p n₂ c₂ / H.scale))
  p_diag : ∀ q : ℕ, 0 < q → p (fun _ => q) (CoordObj.diagCoord q) = H.scale * Real.log (q : ℝ)
  p_smul : ∀ (a : FieldK F) (q : ℚ), ν a = ↑q →
    ∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → FieldK F), (∃ idx, c idx ≠ 0) →
    p n (fun idx => a * c idx) = p n c - (q : ℝ)
  p_on_E : ∀ (n : Fin d → ℕ) (c_E : (∀ s, Fin (n s)) → FieldE F), (∃ idx, c_E idx ≠ 0) →
    p n (fun idx => algebraMap (FieldE F) (FieldK F) (c_E idx)) =
      Price.eval (some H_E) (coordTensor (FieldE F) n c_E)
  p_eval1_le : ∀ (n : Fin d → ℕ) (c_R : (∀ s, Fin (n s)) → RingR F), (∃ idx, c_R idx ≠ 0) →
    ∀ M₀ : ℚ, (∀ idx, ∀ j ∈ (c_R idx).coeff.support, j ≤ M₀) →
      let c_eval1 : (∀ s, Fin (n s)) → FieldE F := fun idx => (c_R idx).coeff.sum (fun _ e => e)
      (∃ idx, c_eval1 idx ≠ 0) →
      Price.eval (some H_E) (coordTensor (FieldE F) n c_eval1) ≤
        p n (fun idx => algebraMap (RingR F) (FieldK F) (c_R idx)) + (M₀ : ℝ)
  betaP_eq_betaPF : ∀ (m : ℕ) (dims : Fin (d + m) → ℕ) (c : (∀ s : Fin (d + m), Fin (dims s)) → FieldK F),
    (∃ idx, c idx ≠ 0) →
    sSup { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
      (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → FieldK F),
      (∀ j i, (0 : WithTop ℚ) ≤ ν (ξ j i)) ∧
      (∃ idx_d, CoordObj.closeCoord (CoordObj.kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
      r = p (fun i => dims (Fin.castAdd m i) ^ n_pow)
            (CoordObj.closeCoord (CoordObj.kronPowCoord c n_pow) ξ) / (n_pow : ℝ) } =
    sSup { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
      (ξ₀ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → F),
      let ξ := fun j i => algebraMap F (FieldK F) (ξ₀ j i)
      (∃ idx_d, CoordObj.closeCoord (CoordObj.kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
      r = p (fun i => dims (Fin.castAdd m i) ^ n_pow)
            (CoordObj.closeCoord (CoordObj.kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }
  star : ∀ (m : ℕ) (dims : Fin (d + m) → ℕ) (deg : ℕ)
      (T : Fin (deg + 1) → ((∀ s : Fin (d + m), Fin (dims s)) → FieldK F))
      (S_var : Finset (Option ℕ)),
    (∃ ℓ : Fin (deg + 1), ∃ idx, T ℓ idx ≠ 0) →
    (∀ ℓ idx (π : Equiv.Perm (Option ℕ)), (∀ v ∈ S_var, π v = v) → σ_K π (T ℓ idx) = T ℓ idx) →
    let Teval (c : FieldK F) : (∀ s : Fin (d + m), Fin (dims s)) → FieldK F :=
      fun idx => ∑ ℓ : Fin (deg + 1), c ^ ℓ.1 * T ℓ idx
    let P (c : FieldK F) : ℝ :=
      sSup { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
        (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → FieldK F),
        (∀ j i, (0 : WithTop ℚ) ≤ ν (ξ j i)) ∧
        (∃ idx_d, CoordObj.closeCoord (CoordObj.kronPowCoord (Teval c) n_pow) ξ idx_d ≠ 0) ∧
        r = p (fun i => dims (Fin.castAdd m i) ^ n_pow)
              (CoordObj.closeCoord (CoordObj.kronPowCoord (Teval c) n_pow) ξ) / (n_pow : ℝ) }
    (∀ u₁ u₂ : Option ℕ, u₁ ∉ S_var → u₂ ∉ S_var → P (varUK F u₁) = P (varUK F u₂)) ∧
    (∀ u : Option ℕ, u ∉ S_var →
      (∃ idx, Teval (varUK F u) idx ≠ 0) ∧
      (∀ c : FieldK F, (0 : WithTop ℚ) ≤ ν c → (∃ idx, Teval c idx ≠ 0) → P c ≤ P (varUK F u)) ∧
      P (varUK F u) =
        sSup { r : ℝ | ∃ a : F, (∃ idx, Teval (algebraMap F (FieldK F) a) idx ≠ 0) ∧
          r = P (algebraMap F (FieldK F) a) }) ∧
    (∀ (u : Option ℕ) (r_inf : ℚ), u ∉ S_var → 0 < r_inf →
      (∃ idx, Teval (tPowK F (-r_inf) * varUK F u) idx ≠ 0) ∧
      P (varUK F u) ≤ P (tPowK F (-r_inf) * varUK F u) ∧
      P (tPowK F (-r_inf) * varUK F u) ≤ P (varUK F u) + (deg : ℝ) * (r_inf : ℝ)) ∧
    (∀ (k : ℕ) (c : Fin k → FieldK F) (r : Fin k → ℚ) (r_inf : ℚ) (u : Option ℕ),
      u ∉ S_var →
      (∀ j : Fin k, (0 : WithTop ℚ) ≤ ν (c j)) →
      (∀ j : Fin k, ∀ π : Equiv.Perm (Option ℕ), (∀ v ∈ S_var, π v = v) → σ_K π (c j) = c j) →
      (∀ i j : Fin k, i ≠ j → ν (c i - c j) = 0) →
      (∀ j : Fin k, 0 < r j) →
      0 < r_inf →
      (∀ j : Fin k, ∃ idx, Teval (c j + tPowK F (r j) * varUK F u) idx ≠ 0) ∧
      ∑ j : Fin k, (P (varUK F u) - P (c j + tPowK F (r j) * varUK F u)) / (r j : ℝ) ≤
        (P (tPowK F (-r_inf) * varUK F u) - P (varUK F u)) / (r_inf : ℝ) ∧
      (P (tPowK F (-r_inf) * varUK F u) - P (varUK F u)) / (r_inf : ℝ) ≤ (deg : ℝ))

private lemma exists_laurentCtx (F : Type) [Field F] [Infinite F] {d : ℕ} (hd : 1 < d)
    (H : ScalePrice F d hd) : Nonempty (LaurentCtx F hd H) := by
  obtain ⟨H_E, ν, σ_K, p, h1, h2, h3, h4, h5, h6⟩ := laurent_lift_and_star F (Option ℕ) hd H
  exact ⟨{
    H_E := H_E, ν := ν, σ_K := σ_K, p := p
    H_E_scale := h1.1, H_E_on_F := h1.2.1, H_E_on_mvPoly := h1.2.2
    ν_zero := h2.1, ν_eq_top := h2.2.1, ν_R := h2.2.2.1, ν_mul := h2.2.2.2.1
    ν_add := h2.2.2.2.2.1, ν_neg := h2.2.2.2.2.2.1, ν_tPow := h2.2.2.2.2.2.2.1
    ν_E := h2.2.2.2.2.2.2.2.1, ν_varU := h2.2.2.2.2.2.2.2.2
    σ_F := h3.1, σ_tPow := h3.2.1, σ_varU := h3.2.2.1, σ_ν := h3.2.2.2.1
    σ_one := h3.2.2.2.2.1, σ_mul := h3.2.2.2.2.2.1, p_perm := h3.2.2.2.2.2.2.1
    σ_fin_supp := h3.2.2.2.2.2.2.2
    p_mono := h4.1, p_kron := h4.2.1, p_add := h4.2.2.1, p_diag := h4.2.2.2.1
    p_smul := h4.2.2.2.2.1, p_on_E := h4.2.2.2.2.2.1
    p_eval1_le := fun n c_R hc M₀ hM₀ => (h4.2.2.2.2.2.2 n c_R hc).2 M₀ hM₀
    betaP_eq_betaPF := fun m dims c hc => (h5 m dims c hc).1
    star := h6 }⟩

namespace LaurentCtx

variable {F : Type} [Field F] [Infinite F] {d : ℕ} {hd : 1 < d} {H : ScalePrice F d hd}
variable (L : LaurentCtx F hd H)

private noncomputable def V : VField (FieldK F) where
  ν := L.ν
  tPow := tPowK F
  ν_zero := L.ν_zero
  ν_eq_top_iff := L.ν_eq_top
  ν_mul := L.ν_mul
  ν_add := L.ν_add
  ν_neg := L.ν_neg
  ν_tPow := L.ν_tPow

private noncomputable def pVal : ValuedPrice L.V H.scale d where
  val X := L.p X.dims X.entry
  mono hX hXY := L.p_mono _ _ _ _ hX hXY
  kron_add hX hY := L.p_kron _ _ _ _ hX hY
  direct_add hX hY := L.p_add _ _ _ _ hX hY
  diag_val q hq := L.p_diag q hq
  smul_val := fun a q ha {_X} hX => L.p_smul a q ha _ _ hX

private lemma algebraMap_F_mem_O (a : F) : algebraMap F (FieldK F) a ∈ L.V.O := by
  by_cases ha : a = 0
  · rw [ha, map_zero]; exact L.V.zero_mem_O
  · change (0 : WithTop ℚ) ≤ L.ν (algebraMap F (FieldK F) a)
    rw [IsScalarTower.algebraMap_apply F (FieldE F) (FieldK F),
      L.ν_E _ ((map_ne_zero (algebraMap F (FieldE F))).mpr ha)]

private noncomputable def sVar (_L : LaurentCtx F hd H) : FieldK F := varUK F none
private noncomputable def uVar (_L : LaurentCtx F hd H) (n : ℕ) : FieldK F := varUK F (some n)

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

private lemma J_add {x y : FieldK F} (hx : x ∈ L.J) (hy : y ∈ L.J) : x + y ∈ L.J :=
  ⟨L.K0_add hx.1 hy.1, lt_of_lt_of_le (lt_min hx.2 hy.2) (L.ν_add x y)⟩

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

private noncomputable def pinUK (n_U : Fin (d + 1) → ℕ)
    (U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F) (c : FieldK F) : CoordObj (FieldK F) (d + 1) :=
  ⟨n_U, fun idx => (U_poly idx).eval₂ (algebraMap F (FieldK F)) c⟩

private lemma ν_tPow_uVar (q : ℚ) (u : ℕ) : L.ν (tPowK F q * L.uVar u) = ↑q := by
  rw [L.ν_mul, L.ν_tPow, show L.ν (L.uVar u) = 0 from L.ν_varU (some u), add_zero]

private lemma tPow_uVar_mem_J (q : ℚ) (hq : 0 < q) (u : ℕ) : tPowK F q * L.uVar u ∈ L.J :=
  ⟨L.K0_mul (L.K0_tPow q) (L.K0_uVar u), by rw [L.ν_tPow_uVar]; exact WithTop.coe_lt_coe.mpr hq⟩

end LaurentCtx

/-- Equality between `CoordObj.kronFold` on uniform-dimension tensors and `Nat.rec`-based `kronFoldCoord`. -/
private lemma kronFold_eq_kronFoldCoord {K : Type} [CommSemiring K] {k : ℕ} {n : Fin k → ℕ} :
    ∀ (a : ℕ) (f : Fin a → ((∀ s : Fin k, Fin (n s)) → K)),
      CoordObj.kronFold a (fun q => (⟨n, f q⟩ : CoordObj K k)) =
        ⟨fun s => n s ^ a,
          Nat.rec (motive := fun m => (Fin m → ((∀ s, Fin (n s)) → K)) → ((∀ s, Fin (n s ^ m)) → K))
            (fun _ _ => 1)
            (fun _ ih g => CoordObj.kronCoord (ih (fun q => g q.castSucc)) (g (Fin.last _))) a f⟩
  | 0, f => by
    have hdims : (fun s : Fin k => n s ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
    rw [CoordObj.kronFold, Fin.foldl_zero]
    dsimp only [CoordObj.one]
    cases hdims; rfl
  | a + 1, f => by
    rw [CoordObj.kronFold, Fin.foldl_succ_last]
    have ih := kronFold_eq_kronFoldCoord a (fun q => f q.castSucc)
    change CoordObj.kron (CoordObj.kronFold a (fun q => (⟨n, f q.castSucc⟩ : CoordObj K k))) ⟨n, f (Fin.last a)⟩ = _
    rw [ih]
    rfl

/-! ## Section 6: Theorem 4.1 Step 3 (Synchronization across polynomial families) -/

/-- Every algebraically closed field is infinite. -/
private lemma infinite_of_isAlgClosed (F : Type) [Field F] [IsAlgClosed F] : Infinite F := by
  by_contra hnot
  rw [not_infinite_iff_finite] at hnot
  let _ : Fintype F := Fintype.ofFinite F
  let prod_p : Polynomial F := ∏ x : F, (Polynomial.X - Polynomial.C x)
  let p : Polynomial F := prod_p + 1
  have hmon : prod_p.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C x
  have hdeg_prod : prod_p.natDegree = Fintype.card F := by
    rw [Polynomial.natDegree_prod _ _ fun x _ => (Polynomial.monic_X_sub_C x).ne_zero]
    simp
  have hcard : 2 ≤ Fintype.card F := by
    have := Fintype.one_lt_card_iff.mpr ⟨(0 : F), 1, zero_ne_one⟩
    omega
  have hdeg_p : p.degree ≠ 0 := by
    have h1 : (1 : Polynomial F).degree < prod_p.degree := by
      rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg_prod]
      exact_mod_cast (by omega : 0 < Fintype.card F)
    rw [show p = prod_p + 1 from rfl, Polynomial.degree_add_eq_left_of_degree_lt h1,
      Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg_prod]
    intro h0
    exact (by omega : Fintype.card F ≠ 0) (Nat.cast_eq_zero.mp (WithBot.coe_eq_coe.mp h0))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg_p
  have hprod0 : prod_p.eval r = 0 := by
    dsimp only [prod_p]; rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
  have h10 : (1 : F) = 0 := by
    simp [p, Polynomial.IsRoot, hprod0] at hr
  exact one_ne_zero h10

private lemma isomorphic_of_toQ_eq {K : Type} [Field K] {d : ℕ} {X Y : MME.TensorObj K d}
    (h : MME.TensorQ.toQ X = MME.TensorQ.toQ Y) : MME.TensorObj.Isomorphic X Y :=
  Quotient.exact h

private lemma toQ_eq_of_isomorphic {K : Type} [Field K] {d : ℕ} {X Y : MME.TensorObj K d}
    (h : MME.TensorObj.Isomorphic X Y) : MME.TensorQ.toQ X = MME.TensorQ.toQ Y :=
  Quotient.sound h

/-- `kronPow` respects `MME.TensorObj.Isomorphic`. -/
private lemma kronPow_iso_kronPow {K : Type} [Field K] {d : ℕ} {X Y : MME.TensorObj K d}
    (h : MME.TensorObj.Isomorphic X Y) (n : ℕ) :
    MME.TensorObj.Isomorphic (kronPow X n) (kronPow Y n) := by
  apply isomorphic_of_toQ_eq
  rw [kronPow_toQ, kronPow_toQ, toQ_eq_of_isomorphic h]

/-- `kronPow (coordTensor K dims c) n ≅ coordTensor K (dims^n) (kronPowCoord c n)`. -/
private lemma kronPow_coordTensor_iso {K : Type} [Field K] {d : ℕ}
    {dims : Fin d → ℕ} (c : (∀ s, Fin (dims s)) → K) (n : ℕ) :
    MME.TensorObj.Isomorphic (kronPow (coordTensor K dims c) n)
      (coordTensor K (fun s => dims s ^ n) (CoordObj.kronPowCoord c n)) := by
  induction n with
  | zero =>
    have h0 : (fun s => dims s ^ 0) = fun _ => 1 := funext fun _ => pow_zero _
    have heq : coordTensor K (fun s => dims s ^ 0) (CoordObj.kronPowCoord c 0) =
        coordTensor K (fun _ => 1) (fun _ => (1 : K)) := by
      dsimp only [CoordObj.kronPowCoord]; cases h0; rfl
    rw [heq]; exact ValuedPrice.coordTensor_one_iso
  | succ q ihq =>
    change MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (kronPow (coordTensor K dims c) q) (coordTensor K dims c)) _
    apply isomorphic_of_toQ_eq
    rw [← MME.TensorQ.toQ_mul, toQ_eq_of_isomorphic ihq, MME.TensorQ.toQ_mul]
    exact toQ_eq_of_isomorphic (ValuedPrice.coordTensor_kron_iso _ _)

/-- Finite `Fin.foldl` Kronecker product of `coordTensor`s equals `coordTensor` of `CoordObj.kronFold`. -/
private lemma coordTensor_kronFold_iso {K : Type} [Field K] {d : ℕ} :
    ∀ (a : ℕ) (g : Fin a → CoordObj K d),
      MME.TensorObj.Isomorphic
        (Fin.foldl a (fun acc q => MME.TensorObj.kron acc (coordTensor K (g q).dims (g q).entry)) MME.TensorObj.oneObj)
        (coordTensor K (CoordObj.kronFold a g).dims (CoordObj.kronFold a g).entry)
  | 0, _ => by
    rw [Fin.foldl_zero, CoordObj.kronFold, Fin.foldl_zero]
    exact ValuedPrice.coordTensor_one_iso
  | a + 1, g => by
    dsimp only [CoordObj.kronFold]
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
    apply isomorphic_of_toQ_eq
    rw [← MME.TensorQ.toQ_mul, toQ_eq_of_isomorphic (coordTensor_kronFold_iso a (fun q => g q.castSucc)), MME.TensorQ.toQ_mul]
    exact toQ_eq_of_isomorphic (ValuedPrice.coordTensor_kron_iso _ _)

private lemma listFoldr_kron_t_ne_zero {K : Type} [Field K] {d : ℕ} (hd : 1 < d) {ι : Type}
    (T : ι → MME.TensorObj K d) :
    ∀ (l : List ι), (∀ i ∈ l, (T i).t ≠ 0) →
      (l.foldr (fun i acc => MME.TensorObj.kron (T i) acc) MME.TensorObj.oneObj).t ≠ 0
  | [], _ => oneObj_t_ne_zero hd
  | a :: tl, h => kron_t_ne_zero hd (h a (by simp))
      (listFoldr_kron_t_ne_zero hd T tl fun i hi => h i (List.mem_cons_of_mem a hi))

/-- `List.foldr` Kronecker product on `List.ofFn g` is isomorphic to `Fin.foldl` Kronecker product. -/
private lemma listFoldr_ofFn_iso_finFoldl {K : Type} [Field K] {d : ℕ} {ι : Type}
    (T : ι → MME.TensorObj K d) :
    ∀ (a : ℕ) (g : Fin a → ι),
      MME.TensorObj.Isomorphic
        ((List.ofFn g).foldr (fun i acc => MME.TensorObj.kron (T i) acc) MME.TensorObj.oneObj)
        (Fin.foldl a (fun acc r => MME.TensorObj.kron acc (T (g r))) MME.TensorObj.oneObj)
  | 0, _ => by
    simp only [List.ofFn_zero, List.foldr_nil, Fin.foldl_zero]
    exact ⟨MME.TensorObj.Restrict.refl _, MME.TensorObj.Restrict.refl _⟩
  | a + 1, g => by
    have h1 : ∀ ls : List ι,
        MME.TensorQ.toQ (ls.foldr (fun i acc => MME.TensorObj.kron (T i) acc) MME.TensorObj.oneObj) =
          (ls.map (fun i => MME.TensorQ.toQ (T i))).prod := by
      intro ls; induction ls with
      | nil => rfl
      | cons x tl ih => simp only [List.foldr_cons, List.map_cons, List.prod_cons, ← MME.TensorQ.toQ_mul, ih]
    apply isomorphic_of_toQ_eq
    rw [h1, List.ofFn_succ', List.concat_eq_append, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, Fin.foldl_succ_last, ← MME.TensorQ.toQ_mul,
      ← toQ_eq_of_isomorphic (listFoldr_ofFn_iso_finFoldl T a (fun r => g r.castSucc)), h1]

/-- `List.foldr` Kronecker product is isomorphic to `Fin.foldl` Kronecker product on `l.get`. -/
private lemma listFoldr_iso_finFoldl {K : Type} [Field K] {d : ℕ} {ι : Type}
    (T : ι → MME.TensorObj K d) (l : List ι) :
    MME.TensorObj.Isomorphic
      (l.foldr (fun i acc => MME.TensorObj.kron (T i) acc) MME.TensorObj.oneObj)
      (Fin.foldl l.length (fun acc q => MME.TensorObj.kron acc (T (l.get q))) MME.TensorObj.oneObj) := by
  have h1 : ∀ ls : List ι,
      MME.TensorQ.toQ (ls.foldr (fun i acc => MME.TensorObj.kron (T i) acc) MME.TensorObj.oneObj) =
        (ls.map (fun i => MME.TensorQ.toQ (T i))).prod := by
    intro ls; induction ls with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.foldr_cons, List.map_cons, List.prod_cons, ← MME.TensorQ.toQ_mul, ih]
  have h2 : ∀ (n : ℕ) (f : Fin n → MME.TensorObj K d),
      MME.TensorQ.toQ (Fin.foldl n (fun acc q => MME.TensorObj.kron acc (f q)) MME.TensorObj.oneObj) =
        ((List.ofFn f).map MME.TensorQ.toQ).prod := by
    intro n; induction n with
    | zero => intro f; simp [Fin.foldl_zero]
    | succ n ihn =>
      intro f
      rw [Fin.foldl_succ_last, ← MME.TensorQ.toQ_mul, ihn (fun q => f q.castSucc),
        List.ofFn_succ', List.concat_eq_append, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
  apply isomorphic_of_toQ_eq
  rw [h1 l, h2 l.length (fun q => T (l.get q))]
  have hl : List.ofFn (fun q : Fin l.length => T (l.get q)) = l.map T := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hl, List.map_map]; rfl

/-- `diagObj K d q ≅ coordTensor K (fun _ => q) (CoordObj.diagCoord q)`. -/
private lemma coordTensor_diag_iso {K : Type} [Field K] {d : ℕ} (hd : 1 < d) (q : ℕ) :
    MME.TensorObj.Isomorphic (MME.TensorObj.diagObj K d q)
      (coordTensor K (fun _ => q) (CoordObj.diagCoord q)) := by
  induction q with
  | zero =>
    apply isomorphic_of_toQ_eq
    have h1 : MME.TensorQ.toQ (MME.TensorObj.diagObj K d 0) = 0 :=
      (toQ_eq_zero_iff hd _).mpr (by
        have : MME.TensorQ.toQ (MME.TensorObj.diagObj K d 0) = (0 : ℕ) := rfl
        rw [Nat.cast_zero] at this; exact (toQ_eq_zero_iff hd _).mp this)
    have h2 : MME.TensorQ.toQ (coordTensor K (fun _ => 0) (CoordObj.diagCoord 0)) = 0 :=
      (toQ_eq_zero_iff hd _).mpr (by
        by_contra hne
        obtain ⟨idx, _⟩ := (coordTensor_ne_zero_iff _ _).mp hne
        exact Fin.elim0 (idx ⟨0, by omega⟩))
    rw [h1, h2]
  | succ q ihq =>
    have hdiag_add : MME.TensorQ.toQ (MME.TensorObj.diagObj K d (q + 1)) =
        MME.TensorQ.toQ (MME.TensorObj.diagObj K d q) + MME.TensorQ.toQ MME.TensorObj.oneObj := by
      change ((q + 1 : ℕ) : MME.TensorQ K d) = (q : MME.TensorQ K d) + (1 : MME.TensorQ K d)
      rw [Nat.cast_add, Nat.cast_one]
    have hcoord_add : MME.TensorObj.Isomorphic
        (coordTensor K (fun _ : Fin d => q + 1) (CoordObj.diagCoord (q + 1)))
        (MME.TensorObj.add (coordTensor K (fun _ : Fin d => q) (CoordObj.diagCoord q))
          (coordTensor K (fun _ : Fin d => 1) (CoordObj.diagCoord 1))) := by
      have ho := CoordObj.oIso_diag_add (K := K) (O := Set.univ) (d := d) trivial trivial (by omega) q 1
      have h12 : MME.TensorObj.Isomorphic
          (coordTensor K (CoordObj.diag (K := K) (d := d) (q + 1)).dims (CoordObj.diag (K := K) (d := d) (q + 1)).entry)
          (coordTensor K (CoordObj.add (CoordObj.diag (K := K) (d := d) q) (CoordObj.diag (K := K) (d := d) 1)).dims
            (CoordObj.add (CoordObj.diag (K := K) (d := d) q) (CoordObj.diag (K := K) (d := d) 1)).entry) :=
        ⟨(coordTensor_restrict_iff _ _).mpr ⟨ho.1.choose, ho.1.choose_spec.2⟩,
         (coordTensor_restrict_iff _ _).mpr ⟨ho.2.choose, ho.2.choose_spec.2⟩⟩
      exact ⟨MME.TensorObj.Restrict.trans h12.1 (ValuedPrice.coordTensor_add_iso (by omega) _ _).2,
             MME.TensorObj.Restrict.trans (ValuedPrice.coordTensor_add_iso (by omega) _ _).1 h12.2⟩
    have hone_eq : coordTensor K (fun _ : Fin d => 1) (CoordObj.diagCoord 1) =
        coordTensor K (fun _ : Fin d => 1) (fun _ => (1 : K)) := by
      congr 1; funext idx; simp [CoordObj.diagCoord, Fin.eq_zero]
    apply isomorphic_of_toQ_eq
    rw [hdiag_add, toQ_eq_of_isomorphic ihq, toQ_eq_of_isomorphic hcoord_add, ← MME.TensorQ.toQ_add,
      hone_eq, toQ_eq_of_isomorphic ValuedPrice.coordTensor_one_iso]

/-- Nonempty finite direct sum of `MME.TensorObj`s. -/
private noncomputable def tensorBigAddSucc {K : Type} [Field K] {d : ℕ} :
    ∀ {t : ℕ}, (Fin (t + 1) → MME.TensorObj K d) → MME.TensorObj K d
  | 0, X => X 0
  | _ + 1, X => MME.TensorObj.add (tensorBigAddSucc (fun i => X i.castSucc)) (X (Fin.last _))

private lemma tensorBigAddSucc_toQ {K : Type} [Field K] {d : ℕ} :
    ∀ {t : ℕ} (X : Fin (t + 1) → MME.TensorObj K d),
      MME.TensorQ.toQ (tensorBigAddSucc X) = ∑ i : Fin (t + 1), MME.TensorQ.toQ (X i)
  | 0, X => by simp [tensorBigAddSucc]
  | t + 1, X => by
    dsimp only [tensorBigAddSucc]
    rw [← MME.TensorQ.toQ_add, tensorBigAddSucc_toQ (fun i => X i.castSucc)]
    exact (Fin.sum_univ_castSucc (fun i => MME.TensorQ.toQ (X i))).symm

private lemma coordTensor_bigAddSucc_iso {K : Type} [Field K] {d : ℕ} (hd : 0 < d) :
    ∀ {t : ℕ} (A : Fin (t + 1) → CoordObj K d),
      MME.TensorObj.Isomorphic
        (tensorBigAddSucc (fun i => coordTensor K (A i).dims (A i).entry))
        (coordTensor K (CoordObj.bigAddSucc A).dims (CoordObj.bigAddSucc A).entry)
  | 0, _ => ⟨MME.TensorObj.Restrict.refl _, MME.TensorObj.Restrict.refl _⟩
  | t + 1, A => by
    dsimp only [tensorBigAddSucc, CoordObj.bigAddSucc]
    have h1 := coordTensor_bigAddSucc_iso hd (fun i => A i.castSucc)
    have h2 : MME.TensorObj.Isomorphic
        (MME.TensorObj.add (tensorBigAddSucc (fun i => coordTensor K (A i.castSucc).dims (A i.castSucc).entry))
          (coordTensor K (A (Fin.last (t + 1))).dims (A (Fin.last (t + 1))).entry))
        (MME.TensorObj.add
          (coordTensor K (CoordObj.bigAddSucc (fun i => A i.castSucc)).dims (CoordObj.bigAddSucc (fun i => A i.castSucc)).entry)
          (coordTensor K (A (Fin.last (t + 1))).dims (A (Fin.last (t + 1))).entry)) := by
      apply isomorphic_of_toQ_eq
      rw [← MME.TensorQ.toQ_add, ← MME.TensorQ.toQ_add, toQ_eq_of_isomorphic h1]
    exact ⟨MME.TensorObj.Restrict.trans h2.1 (ValuedPrice.coordTensor_add_iso hd _ _).1,
           MME.TensorObj.Restrict.trans (ValuedPrice.coordTensor_add_iso hd _ _).2 h2.2⟩

private lemma tensorBigAddSucc_restrict_of_mem {K : Type} [Field K] {d : ℕ} (hd : 1 < d)
    {t : ℕ} (X : Fin (t + 1) → MME.TensorObj K d) (j : Fin (t + 1)) :
    MME.TensorObj.Restrict (X j) (tensorBigAddSucc X) := by
  let SP := MME.TensorQ.tensorStrassen K d hd
  have hle : SP.le (MME.TensorQ.toQ (X j)) (MME.TensorQ.toQ (tensorBigAddSucc X)) := by
    rw [tensorBigAddSucc_toQ, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hsum_nn : SP.le 0 (∑ i ∈ Finset.univ.erase j, MME.TensorQ.toQ (X i)) := SP.zero_le _
    have hadd := SP.add_right 0 (∑ i ∈ Finset.univ.erase j, MME.TensorQ.toQ (X i)) hsum_nn (MME.TensorQ.toQ (X j))
    rw [zero_add, add_comm] at hadd
    exact hadd
  exact hle

/-- Exponential direct-sum bound for a positive-scale price on `tensorBigAddSucc`. -/
private lemma exp_price_tensorBigAddSucc_le {K : Type} [Field K] {d : ℕ} (hd : 1 < d)
    (H : ScalePrice K d hd) :
    ∀ {t : ℕ} (X : Fin (t + 1) → MME.TensorObj K d),
      (tensorBigAddSucc X).t ≠ 0 →
      Real.exp (Price.eval (some H) (tensorBigAddSucc X) / H.scale) ≤
        ∑ i : Fin (t + 1), if (X i).t = 0 then 0 else Real.exp (Price.eval (some H) (X i) / H.scale)
  | 0, X, hne => by
    change (X 0).t ≠ 0 at hne
    change Real.exp (Price.eval (some H) (X 0) / H.scale) ≤
      ∑ i : Fin 1, if (X i).t = 0 then 0 else Real.exp (Price.eval (some H) (X i) / H.scale)
    rw [Fin.sum_univ_one, if_neg hne]
  | t + 1, X, hne => by
    let A := tensorBigAddSucc (fun i => X i.castSucc)
    let B := X (Fin.last (t + 1))
    change (MME.TensorObj.add A B).t ≠ 0 at hne
    change Real.exp (Price.eval (some H) (MME.TensorObj.add A B) / H.scale) ≤ _
    rw [Fin.sum_univ_castSucc]
    by_cases hA : A.t = 0
    · by_cases hB : B.t = 0
      · exfalso; apply hne
        rw [← toQ_eq_zero_iff hd, ← MME.TensorQ.toQ_add,
          (toQ_eq_zero_iff hd A).mpr hA, (toQ_eq_zero_iff hd B).mpr hB, add_zero]
      · have hiso : MME.TensorObj.Isomorphic (MME.TensorObj.add A B) B := by
          apply isomorphic_of_toQ_eq; rw [← MME.TensorQ.toQ_add, (toQ_eq_zero_iff hd A).mpr hA, zero_add]
        rw [price_eval_congr_iso (some H) hiso, if_neg hB]
        have hnn : 0 ≤ ∑ i : Fin (t + 1), if (X i.castSucc).t = 0 then 0
            else Real.exp (Price.eval (some H) (X i.castSucc) / H.scale) :=
          Finset.sum_nonneg fun i _ => by split_ifs; exact le_refl 0; exact le_of_lt (Real.exp_pos _)
        linarith
    · by_cases hB : B.t = 0
      · have hiso : MME.TensorObj.Isomorphic (MME.TensorObj.add A B) A := by
          apply isomorphic_of_toQ_eq; rw [← MME.TensorQ.toQ_add, (toQ_eq_zero_iff hd B).mpr hB, add_zero]
        rw [price_eval_congr_iso (some H) hiso, if_pos hB, add_zero]
        exact exp_price_tensorBigAddSucc_le hd H (fun i => X i.castSucc) hA
      · rw [price_basics.2.1 K hd H A B hA hB,
          mul_div_cancel_left₀ _ (ne_of_gt H.scale_pos),
          Real.exp_log (add_pos (Real.exp_pos _) (Real.exp_pos _)), if_neg hB]
        exact add_le_add (exp_price_tensorBigAddSucc_le hd H (fun i => X i.castSucc) hA) (le_refl _)

private lemma price_eval_tensorBigAddSucc_le {K : Type} [Field K] {d : ℕ} (hd : 1 < d)
    (H : ScalePrice K d hd) {t : ℕ} (X : Fin (t + 1) → MME.TensorObj K d)
    (hne : (tensorBigAddSucc X).t ≠ 0) (B_term : ℝ)
    (hB : ∀ i : Fin (t + 1), (X i).t ≠ 0 → Price.eval (some H) (X i) ≤ B_term) :
    Price.eval (some H) (tensorBigAddSucc X) ≤ B_term + H.scale * Real.log ((t + 1 : ℕ) : ℝ) := by
  have hexp := exp_price_tensorBigAddSucc_le hd H X hne
  have hsum_le : (∑ i : Fin (t + 1), if (X i).t = 0 then 0 else Real.exp (Price.eval (some H) (X i) / H.scale)) ≤
      ((t + 1 : ℕ) : ℝ) * Real.exp (B_term / H.scale) := by
    calc _ ≤ ∑ _i : Fin (t + 1), Real.exp (B_term / H.scale) := Finset.sum_le_sum fun i _ => by
          split_ifs with h0
          · exact le_of_lt (Real.exp_pos _)
          · exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hB i h0) (le_of_lt H.scale_pos))
      _ = ((t + 1 : ℕ) : ℝ) * Real.exp (B_term / H.scale) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hle := le_trans hexp hsum_le
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp, Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt H.scale_pos)
  rw [mul_div_cancel₀ _ (ne_of_gt H.scale_pos), mul_add, mul_div_cancel₀ _ (ne_of_gt H.scale_pos)] at hmul
  linarith

namespace PolyCoordObj

private noncomputable def add {K : Type} [CommRing K] {m : ℕ}
    (P Q : PolyCoordObj K m) : PolyCoordObj K m where
  dims s := P.dims s + Q.dims s
  poly := CoordObj.addCoord P.poly Q.poly

private lemma eval_add {K : Type} [CommRing K] {m : ℕ}
    (P Q : PolyCoordObj K m) (c : K) :
    (P.add Q).eval c = CoordObj.add (P.eval c) (Q.eval c) := by
  dsimp only [PolyCoordObj.add, PolyCoordObj.eval, CoordObj.add, CoordObj.addCoord]
  congr 1; funext idx; split_ifs <;> simp

private noncomputable def bigAddSucc {K : Type} [CommRing K] {m : ℕ} :
    ∀ {t : ℕ}, (Fin (t + 1) → PolyCoordObj K m) → PolyCoordObj K m
  | 0, P => P 0
  | _ + 1, P => PolyCoordObj.add (PolyCoordObj.bigAddSucc (fun i => P i.castSucc)) (P (Fin.last _))

private lemma eval_bigAddSucc {K : Type} [CommRing K] {m : ℕ} :
    ∀ {t : ℕ} (P : Fin (t + 1) → PolyCoordObj K m) (c : K),
      (PolyCoordObj.bigAddSucc P).eval c = CoordObj.bigAddSucc (fun i => (P i).eval c)
  | 0, _, _ => rfl
  | _ + 1, P, c => by
    dsimp only [PolyCoordObj.bigAddSucc, CoordObj.bigAddSucc]
    rw [PolyCoordObj.eval_add, PolyCoordObj.eval_bigAddSucc]

private lemma bigAddSucc_ne_zero {K : Type} [CommRing K] {m : ℕ} :
    ∀ {t : ℕ} (P : Fin (t + 1) → PolyCoordObj K m),
      (∃ idx, (P 0).poly idx ≠ 0) → ∃ idx, (PolyCoordObj.bigAddSucc P).poly idx ≠ 0
  | 0, _, h => h
  | _ + 1, P, h => by
    obtain ⟨idx, hidx⟩ := PolyCoordObj.bigAddSucc_ne_zero (fun i => P i.castSucc) h
    refine ⟨fun s => ⟨(idx s).1, by show (idx s).1 < _ + _; have := (idx s).2; omega⟩, ?_⟩
    dsimp only [PolyCoordObj.bigAddSucc, PolyCoordObj.add, CoordObj.addCoord]
    rw [dif_pos (fun s => (idx s).2)]
    exact hidx

end PolyCoordObj

/-- Pulling back a linear-functional closure along a tensor restriction `Y₁ ≤ Y₂`. -/
private lemma applyClosure_restrict_of_restrict {K : Type} [Field K] {d m : ℕ}
    {Y₁ Y₂ : MME.TensorObj K (d + m)} (hR : MME.TensorObj.Restrict Y₁ Y₂)
    (ξ₁ : ∀ r : Fin m, letI := Y₁.acg; letI := Y₁.mod; Y₁.V (Fin.natAdd d r) →ₗ[K] K) :
    ∃ ξ₂ : ∀ r : Fin m, letI := Y₂.acg; letI := Y₂.mod; Y₂.V (Fin.natAdd d r) →ₗ[K] K,
      MME.TensorObj.Restrict (applyClosure Y₁ ξ₁) (applyClosure Y₂ ξ₂) := by
  obtain ⟨f, hf⟩ := hR
  let _ := Y₁.acg; let _ := Y₁.mod; let _ := Y₂.acg; let _ := Y₂.mod
  let ξ₂ : ∀ r : Fin m, Y₂.V (Fin.natAdd d r) →ₗ[K] K := fun r => (ξ₁ r).comp (f (Fin.natAdd d r))
  refine ⟨ξ₂, fun i => f (Fin.castAdd m i), ?_⟩
  show PiTensorProduct.map (fun i => f (Fin.castAdd m i)) (PiTensorProduct.lift (closureMultilinear Y₂ ξ₂) Y₂.t) =
    PiTensorProduct.lift (closureMultilinear Y₁ ξ₁) Y₁.t
  rw [← hf]
  have heq_lin :
      (PiTensorProduct.map (fun i => f (Fin.castAdd m i))).comp (PiTensorProduct.lift (closureMultilinear Y₂ ξ₂)) =
      (PiTensorProduct.lift (closureMultilinear Y₁ ξ₁)).comp (PiTensorProduct.map f) := by
    apply PiTensorProduct.ext; ext v
    simp [closureMultilinear, PiTensorProduct.lift.tprod, PiTensorProduct.map_tprod, ξ₂]
  exact LinearMap.congr_fun heq_lin Y₂.t

/-- Applying a closure `ξ` to a `coordTensor` yields `coordTensor` of `CoordObj.closeCoord`. -/
private lemma applyClosure_coordTensor_eq {K : Type} [Field K] {d m : ℕ}
    (dims : Fin (d + m) → ℕ) (c : (∀ s, Fin (dims s)) → K)
    (ξ : ∀ r : Fin m, letI := (coordTensor K dims c).acg; letI := (coordTensor K dims c).mod;
      (coordTensor K dims c).V (Fin.natAdd d r) →ₗ[K] K) :
    applyClosure (coordTensor K dims c) ξ =
      coordTensor K (fun i => dims (Fin.castAdd m i))
        (CoordObj.closeCoord c (fun r j => ξ r (Pi.single j (1 : K)))) := by
  let ξ_c : ∀ r : Fin m, Fin (dims (Fin.natAdd d r)) → K := fun r j => ξ r (Pi.single j (1 : K))
  let eIdx : ((∀ i : Fin d, Fin (dims (Fin.castAdd m i))) × (∀ r : Fin m, Fin (dims (Fin.natAdd d r)))) ≃
      (∀ s : Fin (d + m), Fin (dims s)) :=
    { toFun := fun p s => Fin.addCases (motive := fun s => Fin (dims s)) p.1 p.2 s
      invFun := fun idx => (fun i => idx (Fin.castAdd m i), fun r => idx (Fin.natAdd d r))
      left_inv := fun ⟨a, b⟩ => Prod.ext
        (funext fun i => by dsimp only; exact Fin.addCases_left i)
        (funext fun r => by dsimp only; exact Fin.addCases_right r)
      right_inv := fun idx => funext fun s =>
        Fin.addCases (motive := fun s => Fin.addCases (motive := fun s => Fin (dims s))
          (fun i => idx (Fin.castAdd m i)) (fun r => idx (Fin.natAdd d r)) s = idx s)
          (fun i => Fin.addCases_left i) (fun r => Fin.addCases_right r) s }
  have ht : (applyClosure (coordTensor K dims c) ξ).t =
      (coordTensor K (fun i => dims (Fin.castAdd m i)) (CoordObj.closeCoord c ξ_c)).t := by
    let _ := (coordTensor K dims c).acg
    let _ := (coordTensor K dims c).mod
    let L := PiTensorProduct.lift (closureMultilinear (coordTensor K dims c) ξ)
    let bVec (idx : ∀ s : Fin (d + m), Fin (dims s)) : ∀ s : Fin (d + m), (coordTensor K dims c).V s :=
      fun s => Pi.single (idx s) (1 : K)
    have hterm : ∀ idx : ∀ s : Fin (d + m), Fin (dims s),
        L (c idx • tprod K (bVec idx)) =
          (c idx * ∏ r : Fin m, ξ_c r (idx (Fin.natAdd d r))) •
            tprod K (s := fun i => (coordTensor K dims c).V (Fin.castAdd m i))
              (fun i => bVec idx (Fin.castAdd m i)) := fun idx => by
      dsimp only [L]
      rw [map_smul, PiTensorProduct.lift.tprod]
      dsimp only [closureMultilinear, MultilinearMap.coe_mk, ξ_c, bVec]
      rw [smul_smul]
    have h1 : (applyClosure (coordTensor K dims c) ξ).t =
        ∑ idx : ∀ s : Fin (d + m), Fin (dims s), L (c idx • tprod K (bVec idx)) :=
      map_sum L _ _
    have h2 : (∑ idx : ∀ s : Fin (d + m), Fin (dims s), L (c idx • tprod K (bVec idx))) =
        ∑ idx : ∀ s : Fin (d + m), Fin (dims s),
          (c idx * ∏ r : Fin m, ξ_c r (idx (Fin.natAdd d r))) •
            tprod K (s := fun i => (coordTensor K dims c).V (Fin.castAdd m i))
              (fun i => bVec idx (Fin.castAdd m i)) :=
      Finset.sum_congr rfl fun idx _ => hterm idx
    have h3 : (∑ idx : ∀ s : Fin (d + m), Fin (dims s),
          (c idx * ∏ r : Fin m, ξ_c r (idx (Fin.natAdd d r))) •
            tprod K (s := finSpace K (fun i => dims (Fin.castAdd m i)))
              (fun i => Pi.single (idx (Fin.castAdd m i)) (1 : K))) =
        (coordTensor K (fun i => dims (Fin.castAdd m i)) (CoordObj.closeCoord c ξ_c)).t := by
      calc (∑ idx : ∀ s : Fin (d + m), Fin (dims s),
              (c idx * ∏ r : Fin m, ξ_c r (idx (Fin.natAdd d r))) •
                tprod K (s := finSpace K (fun i => dims (Fin.castAdd m i)))
                  (fun i => Pi.single (idx (Fin.castAdd m i)) (1 : K)))
          = ∑ p : (∀ i : Fin d, Fin (dims (Fin.castAdd m i))) × (∀ r : Fin m, Fin (dims (Fin.natAdd d r))),
              (c (eIdx p) * ∏ r : Fin m, ξ_c r (eIdx p (Fin.natAdd d r))) •
                tprod K (s := finSpace K (fun i => dims (Fin.castAdd m i)))
                  (fun i => Pi.single (eIdx p (Fin.castAdd m i)) (1 : K)) :=
              (Fintype.sum_equiv eIdx _ _ fun _ => rfl).symm
        _ = ∑ idx_d : ∀ i : Fin d, Fin (dims (Fin.castAdd m i)),
              ∑ idx_m : ∀ r : Fin m, Fin (dims (Fin.natAdd d r)),
                (c (eIdx (idx_d, idx_m)) * ∏ r : Fin m, ξ_c r (idx_m r)) •
                  tprod K (s := finSpace K (fun i => dims (Fin.castAdd m i)))
                    (fun i => Pi.single (idx_d i) (1 : K)) := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun idx_d _ => Finset.sum_congr rfl fun idx_m _ => ?_
              have hL : ∀ i, eIdx (idx_d, idx_m) (Fin.castAdd m i) = idx_d i := fun i => by
                dsimp only [eIdx, Equiv.coe_fn_mk]; exact Fin.addCases_left i
              have hR : ∀ r, eIdx (idx_d, idx_m) (Fin.natAdd d r) = idx_m r := fun r => by
                dsimp only [eIdx, Equiv.coe_fn_mk]; exact Fin.addCases_right r
              simp only [hL, hR]
        _ = ∑ idx_d : ∀ i : Fin d, Fin (dims (Fin.castAdd m i)),
              (∑ idx_m : ∀ r : Fin m, Fin (dims (Fin.natAdd d r)),
                c (Fin.addCases (motive := fun s => Fin (dims s)) idx_d idx_m) * ∏ r : Fin m, ξ_c r (idx_m r)) •
                tprod K (s := finSpace K (fun i => dims (Fin.castAdd m i)))
                  (fun i => Pi.single (idx_d i) (1 : K)) :=
              Finset.sum_congr rfl fun idx_d _ => Finset.sum_smul.symm
    exact (h1.trans h2).trans h3
  dsimp only [applyClosure, coordTensor, mkFinObj] at ht ⊢
  congr 1

/-- Uniform upper bound on `Price.eval (some H) (coordTensor F n c)` depending only on `n`. -/
private lemma coordTensor_eval_upper_bound {F : Type} [Field F] {d : ℕ} (hd : 1 < d)
    (H : ScalePrice F d hd) (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → F)
    (hc : (coordTensor F n c).t ≠ 0) :
    Price.eval (some H) (coordTensor F n c) ≤
      H.scale * Real.log ((Fintype.card (∀ s, Fin (n s)) : ℕ) : ℝ) := by
  obtain ⟨idx₀, _⟩ := (coordTensor_ne_zero_iff n c).mp hc
  let N : ℕ := Fintype.card (∀ s, Fin (n s))
  have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨idx₀⟩
  let e : Fin N ≃ (∀ s, Fin (n s)) := (Fintype.equivFin _).symm
  let f : Fin N → PiTensorProduct F (finSpace F n) :=
    fun j => c (e j) • tprod F (s := finSpace F n) (fun s => Pi.single (e j s) (1 : F))
  have hsum_eq : (coordTensor F n c).t = ∑ j : Fin N, f j := by
    change (∑ idx, c idx • tprod F (s := finSpace F n) (fun s => Pi.single (idx s) (1 : F))) = ∑ j, f j
    exact (Fintype.sum_equiv e f _ fun _ => rfl).symm
  have hne_sum : (∑ j : Fin N, f j) ≠ 0 := hsum_eq ▸ hc
  have hone0 : Price.eval (some H) MME.TensorObj.oneObj = 0 := by
    have h0 := (price_basics.1 F hd (some H)).2.2.2.2.1 MME.TensorObj.oneObj 0 (oneObj_t_ne_zero hd)
    simpa [kronPow] using h0
  have hfj : ∀ j : Fin N, f j ≠ 0 → Price.eval (some H) (mkFinObj F n (f j)) ≤ 0 := fun j hfj_ne => by
    have hR : MME.TensorObj.Restrict (mkFinObj F n (f j)) MME.TensorObj.oneObj := by
      let s₀ : Fin d := ⟨0, by omega⟩
      let g : ∀ s : Fin d, F →ₗ[F] finSpace F n s := fun s =>
        LinearMap.toSpanSingleton F (finSpace F n s)
          ((if s = s₀ then c (e j) else 1) • Pi.single (e j s) (1 : F))
      refine ⟨g, ?_⟩
      show PiTensorProduct.map g (tprod F (fun _ => (1 : F))) = f j
      rw [PiTensorProduct.map_tprod]
      have hvec : (fun s => g s 1) =
          Function.update (fun s => Pi.single (e j s) (1 : F)) s₀
            (c (e j) • Pi.single (e j s₀) (1 : F)) := funext fun s => by
        dsimp only [g, LinearMap.toSpanSingleton_apply, one_smul]
        by_cases hs : s = s₀
        · subst hs; simp
        · simp [hs]
      rw [hvec, MultilinearMap.map_update_smul]
      congr 1; congr 1; funext s
      by_cases hs : s = s₀
      · subst hs; simp
      · simp [Function.update_of_ne hs]
    have hle := (price_basics.1 F hd (some H)).2.2.1 _ _ hR hfj_ne
    linarith [hone0]
  have hbd := (price_basics.1 F hd (some H)).2.2.2.2.2.2 n hN f 0 hne_sum hfj
  have hobj_eq : coordTensor F n c = mkFinObj F n (∑ j : Fin N, f j) := by
    dsimp only [coordTensor, mkFinObj]; congr 1
  rw [hobj_eq]; simpa only [zero_add, Price.scale] using hbd

/-! ### `RingR` evaluation at `t = 1`, support degree bounds, and `RingHom` commutativity -/

private lemma ringR_eq_sum_single {F : Type} [Field F] (a : RingR F) :
    a = ∑ q ∈ a.coeff.support, AddMonoidAlgebra.single q (a.coeff q) := by
  have hcoeff_sum : ∀ {α : Type} (s : Finset α) (f : α → RingR F) (j : ℚ),
      (∑ q ∈ s, f q).coeff j = ∑ q ∈ s, (f q).coeff j := by
    intro α s f j; induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have hadd := congrArg (fun g => g j) (AddMonoidAlgebra.coeff_add (f i) (∑ q ∈ s, f q))
      change (f i + ∑ q ∈ s, f q).coeff j = (f i).coeff j + (∑ q ∈ s, f q).coeff j at hadd
      rw [hadd, ih]
  apply AddMonoidAlgebra.coeff_injective; ext j
  rw [hcoeff_sum]
  by_cases hj : j ∈ a.coeff.support
  · rw [Finset.sum_eq_single j]
    · simp [AddMonoidAlgebra.coeff_single]
    · intro q _ hqj; simp [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hqj.symm]
    · intro h; exact absurd hj h
  · rw [Finsupp.notMem_support_iff.mp hj]
    symm; refine Finset.sum_eq_zero fun q hq => ?_
    have hqj : q ≠ j := fun h => hj (h ▸ hq)
    simp [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hqj.symm]

/-- Ring homomorphism `t ↦ 1` from `RingR F` to `FieldE F`. -/
private noncomputable def eval1R (F : Type) [Field F] : RingR F →+* FieldE F := by
  let ev (a : RingR F) : FieldE F := a.coeff.sum (fun _ e => e)
  have hev_single : ∀ (q : ℚ) (e : FieldE F), ev (AddMonoidAlgebra.single q e) = e := fun q e => by
    dsimp only [ev]; rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]
  have hev_add : ∀ a b : RingR F, ev (a + b) = ev a + ev b := fun a b => by
    dsimp only [ev]; rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have hev_sum : ∀ {α : Type} (s : Finset α) (f : α → RingR F), ev (∑ i ∈ s, f i) = ∑ i ∈ s, ev (f i) := by
    intro α s f; induction s using Finset.induction_on with
    | empty => dsimp only [ev]; simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hev_add, ih]
  refine
    { toFun := ev
      map_one' := by
        change ev (AddMonoidAlgebra.single (0 : ℚ) (1 : FieldE F)) = 1
        exact hev_single 0 1
      map_zero' := by dsimp only [ev]; simp
      map_add' := hev_add
      map_mul' := fun a b => by
        conv_lhs => rw [ringR_eq_sum_single a, ringR_eq_sum_single b, Finset.sum_mul]
        rw [hev_sum]
        have hstep : ∀ q ∈ a.coeff.support,
            ev (AddMonoidAlgebra.single q (a.coeff q) * ∑ r ∈ b.coeff.support, AddMonoidAlgebra.single r (b.coeff r)) =
              a.coeff q * ev b := fun q _ => by
          rw [Finset.mul_sum, hev_sum]
          have h1 : ∀ r ∈ b.coeff.support,
              ev (AddMonoidAlgebra.single q (a.coeff q) * AddMonoidAlgebra.single r (b.coeff r)) =
                a.coeff q * b.coeff r := fun r _ => by
            rw [AddMonoidAlgebra.single_mul_single, hev_single]
          rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]; rfl
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul]; rfl }

private lemma eval1R_apply {F : Type} [Field F] (a : RingR F) :
    eval1R F a = a.coeff.sum (fun _ e => e) := rfl

private lemma eval1R_single {F : Type} [Field F] (q : ℚ) (e : FieldE F) :
    eval1R F (AddMonoidAlgebra.single q e) = e := by
  rw [eval1R_apply, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]

private lemma eval1R_algebraMap_E {F : Type} [Field F] (e : FieldE F) :
    eval1R F (algebraMap (FieldE F) (RingR F) e) = e :=
  eval1R_single 0 e

private lemma eval1R_algebraMap_F {F : Type} [Field F] (c : F) :
    eval1R F (algebraMap F (RingR F) c) = algebraMap F (FieldE F) c := by
  rw [IsScalarTower.algebraMap_apply F (FieldE F) (RingR F), eval1R_algebraMap_E]

private def SuppLe {F : Type} [Field F] (a : RingR F) (M : ℚ) : Prop :=
  ∀ j ∈ a.coeff.support, j ≤ M

private lemma suppLe_zero {F : Type} [Field F] (M : ℚ) : SuppLe (0 : RingR F) M := by
  intro j hj; simp at hj

private lemma suppLe_mono {F : Type} [Field F] {a : RingR F} {M₁ M₂ : ℚ}
    (ha : SuppLe a M₁) (h12 : M₁ ≤ M₂) : SuppLe a M₂ := fun j hj => le_trans (ha j hj) h12

private lemma suppLe_single {F : Type} [Field F] (q : ℚ) (e : FieldE F) {M : ℚ} (hq : q ≤ M) :
    SuppLe (AddMonoidAlgebra.single q e) M := by
  intro j hj
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single] at hj
  by_cases hqj : q = j
  · exact hqj ▸ hq
  · exfalso; exact hj (Finsupp.single_eq_of_ne (Ne.symm hqj))

private lemma suppLe_algebraMap_E {F : Type} [Field F] (e : FieldE F) {M : ℚ} (hM : 0 ≤ M) :
    SuppLe (algebraMap (FieldE F) (RingR F) e) M := suppLe_single 0 e hM

private lemma suppLe_algebraMap_F {F : Type} [Field F] (c : F) {M : ℚ} (hM : 0 ≤ M) :
    SuppLe (algebraMap F (RingR F) c) M := by
  rw [IsScalarTower.algebraMap_apply F (FieldE F) (RingR F)]; exact suppLe_algebraMap_E _ hM

private lemma suppLe_add {F : Type} [Field F] {a b : RingR F} {M : ℚ}
    (ha : SuppLe a M) (hb : SuppLe b M) : SuppLe (a + b) M := by
  intro j hj
  by_contra hnot
  have h1 : a.coeff j = 0 := Finsupp.notMem_support_iff.mp fun h => hnot (ha j h)
  have h2 : b.coeff j = 0 := Finsupp.notMem_support_iff.mp fun h => hnot (hb j h)
  have hadd : (a + b).coeff j = a.coeff j + b.coeff j :=
    congrArg (fun g => g j) (AddMonoidAlgebra.coeff_add a b)
  rw [Finsupp.mem_support_iff, hadd, h1, h2, add_zero] at hj
  exact hj rfl

private lemma suppLe_sum {F : Type} [Field F] {α : Type*} {s : Finset α} {f : α → RingR F} {M : ℚ}
    (hf : ∀ i ∈ s, SuppLe (f i) M) : SuppLe (∑ i ∈ s, f i) M := by
  induction s using Finset.induction_on with
  | empty => simpa using suppLe_zero (F := F) M
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact suppLe_add (hf i (Finset.mem_insert_self i s))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma suppLe_mul {F : Type} [Field F] {a b : RingR F} {Ma Mb : ℚ}
    (ha : SuppLe a Ma) (hb : SuppLe b Mb) : SuppLe (a * b) (Ma + Mb) := by
  intro j hj
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul] at hj
  by_contra hnot
  apply hj
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun m₁ hm₁ => ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
  rw [if_neg]
  intro heq
  exact hnot (heq ▸ add_le_add (ha m₁ hm₁) (hb m₂ hm₂))

private lemma suppLe_pow {F : Type} [Field F] {a : RingR F} {M : ℚ}
    (ha : SuppLe a M) (n : ℕ) : SuppLe (a ^ n) ((n : ℚ) * M) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    change SuppLe (AddMonoidAlgebra.single (0 : ℚ) (1 : FieldE F)) 0
    exact suppLe_single 0 1 (le_refl 0)
  | succ n ihn =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact suppLe_mul ihn ha

private lemma suppLe_eval₂ {F : Type} [Field F] {p : Polynomial F} {a : RingR F} {r : ℚ}
    (hr : 0 ≤ r) (ha : SuppLe a r) :
    SuppLe (p.eval₂ (algebraMap F (RingR F)) a) ((p.natDegree : ℚ) * r) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine suppLe_sum fun k hk => ?_
  have hk_le : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 := suppLe_mul (suppLe_algebraMap_F (p.coeff k) (le_refl 0)) (suppLe_pow ha k)
  rw [zero_add] at h1
  exact suppLe_mono h1 (mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le) hr)

private lemma coordObj_entry_eq_of_eq {R : Type} {m : ℕ} {X Y : CoordObj R m} (h : X = Y)
    (idx : ∀ s, Fin (X.dims s)) :
    X.entry idx = Y.entry (fun s => Fin.cast (by rw [h]) (idx s)) := by
  subst h; rfl

private lemma suppLe_kronFold {F : Type} [Field F] {m : ℕ} (M : ℚ) (hM : 0 ≤ M) :
    ∀ (a : ℕ) (g : Fin a → CoordObj (RingR F) m),
      (∀ q idx, SuppLe ((g q).entry idx) M) →
      ∀ idx, SuppLe ((CoordObj.kronFold a g).entry idx) ((a : ℚ) * M)
  | 0, g, _, idx => by
    have h0 : CoordObj.kronFold 0 g = CoordObj.one := Fin.foldl_zero _ _
    rw [coordObj_entry_eq_of_eq h0 idx, Nat.cast_zero, zero_mul]
    change SuppLe (AddMonoidAlgebra.single (0 : ℚ) (1 : FieldE F)) 0
    exact suppLe_single 0 1 (le_refl 0)
  | a + 1, g, hg, idx => by
    have hs : CoordObj.kronFold (a + 1) g =
        CoordObj.kron (CoordObj.kronFold a (fun q => g q.castSucc)) (g (Fin.last a)) :=
      Fin.foldl_succ_last (fun acc r => CoordObj.kron acc (g r)) CoordObj.one
    rw [coordObj_entry_eq_of_eq hs idx, Nat.cast_succ, add_mul, one_mul]
    exact suppLe_mul (suppLe_kronFold M hM a (fun q => g q.castSucc) (fun q => hg q.castSucc) _) (hg (Fin.last a) _)

private lemma suppLe_kronPowCoord {F : Type} [Field F] {m : ℕ} {dims : Fin m → ℕ}
    {c : (∀ s, Fin (dims s)) → RingR F} {M : ℚ} (hc : ∀ idx, SuppLe (c idx) M) :
    ∀ (n : ℕ) (idx : ∀ s, Fin (dims s ^ n)),
      SuppLe (CoordObj.kronPowCoord c n idx) ((n : ℚ) * M)
  | 0, _ => by
    rw [Nat.cast_zero, zero_mul]
    change SuppLe (AddMonoidAlgebra.single (0 : ℚ) (1 : FieldE F)) 0
    exact suppLe_single 0 1 (le_refl 0)
  | n + 1, idx => by
    rw [Nat.cast_succ, add_mul, one_mul]
    exact suppLe_mul (suppLe_kronPowCoord hc n _) (hc _)

private lemma kronFold_dims_eq {R₁ R₂ : Type} [CommSemiring R₁] [CommSemiring R₂] {m : ℕ} :
    ∀ (b : ℕ) (dims : Fin b → Fin m → ℕ)
      (c₁ : ∀ q, (∀ s, Fin (dims q s)) → R₁) (c₂ : ∀ q, (∀ s, Fin (dims q s)) → R₂),
      (CoordObj.kronFold b (fun q => (⟨dims q, c₁ q⟩ : CoordObj R₁ m))).dims =
      (CoordObj.kronFold b (fun q => (⟨dims q, c₂ q⟩ : CoordObj R₂ m))).dims
  | 0, _, _, _ => rfl
  | b + 1, dims, c₁, c₂ => by
    simp only [CoordObj.kronFold, Fin.foldl_succ_last, CoordObj.kron]
    funext s; congr 1
    exact congrFun (kronFold_dims_eq b (fun q => dims q.castSucc) (fun q => c₁ q.castSucc) (fun q => c₂ q.castSucc)) s

private lemma coordObj_map_kron {R₁ R₂ : Type} [CommSemiring R₁] [CommSemiring R₂]
    (φ : R₁ →+* R₂) {m : ℕ}
    (A₁ : CoordObj R₁ m) (A₂ : CoordObj R₂ m) (hAd : A₁.dims = A₂.dims)
    (hAe : ∀ idx, φ (A₁.entry idx) = A₂.entry (fun s => Fin.cast (congrFun hAd s) (idx s)))
    (B₁ : CoordObj R₁ m) (B₂ : CoordObj R₂ m) (hBd : B₁.dims = B₂.dims)
    (hBe : ∀ idx, φ (B₁.entry idx) = B₂.entry (fun s => Fin.cast (congrFun hBd s) (idx s)))
    (hd : (CoordObj.kron A₁ B₁).dims = (CoordObj.kron A₂ B₂).dims)
    (idx : ∀ s, Fin ((CoordObj.kron A₁ B₁).dims s)) :
    φ ((CoordObj.kron A₁ B₁).entry idx) =
      (CoordObj.kron A₂ B₂).entry (fun s => Fin.cast (congrFun hd s) (idx s)) := by
  cases A₁ with | mk dA₁ eA₁ =>
  cases A₂ with | mk dA₂ eA₂ =>
  cases B₁ with | mk dB₁ eB₁ =>
  cases B₂ with | mk dB₂ eB₂ =>
  dsimp only at hAd hBd hAe hBe
  subst hAd; subst hBd
  change φ (eA₁ _ * eB₁ _) = eA₂ _ * eB₂ _
  rw [map_mul, hAe, hBe]; rfl

/-- Generic `RingHom` commutativity with `CoordObj.kronFold`, `kronPowCoord`, and `closeCoord`. -/
private lemma ringHom_kronFold {R₁ R₂ : Type} [CommSemiring R₁] [CommSemiring R₂]
    (φ : R₁ →+* R₂) {m : ℕ} :
    ∀ (a : ℕ) (dims : Fin a → Fin m → ℕ) (c : ∀ q : Fin a, (∀ s, Fin (dims q s)) → R₁)
      (idx : ∀ s, Fin ((CoordObj.kronFold a (fun q => (⟨dims q, c q⟩ : CoordObj R₁ m))).dims s)),
      φ ((CoordObj.kronFold a (fun q => (⟨dims q, c q⟩ : CoordObj R₁ m))).entry idx) =
        (CoordObj.kronFold a (fun q => (⟨dims q, fun i => φ (c q i)⟩ : CoordObj R₂ m))).entry
          (fun s => Fin.cast (congrFun (kronFold_dims_eq a dims c (fun q i => φ (c q i))) s) (idx s)) := by
  intro a; induction a with
  | zero =>
    intro dims c idx
    have hL : CoordObj.kronFold 0 (fun q => (⟨dims q, c q⟩ : CoordObj R₁ m)) = CoordObj.one := Fin.foldl_zero _ _
    have hR : CoordObj.kronFold 0 (fun q => (⟨dims q, fun i => φ (c q i)⟩ : CoordObj R₂ m)) = CoordObj.one := Fin.foldl_zero _ _
    rw [coordObj_entry_eq_of_eq hL idx, coordObj_entry_eq_of_eq hR]
    exact map_one φ
  | succ a iha =>
    intro dims c idx
    have hL : CoordObj.kronFold (a + 1) (fun q => (⟨dims q, c q⟩ : CoordObj R₁ m)) =
        CoordObj.kron (CoordObj.kronFold a (fun q => ⟨dims q.castSucc, c q.castSucc⟩))
          ⟨dims (Fin.last a), c (Fin.last a)⟩ :=
      Fin.foldl_succ_last _ _
    have hR : CoordObj.kronFold (a + 1) (fun q => (⟨dims q, fun i => φ (c q i)⟩ : CoordObj R₂ m)) =
        CoordObj.kron (CoordObj.kronFold a (fun q => ⟨dims q.castSucc, fun i => φ (c q.castSucc i)⟩))
          ⟨dims (Fin.last a), fun i => φ (c (Fin.last a) i)⟩ :=
      Fin.foldl_succ_last _ _
    rw [coordObj_entry_eq_of_eq hL idx, coordObj_entry_eq_of_eq hR]
    have hstep := coordObj_map_kron φ
      (CoordObj.kronFold a (fun q => ⟨dims q.castSucc, c q.castSucc⟩))
      (CoordObj.kronFold a (fun q => ⟨dims q.castSucc, fun i => φ (c q.castSucc i)⟩))
      (kronFold_dims_eq a (fun q => dims q.castSucc) (fun q => c q.castSucc) (fun q i => φ (c q.castSucc i)))
      (iha (fun q => dims q.castSucc) (fun q => c q.castSucc))
      ⟨dims (Fin.last a), c (Fin.last a)⟩
      ⟨dims (Fin.last a), fun i => φ (c (Fin.last a) i)⟩
      rfl (fun _ => rfl)
      (by
        funext s; dsimp only [CoordObj.kron]
        rw [congrFun (kronFold_dims_eq a (fun q => dims q.castSucc) (fun q => c q.castSucc) (fun q i => φ (c q.castSucc i))) s])
      (fun s => Fin.cast (by rw [hL]) (idx s))
    rw [hstep]; congr 1

private lemma ringHom_kronFold_eq {R₁ R₂ : Type} [CommSemiring R₁] [CommSemiring R₂]
    (φ : R₁ →+* R₂) {m : ℕ} (a : ℕ) (dims : Fin a → Fin m → ℕ)
    (c₁ : ∀ q : Fin a, (∀ s, Fin (dims q s)) → R₁)
    (c₂ : ∀ q : Fin a, (∀ s, Fin (dims q s)) → R₂)
    (hc : ∀ q i, φ (c₁ q i) = c₂ q i)
    (hd : (CoordObj.kronFold a (fun q => (⟨dims q, c₁ q⟩ : CoordObj R₁ m))).dims =
          (CoordObj.kronFold a (fun q => (⟨dims q, c₂ q⟩ : CoordObj R₂ m))).dims)
    (idx : ∀ s, Fin ((CoordObj.kronFold a (fun q => (⟨dims q, c₁ q⟩ : CoordObj R₁ m))).dims s)) :
    φ ((CoordObj.kronFold a (fun q => (⟨dims q, c₁ q⟩ : CoordObj R₁ m))).entry idx) =
      (CoordObj.kronFold a (fun q => (⟨dims q, c₂ q⟩ : CoordObj R₂ m))).entry
        (fun s => Fin.cast (congrFun hd s) (idx s)) := by
  have hceq : (fun q i => φ (c₁ q i)) = c₂ := funext fun q => funext fun i => hc q i
  subst hceq
  exact (ringHom_kronFold φ a dims c₁ idx).trans (congrArg _ (funext fun s => Fin.ext rfl))

private lemma ringHom_kronPowCoord {R₁ R₂ : Type} [CommSemiring R₁] [CommSemiring R₂]
    (φ : R₁ →+* R₂) {m : ℕ} {dims : Fin m → ℕ} (c : (∀ s, Fin (dims s)) → R₁) :
    ∀ (n : ℕ) (idx : ∀ s, Fin (dims s ^ n)),
      φ (CoordObj.kronPowCoord c n idx) = CoordObj.kronPowCoord (fun i => φ (c i)) n idx
  | 0, _ => map_one φ
  | n + 1, idx => by
    change φ (CoordObj.kronPowCoord c n _ * c _) = _
    rw [map_mul, ringHom_kronPowCoord φ c n]

private lemma ringHom_closeCoord {R₁ R₂ : Type} [CommSemiring R₁] [CommSemiring R₂]
    (φ : R₁ →+* R₂) {d m : ℕ} {dims : Fin (d + m) → ℕ}
    (c : (∀ s, Fin (dims s)) → R₁) (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j)) → R₁)
    (idx_d : ∀ i : Fin d, Fin (dims (Fin.castAdd m i))) :
    φ (CoordObj.closeCoord c ξ idx_d) =
      CoordObj.closeCoord (fun i => φ (c i)) (fun j i => φ (ξ j i)) idx_d := by
  dsimp only [CoordObj.closeCoord]
  rw [map_sum]; refine Finset.sum_congr rfl fun idx_m _ => ?_
  rw [map_mul, map_prod]

private lemma pVal_val_congr_dims {F : Type} [Field F] [Infinite F] {d : ℕ} {hd : 1 < d} {H : ScalePrice F d hd}
    (L : LaurentCtx F hd H) {n₁ n₂ : Fin d → ℕ} (hn : n₁ = n₂)
    (c₁ : (∀ s, Fin (n₁ s)) → FieldK F) (c₂ : (∀ s, Fin (n₂ s)) → FieldK F)
    (hc : ∀ idx, c₁ idx = c₂ (fun s => Fin.cast (congrFun hn s) (idx s))) :
    L.p n₁ c₁ = L.p n₂ c₂ := by
  subst hn; have hc' : c₁ = c₂ := funext hc; subst hc'; rfl

private lemma kronPowCoord_congr_dims {R : Type} [CommSemiring R] {m : ℕ}
    {n₁ n₂ : Fin m → ℕ} (hn : n₁ = n₂)
    (c₁ : (∀ s, Fin (n₁ s)) → R) (c₂ : (∀ s, Fin (n₂ s)) → R)
    (hc : ∀ idx, c₁ idx = c₂ (fun s => Fin.cast (congrFun hn s) (idx s)))
    (k : ℕ) (idx : ∀ s, Fin (n₁ s ^ k)) :
    CoordObj.kronPowCoord c₁ k idx =
      CoordObj.kronPowCoord c₂ k (fun s => Fin.cast (by rw [congrFun hn s]) (idx s)) := by
  subst hn; have hc' : c₁ = c₂ := funext hc; subst hc'; rfl

private lemma closeCoord_congr_dims {R : Type} [CommSemiring R] {d m : ℕ}
    {n₁ n₂ : Fin (d + m) → ℕ} (hn : n₁ = n₂)
    (c₁ : (∀ s, Fin (n₁ s)) → R) (c₂ : (∀ s, Fin (n₂ s)) → R)
    (hc : ∀ idx, c₁ idx = c₂ (fun s => Fin.cast (congrFun hn s) (idx s)))
    (ξ₁ : ∀ j : Fin m, Fin (n₁ (Fin.natAdd d j)) → R)
    (ξ₂ : ∀ j : Fin m, Fin (n₂ (Fin.natAdd d j)) → R)
    (hξ : ∀ j i, ξ₁ j i = ξ₂ j (Fin.cast (congrFun hn _) i))
    (idx_d : ∀ i : Fin d, Fin (n₁ (Fin.castAdd m i))) :
    CoordObj.closeCoord c₁ ξ₁ idx_d =
      CoordObj.closeCoord c₂ ξ₂ (fun i => Fin.cast (congrFun hn _) (idx_d i)) := by
  subst hn
  have hc' : c₁ = c₂ := funext hc
  have hξ' : ξ₁ = ξ₂ := funext fun j => funext fun i => hξ j i
  subst hc'; subst hξ'; rfl

/-- **Theorem 4.1 Step 3a (Single polynomial family synchronization):**
Under `MME.matMulExp F < 9 / 4`, a pointwise bound `β_H(U(c)) ≤ B` on a nonzero polynomial family `U(c)`
synchronizes across arbitrary parameters `σ : Fin a → F`: `β_H(⨂_q U(σ q)) ≤ a * B`. -/
private lemma single_poly_family_sync {F : Type} [Field F] [Infinite F]
    (hOmega : MME.matMulExp F < (9 : ℝ) / 4)
    (hBusProp : BusPropType F) (hProp4Star : Prop4StarType F)
    {d : ℕ} (hd : 1 < d) (H : ScalePrice F d hd)
    (n_U : Fin (d + 1) → ℕ)
    (U_poly : (∀ s : Fin (d + 1), Fin (n_U s)) → Polynomial F)
    (hU_ne : ∃ idx, U_poly idx ≠ 0)
    (B : ℝ)
    (hB : ∀ c : F, (coordTensor F n_U (fun idx => (U_poly idx).eval c)).t ≠ 0 →
      Price.betaLower (some H) (coordTensor F n_U (fun idx => (U_poly idx).eval c)) ≤ B)
    (a : ℕ) (ha : 0 < a) (σ : Fin a → F) :
    Price.betaLower (some H)
      (Fin.foldl a (fun acc q => MME.TensorObj.kron acc
        (coordTensor F n_U (fun idx => (U_poly idx).eval (σ q)))) MME.TensorObj.oneObj) ≤
      (a : ℝ) * B := by
  -- First note `0 ≤ B` (pick `c₀ : F` where `U_poly` does not vanish).
  have hB_nn : 0 ≤ B := by
    obtain ⟨idx₀, hidx₀⟩ := hU_ne
    have hinf : (Set.univ : Set F).Infinite := Set.infinite_univ
    have hfin : { c : F | (U_poly idx₀).eval c = 0 }.Finite := by
      refine Set.Finite.subset (U_poly idx₀).roots.toFinset.finite_toSet fun c hc => ?_
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hidx₀).mpr hc)
    obtain ⟨c₀, _, hc₀⟩ := (hinf.sdiff hfin).nonempty
    have hT0 : (coordTensor F n_U (fun idx => (U_poly idx).eval c₀)).t ≠ 0 :=
      (coordTensor_ne_zero_iff n_U _).mpr ⟨idx₀, hc₀⟩
    have hbl_nn : 0 ≤ Price.betaLower (some H) (coordTensor F n_U (fun idx => (U_poly idx).eval c₀)) := by
      obtain ⟨P_ext, _, _, hAtt⟩ := (price_extension_amalgamation.2.1 F hd (some H) _ hT0).1
      rw [← hAtt]; exact (price_basics.1 F (by omega) P_ext).2.1 _ hT0
    linarith [hB c₀ hT0]
  obtain ⟨L⟩ := exists_laurentCtx F hd H
  -- Step 1: From `exists_pinning_sites` + `pinning_sites_frozen`, get `β_p(⨂ U(s + t^r u_q)) ≤ a * B` for all `r > 0`.
  have hbeta_K : ∀ (r : ℚ) (hr : 0 < r),
      L.pVal.betaVal (CoordObj.kronFold a fun q => LaurentCtx.pinUK n_U U_poly (L.sVar + tPowK F r * L.uVar q.1)) ≤
        (a : ℝ) * B := fun r hr => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((a : ℝ) * H.scale * Real.log 3 / ε)
    let M : ℕ := M₀ + 1
    have hM : 0 < M := Nat.succ_pos M₀
    have hValExt := fun {d₀ : ℕ} (hd₀ : 0 < d₀) p₀ hp₀ =>
      SimpleOmega94.frozen_valued_ext (FieldK F) L.ν L.ν_zero L.ν_eq_top L.ν_mul L.ν_add L.ν_neg
        (tPowK F) L.ν_tPow H.scale H.scale_pos hd₀ p₀ hp₀
    have hPinCore := SimpleOmega94.frozen_pinning_core F (FieldK F) (algebraMap F (FieldK F))
      L.ν L.ν_zero L.ν_eq_top L.ν_mul L.ν_add L.ν_neg (tPowK F) L.ν_tPow
      L.algebraMap_F_mem_O H.scale H.scale_pos hd hBusProp hValExt L.p
      ⟨L.p_mono, L.p_kron, L.p_add, L.p_diag, L.p_smul⟩
    have hp_on_F : ∀ (n : Fin d → ℕ) (c_F : (∀ s, Fin (n s)) → F), (∃ idx, c_F idx ≠ 0) →
        L.p n (fun idx => algebraMap F (FieldK F) (c_F idx)) = Price.eval (some H) (coordTensor F n c_F) := fun n c_F hc => by
      have h1 : (fun idx => algebraMap F (FieldK F) (c_F idx)) =
          fun idx => algebraMap (FieldE F) (FieldK F) (algebraMap F (FieldE F) (c_F idx)) :=
        funext fun idx => (IsScalarTower.algebraMap_apply F (FieldE F) (FieldK F) (c_F idx)).symm
      rw [h1, L.p_on_E _ _ (by obtain ⟨idx, h⟩ := hc; exact ⟨idx, (map_ne_zero _).mpr h⟩), L.H_E_on_F _ _ hc]
    obtain ⟨X₀, x, hshift, hperm, hstar, hcont, hdist_le, hcoll⟩ :=
      SimpleOmega94.frozen_pinning_sites F (FieldK F) (algebraMap F (FieldK F)) hd H
        L.ν (tPowK F) (varUK F) L.σ_K L.p
        ⟨L.ν_zero, L.ν_eq_top, L.ν_mul, L.ν_add, L.ν_neg, L.ν_tPow, L.algebraMap_F_mem_O, L.ν_varU⟩
        ⟨L.σ_F, L.σ_tPow, L.σ_varU, L.σ_ν, L.σ_one, L.σ_mul, L.p_perm, L.σ_fin_supp⟩
        ⟨⟨L.p_mono, L.p_kron, L.p_add, L.p_diag, L.p_smul⟩, hp_on_F⟩
        L.betaP_eq_betaPF L.star hBusProp hPinCore n_U U_poly hU_ne M hM B hB
    have hfr : ∀ (h0J : (0 : FieldK F) ∈ L.J) (z : { z : FieldK F // z ∈ L.J }), x z = x ⟨0, h0J⟩ := by
      intro h0J z; by_contra hne
      obtain ⟨X, Λ, hs, hp', hd1, hd2, hst⟩ := SimpleOmega94.frozen_tree_zoom F L.ν
        ⟨L.ν_zero, L.ν_eq_top, L.ν_R, L.ν_mul, L.ν_add, L.ν_neg, L.ν_tPow, L.ν_E, L.ν_varU⟩
        L.σ_K ⟨L.σ_F, L.σ_tPow, L.σ_varU, L.σ_ν, L.σ_one, L.σ_mul, L.σ_fin_supp⟩
        hBusProp H.scale H.scale_pos X₀ x hshift hperm hstar hcont hdist_le (fun _ => ⟨z, hne⟩)
      exact SimpleOmega94.frozen_tree_blowup F hOmega L.ν
        ⟨L.ν_zero, L.ν_eq_top, L.ν_R, L.ν_mul, L.ν_add, L.ν_neg, L.ν_tPow, L.ν_E, L.ν_varU⟩
        L.σ_K ⟨L.σ_F, L.σ_tPow, L.σ_varU, L.σ_ν, L.σ_one, L.σ_mul, L.σ_fin_supp⟩
        hBusProp hProp4Star X Λ hs hp' hd1 hd2 hst
    have hbd_raw := hcoll hfr a ha (fun q => ⟨tPowK F r * L.uVar q.1, L.tPow_uVar_mem_J r hr q.1⟩)
    have hbd : L.pVal.betaVal (CoordObj.kronFold a fun q => LaurentCtx.pinUK n_U U_poly (L.sVar + tPowK F r * L.uVar q.1)) ≤
        (a : ℝ) * (B + H.scale * Real.log 3 / (M : ℝ)) := by
      have heq := kronFold_eq_kronFoldCoord a (fun q idx => (U_poly idx).eval₂ (algebraMap F (FieldK F)) (L.sVar + tPowK F r * L.uVar q.1))
      change L.pVal.betaVal (CoordObj.kronFold a (fun q => (⟨n_U, fun idx => (U_poly idx).eval₂ (algebraMap F (FieldK F)) (L.sVar + tPowK F r * L.uVar q.1)⟩ : CoordObj (FieldK F) (d + 1)))) ≤ _
      rw [heq]; exact hbd_raw
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hlt : (a : ℝ) * H.scale * Real.log 3 / ε < (M : ℝ) := by
      dsimp only [M]; push_cast; linarith
    have hmul := (div_lt_iff₀ hε).mp hlt
    have hε_le : (a : ℝ) * (H.scale * Real.log 3 / (M : ℝ)) ≤ ε := by
      have : (a : ℝ) * (H.scale * Real.log 3 / (M : ℝ)) = (a : ℝ) * H.scale * Real.log 3 / (M : ℝ) := by ring
      rw [this]; exact le_of_lt ((div_lt_iff₀ hM_pos).mpr (by linarith))
    linarith [mul_add (a : ℝ) B (H.scale * Real.log 3 / (M : ℝ))]
  -- Step 2: Apply `Real.sSup_le` to `Price.betaLower (some H) W`.
  let W : MME.TensorObj F (d + 1) :=
    Fin.foldl a (fun acc q => MME.TensorObj.kron acc
      (coordTensor F n_U (fun idx => (U_poly idx).eval (σ q)))) MME.TensorObj.oneObj
  refine Real.sSup_le ?_ (mul_nonneg (Nat.cast_nonneg a) hB_nn)
  rintro val ⟨n, hn, ξ, hcl_ne, rfl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn_pos]
  let W_F : CoordObj F (d + 1) :=
    CoordObj.kronFold a (fun q => (⟨n_U, fun idx => (U_poly idx).eval (σ q)⟩ : CoordObj F (d + 1)))
  have hW_iso : MME.TensorObj.Isomorphic W (coordTensor F W_F.dims W_F.entry) :=
    coordTensor_kronFold_iso a _
  have hWn_iso : MME.TensorObj.Isomorphic (kronPow W n)
      (coordTensor F (fun s => W_F.dims s ^ n) (CoordObj.kronPowCoord W_F.entry n)) :=
    ⟨MME.TensorObj.Restrict.trans (kronPow_iso_kronPow hW_iso n).1 (kronPow_coordTensor_iso W_F.entry n).1,
     MME.TensorObj.Restrict.trans (kronPow_coordTensor_iso W_F.entry n).2 (kronPow_iso_kronPow hW_iso n).2⟩
  obtain ⟨ξ_lin, hcl_R⟩ := applyClosure_restrict_of_restrict hWn_iso.1 ξ
  rw [applyClosure_coordTensor_eq] at hcl_R
  let ξ_c : ∀ j : Fin 1, Fin (W_F.dims (Fin.natAdd d j) ^ n) → F :=
    fun j i => ξ_lin j (Pi.single i (1 : F))
  let dims_d : Fin d → ℕ := fun i => W_F.dims (Fin.castAdd 1 i) ^ n
  let C_F : (∀ i : Fin d, Fin (dims_d i)) → F :=
    CoordObj.closeCoord (CoordObj.kronPowCoord W_F.entry n) ξ_c
  have hCF_t_ne : (coordTensor F dims_d C_F).t ≠ 0 := by
    intro h0; apply hcl_ne; obtain ⟨g, hg⟩ := hcl_R; rw [h0, map_zero] at hg; exact hg.symm
  have hCF_ne : ∃ idx_d, C_F idx_d ≠ 0 := (coordTensor_ne_zero_iff dims_d C_F).mp hCF_t_ne
  have hmono_cl : Price.eval (some H) (applyClosure (kronPow W n) ξ) ≤
      Price.eval (some H) (coordTensor F dims_d C_F) :=
    (price_basics.1 F hd (some H)).2.2.1 _ _ hcl_R hcl_ne
  -- Step 3: Lift `C_F` to `RingR F` at `s + t^r u_q`, bound via `p_eval1_le` and `hbeta_K`, and send `r ↓ 0`.
  let D_U : ℕ := Finset.univ.sup fun idx => (U_poly idx).natDegree
  have hDU : ∀ idx, (U_poly idx).natDegree ≤ D_U := fun idx =>
    Finset.le_sup (f := fun i => (U_poly i).natDegree) (Finset.mem_univ idx)
  have hCF_le_r : ∀ (r : ℚ) (hr : 0 < r),
      Price.eval (some H) (coordTensor F dims_d C_F) ≤
        (a : ℝ) * B * (n : ℝ) + ((n * a * D_U : ℕ) : ℝ) * (r : ℝ) := fun r hr => by
    let s_R : RingR F :=
      algebraMap (FieldE F) (RingR F) (algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) (MvPolynomial.X none))
    let u_R (q : Fin a) : RingR F :=
      AddMonoidAlgebra.single r (algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) (MvPolynomial.X (some q.1)))
    let U_R (q : Fin a) : CoordObj (RingR F) (d + 1) :=
      ⟨n_U, fun idx => (U_poly idx).eval₂ (algebraMap F (RingR F)) (s_R + u_R q)⟩
    let W_R : CoordObj (RingR F) (d + 1) := CoordObj.kronFold a U_R
    have hdims_WF_WR : W_R.dims = W_F.dims := kronFold_dims_eq a (fun _ => n_U) _ _
    let C_R : (∀ i : Fin d, Fin (dims_d i)) → RingR F :=
      CoordObj.closeCoord
        (CoordObj.kronPowCoord (fun idx => W_R.entry (fun s => Fin.cast (congrFun hdims_WF_WR.symm s) (idx s))) n)
        (fun j i => algebraMap F (RingR F) (ξ_c j i))
    -- (a) `eval1R F (C_R idx_d)` equals `algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) (C_mv idx_d)`
    let U_mv (q : Fin a) : CoordObj (MvPolynomial (Option ℕ) F) (d + 1) :=
      ⟨n_U, fun idx => (U_poly idx).eval₂ MvPolynomial.C (MvPolynomial.X none + MvPolynomial.X (some q.1))⟩
    let W_mv : CoordObj (MvPolynomial (Option ℕ) F) (d + 1) := CoordObj.kronFold a U_mv
    have hdims_WF_Wmv : W_mv.dims = W_F.dims := kronFold_dims_eq a (fun _ => n_U) _ _
    let C_mv : (∀ i : Fin d, Fin (dims_d i)) → MvPolynomial (Option ℕ) F :=
      CoordObj.closeCoord
        (CoordObj.kronPowCoord (fun idx => W_mv.entry (fun s => Fin.cast (congrFun hdims_WF_Wmv.symm s) (idx s))) n)
        (fun j i => MvPolynomial.C (ξ_c j i))
    let a_pt : Option ℕ → F := fun o => match o with
      | none => 0
      | some m => if hm : m < a then σ ⟨m, hm⟩ else 0
    have hmv_eval_a : ∀ idx_d, MvPolynomial.eval a_pt (C_mv idx_d) = C_F idx_d := fun idx_d => by
      dsimp only [C_mv, C_F]
      rw [ringHom_closeCoord (MvPolynomial.eval a_pt),
        show (fun i => (MvPolynomial.eval a_pt) (CoordObj.kronPowCoord _ n i)) =
          CoordObj.kronPowCoord (fun i => MvPolynomial.eval a_pt (W_mv.entry (fun s => Fin.cast (congrFun hdims_WF_Wmv.symm s) (i s)))) n from
          funext fun i => ringHom_kronPowCoord (MvPolynomial.eval a_pt) _ n i]
      congr 1
      · congr 1; funext idx
        have hUq : ∀ (q : Fin a) (i : ∀ s, Fin (n_U s)),
            MvPolynomial.eval a_pt ((U_mv q).entry i) = (U_poly i).eval (σ q) := fun q i => by
          dsimp only [U_mv]
          rw [Polynomial.hom_eval₂]
          have hcomp : (MvPolynomial.eval a_pt).comp MvPolynomial.C = RingHom.id F := by
            ext x; simp
          rw [hcomp, Polynomial.eval₂_id]
          simp [a_pt, q.2]
        exact (ringHom_kronFold_eq (MvPolynomial.eval a_pt) a (fun _ => n_U) (fun q => (U_mv q).entry)
          (fun q i => (U_poly i).eval (σ q)) hUq hdims_WF_Wmv
          (fun s => Fin.cast (congrFun hdims_WF_Wmv.symm s) (idx s))).trans
          (congrArg _ (funext fun s => Fin.ext rfl))
      · funext j i; simp
    have hCmv_ne : ∃ idx_d, C_mv idx_d ≠ 0 := by
      obtain ⟨idx_d, hidx_d⟩ := hCF_ne
      exact ⟨idx_d, fun h0 => hidx_d (by rw [← hmv_eval_a idx_d, h0, map_zero])⟩
    have hev1_eq : ∀ idx_d, (C_R idx_d).coeff.sum (fun _ e => e) =
        algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) (C_mv idx_d) := fun idx_d => by
      rw [← eval1R_apply]
      dsimp only [C_R, C_mv]
      rw [ringHom_closeCoord (eval1R F),
        ringHom_closeCoord (algebraMap (MvPolynomial (Option ℕ) F) (FieldE F)),
        show (fun i => (eval1R F) (CoordObj.kronPowCoord _ n i)) =
          CoordObj.kronPowCoord (fun i => eval1R F (W_R.entry (fun s => Fin.cast (congrFun hdims_WF_WR.symm s) (i s)))) n from
          funext fun i => ringHom_kronPowCoord (eval1R F) _ n i,
        show (fun i => algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) (CoordObj.kronPowCoord _ n i)) =
          CoordObj.kronPowCoord (fun i => algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) (W_mv.entry (fun s => Fin.cast (congrFun hdims_WF_Wmv.symm s) (i s)))) n from
          funext fun i => ringHom_kronPowCoord (algebraMap (MvPolynomial (Option ℕ) F) (FieldE F)) _ n i]
      congr 1
      · congr 1; funext idx
        have hUq : ∀ (q : Fin a) (i : ∀ s, Fin (n_U s)),
            eval1R F ((U_R q).entry i) = algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) ((U_mv q).entry i) := fun q i => by
          dsimp only [U_R, U_mv]
          rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂]
          have hc1 : (eval1R F).comp (algebraMap F (RingR F)) = algebraMap F (FieldE F) := by
            ext x; exact eval1R_algebraMap_F x
          have hc2 : (algebraMap (MvPolynomial (Option ℕ) F) (FieldE F)).comp MvPolynomial.C =
              algebraMap F (FieldE F) := by
            ext x; exact (IsScalarTower.algebraMap_apply F (MvPolynomial (Option ℕ) F) (FieldE F) x).symm
          rw [hc1, hc2, map_add, map_add]
          congr 1
          dsimp only [s_R, u_R]
          rw [eval1R_algebraMap_E, eval1R_single]
        let cE : ∀ _ : Fin a, (∀ s, Fin (n_U s)) → FieldE F :=
          fun q i => algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) ((U_mv q).entry i)
        have h1 := ringHom_kronFold_eq (eval1R F) a (fun _ => n_U) (fun q => (U_R q).entry) cE hUq
          (kronFold_dims_eq a (fun _ => n_U) _ _) (fun s => Fin.cast (congrFun hdims_WF_WR.symm s) (idx s))
        have h2 := ringHom_kronFold_eq (algebraMap (MvPolynomial (Option ℕ) F) (FieldE F)) a (fun _ => n_U)
          (fun q => (U_mv q).entry) cE (fun _ _ => rfl)
          (kronFold_dims_eq a (fun _ => n_U) _ _) (fun s => Fin.cast (congrFun hdims_WF_Wmv.symm s) (idx s))
        rw [h1, h2]; congr 1
      · funext j i
        rw [eval1R_algebraMap_F, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    have hev1_ne : ∃ idx_d, (C_R idx_d).coeff.sum (fun _ e => e) ≠ 0 := by
      obtain ⟨idx_d, hidx_d⟩ := hCmv_ne
      refine ⟨idx_d, ?_⟩
      rw [hev1_eq idx_d]
      intro h0
      exact hidx_d (IsFractionRing.injective (MvPolynomial (Option ℕ) F) (FieldE F) (by rwa [map_zero]))
    have hCR_ne : ∃ idx_d, C_R idx_d ≠ 0 := by
      obtain ⟨idx_d, hidx_d⟩ := hev1_ne
      exact ⟨idx_d, fun h0 => hidx_d (by rw [h0, ← eval1R_apply, map_zero])⟩
    -- (b) Support bound `SuppLe (C_R idx_d) ((n * a * D_U : ℕ) * r)`
    have hsupp_U : ∀ (q : Fin a) (idx : ∀ s, Fin (n_U s)),
        SuppLe ((U_R q).entry idx) ((D_U : ℚ) * r) := fun q idx => by
      have hs : SuppLe (s_R + u_R q) r :=
        suppLe_add (suppLe_algebraMap_E _ (le_of_lt hr)) (suppLe_single r _ (le_refl r))
      exact suppLe_mono (suppLe_eval₂ (le_of_lt hr) hs)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hDU idx) (le_of_lt hr))
    have hsupp_CR : ∀ idx_d, SuppLe (C_R idx_d) (((n * a * D_U : ℕ) : ℚ) * r) := fun idx_d => by
      dsimp only [C_R, CoordObj.closeCoord]
      refine suppLe_sum fun idx_m _ => ?_
      refine suppLe_mono (suppLe_mul
        (suppLe_kronPowCoord (fun idx => suppLe_kronFold ((D_U : ℚ) * r) (by positivity) a U_R hsupp_U _) n _)
        (by rw [Fin.prod_univ_one]; exact suppLe_algebraMap_F _ (le_refl 0)))
        (le_of_eq (by push_cast; ring))
    -- (c) `Price.eval (some H) (coordTensor C_F) ≤ Price.eval (some L.H_E) (coordTensor c_eval1)`
    have hH_le_HE : Price.eval (some H) (coordTensor F dims_d C_F) ≤
        Price.eval (some L.H_E) (coordTensor (FieldE F) dims_d (fun idx => (C_R idx).coeff.sum (fun _ e => e))) := by
      rw [show (fun idx => (C_R idx).coeff.sum (fun _ e => e)) =
          fun idx => algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) (C_mv idx) from funext hev1_eq,
        L.H_E_on_mvPoly dims_d C_mv hCmv_ne]
      have hBdd : BddAbove { v : ℝ | ∃ pt : Option ℕ → F,
          (∃ idx, MvPolynomial.eval pt (C_mv idx) ≠ 0) ∧
          v = Price.eval (some H) (coordTensor F dims_d (fun idx => MvPolynomial.eval pt (C_mv idx))) } := by
        refine ⟨H.scale * Real.log ((Fintype.card (∀ i : Fin d, Fin (dims_d i)) : ℕ) : ℝ), ?_⟩
        rintro _ ⟨pt, hpt_ne, rfl⟩
        exact coordTensor_eval_upper_bound hd H dims_d _ ((coordTensor_ne_zero_iff dims_d _).mpr hpt_ne)
      refine le_csSup hBdd ⟨a_pt, ?_, ?_⟩
      · obtain ⟨idx_d, hidx_d⟩ := hCF_ne; exact ⟨idx_d, by rw [hmv_eval_a idx_d]; exact hidx_d⟩
      · congr 1; congr 1; funext idx_d; exact (hmv_eval_a idx_d).symm
    -- (d) `L.p_eval1_le` + `ValuedPrice.le_betaVal` + `hbeta_K`
    have hHE_le_p := L.p_eval1_le dims_d C_R hCR_ne (((n * a * D_U : ℕ) : ℚ) * r) hsupp_CR hev1_ne
    let W_K : CoordObj (FieldK F) (d + 1) :=
      CoordObj.kronFold a fun q => LaurentCtx.pinUK n_U U_poly (L.sVar + tPowK F r * L.uVar q.1)
    have hdims_WF_WK : W_K.dims = W_F.dims := kronFold_dims_eq a (fun _ => n_U) _ _
    have hdims_pow_eq : (fun s => W_F.dims s ^ n) = (fun s => W_K.dims s ^ n) := by
      funext s; rw [congrFun hdims_WF_WK s]
    have hdims_d_eq : dims_d = (fun i => W_K.dims (Fin.castAdd 1 i) ^ n) := by
      funext i; dsimp only [dims_d]; rw [congrFun hdims_WF_WK (Fin.castAdd 1 i)]
    let ξ_K : ∀ j : Fin 1, Fin (W_K.dims (Fin.natAdd d j) ^ n) → FieldK F :=
      fun j i => algebraMap F (FieldK F) (ξ_c j (Fin.cast (by rw [congrFun hdims_WF_WK _]) i))
    have hCR_to_K : ∀ idx_d, algebraMap (RingR F) (FieldK F) (C_R idx_d) =
        (CoordObj.close (CoordObj.kronPow W_K n) ξ_K).entry
          (fun s => Fin.cast (congrFun hdims_d_eq s) (idx_d s)) := fun idx_d => by
      dsimp only [C_R, CoordObj.close, CoordObj.kronPow]
      rw [ringHom_closeCoord (algebraMap (RingR F) (FieldK F)),
        show (fun i => algebraMap (RingR F) (FieldK F) (CoordObj.kronPowCoord _ n i)) =
          CoordObj.kronPowCoord (fun i => algebraMap (RingR F) (FieldK F) (W_R.entry (fun s => Fin.cast (congrFun hdims_WF_WR.symm s) (i s)))) n from
          funext fun i => ringHom_kronPowCoord (algebraMap (RingR F) (FieldK F)) _ n i]
      have hW_eq : ∀ (idx : ∀ s, Fin (W_F.dims s)),
          algebraMap (RingR F) (FieldK F) (W_R.entry (fun s => Fin.cast (congrFun hdims_WF_WR.symm s) (idx s))) =
          W_K.entry (fun s => Fin.cast (congrFun hdims_WF_WK.symm s) (idx s)) := fun idx => by
        have hs_eq : algebraMap (RingR F) (FieldK F) s_R = L.sVar := by
          dsimp only [s_R, LaurentCtx.sVar, varUK]
          rw [← IsScalarTower.algebraMap_apply (FieldE F) (RingR F) (FieldK F)]
        have hUq : ∀ (q : Fin a) (i : ∀ s, Fin (n_U s)),
            algebraMap (RingR F) (FieldK F) ((U_R q).entry i) =
              (LaurentCtx.pinUK n_U U_poly (L.sVar + tPowK F r * L.uVar q.1)).entry i := fun q i => by
          dsimp only [U_R, LaurentCtx.pinUK]
          rw [Polynomial.hom_eval₂]
          have hcomp : (algebraMap (RingR F) (FieldK F)).comp (algebraMap F (RingR F)) =
              algebraMap F (FieldK F) := by
            ext x; exact (IsScalarTower.algebraMap_apply F (RingR F) (FieldK F) x).symm
          have hu_eq : algebraMap (RingR F) (FieldK F) (u_R q) = tPowK F r * L.uVar q.1 := by
            dsimp only [u_R, tPowK, LaurentCtx.uVar, varUK]
            have hsingle : AddMonoidAlgebra.single r (algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) (MvPolynomial.X (some q.1))) =
                AddMonoidAlgebra.single r (1 : FieldE F) *
                  algebraMap (FieldE F) (RingR F) (algebraMap (MvPolynomial (Option ℕ) F) (FieldE F) (MvPolynomial.X (some q.1))) := by
              change _ = AddMonoidAlgebra.single r 1 * AddMonoidAlgebra.single (0 : ℚ) _
              rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul]; simp
            rw [hsingle, map_mul, ← IsScalarTower.algebraMap_apply (FieldE F) (RingR F) (FieldK F)]
          rw [hcomp, map_add, hs_eq, hu_eq]
        exact (ringHom_kronFold_eq (algebraMap (RingR F) (FieldK F)) a (fun _ => n_U) (fun q => (U_R q).entry)
          (fun q => (LaurentCtx.pinUK n_U U_poly (L.sVar + tPowK F r * L.uVar q.1)).entry) hUq
          (hdims_WF_WR.trans hdims_WF_WK.symm)
          (fun s => Fin.cast (congrFun hdims_WF_WR.symm s) (idx s))).trans
          (congrArg _ (funext fun s => Fin.ext rfl))
      exact closeCoord_congr_dims hdims_pow_eq _ _
        (fun idx => kronPowCoord_congr_dims hdims_WF_WK.symm _ W_K.entry hW_eq n idx)
        _ ξ_K (fun j i => by
          dsimp only [ξ_K]
          rw [show Fin.cast (by rw [congrFun hdims_WF_WK _]) (Fin.cast (congrFun hdims_pow_eq (Fin.natAdd d j)) i) = i from Fin.ext rfl]
          exact (IsScalarTower.algebraMap_apply F (RingR F) (FieldK F) (ξ_c j i)).symm) idx_d
    have hp_le_beta : L.p dims_d (fun idx => algebraMap (RingR F) (FieldK F) (C_R idx)) ≤
        (n : ℝ) * L.pVal.betaVal W_K := by
      have hCK_ne : (CoordObj.close (CoordObj.kronPow W_K n) ξ_K).NeZero := by
        obtain ⟨idx_d, hidx_d⟩ := hCR_ne
        refine ⟨fun s => Fin.cast (congrFun hdims_d_eq s) (idx_d s), ?_⟩
        rw [← hCR_to_K idx_d]
        intro h0
        exact hidx_d (IsFractionRing.injective (RingR F) (FieldK F) (by rwa [map_zero]))
      have hWK_ne : W_K.NeZero := by
        by_contra h0; push Not at h0
        obtain ⟨idx_d, hidx_d⟩ := hCK_ne
        apply hidx_d
        dsimp only [CoordObj.close, CoordObj.closeCoord]
        refine Finset.sum_eq_zero fun idx_m _ => ?_
        have hpow0 : ∀ k, 0 < k → ∀ i, CoordObj.kronPowCoord W_K.entry k i = 0 := fun k hk => by
          cases k with
          | zero => omega
          | succ k => intro i; change _ * W_K.entry _ = 0; rw [h0 _, mul_zero]
        rw [hpow0 n hn, zero_mul]
      have hle_b := L.pVal.le_betaVal H.scale_pos (by omega) hWK_ne hn ξ_K
        (fun j i => L.algebraMap_F_mem_O _) hCK_ne
      have hp_eq : L.p dims_d (fun idx => algebraMap (RingR F) (FieldK F) (C_R idx)) =
          L.pVal.val (CoordObj.close (CoordObj.kronPow W_K n) ξ_K) :=
        pVal_val_congr_dims L hdims_d_eq _ _ hCR_to_K
      rw [hp_eq]
      linarith [(div_le_iff₀ hn_pos).mp hle_b]
    have hbeta_bd := hbeta_K r hr
    have hmul_b : (n : ℝ) * L.pVal.betaVal W_K ≤ (a : ℝ) * B * (n : ℝ) := by nlinarith
    have hcast_M : ((((n * a * D_U : ℕ) : ℚ) * r : ℚ) : ℝ) = ((n * a * D_U : ℕ) : ℝ) * (r : ℝ) := by
      push_cast; ring
    rw [hcast_M] at hHE_le_p
    linarith
  -- Step 4: Send `r ↓ 0`!
  have hCF_le : Price.eval (some H) (coordTensor F dims_d C_F) ≤ (a : ℝ) * B * (n : ℝ) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (((n * a * D_U : ℕ) : ℝ) / ε)
    let r : ℚ := 1 / ((N : ℚ) + 1)
    have hr : 0 < r := by dsimp only [r]; positivity
    have h1 := hCF_le_r r hr
    have h2 : ((n * a * D_U : ℕ) : ℝ) * (r : ℝ) ≤ ε := by
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hlt : ((n * a * D_U : ℕ) : ℝ) / ε < (N : ℝ) + 1 := by linarith
      have hmul := (div_lt_iff₀ hε).mp hlt
      have hr_eq : (r : ℝ) = 1 / ((N : ℝ) + 1) := by dsimp only [r]; push_cast; rfl
      rw [hr_eq, mul_one_div]
      exact le_of_lt ((div_lt_iff₀ hN1).mpr (by linarith))
    linarith
  linarith

/-- Extend the pointwise Kronecker lower-extension hypothesis from cofinite `Ω` to all of `F`
via `price_basics` Part (4a) (Zariski closure of sublevel sets). -/
private lemma extend_hyp_from_cofinite {F : Type} [Field F] [Infinite F]
    {k : ℕ} (hk : 1 < k) (H : ScalePrice F k hk)
    {ι : Type} (n : ι → Fin (k + 1) → ℕ)
    (U : ∀ i : ι, (∀ s : Fin (k + 1), Fin (n i s)) → Polynomial F)
    (Ω : Set F) (hΩ : Ωᶜ.Finite) (h_bd : ι → ℝ)
    (hHyp : ∀ (l : List ι) (s : F), l ≠ [] → s ∈ Ω →
      (∀ i ∈ l, (coordTensor F (n i) (fun idx => (U i idx).eval s)).t ≠ 0) →
      Price.betaLower (some H)
        (l.foldr (fun i acc => MME.TensorObj.kron
          (coordTensor F (n i) (fun idx => (U i idx).eval s)) acc) MME.TensorObj.oneObj) ≤
        (l.map h_bd).sum)
    (l : List ι) (hl : l ≠ []) (s₀ : F)
    (hs₀ : ∀ i ∈ l, (coordTensor F (n i) (fun idx => (U i idx).eval s₀)).t ≠ 0) :
    Price.betaLower (some H)
      (l.foldr (fun i acc => MME.TensorObj.kron
        (coordTensor F (n i) (fun idx => (U i idx).eval s₀)) acc) MME.TensorObj.oneObj) ≤
      (l.map h_bd).sum := by
  let T (i : ι) (s : F) : MME.TensorObj F (k + 1) :=
    coordTensor F (n i) (fun idx => (U i idx).eval s)
  -- Show `S_good := Ω ∩ { s | ∀ i ∈ l, (T i s).t ≠ 0 }` has finite complement, hence is infinite.
  have hS_cofin : (Ω ∩ { s : F | ∀ i ∈ l, (T i s).t ≠ 0 })ᶜ.Finite := by
    rw [Set.compl_inter]
    refine hΩ.union ?_
    have hbad_sub : { s : F | ∀ i ∈ l, (T i s).t ≠ 0 }ᶜ ⊆
        ⋃ i ∈ l.toFinset, { s : F | (T i s).t = 0 } := by
      intro s hs; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hs
      obtain ⟨i, hi, h0⟩ := hs
      exact Set.mem_biUnion (List.mem_toFinset.mpr hi) (not_not.mp h0)
    refine Set.Finite.subset (l.toFinset.finite_toSet.biUnion fun i hi => ?_) hbad_sub
    have hi_l : i ∈ l := List.mem_toFinset.mp hi
    obtain ⟨idx, hidx⟩ := (coordTensor_ne_zero_iff (n i) _).mp (hs₀ i hi_l)
    have hU_ne : U i idx ≠ 0 := fun h0 => hidx (by rw [h0, Polynomial.eval_zero])
    refine Set.Finite.subset (U i idx).roots.toFinset.finite_toSet fun s hs => ?_
    have h0 : (U i idx).eval s = 0 := by
      by_contra hne
      exact (coordTensor_ne_zero_iff (n i) _).mpr ⟨idx, hne⟩ hs
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hU_ne).mpr h0)
  have hS_inf : (Ω ∩ { s : F | ∀ i ∈ l, (T i s).t ≠ 0 }).Infinite := by
    have hinf : (Set.univ : Set F).Infinite := Set.infinite_univ
    simpa [Set.sdiff_eq, Set.univ_inter] using hinf.sdiff hS_cofin
  -- Hence `0 ≤ (l.map h_bd).sum`
  have hsum_nn : 0 ≤ (l.map h_bd).sum := by
    obtain ⟨s₁, hs₁Ω, hs₁ne⟩ := hS_inf.nonempty
    let W₁ := l.foldr (fun i acc => MME.TensorObj.kron (T i s₁) acc) MME.TensorObj.oneObj
    have hW₁_ne : W₁.t ≠ 0 := listFoldr_kron_t_ne_zero (by omega) (fun i => T i s₁) l hs₁ne
    obtain ⟨P_ext, _, _, hAtt⟩ := (price_extension_amalgamation.2.1 F hk (some H) W₁ hW₁_ne).1
    have hnn : 0 ≤ Price.betaLower (some H) W₁ := by
      rw [← hAtt]; exact (price_basics.1 F (by omega) P_ext).2.1 W₁ hW₁_ne
    linarith [hHyp l s₁ hl hs₁Ω hs₁ne]
  -- Apply `Real.sSup_le`
  let W (s : F) : MME.TensorObj F (k + 1) :=
    l.foldr (fun i acc => MME.TensorObj.kron (T i s) acc) MME.TensorObj.oneObj
  let W_poly : PolyCoordObj F (k + 1) :=
    PolyCoordObj.kronFold l.length (fun q => ⟨n (l.get q), U (l.get q)⟩)
  have hW_iso : ∀ s : F, MME.TensorObj.Isomorphic (W s)
      (coordTensor F W_poly.dims (fun idx => (W_poly.poly idx).eval s)) := fun s => by
    have h1 := listFoldr_iso_finFoldl (fun i => T i s) l
    have h2 := coordTensor_kronFold_iso l.length (fun q => (⟨n (l.get q), fun idx => (U (l.get q) idx).eval s⟩ : CoordObj F (k + 1)))
    change MME.TensorObj.Isomorphic (W s) (coordTensor F (W_poly.eval s).dims (W_poly.eval s).entry)
    rw [PolyCoordObj.eval_kronFold]
    exact ⟨MME.TensorObj.Restrict.trans h1.1 h2.1, MME.TensorObj.Restrict.trans h2.2 h1.2⟩
  refine Real.sSup_le ?_ hsum_nn
  rintro val ⟨m, hm, ξ, hcl_ne, rfl⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [div_le_iff₀ hm_pos]
  have hWm_iso : MME.TensorObj.Isomorphic (kronPow (W s₀) m)
      (coordTensor F (fun s => W_poly.dims s ^ m) (CoordObj.kronPowCoord (fun idx => (W_poly.poly idx).eval s₀) m)) :=
    ⟨MME.TensorObj.Restrict.trans (kronPow_iso_kronPow (hW_iso s₀) m).1 (kronPow_coordTensor_iso _ m).1,
     MME.TensorObj.Restrict.trans (kronPow_coordTensor_iso _ m).2 (kronPow_iso_kronPow (hW_iso s₀) m).2⟩
  obtain ⟨ξ_lin, hcl_R⟩ := applyClosure_restrict_of_restrict hWm_iso.1 ξ
  rw [applyClosure_coordTensor_eq] at hcl_R
  let ξ_c : ∀ j : Fin 1, Fin (W_poly.dims (Fin.natAdd k j) ^ m) → F :=
    fun j i => ξ_lin j (Pi.single i (1 : F))
  let dims_k : Fin k → ℕ := fun i => W_poly.dims (Fin.castAdd 1 i) ^ m
  let c_poly : (∀ i : Fin k, Fin (dims_k i)) → Polynomial F :=
    CoordObj.closeCoord (CoordObj.kronPowCoord W_poly.poly m) (fun j i => Polynomial.C (ξ_c j i))
  let c_mv : (∀ i : Fin k, Fin (dims_k i)) → MvPolynomial (Fin 1) F :=
    fun idx => Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) (c_poly idx)
  have heval_mv : ∀ (a : Fin 1 → F) (idx : ∀ i : Fin k, Fin (dims_k i)),
      MvPolynomial.eval a (c_mv idx) =
        CoordObj.closeCoord (CoordObj.kronPowCoord (fun idx => (W_poly.poly idx).eval (a 0)) m) ξ_c idx := fun a idx => by
    dsimp only [c_mv, c_poly]
    have h1 : MvPolynomial.eval a (Polynomial.aeval (MvPolynomial.X (0 : Fin 1))
        (CoordObj.closeCoord (CoordObj.kronPowCoord W_poly.poly m) (fun j i => Polynomial.C (ξ_c j i)) idx)) =
        (CoordObj.closeCoord (CoordObj.kronPowCoord W_poly.poly m) (fun j i => Polynomial.C (ξ_c j i)) idx).eval (a 0) := by
      have hcomp : (MvPolynomial.eval a).comp (Polynomial.aeval (MvPolynomial.X (0 : Fin 1))).toRingHom =
          Polynomial.evalRingHom (a 0) := by
        apply Polynomial.ringHom_ext
        · intro x; simp
        · simp
      exact RingHom.congr_fun hcomp _
    rw [h1]
    change (Polynomial.evalRingHom (a 0)) _ = _
    rw [ringHom_closeCoord (Polynomial.evalRingHom (a 0)),
      show (fun i => (Polynomial.evalRingHom (a 0)) (CoordObj.kronPowCoord W_poly.poly m i)) =
        CoordObj.kronPowCoord (fun idx => (W_poly.poly idx).eval (a 0)) m from
        funext fun i => ringHom_kronPowCoord (Polynomial.evalRingHom (a 0)) W_poly.poly m i]
    congr 1; funext j i; simp
  have hC0_ne : (coordTensor F dims_k (fun idx => MvPolynomial.eval ![s₀] (c_mv idx))).t ≠ 0 := by
    have heq : (fun idx => MvPolynomial.eval ![s₀] (c_mv idx)) =
        CoordObj.closeCoord (CoordObj.kronPowCoord (fun idx => (W_poly.poly idx).eval s₀) m) ξ_c :=
      funext fun idx => by rw [heval_mv ![s₀] idx]; rfl
    rw [heq]; intro h0; apply hcl_ne; obtain ⟨g, hg⟩ := hcl_R; rw [h0, map_zero] at hg; exact hg.symm
  have hmono : Price.eval (some H) (applyClosure (kronPow (W s₀) m) ξ) ≤
      Price.eval (some H) (coordTensor F dims_k (fun idx => MvPolynomial.eval ![s₀] (c_mv idx))) := by
    have heq : (fun idx => MvPolynomial.eval ![s₀] (c_mv idx)) =
        CoordObj.closeCoord (CoordObj.kronPowCoord (fun idx => (W_poly.poly idx).eval s₀) m) ξ_c :=
      funext fun idx => by rw [heval_mv ![s₀] idx]; rfl
    rw [heq]; exact (price_basics.1 F hk (some H)).2.2.1 _ _ hcl_R hcl_ne
  -- Apply `price_basics` Part (4a) at `a₀ = ![s₀]`
  have hzar_le : Price.eval (some H) (coordTensor F dims_k (fun idx => MvPolynomial.eval ![s₀] (c_mv idx))) ≤
      (l.map h_bd).sum * (m : ℝ) := by
    refine price_basics.2.2.2.2.2.1 F hk (some H) dims_k c_mv ((l.map h_bd).sum * (m : ℝ)) ![s₀] hC0_ne ?_
    intro g hg
    let g₁ : Polynomial F := MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X) g
    have hg₁_eval : ∀ s : F, g₁.eval s = MvPolynomial.eval (fun _ : Fin 1 => s) g := fun s => by
      have hcomp : (Polynomial.evalRingHom s).comp (MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X)).toRingHom =
          MvPolynomial.eval (fun _ : Fin 1 => s) := by
        apply MvPolynomial.ringHom_ext
        · intro x; simp
        · intro _; simp
      exact RingHom.congr_fun hcomp g
    have hg₁_zero_on_S : ∀ s ∈ (Ω ∩ { s : F | ∀ i ∈ l, (T i s).t ≠ 0 }), g₁.eval s = 0 := by
      rintro s ⟨hsΩ, hsne⟩
      rw [hg₁_eval s]
      refine hg (fun _ => s) ?_
      by_cases hCt : (coordTensor F dims_k (fun idx => MvPolynomial.eval (fun _ => s) (c_mv idx))).t = 0
      · exact Or.inl hCt
      · right
        have hWs_ne : (W s).t ≠ 0 := listFoldr_kron_t_ne_zero (by omega) (fun i => T i s) l hsne
        obtain ⟨P_ext, _, hExt, hAtt⟩ := (price_extension_amalgamation.2.1 F hk (some H) (W s) hWs_ne).1
        have hcl_obj : MME.TensorObj.Restrict
            (relabelObj F (Fin.castAdd 1) (coordTensor F dims_k (fun idx => MvPolynomial.eval (fun _ => s) (c_mv idx))))
            (coordTensor F (fun j => W_poly.dims j ^ m) (CoordObj.kronPowCoord (fun idx => (W_poly.poly idx).eval s) m)) := by
          have heq : (fun idx => MvPolynomial.eval (fun _ => s) (c_mv idx)) =
              CoordObj.closeCoord (CoordObj.kronPowCoord (fun idx => (W_poly.poly idx).eval s) m) ξ_c :=
            funext fun idx => heval_mv (fun _ => s) idx
          rw [heq]
          have hOR := CoordObj.oRestrict_relabel_castAdd_close (O := Set.univ) trivial trivial
            (CoordObj.kronPow (⟨W_poly.dims, fun idx => (W_poly.poly idx).eval s⟩ : CoordObj F (k + 1)) m) ξ_c (fun _ _ => trivial)
          exact MME.TensorObj.Restrict.trans (coordTensor_relabel_iso (Fin.castAdd 1) _).1
            ((coordTensor_restrict_iff _ _).mpr ⟨hOR.choose, hOR.choose_spec.2⟩)
        have hrel_ne : (relabelObj F (Fin.castAdd 1)
            (coordTensor F dims_k (fun idx => MvPolynomial.eval (fun _ => s) (c_mv idx)))).t ≠ 0 := by
          intro h0
          have hc_ne := (coordTensor_ne_zero_iff dims_k _).mp hCt
          apply (coordTensor_ne_zero_iff _ _).mpr (CoordObj.relabel_neZero (Fin.castAdd 1) (X := ⟨dims_k, _⟩) hc_ne)
          obtain ⟨φ, hφ⟩ := (coordTensor_relabel_iso (Fin.castAdd 1) (⟨dims_k, _⟩ : CoordObj F k)).2
          rw [h0, map_zero] at hφ; exact hφ.symm
        have hpow_iso_s : MME.TensorObj.Isomorphic (kronPow (W s) m)
            (coordTensor F (fun j => W_poly.dims j ^ m) (CoordObj.kronPowCoord (fun idx => (W_poly.poly idx).eval s) m)) :=
          ⟨MME.TensorObj.Restrict.trans (kronPow_iso_kronPow (hW_iso s) m).1 (kronPow_coordTensor_iso _ m).1,
           MME.TensorObj.Restrict.trans (kronPow_coordTensor_iso _ m).2 (kronPow_iso_kronPow (hW_iso s) m).2⟩
        have hle1 : Price.eval (some H) (coordTensor F dims_k (fun idx => MvPolynomial.eval (fun _ => s) (c_mv idx))) ≤
            (m : ℝ) * Price.betaLower (some H) (W s) := by
          calc Price.eval (some H) (coordTensor F dims_k _)
              = P_ext.eval (relabelObj F (Fin.castAdd 1) (coordTensor F dims_k _)) := (hExt _ hCt).symm
            _ ≤ P_ext.eval (coordTensor F (fun j => W_poly.dims j ^ m) (CoordObj.kronPowCoord (fun idx => (W_poly.poly idx).eval s) m)) :=
                (price_basics.1 F (by omega) P_ext).2.2.1 _ _ hcl_obj hrel_ne
            _ = P_ext.eval (kronPow (W s) m) := (price_eval_congr_iso P_ext hpow_iso_s).symm
            _ = (m : ℝ) * P_ext.eval (W s) := (price_basics.1 F (by omega) P_ext).2.2.2.2.1 (W s) m hWs_ne
            _ = (m : ℝ) * Price.betaLower (some H) (W s) := by rw [hAtt]
        have hle2 := hHyp l s hl hsΩ hsne
        nlinarith
    have hg₁_zero : g₁ = 0 := by
      by_contra hne
      have hfin : (Ω ∩ { s : F | ∀ i ∈ l, (T i s).t ≠ 0 }).Finite :=
        Set.Finite.subset g₁.roots.toFinset.finite_toSet fun s hs =>
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hg₁_zero_on_S s hs))
      exact hS_inf hfin
    have hvec : (![s₀] : Fin 1 → F) = fun _ : Fin 1 => s₀ := funext fun i => by rw [Fin.eq_zero i]; rfl
    rw [hvec, ← hg₁_eval s₀, hg₁_zero, Polynomial.eval_zero]
  linarith

/-- **Theorem 4.1 Step 3b (Finite family direct sum + ultralimit):**
Synchronize any finite collection of polynomial families into a single frozen extension `P_ext`. -/
private lemma frozen_positions_aux
    (F : Type) [Field F] [IsAlgClosed F]
    (hOmega : MME.matMulExp F < (9 : ℝ) / 4)
    (hBusProp : BusPropType F) (hProp4Star : Prop4StarType F)
    {k : ℕ} (hk : 1 < k) (H : ScalePrice F k hk)
    {ι : Type} [Fintype ι] (n : ι → Fin (k + 1) → ℕ)
    (U : ∀ i : ι, (∀ s : Fin (k + 1), Fin (n i s)) → Polynomial F)
    (Ω : Set F) (hΩ : Ωᶜ.Finite) (h_bd : ι → ℝ)
    (hHyp : ∀ (l : List ι) (s : F), l ≠ [] → s ∈ Ω →
      (∀ i ∈ l, (coordTensor F (n i) (fun idx => (U i idx).eval s)).t ≠ 0) →
      Price.betaLower (some H)
        (l.foldr (fun i acc => MME.TensorObj.kron
          (coordTensor F (n i) (fun idx => (U i idx).eval s)) acc) MME.TensorObj.oneObj) ≤
        (l.map h_bd).sum) :
    ∃ P_ext : Price F (k + 1) (by omega),
      P_ext.scale = H.scale ∧
      Price.Extends (some H) P_ext ∧
      ∀ (i : ι) (s : F), s ∈ Ω →
        (coordTensor F (n i) (fun idx => (U i idx).eval s)).t ≠ 0 →
        P_ext.eval (coordTensor F (n i) (fun idx => (U i idx).eval s)) ≤ h_bd i := by
  let _ : Infinite F := infinite_of_isAlgClosed F
  let T (i : ι) (s : F) : MME.TensorObj F (k + 1) :=
    coordTensor F (n i) (fun idx => (U i idx).eval s)
  -- Extend hypothesis from cofinite `Ω` to all of `F`
  have hHypAll : ∀ (l : List ι) (s : F), l ≠ [] → (∀ i ∈ l, (T i s).t ≠ 0) →
      Price.betaLower (some H) (l.foldr (fun i acc => MME.TensorObj.kron (T i s) acc) MME.TensorObj.oneObj) ≤
        (l.map h_bd).sum :=
    fun l s hl hs => extend_hyp_from_cofinite hk H n U Ω hΩ h_bd hHyp l hl s hs
  -- Restrict to indices with nonzero polynomial tensor
  let ι' := { i : ι // ∃ idx, U i idx ≠ 0 }
  by_cases hEmpty : IsEmpty ι'
  · obtain ⟨P_ext, hsc, hExt, _⟩ :=
      (price_extension_amalgamation.2.1 F (m := 1) hk (some H) MME.TensorObj.oneObj (oneObj_t_ne_zero (by omega))).1
    refine ⟨P_ext, hsc, hExt, fun i s _ hne => ?_⟩
    exfalso
    obtain ⟨idx, hidx⟩ := (coordTensor_ne_zero_iff (n i) _).mp hne
    exact hEmpty.false ⟨i, idx, fun h0 => hidx (by rw [h0, Polynomial.eval_zero])⟩
  · rw [not_isEmpty_iff] at hEmpty
    let k_fam : ℕ := Fintype.card ι'
    have hk_fam : 0 < k_fam := Fintype.card_pos
    obtain ⟨k', hk'⟩ : ∃ k', k_fam = k' + 1 := ⟨k_fam - 1, by omega⟩
    let e_fam : Fin (k' + 1) ≃ ι' := (Fintype.equivFinOfCardEq hk').symm
    let C : ℝ := (∑ i : ι', |h_bd i.1|) + 1
    have hC_gt : ∀ i : ι', h_bd i.1 < C := fun i => by
      have h1 : |h_bd i.1| ≤ ∑ j : ι', |h_bd j.1| :=
        Finset.single_le_sum (f := fun j : ι' => |h_bd j.1|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      linarith [le_abs_self (h_bd i.1)]
    let K_err : ℝ := H.scale * Real.log 2 + H.scale * Real.log ((k' + 1 : ℕ) : ℝ)
    -- For each `m : ℕ` (`n_step = m + 1`), build a synchronized extension `P_m`
    have hex_Pm : ∀ m : ℕ, ∃ P_m : Price F (k + 1) (by omega),
        P_m.scale = H.scale ∧ Price.Extends (some H) P_m ∧
        ∀ (i : ι') (s : F), (T i.1 s).t ≠ 0 →
          P_m.eval (T i.1 s) ≤ h_bd i.1 + K_err / ((m : ℝ) + 1) := by
      intro m
      let n_step : ℕ := m + 1
      have hn_pos : (0 : ℝ) < (n_step : ℝ) := by positivity
      let q_i (i : ι') : ℕ := Nat.ceil (Real.exp ((n_step : ℝ) * (C - h_bd i.1) / H.scale))
      have hq_exp_gt1 : ∀ i : ι', 1 < Real.exp ((n_step : ℝ) * (C - h_bd i.1) / H.scale) := fun i =>
        Real.one_lt_exp_iff.mpr (div_pos (mul_pos hn_pos (sub_pos.mpr (hC_gt i))) H.scale_pos)
      have hq_pos : ∀ i : ι', 0 < q_i i := fun i =>
        Nat.ceil_pos.mpr (Real.exp_pos _)
      have hq_lo : ∀ i : ι', Real.exp ((n_step : ℝ) * (C - h_bd i.1) / H.scale) ≤ (q_i i : ℝ) := fun i =>
        Nat.le_ceil _
      have hq_hi : ∀ i : ι', (q_i i : ℝ) ≤ 2 * Real.exp ((n_step : ℝ) * (C - h_bd i.1) / H.scale) := fun i => by
        have hlt := Nat.ceil_lt_add_one (le_of_lt (Real.exp_pos ((n_step : ℝ) * (C - h_bd i.1) / H.scale)))
        linarith [hq_exp_gt1 i]
      let term_p (j : Fin (k' + 1)) : PolyCoordObj F (k + 1) :=
        PolyCoordObj.kron (PolyCoordObj.const (CoordObj.diag (q_i (e_fam j))))
          ((⟨n (e_fam j).1, U (e_fam j).1⟩ : PolyCoordObj F (k + 1)).kronPow n_step)
      let U_m : PolyCoordObj F (k + 1) := PolyCoordObj.bigAddSucc term_p
      have hUm_ne : ∃ idx, U_m.poly idx ≠ 0 := by
        refine PolyCoordObj.bigAddSucc_ne_zero term_p ?_
        obtain ⟨idx₀, hidx₀⟩ := (e_fam 0).2
        have hpow_ne : ∀ r : ℕ, ∃ idx,
            ((⟨n (e_fam 0).1, U (e_fam 0).1⟩ : PolyCoordObj F (k + 1)).kronPow r).poly idx ≠ 0 := by
          intro r; induction r with
          | zero => exact ⟨fun _ => ⟨0, by change 0 < 1; omega⟩, one_ne_zero⟩
          | succ r ihr =>
            obtain ⟨i1, h1⟩ := ihr
            refine ⟨fun s => finProdFinEquiv (i1 s, idx₀ s), ?_⟩
            change _ * _ ≠ 0; simp only [Equiv.symm_apply_apply]; exact mul_ne_zero h1 hidx₀
        obtain ⟨i_p, hi_p⟩ := hpow_ne n_step
        obtain ⟨i_d, hi_d⟩ := ValuedPrice.diag_neZero (K := F) (d := k + 1) (hq_pos (e_fam 0))
        refine ⟨fun s => finProdFinEquiv (i_d s, i_p s), ?_⟩
        change Polynomial.C ((CoordObj.diag (q_i (e_fam 0))).entry (fun s => (finProdFinEquiv.symm (finProdFinEquiv (i_d s, i_p s))).1)) *
          ((⟨n (e_fam 0).1, U (e_fam 0).1⟩ : PolyCoordObj F (k + 1)).kronPow n_step).poly
            (fun s => (finProdFinEquiv.symm (finProdFinEquiv (i_d s, i_p s))).2) ≠ 0
        simp only [Equiv.symm_apply_apply]
        exact mul_ne_zero (Polynomial.C_ne_zero.mpr hi_d) hi_p
      let Y_m (s : F) (j : Fin (k' + 1)) : MME.TensorObj F (k + 1) :=
        MME.TensorObj.kron (MME.TensorObj.diagObj F (k + 1) (q_i (e_fam j))) (kronPow (T (e_fam j).1 s) n_step)
      have hUm_iso : ∀ s : F, MME.TensorObj.Isomorphic
          (coordTensor F U_m.dims (fun idx => (U_m.poly idx).eval s))
          (tensorBigAddSucc (Y_m s)) := fun s => by
        have h1 : coordTensor F U_m.dims (fun idx => (U_m.poly idx).eval s) =
            coordTensor F (U_m.eval s).dims (U_m.eval s).entry := rfl
        rw [h1, show U_m.eval s = CoordObj.bigAddSucc (fun j => (term_p j).eval s) from PolyCoordObj.eval_bigAddSucc term_p s]
        have hba := coordTensor_bigAddSucc_iso (K := F) (d := k + 1) (by omega) (fun j => (term_p j).eval s)
        have hterm_iso : ∀ j : Fin (k' + 1), MME.TensorObj.Isomorphic
            (coordTensor F ((term_p j).eval s).dims ((term_p j).eval s).entry) (Y_m s j) := fun j => by
          dsimp only [term_p, Y_m]
          rw [PolyCoordObj.eval_kron, PolyCoordObj.eval_const, PolyCoordObj.eval_kronPow]
          have hd_iso := coordTensor_diag_iso (K := F) (d := k + 1) (by omega) (q_i (e_fam j))
          have hp_iso := kronPow_coordTensor_iso (K := F) (fun idx => (U (e_fam j).1 idx).eval s) n_step
          have hk_iso := ValuedPrice.coordTensor_kron_iso
            (CoordObj.diagCoord (A := F) (k := k + 1) (q_i (e_fam j)))
            (CoordObj.kronPowCoord (fun idx => (U (e_fam j).1 idx).eval s) n_step)
          apply isomorphic_of_toQ_eq
          dsimp only [T, PolyCoordObj.eval, CoordObj.kron, CoordObj.diag, CoordObj.kronPow]
          rw [← toQ_eq_of_isomorphic hk_iso, ← MME.TensorQ.toQ_mul, ← MME.TensorQ.toQ_mul,
            toQ_eq_of_isomorphic hd_iso, toQ_eq_of_isomorphic hp_iso]
        apply isomorphic_of_toQ_eq
        rw [← toQ_eq_of_isomorphic hba, tensorBigAddSucc_toQ, tensorBigAddSucc_toQ]
        exact Finset.sum_congr rfl fun j _ => toQ_eq_of_isomorphic (hterm_iso j)
      -- Pointwise bound on `β_H(U_m(s)) ≤ B_m` for every `s : F`
      let B_m : ℝ := (n_step : ℝ) * C + K_err
      have hUm_pt_bd : ∀ s : F, (coordTensor F U_m.dims (fun idx => (U_m.poly idx).eval s)).t ≠ 0 →
          Price.betaLower (some H) (coordTensor F U_m.dims (fun idx => (U_m.poly idx).eval s)) ≤ B_m := fun s hs_ne => by
        let I_s := { i : ι' // (T i.1 s).t ≠ 0 }
        have hExt_cond : ∀ (a : ℕ), 0 < a → ∀ (idx : Fin a → I_s),
            Price.betaLower (some H)
              (Fin.foldl a (fun acc r => MME.TensorObj.kron acc (T (idx r).1.1 s)) MME.TensorObj.oneObj) ≤
              ∑ r : Fin a, h_bd (idx r).1.1 := fun a ha idx => by
          let l : List ι := List.ofFn fun r => (idx r).1.1
          have hl_ne : l ≠ [] := by intro h0; have := congrArg List.length h0; simp [l] at this; omega
          have hl_nz : ∀ i ∈ l, (T i s).t ≠ 0 := by
            intro i hi; simp only [l, List.mem_ofFn] at hi; obtain ⟨r, rfl⟩ := hi; exact (idx r).2
          have hiso := listFoldr_ofFn_iso_finFoldl (fun i => T i s) a (fun r => (idx r).1.1)
          have hbl_eq : Price.betaLower (some H) (Fin.foldl a (fun acc r => MME.TensorObj.kron acc (T (idx r).1.1 s)) MME.TensorObj.oneObj) =
              Price.betaLower (some H) (l.foldr (fun i acc => MME.TensorObj.kron (T i s) acc) MME.TensorObj.oneObj) := by
            have hnz_l : (l.foldr (fun i acc => MME.TensorObj.kron (T i s) acc) MME.TensorObj.oneObj).t ≠ 0 :=
              listFoldr_kron_t_ne_zero (by omega) (fun i => T i s) l hl_nz
            have hnz_f : (Fin.foldl a (fun acc r => MME.TensorObj.kron acc (T (idx r).1.1 s)) MME.TensorObj.oneObj).t ≠ 0 := by
              intro h0; apply hnz_l; obtain ⟨g, hg⟩ := hiso.1; rw [h0, map_zero] at hg; exact hg.symm
            obtain ⟨P1, _, hE1, hA1⟩ := (price_extension_amalgamation.2.1 F hk (some H) _ hnz_f).1
            obtain ⟨P2, _, hE2, hA2⟩ := (price_extension_amalgamation.2.1 F hk (some H) _ hnz_l).1
            apply le_antisymm
            · rw [← hA2, price_eval_congr_iso P2 hiso]
              exact (price_extension_amalgamation.2.1 F hk (some H) _ hnz_f).2 P2 hE2
            · rw [← hA1, ← price_eval_congr_iso P1 hiso]
              exact (price_extension_amalgamation.2.1 F hk (some H) _ hnz_l).2 P1 hE1
          rw [hbl_eq]
          have hsum_eq : (l.map h_bd).sum = ∑ r : Fin a, h_bd (idx r).1.1 := by
            simp [l, List.map_ofFn, List.sum_ofFn]
          rw [← hsum_eq]
          exact hHypAll l s hl_ne hl_nz
        obtain ⟨Q_s, hQs_sc, hQs_ext, hQs_bd⟩ :=
          (price_extension_amalgamation.1 F hk (some H) (fun i : I_s => T i.1.1 s) (fun i : I_s => h_bd i.1.1)
            (fun i => i.2)).mpr hExt_cond
        -- `Q_s = some Q_s'` since `Q_s.scale = H.scale > 0`
        cases hQs : Q_s with
        | none =>
          exfalso; rw [hQs] at hQs_sc; exact (ne_of_gt H.scale_pos) hQs_sc.symm
        | some Q_s' =>
          have hQsc : Q_s'.scale = H.scale := by rw [hQs] at hQs_sc; exact hQs_sc
          have hba_ne : (tensorBigAddSucc (Y_m s)).t ≠ 0 := by
            intro h0; apply hs_ne; obtain ⟨g, hg⟩ := (hUm_iso s).1; rw [h0, map_zero] at hg; exact hg.symm
          have hterm_le : ∀ j : Fin (k' + 1), (Y_m s j).t ≠ 0 →
              Price.eval (some Q_s') (Y_m s j) ≤ (n_step : ℝ) * C + H.scale * Real.log 2 := fun j hj_ne => by
            have hT_ne : (T (e_fam j).1 s).t ≠ 0 := by
              intro h0; apply hj_ne
              rw [← toQ_eq_zero_iff (by omega), ← MME.TensorQ.toQ_mul, kronPow_toQ,
                (toQ_eq_zero_iff (by omega) _).mpr h0, zero_pow (Nat.succ_ne_zero m), mul_zero]
            have h1 := (price_basics.1 F (by omega) (some Q_s')).2.2.2.1 _ _
              (diagObj_t_ne_zero (by omega) (hq_pos (e_fam j))) (kronPow_t_ne_zero (by omega) hT_ne n_step)
            have h2 := (price_basics.1 F (by omega) (some Q_s')).2.2.2.2.2.1 (q_i (e_fam j)) (hq_pos (e_fam j))
            have h3 := (price_basics.1 F (by omega) (some Q_s')).2.2.2.2.1 (T (e_fam j).1 s) n_step hT_ne
            have h4 : Price.eval (some Q_s') (T (e_fam j).1 s) ≤ h_bd (e_fam j).1 := by
              rw [← hQs]; exact hQs_bd ⟨e_fam j, hT_ne⟩
            have hlog_q : Real.log (q_i (e_fam j) : ℝ) ≤
                Real.log 2 + (n_step : ℝ) * (C - h_bd (e_fam j).1) / H.scale := by
              have hle_q := Real.log_le_log (by exact_mod_cast hq_pos (e_fam j)) (hq_hi (e_fam j))
              rwa [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hle_q
            dsimp only [Y_m]; rw [h1, h2, h3]
            change Q_s'.scale * Real.log (q_i (e_fam j) : ℝ) + (n_step : ℝ) * Price.eval (some Q_s') (T (e_fam j).1 s) ≤ _
            rw [hQsc]
            have hm1 := mul_le_mul_of_nonneg_left hlog_q (le_of_lt H.scale_pos)
            rw [mul_add, mul_div_cancel₀ _ (ne_of_gt H.scale_pos)] at hm1
            have hm2 := mul_le_mul_of_nonneg_left h4 (le_of_lt hn_pos)
            linarith
          have hQ_ba := price_eval_tensorBigAddSucc_le (by omega) Q_s' (Y_m s) hba_ne
            ((n_step : ℝ) * C + H.scale * Real.log 2) hterm_le
          rw [hQsc] at hQ_ba
          have hbl_le := (price_extension_amalgamation.2.1 F hk (some H) _ hs_ne).2 (some Q_s') (hQs ▸ hQs_ext)
          rw [price_eval_congr_iso (some Q_s') (hUm_iso s)] at hbl_le
          dsimp only [B_m, K_err]; linarith
      -- Synchronize `U_m` via `single_poly_family_sync` + `price_extension_amalgamation.1`!
      let C_dom := { s : F // (coordTensor F U_m.dims (fun idx => (U_m.poly idx).eval s)).t ≠ 0 }
      obtain ⟨P_m, hPm_sc, hPm_ext, hPm_bd⟩ :=
        (price_extension_amalgamation.1 F hk (some H)
          (fun s : C_dom => coordTensor F U_m.dims (fun idx => (U_m.poly idx).eval s.1))
          (fun _ : C_dom => B_m) (fun s => s.2)).mpr (fun a ha σ => by
            have hsync := single_poly_family_sync hOmega hBusProp hProp4Star hk H U_m.dims U_m.poly hUm_ne B_m hUm_pt_bd a ha (fun r => (σ r).1)
            simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsync)
      refine ⟨P_m, hPm_sc, hPm_ext, fun i s hT_ne => ?_⟩
      let j : Fin (k' + 1) := e_fam.symm i
      have hj_eq : e_fam j = i := e_fam.apply_symm_apply i
      have hYj_ne : (Y_m s j).t ≠ 0 :=
        kron_t_ne_zero (by omega) (diagObj_t_ne_zero (by omega) (hq_pos (e_fam j)))
          (kronPow_t_ne_zero (by omega) (by rwa [hj_eq]) n_step)
      have hR_j : MME.TensorObj.Restrict (Y_m s j) (coordTensor F U_m.dims (fun idx => (U_m.poly idx).eval s)) :=
        MME.TensorObj.Restrict.trans (tensorBigAddSucc_restrict_of_mem (by omega) (Y_m s) j) (hUm_iso s).2
      have hUm_s_ne : (coordTensor F U_m.dims (fun idx => (U_m.poly idx).eval s)).t ≠ 0 := by
        intro h0; apply hYj_ne; obtain ⟨g, hg⟩ := hR_j; rw [h0, map_zero] at hg; exact hg.symm
      have hP_j_le : P_m.eval (Y_m s j) ≤ B_m :=
        le_trans ((price_basics.1 F (by omega) P_m).2.2.1 _ _ hR_j hYj_ne) (hPm_bd ⟨s, hUm_s_ne⟩)
      have hP_j_eq : P_m.eval (Y_m s j) =
          H.scale * Real.log (q_i i : ℝ) + (n_step : ℝ) * P_m.eval (T i.1 s) := by
        dsimp only [Y_m]; rw [hj_eq,
          (price_basics.1 F (by omega) P_m).2.2.2.1 _ _ (diagObj_t_ne_zero (by omega) (hq_pos i)) (kronPow_t_ne_zero (by omega) hT_ne n_step),
          (price_basics.1 F (by omega) P_m).2.2.2.2.2.1 (q_i i) (hq_pos i),
          (price_basics.1 F (by omega) P_m).2.2.2.2.1 (T i.1 s) n_step hT_ne, hPm_sc]; rfl
      have hlog_lo : (n_step : ℝ) * (C - h_bd i.1) ≤ H.scale * Real.log (q_i i : ℝ) := by
        have h1 := Real.log_le_log (Real.exp_pos _) (hq_lo i)
        rw [Real.log_exp] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt H.scale_pos)
        rwa [mul_div_cancel₀ _ (ne_of_gt H.scale_pos)] at h2
      have hn_le : (n_step : ℝ) * P_m.eval (T i.1 s) ≤ (n_step : ℝ) * h_bd i.1 + K_err := by
        dsimp only [B_m] at hP_j_le; linarith
      have hdiv := div_le_div_of_nonneg_right hn_le (le_of_lt hn_pos)
      rw [mul_div_cancel_left₀ _ (ne_of_gt hn_pos), add_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)] at hdiv
      have hcast_n : (n_step : ℝ) = (m : ℝ) + 1 := by dsimp only [n_step]; push_cast; rfl
      rwa [hcast_n] at hdiv
    -- Ultralimit as `m → ∞` along `𝒰 = Ultrafilter.of atTop`
    choose P_m hPm_sc hPm_ext hPm_bd using hex_Pm
    let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
    have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
    obtain ⟨P_ext, _, hsc_tend, hev_tend⟩ :=
      price_basics.2.2.2.2.2.2.2.2 F (by omega : 1 < k + 1) 𝒰 P_m H.scale
        (le_of_lt H.scale_pos) (fun m => le_of_eq (hPm_sc m))
    refine ⟨P_ext, ?_, ?_, ?_⟩
    · have hconst : (fun m => (P_m m).scale) = fun _ => H.scale := funext hPm_sc
      rw [hconst] at hsc_tend
      exact tendsto_nhds_unique hsc_tend tendsto_const_nhds
    · intro X hX
      have hrel_ne : (relabelObj F (Fin.castAdd 1) X).t ≠ 0 := by
        obtain ⟨nX, cX, _, hX_iso⟩ := exists_coordTensor_iso X
        have hcX : (⟨nX, cX⟩ : CoordObj F k).NeZero := (coordTensor_ne_zero_iff nX cX).mp (by
          intro h0; apply hX; obtain ⟨g, hg⟩ := hX_iso.1; rw [h0, map_zero] at hg; exact hg.symm)
        intro h0; apply (coordTensor_ne_zero_iff _ _).mpr (CoordObj.relabel_neZero (Fin.castAdd 1) hcX)
        obtain ⟨ψ, hψ⟩ := MME.TensorObj.Restrict.trans (coordTensor_relabel_iso (Fin.castAdd 1) ⟨nX, cX⟩).2
          (LaurentCtx.relabelObj_map_restrict (Fin.castAdd 1) hX_iso.2)
        rw [h0, map_zero] at hψ; exact hψ.symm
      have ht := hev_tend (relabelObj F (Fin.castAdd 1) X) hrel_ne
      have hconst : (fun m => (P_m m).eval (relabelObj F (Fin.castAdd 1) X)) = fun _ => Price.eval (some H) X :=
        funext fun m => hPm_ext m X hX
      rw [hconst] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    · intro i s _ hT_ne
      obtain ⟨idx, hidx⟩ := (coordTensor_ne_zero_iff (n i) _).mp hT_ne
      let i' : ι' := ⟨i, idx, fun h0 => hidx (by rw [h0, Polynomial.eval_zero])⟩
      have ht1 := hev_tend (T i s) hT_ne
      have ht2 : Tendsto (fun m : ℕ => h_bd i + K_err / ((m : ℝ) + 1)) 𝒰 (𝓝 (h_bd i)) := by
        have h0 : Tendsto (fun m : ℕ => K_err / ((m : ℝ) + 1)) atTop (𝓝 0) := by
          have hc := (tendsto_const_div_atTop_nhds_zero_nat K_err).comp (tendsto_add_atTop_nat 1)
          simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using hc
        simpa [add_zero] using (tendsto_const_nhds.add h0).mono_left h𝒰
      exact le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall fun m => hPm_bd m i' s hT_ne)

end SimpleOmega94.FrozenPositions

/-! ## Top-Level Solution Theorem (matching `SimpleOmega94.frozen_positions`) -/

open SimpleOmega94 in
theorem solution
    (F : Type) [Field F] [IsAlgClosed F]
    (hOmega : MME.matMulExp F < (9 : ℝ) / 4)
    (hBusProp :
      -- (0) Unique segment points
      (∀ {d : ℕ} (hd : 1 < d) (P : Price F d hd)
          (a b z z' : Fin d) (t : ℝ),
        0 ≤ t → t ≤ 1 →
        P.dist a z = t * P.dist a b →
        P.dist z b = (1 - t) * P.dist a b →
        P.dist a z' = t * P.dist a b →
        P.dist z' b = (1 - t) * P.dist a b →
        P.dist z z' = 0) ∧
      -- (1) Segment-point persistence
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
      -- (2a) Coupled convexity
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
      -- (2b) Busemann convexity in every `SpectralSpace F`
      (∀ (X : SpectralSpace F) (a b a' b' : X.carrier) (t : ℝ),
        0 ≤ t → t ≤ 1 →
        dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b') ∧
      -- (2c-i) Embedding any compatible price system into a complete geodesic `SpectralSpace F`
      (∀ (S₀ : Type)
          (P : ∀ {d : ℕ} (hd : 1 < d), (Fin d → S₀) → Price F d hd),
        (∀ {d d' : ℕ} (hd : 1 < d) (hd' : 1 < d') (f : Fin d → Fin d')
            (x : Fin d' → S₀) (T : MME.TensorObj F d),
          T.t ≠ 0 → (P hd (x ∘ f)).eval T = (P hd' x).eval (relabelObj F f T)) →
        ∃ (X : SpectralSpace F) (ι : S₀ → X.carrier),
          ∀ {d : ℕ} (hd : 1 < d) (x : Fin d → S₀) (T : MME.TensorObj F d),
            T.t ≠ 0 → (X.price hd (ι ∘ x)).eval T = (P hd x).eval T) ∧
      -- (2c-ii) Embedding any finite price `P : Price F d hd` into a complete geodesic `SpectralSpace F`
      (∀ {d : ℕ} (hd : 1 < d) (P : Price F d hd),
        ∃ (X : SpectralSpace F) (ι : Fin d → X.carrier),
          (∀ T : MME.TensorObj F d, T.t ≠ 0 → (X.price hd ι).eval T = P.eval T) ∧
          (∀ i j : Fin d, dist (ι i) (ι j) = P.dist i j)))
    (hProp4Star :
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
          (9 : ℝ) / 4 ≤ MME.matMulExp F) :
    ∀ {k : ℕ} (hk : 1 < k) (H : ScalePrice F k hk)
      {ι : Type} [Fintype ι] (n : ι → Fin (k + 1) → ℕ)
      (U : ∀ i : ι, (∀ s : Fin (k + 1), Fin (n i s)) → Polynomial F)
      (Ω : Set F), Ωᶜ.Finite → ∀ (h_bd : ι → ℝ),
      let T : ι → F → MME.TensorObj F (k + 1) :=
        fun i s => coordTensor F (n i) (fun idx => (U i idx).eval s)
      (∀ (l : List ι) (s : F), l ≠ [] → s ∈ Ω → (∀ i ∈ l, (T i s).t ≠ 0) →
        Price.betaLower (some H)
          (l.foldr (fun i acc => MME.TensorObj.kron (T i s) acc) MME.TensorObj.oneObj) ≤
          (l.map h_bd).sum) →
      ∃ P_ext : Price F (k + 1) (by omega),
        P_ext.scale = H.scale ∧
        Price.Extends (some H) P_ext ∧
        ∀ (i : ι) (s : F), s ∈ Ω → (T i s).t ≠ 0 → P_ext.eval (T i s) ≤ h_bd i :=
  fun {_k} hk H {_ι} _ n U Ω hΩ h_bd hHyp =>
    SimpleOmega94.FrozenPositions.frozen_positions_aux F hOmega hBusProp hProp4Star hk H n U Ω hΩ h_bd hHyp
