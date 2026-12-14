-- Prove2me | solution 1 for SimpleOmega94.kstar_upper_and_rigidity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T12:13:53.189032+00:00
-- url     : https://prove2.me/submissions/a826ebd8-d7e5-47bd-9a63-ec0efc0e85d9

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Theorems.hex_72.hex_84.Thm_SimpleOmega94_price_basics
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Basic

set_option autoImplicit false

open Filter Topology BigOperators PiTensorProduct TensorProduct
open scoped Classical

noncomputable section

namespace SimpleOmega94.KStarUpper

/-! ## Section 0: Accessors for `price_basics` and `coordTensor` / `polyMulKObj` toolkit -/

private lemma pb_scale_nonneg {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd) :
    0 ≤ P.scale := (SimpleOmega94.price_basics.1 K hd P).1

private lemma pb_eval_nonneg {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X : MME.TensorObj K d} (hX : X.t ≠ 0) : 0 ≤ P.eval X :=
  (SimpleOmega94.price_basics.1 K hd P).2.1 X hX

private lemma pb_eval_mono {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X Y : MME.TensorObj K d} (hXY : MME.TensorObj.Restrict X Y) (hX : X.t ≠ 0) :
    P.eval X ≤ P.eval Y :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.1 X Y hXY hX

private lemma pb_eval_iso {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X Y : MME.TensorObj K d} (hXY : MME.TensorObj.Isomorphic X Y) (hX : X.t ≠ 0) (hY : Y.t ≠ 0) :
    P.eval X = P.eval Y :=
  le_antisymm (pb_eval_mono P hXY.1 hX) (pb_eval_mono P hXY.2 hY)

private lemma pb_eval_kron {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X Y : MME.TensorObj K d} (hX : X.t ≠ 0) (hY : Y.t ≠ 0) :
    P.eval (MME.TensorObj.kron X Y) = P.eval X + P.eval Y :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.2.1 X Y hX hY

private lemma pb_eval_kronPow {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X : MME.TensorObj K d} (n : ℕ) (hX : X.t ≠ 0) :
    P.eval (kronPow X n) = (n : ℝ) * P.eval X :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.2.2.1 X n hX

private lemma pb_eval_diag {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {q : ℕ} (hq : 0 < q) :
    P.eval (MME.TensorObj.diagObj K d q) = P.scale * Real.log (q : ℝ) :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.2.2.2.1 q hq

private lemma pb_dist_nonneg {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (i j : Fin d) : 0 ≤ P.dist i j :=
  (SimpleOmega94.price_basics.2.2.1 K hd P).2.1 i j

private lemma pb_dist_symm {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (i j : Fin d) : P.dist i j = P.dist j i :=
  (SimpleOmega94.price_basics.2.2.1 K hd P).2.2.1 i j

private lemma pb_dist_le_scale {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (i j : Fin d) : P.dist i j ≤ P.scale :=
  (SimpleOmega94.price_basics.2.2.1 K hd P).2.2.2.2.1 i j

private lemma pb_eval_edge {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (i j : Fin d) {q : ℕ} (hq : 0 < q) :
    P.eval (edgeObj K d i j q) = P.dist i j * Real.log (q : ℝ) :=
  (SimpleOmega94.price_basics.2.2.1 K hd P).2.2.2.2.2 i j q hq

private lemma pb_relabel {K : Type} [Field K] {d d' : ℕ} {hd : 1 < d} (hd' : 1 < d')
    (f : Fin d' → Fin d) (P : Price K d hd) :
    ∃ P' : Price K d' hd', P'.scale ≤ P.scale ∧
      ∀ X : MME.TensorObj K d', X.t ≠ 0 → P'.eval X = P.eval (relabelObj K f X) :=
  SimpleOmega94.price_basics.2.2.2.1 K hd hd' f P

private lemma pb_field_ext {K L : Type} [Field K] [Field L] (σ : K →+* L)
    {d : ℕ} {hd : 1 < d} (P : Price K d hd) :
    ∃ P_L : Price L d hd, P_L.scale = P.scale ∧
      ∀ (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K),
        (coordTensor K n c).t ≠ 0 →
        P_L.eval (coordTensor L n (σ ∘ c)) = P.eval (coordTensor K n c) :=
  SimpleOmega94.price_basics.2.2.2.2.1 K L σ hd P

private lemma pb_poly_degen {K : Type} [Field K] [Infinite K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → Polynomial K)
    (X : MME.TensorObj K d) (hX : X.t ≠ 0)
    (h0 : (coordTensor K n (fun idx => (c idx).eval 0)).t ≠ 0)
    (hε : ∀ ε : K, ε ≠ 0 →
      MME.TensorObj.Restrict (coordTensor K n (fun idx => (c idx).eval ε)) X) :
    P.eval (coordTensor K n (fun idx => (c idx).eval 0)) ≤ P.eval X :=
  SimpleOmega94.price_basics.2.2.2.2.2.2.1 K hd P n c X hX h0 hε

/-! ### Coordinate characterization of `coordTensor` -/

private lemma tprod_basis_coord_sum {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s : Fin d, Fin (n s)) → K) (idx : ∀ s : Fin d, Fin (n s)) :
    (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (∑ j : ∀ s : Fin d, Fin (n s),
          c j • tprod K (s := finSpace K n) (fun s => Pi.single (j s) (1 : K)))) = c idx := by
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

private lemma tprod_basis_coord {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s : Fin d, Fin (n s)) → K) (idx : ∀ s : Fin d, Fin (n s)) :
    (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (coordTensor K n c).t) = c idx :=
  tprod_basis_coord_sum c idx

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
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
        PiTensorProduct.map_tprod, AlgEquiv.toLinearMap_apply, constantBaseRingEquiv_tprod,
        Module.Basis.coord_apply, LinearMap.proj_apply]
      have hb := (Basis.piTensorProduct_repr_tprod_apply b v idx).symm
      simp [b, B, Pi.basisFun_repr]
    have := LinearMap.congr_fun key t
    simpa [Module.Basis.coord_apply] using this
  rw [← hcoord t₁, ← hcoord t₂, h idx]

private def tensorCoord {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (t : PiTensorProduct K (finSpace K n)) (idx : ∀ s : Fin d, Fin (n s)) : K :=
  (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t)

private lemma mkFinObj_eq_of_t_eq {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    {t₁ t₂ : PiTensorProduct K (finSpace K n)} (h : t₁ = t₂) :
    mkFinObj K n t₁ = mkFinObj K n t₂ := by
  rw [h]

private lemma coordTensor_eq_mkFinObj {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (t : PiTensorProduct K (finSpace K n)) :
    mkFinObj K n t = coordTensor K n (tensorCoord t) := by
  apply mkFinObj_eq_of_t_eq
  apply coordTensor_ext_t
  intro idx
  rw [tprod_basis_coord_sum]
  rfl

private lemma iso_of_linearEquivs {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K d}
    (e : ∀ s : Fin d, letI := X.acg; letI := X.mod; letI := Y.acg; letI := Y.mod;
      X.V s ≃ₗ[K] Y.V s)
    (hfwd : letI := X.acg; letI := X.mod; letI := Y.acg; letI := Y.mod;
      PiTensorProduct.map (fun s => (e s).toLinearMap) X.t = Y.t) :
    MME.TensorObj.Isomorphic X Y := by
  let := X.acg; let := X.mod; let := Y.acg; let := Y.mod
  refine ⟨⟨fun s => (e s).symm.toLinearMap, ?_⟩, ⟨fun s => (e s).toLinearMap, hfwd⟩⟩
  rw [← hfwd, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hcomp : (fun s => (e s).symm.toLinearMap ∘ₗ (e s).toLinearMap) = fun _ => LinearMap.id := by
    funext s; ext x; exact (e s).left_inv x
  rw [hcomp, PiTensorProduct.map_id, LinearMap.id_apply]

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
              c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K))))) =
        c₁ idx₁ := hL
    rw [← hL', map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
      LinearMap.proj_apply, smul_eq_mul]
  · rintro ⟨M, hM⟩
    let g : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s := fun s =>
      { toFun := fun v i => ∑ j : Fin (n₂ s), M s i j * v j
        map_add' := fun u v => by ext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a v => by
          ext i; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring }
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

private lemma coordTensor_restrict_diag_scale {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (c₁ c₂ : (∀ s : Fin d, Fin (n s)) → K)
    (w : ∀ s : Fin d, Fin (n s) → K)
    (h : ∀ idx, c₁ idx = c₂ idx * ∏ s : Fin d, w s (idx s)) :
    MME.TensorObj.Restrict (coordTensor K n c₁) (coordTensor K n c₂) := by
  rw [coordTensor_restrict_iff]
  refine ⟨fun s i j => if i = j then w s i else 0, fun idx₁ => ?_⟩
  rw [Finset.sum_eq_single idx₁]
  · simp [h idx₁]
  · intro idx₂ _ hne
    have hex : ∃ s, idx₁ s ≠ idx₂ s := by
      by_contra hall; push Not at hall; exact hne (funext fun s => (hall s).symm)
    obtain ⟨s₀, hs₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma coordTensor_iso_of_equiv {K : Type} [Field K] {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (e : ∀ s : Fin d, Fin (n₁ s) ≃ Fin (n₂ s))
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K)
    (h : ∀ idx₁, c₁ idx₁ = c₂ (fun s => e s (idx₁ s))) :
    MME.TensorObj.Isomorphic (coordTensor K n₁ c₁) (coordTensor K n₂ c₂) := by
  constructor
  · rw [coordTensor_restrict_iff]
    refine ⟨fun s i j => if e s i = j then 1 else 0, fun idx₁ => ?_⟩
    rw [Finset.sum_eq_single (fun s => e s (idx₁ s))]
    · simp [h idx₁]
    · intro idx₂ _ hne
      have hex : ∃ s, e s (idx₁ s) ≠ idx₂ s := by
        by_contra hall; push Not at hall; exact hne (funext fun s => (hall s).symm)
      obtain ⟨s₀, hs₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [coordTensor_restrict_iff]
    refine ⟨fun s j i => if (e s).symm j = i then 1 else 0, fun idx₂ => ?_⟩
    rw [Finset.sum_eq_single (fun s => (e s).symm (idx₂ s))]
    · simp [h, Equiv.apply_symm_apply]
    · intro idx₁ _ hne
      have hex : ∃ s, (e s).symm (idx₂ s) ≠ idx₁ s := by
        by_contra hall; push Not at hall; exact hne (funext fun s => (hall s).symm)
      obtain ⟨s₀, hs₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-! ### Kronecker product, `diagObj`, `edgeObj`, `relabelObj`, `polyMulKObj` as `coordTensor`s -/

private lemma interchange_tprod_gen {K : Type} [Field K] {d : ℕ}
    {V W : Fin d → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (v : ∀ i, V i) (w : ∀ i, W i) :
    MME.interchange (tprod K v) (tprod K w) = tprod K (fun i => v i ⊗ₜ[K] w i) := by
  show (MME.interchange (tprod K v)) (tprod K w) = _
  unfold MME.interchange; rw [PiTensorProduct.lift.tprod]
  show (PiTensorProduct.lift (MME.interchangeInner v)) (tprod K w) = _
  rw [PiTensorProduct.lift.tprod]; rfl

private lemma coordTensor_kron_iso {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K) :
    MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
      (coordTensor K (fun s => n₁ s * n₂ s) fun idx =>
        c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
        c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)) := by
  let b₁ (s : Fin d) := Pi.basisFun K (Fin (n₁ s))
  let b₂ (s : Fin d) := Pi.basisFun K (Fin (n₂ s))
  let b₁₂ (s : Fin d) := Pi.basisFun K (Fin (n₁ s * n₂ s))
  let e_lin (s : Fin d) :
      ((Fin (n₁ s) → K) ⊗[K] (Fin (n₂ s) → K)) ≃ₗ[K] (Fin (n₁ s * n₂ s) → K) :=
    ((b₁ s).tensorProduct (b₂ s)).equiv (b₁₂ s) finProdFinEquiv
  have he_tmul : ∀ (s : Fin d) (i : Fin (n₁ s)) (j : Fin (n₂ s)),
      e_lin s ((Pi.single i (1 : K) : Fin (n₁ s) → K) ⊗ₜ[K]
        (Pi.single j (1 : K) : Fin (n₂ s) → K)) =
      Pi.single (finProdFinEquiv (i, j)) (1 : K) := by
    intro s i j
    have h1 : (Pi.single i (1 : K) : Fin (n₁ s) → K) = b₁ s i := by
      ext x; simp [b₁, Pi.basisFun_apply, Pi.single_apply]
    have h2 : (Pi.single j (1 : K) : Fin (n₂ s) → K) = b₂ s j := by
      ext x; simp [b₂, Pi.basisFun_apply, Pi.single_apply]
    have h3 : (Pi.single (finProdFinEquiv (i, j)) (1 : K) : Fin (n₁ s * n₂ s) → K) =
        b₁₂ s (finProdFinEquiv (i, j)) := by
      ext x; simp [b₁₂, Pi.basisFun_apply, Pi.single_apply]
    rw [h1, h2, h3]
    rw [← Module.Basis.tensorProduct_apply (b₁ s) (b₂ s) i j]
    exact Module.Basis.equiv_apply _ _ _ _
  let c₁₂ : (∀ s : Fin d, Fin (n₁ s * n₂ s)) → K := fun idx =>
    c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
    c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)
  have hfwd : PiTensorProduct.map (R := K)
      (s := fun s => (Fin (n₁ s) → K) ⊗[K] (Fin (n₂ s) → K))
      (t := finSpace K (fun s => n₁ s * n₂ s))
      (fun s => (e_lin s).toLinearMap)
      ((MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂)).t :
        PiTensorProduct K (fun s => (Fin (n₁ s) → K) ⊗[K] (Fin (n₂ s) → K))) =
      ((coordTensor K (fun s => n₁ s * n₂ s) c₁₂).t :
        PiTensorProduct K (finSpace K (fun s => n₁ s * n₂ s))) := by
    change PiTensorProduct.map (R := K)
      (s := fun s => (Fin (n₁ s) → K) ⊗[K] (Fin (n₂ s) → K))
      (t := finSpace K (fun s => n₁ s * n₂ s))
      (fun s => (e_lin s).toLinearMap)
      (MME.interchange
        (∑ idx₁, c₁ idx₁ • tprod K (s := finSpace K n₁) (fun s => Pi.single (idx₁ s) (1 : K)))
        (∑ idx₂, c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K)))) =
      ∑ idx, c₁₂ idx • tprod K (s := finSpace K (fun s => n₁ s * n₂ s))
        (fun s => Pi.single (idx s) (1 : K))
    have hlin1 : MME.interchange
        (∑ idx₁ : ∀ s : Fin d, Fin (n₁ s),
          c₁ idx₁ • tprod K (s := finSpace K n₁) (fun s => Pi.single (idx₁ s) (1 : K))) =
        ∑ idx₁ : ∀ s : Fin d, Fin (n₁ s),
          c₁ idx₁ • MME.interchange (W := finSpace K n₂)
            (tprod K (s := finSpace K n₁) (fun s => Pi.single (idx₁ s) (1 : K))) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun _ _ => map_smul ..
    rw [hlin1, LinearMap.sum_apply, map_sum]
    have hstep : ∀ idx₁ : ∀ s : Fin d, Fin (n₁ s),
        PiTensorProduct.map (R := K)
          (s := fun s => (Fin (n₁ s) → K) ⊗[K] (Fin (n₂ s) → K))
          (t := finSpace K (fun s => n₁ s * n₂ s))
          (fun s => (e_lin s).toLinearMap)
          (c₁ idx₁ • MME.interchange (W := finSpace K n₂)
            (tprod K (s := finSpace K n₁) (fun s => Pi.single (idx₁ s) (1 : K)))
            (∑ idx₂, c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K)))) =
        ∑ idx₂, (c₁ idx₁ * c₂ idx₂) •
          tprod K (s := finSpace K (fun s => n₁ s * n₂ s))
            (fun s => Pi.single (finProdFinEquiv (idx₁ s, idx₂ s)) (1 : K)) := by
      intro idx₁
      rw [map_smul, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun idx₂ _ => ?_
      rw [map_smul, map_smul, smul_smul, interchange_tprod_gen, PiTensorProduct.map_tprod]
      congr 2; funext s; exact he_tmul s (idx₁ s) (idx₂ s)
    simp_rw [LinearMap.smul_apply, hstep]
    let eAll : (∀ s : Fin d, Fin (n₁ s)) × (∀ s : Fin d, Fin (n₂ s)) ≃
        (∀ s : Fin d, Fin (n₁ s * n₂ s)) :=
      { toFun := fun p s => finProdFinEquiv (p.1 s, p.2 s)
        invFun := fun idx =>
          (fun s => (finProdFinEquiv.symm (idx s)).1, fun s => (finProdFinEquiv.symm (idx s)).2)
        left_inv := fun ⟨p1, p2⟩ => by ext s <;> simp
        right_inv := fun idx => by funext s; exact Equiv.apply_symm_apply finProdFinEquiv (idx s) }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eAll]
    refine Finset.sum_congr rfl fun ⟨idx₁, idx₂⟩ _ => ?_
    congr 1
    dsimp only [eAll, c₁₂]
    congr 1 <;> (congr 1; funext s; simp)
  exact iso_of_linearEquivs (X := MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
    (Y := coordTensor K (fun s => n₁ s * n₂ s) c₁₂) e_lin hfwd

private lemma diagObj_eq_coordTensor {K : Type} [Field K] {d : ℕ} (hd : 0 < d) (q : ℕ) :
    MME.TensorObj.diagObj K d q =
      coordTensor K (fun _ : Fin d => q) (fun idx =>
        if ∀ s : Fin d, idx s = idx ⟨0, hd⟩ then 1 else 0) := by
  let c : (Fin d → Fin q) → K := fun idx => if ∀ s : Fin d, idx s = idx ⟨0, hd⟩ then 1 else 0
  have ht : (MME.TensorObj.diagObj K d q).t = (coordTensor K (fun _ : Fin d => q) c).t := by
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord]
    change (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (∑ j : Fin q, tprod K (s := finSpace K (fun _ => q)) (fun _ => Pi.single j (1 : K)))) = c idx
    rw [map_sum, map_sum]
    dsimp only [c]
    by_cases hall : ∀ s : Fin d, idx s = idx ⟨0, hd⟩
    · rw [if_pos hall, Finset.sum_eq_single (idx ⟨0, hd⟩)]
      · simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
        exact Finset.prod_eq_one fun s _ => by rw [hall s, Pi.single_eq_same]
      · intro j _ hj
        simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d))
          (by simp [Pi.single_eq_of_ne (Ne.symm hj)])
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hall]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
      have hex : ∃ s : Fin d, idx s ≠ j := by
        by_contra h; push Not at h
        exact hall fun s => (h s).trans (h ⟨0, hd⟩).symm
      obtain ⟨s₀, hs₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [Pi.single_eq_of_ne hs₀])
  exact mkFinObj_eq_of_t_eq ht

private lemma diagObj_ne_zero {K : Type} [Field K] {d : ℕ} (hd : 0 < d) {q : ℕ} (hq : 0 < q) :
    (MME.TensorObj.diagObj K d q).t ≠ 0 := by
  rw [diagObj_eq_coordTensor hd q, coordTensor_t_ne_zero_iff]
  exact ⟨fun _ => ⟨0, hq⟩, by simp⟩

private lemma edgeObj_eq_coordTensor {K : Type} [Field K] {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (q : ℕ) :
    edgeObj K d i j q =
      coordTensor K (fun s => if s = i ∨ s = j then q else 1) (fun idx =>
        if (idx i).1 = (idx j).1 then 1 else 0) := by
  unfold edgeObj
  rw [dif_neg hij]
  let dims : Fin d → ℕ := fun s => if s = i ∨ s = j then q else 1
  let c : (∀ s : Fin d, Fin (dims s)) → K := fun idx => if (idx i).1 = (idx j).1 then 1 else 0
  apply mkFinObj_eq_of_t_eq (n := dims)
  apply coordTensor_ext_t; intro idx
  rw [tprod_basis_coord_sum]
  change (constantBaseRingEquiv (Fin d) K)
    (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
      (∑ k : Fin q, tprod K (s := finSpace K dims) fun s =>
        if hs : s = i ∨ s = j then
          Pi.single (⟨k.1, by simp only [dims, if_pos hs]; exact k.2⟩ : Fin (dims s)) (1 : K)
        else
          Pi.single (⟨0, by simp only [dims, if_neg hs]; omega⟩ : Fin (dims s)) (1 : K))) = c idx
  rw [map_sum, map_sum]
  dsimp only [c]
  by_cases heq : (idx i).1 = (idx j).1
  · rw [if_pos heq]
    have hi_lt : (idx i).1 < q := by simpa using (idx i).2
    rw [Finset.sum_eq_single (⟨(idx i).1, hi_lt⟩ : Fin q)]
    · simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
      refine Finset.prod_eq_one fun s _ => ?_
      by_cases hs : s = i ∨ s = j
      · rw [dif_pos hs]
        have hfin : (⟨(idx i).1, by simp only [dims, if_pos hs]; exact hi_lt⟩ : Fin (dims s)) = idx s := by
          apply Fin.ext
          rcases hs with rfl | rfl
          · rfl
          · exact heq
        rw [hfin, Pi.single_eq_same]
      · rw [dif_neg hs]
        have h0 : idx s = ⟨0, by simp only [if_neg hs]; omega⟩ := by
          apply Fin.ext
          change (idx s).1 = 0
          have h : (idx s).1 < 1 := by simpa [hs] using (idx s).2
          omega
        rw [h0, Pi.single_eq_same]
    · intro k _ hk
      simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [dif_pos (Or.inl rfl)]
      have hne : idx i ≠ ⟨k.1, by simp⟩ := by
        intro h; exact hk (Fin.ext (congrArg Fin.val h).symm)
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg heq]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
    by_cases hki : (idx i).1 = k.1
    · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [dif_pos (Or.inr rfl)]
      have hne : idx j ≠ ⟨k.1, by simp⟩ := by
        intro h; exact heq (hki.trans (congrArg Fin.val h).symm)
      simp [Pi.single_eq_of_ne hne]
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [dif_pos (Or.inl rfl)]
      have hne : idx i ≠ ⟨k.1, by simp⟩ := by
        intro h; exact hki (congrArg Fin.val h)
      simp [Pi.single_eq_of_ne hne]

private lemma edgeObj_ne_zero {K : Type} [Field K] {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {q : ℕ} (hq : 0 < q) : (edgeObj K d i j q).t ≠ 0 := by
  rw [edgeObj_eq_coordTensor hij q, coordTensor_t_ne_zero_iff]
  refine ⟨fun s => ⟨0, by split_ifs <;> omega⟩, ?_⟩
  simp

private lemma polyMulKObj_eq_coordTensor {K : Type} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (out : Fin k) (L : Fin k → ℕ) (_hL : ∀ j : Fin k, j ≠ out → 0 < L j) :
    polyMulKObj K out L =
      coordTensor K (fun s => if s = out then ∑ j ∈ Finset.univ.erase out, L j else L s)
        (fun idx => if (idx out).1 = ∑ j ∈ Finset.univ.erase out, (idx j).1 then 1 else 0) := by
  unfold polyMulKObj
  let outDim : ℕ := ∑ j ∈ Finset.univ.erase out, L j
  let dims : Fin k → ℕ := fun s => if s = out then outDim else L s
  let c : (∀ s : Fin k, Fin (dims s)) → K :=
    fun idx => if (idx out).1 = ∑ j ∈ Finset.univ.erase out, (idx j).1 then 1 else 0
  apply mkFinObj_eq_of_t_eq (n := dims)
  apply coordTensor_ext_t; intro idx
  rw [tprod_basis_coord_sum]
  change (constantBaseRingEquiv (Fin k) K)
    (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
      (∑ degs : (j : { j : Fin k // j ≠ out }) → Fin (L j.1),
        tprod K (s := finSpace K dims) fun s =>
          if hs : s = out then
            if hlt : (∑ j : { j : Fin k // j ≠ out }, (degs j).1) < dims s then
              Pi.single (⟨∑ j : { j : Fin k // j ≠ out }, (degs j).1, hlt⟩ : Fin (dims s)) (1 : K)
            else 0
          else
            Pi.single (⟨(degs ⟨s, hs⟩).1, by simp only [dims, if_neg hs]; exact (degs ⟨s, hs⟩).2⟩ :
              Fin (dims s)) (1 : K))) = c idx
  rw [map_sum, map_sum]
  dsimp only [c]
  let deg0 : (j : { j : Fin k // j ≠ out }) → Fin (L j.1) := fun j =>
    ⟨(idx j.1).1, by have h := (idx j.1).2; simp only [if_neg j.2] at h; exact h⟩
  have hsum_deg0 : (∑ j : { j : Fin k // j ≠ out }, (deg0 j).1) =
      ∑ j ∈ Finset.univ.erase out, (idx j).1 :=
    (Finset.sum_subtype (Finset.univ.erase out) (fun j => by simp) (fun j => (idx j).1)).symm
  have hsum_lt : (∑ j : { j : Fin k // j ≠ out }, (deg0 j).1) < dims out := by
    rw [hsum_deg0]
    simp only [dims, ↓reduceIte, outDim]
    have hne : (Finset.univ.erase out).Nonempty := by
      have hcard : (Finset.univ.erase out).card = k - 1 := by simp
      exact Finset.card_pos.mp (by omega)
    exact Finset.sum_lt_sum_of_nonempty hne fun j hj => by
      have hne' : j ≠ out := Finset.ne_of_mem_erase hj
      have h := (idx j).2; simp only [if_neg hne'] at h; exact h
  rw [Finset.sum_eq_single deg0]
  · simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ out)]
    have hrest : (∏ s ∈ Finset.univ.erase out,
        (if hs : s = out then
          if hlt : (∑ j : { j : Fin k // j ≠ out }, (deg0 j).1) < dims s then
            (Pi.single (⟨∑ j : { j : Fin k // j ≠ out }, (deg0 j).1, hlt⟩ : Fin (dims s)) (1 : K) :
              finSpace K dims s)
          else 0
        else
          Pi.single (⟨(deg0 ⟨s, hs⟩).1, by simp only [dims, if_neg hs]; exact (deg0 ⟨s, hs⟩).2⟩ :
            Fin (dims s)) (1 : K)) (idx s)) = 1 := by
      refine Finset.prod_eq_one fun s hs => ?_
      have hne : s ≠ out := Finset.ne_of_mem_erase hs
      rw [dif_neg hne]
      exact Pi.single_eq_same _ _
    rw [hrest, mul_one, dif_pos rfl, dif_pos hsum_lt, Pi.single_apply]
    by_cases hcond : (idx out).1 = ∑ j ∈ Finset.univ.erase out, (idx j).1
    · rw [if_pos hcond, if_pos (Fin.ext (by simpa [hsum_deg0] using hcond))]
    · rw [if_neg hcond, if_neg (fun h => hcond (by simpa [hsum_deg0] using congrArg Fin.val h))]
  · intro degs _ hne
    have hex : ∃ j : { j : Fin k // j ≠ out }, degs j ≠ deg0 j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨⟨j₀, hj₀⟩, hjne⟩ := hex
    simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [dif_neg hj₀]
    have hne' : idx j₀ ≠ ⟨(degs ⟨j₀, hj₀⟩).1, by
        simp only [if_neg hj₀]; exact (degs ⟨j₀, hj₀⟩).2⟩ := by
      intro h; exact hjne (Fin.ext (congrArg Fin.val h).symm)
    simp [Pi.single_eq_of_ne hne']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma polyMulKObj_ne_zero {K : Type} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (out : Fin k) (L : Fin k → ℕ) (hL : ∀ j : Fin k, j ≠ out → 0 < L j) :
    (polyMulKObj K out L).t ≠ 0 := by
  rw [polyMulKObj_eq_coordTensor hk out L hL, coordTensor_t_ne_zero_iff]
  have hout_pos : 0 < ∑ j ∈ Finset.univ.erase out, L j := by
    have hne : (Finset.univ.erase out).Nonempty := by
      have : (Finset.univ.erase out).card = k - 1 := by simp
      exact Finset.card_pos.mp (by omega)
    obtain ⟨j₀, hj₀⟩ := hne
    exact lt_of_lt_of_le (hL j₀ (Finset.ne_of_mem_erase hj₀))
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj₀)
  refine ⟨fun s => ⟨0, ?_⟩, ?_⟩
  · by_cases hs : s = out
    · simpa [hs] using hout_pos
    · simpa [hs] using hL s hs
  · simp

private lemma polyMulKObj_congr_iso {K : Type} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (out : Fin k) {L₁ L₂ : Fin k → ℕ}
    (hL₁ : ∀ j : Fin k, j ≠ out → 0 < L₁ j)
    (heq : ∀ j : Fin k, j ≠ out → L₁ j = L₂ j) :
    MME.TensorObj.Isomorphic (polyMulKObj K out L₁) (polyMulKObj K out L₂) := by
  have hL₂ : ∀ j : Fin k, j ≠ out → 0 < L₂ j := fun j hj => by rw [← heq j hj]; exact hL₁ j hj
  rw [polyMulKObj_eq_coordTensor hk out L₁ hL₁, polyMulKObj_eq_coordTensor hk out L₂ hL₂]
  have hdims : ∀ s : Fin k,
      (if s = out then ∑ j ∈ Finset.univ.erase out, L₁ j else L₁ s) =
      (if s = out then ∑ j ∈ Finset.univ.erase out, L₂ j else L₂ s) := by
    intro s
    by_cases hs : s = out
    · simp only [if_pos hs]
      exact Finset.sum_congr rfl fun j hj => heq j (Finset.ne_of_mem_erase hj)
    · simp only [if_neg hs]; exact heq s hs
  exact coordTensor_iso_of_equiv (fun s => finCongr (hdims s)) _ _ fun idx => rfl

private lemma polyMulKObj_mono {K : Type} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (out : Fin k) {L₁ L₂ : Fin k → ℕ}
    (hL₁ : ∀ j : Fin k, j ≠ out → 0 < L₁ j)
    (hle : ∀ j : Fin k, j ≠ out → L₁ j ≤ L₂ j) :
    MME.TensorObj.Restrict (polyMulKObj K out L₁) (polyMulKObj K out L₂) := by
  have hL₂ : ∀ j : Fin k, j ≠ out → 0 < L₂ j := fun j hj =>
    lt_of_lt_of_le (hL₁ j hj) (hle j hj)
  rw [polyMulKObj_eq_coordTensor hk out L₁ hL₁, polyMulKObj_eq_coordTensor hk out L₂ hL₂,
    coordTensor_restrict_iff]
  let d₁ (s : Fin k) : ℕ := if s = out then ∑ j ∈ Finset.univ.erase out, L₁ j else L₁ s
  let d₂ (s : Fin k) : ℕ := if s = out then ∑ j ∈ Finset.univ.erase out, L₂ j else L₂ s
  have hd_le : ∀ s : Fin k, d₁ s ≤ d₂ s := fun s => by
    dsimp only [d₁, d₂]
    split_ifs with hs
    · exact Finset.sum_le_sum fun j hj => hle j (Finset.ne_of_mem_erase hj)
    · exact hle s hs
  refine ⟨fun s i j => if i.1 = j.1 then 1 else 0, fun idx₁ => ?_⟩
  let idx₂₀ : ∀ s : Fin k, Fin (d₂ s) := fun s => ⟨(idx₁ s).1, lt_of_lt_of_le (idx₁ s).2 (hd_le s)⟩
  rw [Finset.sum_eq_single idx₂₀]
  · simp [idx₂₀]
  · intro idx₂ _ hne
    have hex : ∃ s, (idx₁ s).1 ≠ (idx₂ s).1 := by
      by_contra hall; push Not at hall
      exact hne (funext fun s => Fin.ext (hall s).symm)
    obtain ⟨s₀, hs₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### `relabelObj` on `coordTensor` along injections and permutations -/

private lemma relabelObj_lift_coordTensor {K : Type} [Field K] {r d : ℕ}
    (f : Fin r → Fin d) (n : Fin r → ℕ) (c : (∀ a : Fin r, Fin (n a)) → K) :
    (relabelObj K f (coordTensor K n c)).t =
      ∑ idx : ∀ a : Fin r, Fin (n a),
        c idx • tprod K
          (s := fun j : Fin d => PiTensorProduct K (fun i : { a : Fin r // f a = j } => finSpace K n i.1))
          (fun j : Fin d => tprod K (fun i : { a : Fin r // f a = j } =>
            (Pi.single (idx i.1) (1 : K) : finSpace K n i.1))) := by
  let L : PiTensorProduct K (finSpace K n) →ₗ[K]
      PiTensorProduct K (fun j : Fin d =>
        PiTensorProduct K (fun i : { a : Fin r // f a = j } => finSpace K n i.1)) :=
    PiTensorProduct.lift (relabelMultilinear K f (coordTensor K n c))
  change L (∑ idx : ∀ a : Fin r, Fin (n a),
        c idx • tprod K (s := finSpace K n) (fun a => Pi.single (idx a) (1 : K))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [map_smul]
  congr 1
  exact PiTensorProduct.lift.tprod (fun a => (Pi.single (idx a) (1 : K) : finSpace K n a))

private lemma relabelObj_inj_iso_coordTensor {K : Type} [Field K] {r d : ℕ}
    (ι : Fin r ↪ Fin d) (n : Fin r → ℕ) (c : (∀ a : Fin r, Fin (n a)) → K) :
    let n' : Fin d → ℕ := fun s => if h : ∃ a : Fin r, ι a = s then n h.choose else 1
    let c' : (∀ s : Fin d, Fin (n' s)) → K := fun idx =>
      c fun a =>
        ⟨(idx (ι a)).1, by
          have hex : ∃ a' : Fin r, ι a' = ι a := ⟨a, rfl⟩
          have hch : hex.choose = a := ι.injective hex.choose_spec
          have hlt := (idx (ι a)).2
          simp only [n', dif_pos hex, hch] at hlt
          exact hlt⟩
    MME.TensorObj.Isomorphic (relabelObj K ι (coordTensor K n c)) (coordTensor K n' c') := by
  intro n' c'
  let fiberEquiv (s : Fin d) :
      PiTensorProduct K (fun i : { a : Fin r // ι a = s } => finSpace K n i.1) ≃ₗ[K]
        finSpace K n' s :=
    if hs : ∃ a : Fin r, ι a = s then
      haveI : Unique { a : Fin r // ι a = s } :=
        { default := ⟨hs.choose, hs.choose_spec⟩
          uniq := fun ⟨a, ha⟩ => Subtype.ext (ι.injective (ha.trans hs.choose_spec.symm)) }
      (PiTensorProduct.subsingletonEquiv (⟨hs.choose, hs.choose_spec⟩ : { a : Fin r // ι a = s })).trans
        (LinearEquiv.funCongrLeft K K (finCongr (by simp only [n', dif_pos hs]))).symm
    else
      haveI : IsEmpty { a : Fin r // ι a = s } := ⟨fun ⟨a, ha⟩ => hs ⟨a, ha⟩⟩
      let eK : K ≃ₗ[K] (Fin 1 → K) :=
        { toFun := fun x _ => x
          invFun := fun v => v 0
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun v => by ext x; fin_cases x; rfl }
      (PiTensorProduct.isEmptyEquiv _).trans
        (eK.trans (LinearEquiv.funCongrLeft K K (finCongr (by simp only [n', dif_neg hs]))).symm)
  have hfwd_tprod : ∀ idx : ∀ a : Fin r, Fin (n a),
      PiTensorProduct.map (R := K)
        (s := fun s : Fin d => PiTensorProduct K (fun i : { a : Fin r // ι a = s } => finSpace K n i.1))
        (t := finSpace K n')
        (fun s => (fiberEquiv s).toLinearMap)
        (tprod K fun j : Fin d => tprod K (fun i : { a : Fin r // ι a = j } =>
          (Pi.single (idx i.1) (1 : K) : finSpace K n i.1))) =
      tprod K (s := finSpace K n') fun s =>
        if hs : ∃ a : Fin r, ι a = s then
          Pi.single (⟨(idx hs.choose).1, by simp only [n', dif_pos hs]; exact (idx hs.choose).2⟩ :
            Fin (n' s)) (1 : K)
        else
          Pi.single (⟨0, by simp only [n', dif_neg hs]; omega⟩ : Fin (n' s)) (1 : K) := by
    intro idx
    rw [PiTensorProduct.map_tprod]
    congr 1; funext s
    by_cases hs : ∃ a : Fin r, ι a = s
    · have : Subsingleton { a : Fin r // ι a = s } :=
        ⟨fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ => Subtype.ext (ι.injective (h₁.trans h₂.symm))⟩
      simp only [fiberEquiv, dif_pos hs, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
      rw [PiTensorProduct.subsingletonEquiv_apply_tprod]
      ext x
      simp [LinearEquiv.funCongrLeft, Pi.single_apply, Fin.ext_iff]
    · have : IsEmpty { a : Fin r // ι a = s } := ⟨fun ⟨a, ha⟩ => hs ⟨a, ha⟩⟩
      simp only [fiberEquiv, dif_neg hs, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
      rw [PiTensorProduct.isEmptyEquiv_apply_tprod]
      ext x
      have hx0 : x.1 = 0 := by have := x.2; simp only [n', dif_neg hs] at this; omega
      simp [LinearEquiv.funCongrLeft, Pi.single_apply, Fin.ext_iff, hx0]
  have hfwd : PiTensorProduct.map (R := K)
      (s := fun s : Fin d => PiTensorProduct K (fun i : { a : Fin r // ι a = s } => finSpace K n i.1))
      (t := finSpace K n')
      (fun s => (fiberEquiv s).toLinearMap)
      (relabelObj K ι (coordTensor K n c)).t = (coordTensor K n' c').t := by
    rw [relabelObj_lift_coordTensor, map_sum]
    simp_rw [map_smul, hfwd_tprod]
    apply coordTensor_ext_t; intro idx'
    rw [tprod_basis_coord, map_sum, map_sum]
    let idx0 : ∀ a : Fin r, Fin (n a) := fun a =>
      ⟨(idx' (ι a)).1, by
        have hex : ∃ a' : Fin r, ι a' = ι a := ⟨a, rfl⟩
        have hch : hex.choose = a := ι.injective hex.choose_spec
        have hlt := (idx' (ι a)).2
        simp only [n', dif_pos hex, hch] at hlt; exact hlt⟩
    rw [Finset.sum_eq_single idx0]
    · simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
        LinearMap.proj_apply, smul_eq_mul]
      have hprod : (∏ s : Fin d,
          (if hs : ∃ a : Fin r, ι a = s then
            (Pi.single (⟨(idx0 hs.choose).1, by simp only [n', dif_pos hs]; exact (idx0 hs.choose).2⟩ :
              Fin (n' s)) (1 : K) : finSpace K n' s)
          else
            Pi.single (⟨0, by simp only [n', dif_neg hs]; omega⟩ : Fin (n' s)) (1 : K)) (idx' s)) = 1 := by
        refine Finset.prod_eq_one fun s _ => ?_
        by_cases hs : ∃ a : Fin r, ι a = s
        · rw [dif_pos hs]
          have hfin : (⟨(idx0 hs.choose).1, by simp only [n', dif_pos hs]; exact (idx0 hs.choose).2⟩ :
              Fin (n' s)) = idx' s := by
            apply Fin.ext; dsimp only [idx0]; rw [hs.choose_spec]
          rw [hfin, Pi.single_eq_same]
        · rw [dif_neg hs]
          have hfin : idx' s = ⟨0, by simp only [n', dif_neg hs]; omega⟩ := by
            apply Fin.ext
            change (idx' s).1 = 0
            have h := (idx' s).2; simp only [n', dif_neg hs] at h; omega
          rw [hfin, Pi.single_eq_same]
      rw [hprod, mul_one]
    · intro idx _ hne
      have hex : ∃ a : Fin r, idx a ≠ idx0 a := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨a₀, ha₀⟩ := hex
      simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
        LinearMap.proj_apply, smul_eq_mul]
      have h0 : (if hs : ∃ a : Fin r, ι a = ι a₀ then
            (Pi.single (⟨(idx hs.choose).1, by simp only [n', dif_pos hs]; exact (idx hs.choose).2⟩ :
              Fin (n' (ι a₀))) (1 : K) : finSpace K n' (ι a₀))
          else
            Pi.single (⟨0, by simp only [n', dif_neg hs]; omega⟩ : Fin (n' (ι a₀))) (1 : K))
          (idx' (ι a₀)) = 0 := by
        have hmem : ∃ a : Fin r, ι a = ι a₀ := ⟨a₀, rfl⟩
        rw [dif_pos hmem]
        have hch : hmem.choose = a₀ := ι.injective hmem.choose_spec
        have hne' : idx' (ι a₀) ≠ ⟨(idx hmem.choose).1, by
            simp only [n', dif_pos hmem]; exact (idx hmem.choose).2⟩ := by
          intro h; apply ha₀; apply Fin.ext
          have := congrArg Fin.val h; dsimp only [idx0] at this ⊢; rw [hch] at this; exact this.symm
        simp [Pi.single_eq_of_ne hne']
      rw [Finset.prod_eq_zero (Finset.mem_univ (ι a₀)) h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact iso_of_linearEquivs (X := relabelObj K ι (coordTensor K n c))
    (Y := coordTensor K n' c') fiberEquiv hfwd

private lemma relabelObj_perm_iso_coordTensor {K : Type} [Field K] {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K) :
    MME.TensorObj.Isomorphic (relabelObj K σ (coordTensor K n c))
      (coordTensor K (fun s => n (σ.symm s)) fun idx =>
        c fun s =>
          ⟨(idx (σ s)).1, by have := (idx (σ s)).2; simpa using this⟩) := by
  have hiso1 := relabelObj_inj_iso_coordTensor σ.toEmbedding n c
  dsimp only at hiso1
  refine hiso1.trans ?_
  let n' : Fin d → ℕ := fun s => if h : ∃ a : Fin d, σ a = s then n h.choose else 1
  have hn' : ∀ s : Fin d, n' s = n (σ.symm s) := fun s => by
    have hex : ∃ a : Fin d, σ a = s := ⟨σ.symm s, σ.apply_symm_apply s⟩
    have hch : hex.choose = σ.symm s := σ.injective (hex.choose_spec.trans (σ.apply_symm_apply s).symm)
    simp only [n', dif_pos hex, hch]
  exact coordTensor_iso_of_equiv (fun s => finCongr (hn' s)) _ _ fun idx => rfl

private lemma polyMulKObj_relabel_perm_iso {K : Type} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (σ : Equiv.Perm (Fin k)) (out : Fin k) (L : Fin k → ℕ)
    (hL : ∀ j : Fin k, j ≠ out → 0 < L j) :
    MME.TensorObj.Isomorphic (relabelObj K σ (polyMulKObj K out L))
      (polyMulKObj K (σ out) (L ∘ σ.symm)) := by
  have hL' : ∀ j : Fin k, j ≠ σ out → 0 < (L ∘ σ.symm) j := fun j hj => by
    apply hL (σ.symm j)
    intro heq; exact hj (by simpa [heq] using (σ.apply_symm_apply j).symm)
  rw [polyMulKObj_eq_coordTensor hk out L hL, polyMulKObj_eq_coordTensor hk (σ out) (L ∘ σ.symm) hL']
  refine (relabelObj_perm_iso_coordTensor σ _ _).trans ?_
  have hsum_eq : (∑ j ∈ Finset.univ.erase out, L j) =
      ∑ j ∈ Finset.univ.erase (σ out), L (σ.symm j) := by
    refine Finset.sum_nbij (fun j => σ j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
      exact fun h => hj (σ.injective h)
    · intro j₁ _ j₂ _ h; exact σ.injective h
    · intro j hj; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hj
      refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      intro h; exact hj (by simpa [h] using (σ.apply_symm_apply j).symm)
    · intro j _; simp
  have hdims : ∀ s : Fin k,
      (if σ.symm s = out then ∑ j ∈ Finset.univ.erase out, L j else L (σ.symm s)) =
      (if s = σ out then ∑ j ∈ Finset.univ.erase (σ out), (L ∘ σ.symm) j else (L ∘ σ.symm) s) := by
    intro s
    by_cases hs : s = σ out
    · subst hs; simp [hsum_eq]
    · have hs' : σ.symm s ≠ out := fun h => hs (by simpa [h] using (σ.apply_symm_apply s).symm)
      simp [hs, hs']
  exact coordTensor_iso_of_equiv (fun s => finCongr (hdims s)) _ _ fun idx => by
    have hsum_idx : (∑ j ∈ Finset.univ.erase out, (idx (σ j)).1) =
        ∑ j ∈ Finset.univ.erase (σ out), (finCongr (hdims j) (idx j)).1 := by
      refine Finset.sum_nbij (fun j => σ j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
        exact fun h => hj (σ.injective h)
      · intro j₁ _ j₂ _ h; exact σ.injective h
      · intro j hj; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hj
        refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
        intro h; exact hj (by simpa [h] using (σ.apply_symm_apply j).symm)
      · intro j _; simp
    simp only [hsum_idx]
    rfl

/-! ### Infinite field extension via `RatFunc K` -/

private lemma ratFunc_infinite (K : Type) [Field K] : Infinite (RatFunc K) := by
  refine Infinite.of_injective
    (fun n : ℕ => algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ n)) ?_
  intro m n h
  have hpoly : (Polynomial.X : Polynomial K) ^ m = Polynomial.X ^ n :=
    IsFractionRing.injective (Polynomial K) (RatFunc K) h
  have hdeg := congrArg Polynomial.natDegree hpoly
  simpa using hdeg

private lemma price_extend_ratFunc {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) :
    ∃ P_L : Price (RatFunc K) d hd,
      P_L.scale = P.scale ∧
      (∀ i j : Fin d, P_L.dist i j = P.dist i j) ∧
      (∀ (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K),
        (coordTensor K n c).t ≠ 0 →
        P_L.eval (coordTensor (RatFunc K) n (algebraMap K (RatFunc K) ∘ c)) =
          P.eval (coordTensor K n c)) := by
  obtain ⟨P_L, hsc, heval⟩ := pb_field_ext (algebraMap K (RatFunc K)) P
  refine ⟨P_L, hsc, ?_, heval⟩
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [(SimpleOmega94.price_basics.2.2.1 K hd P).1 i,
      (SimpleOmega94.price_basics.2.2.1 (RatFunc K) hd P_L).1 i]
  · unfold Price.dist
    congr 1
    have hne : (edgeObj K d i j 2).t ≠ 0 := edgeObj_ne_zero hij (by omega)
    rw [edgeObj_eq_coordTensor hij 2] at hne ⊢
    rw [edgeObj_eq_coordTensor hij 2]
    have hcomp : (algebraMap K (RatFunc K) ∘ fun idx :
        ∀ s : Fin d, Fin (if s = i ∨ s = j then 2 else 1) =>
        if (idx i).1 = (idx j).1 then (1 : K) else 0) =
        (fun idx => if (idx i).1 = (idx j).1 then (1 : RatFunc K) else 0) := by
      funext idx; simp only [Function.comp_apply]; split_ifs <;> simp
    rw [← hcomp]
    exact heval _ _ hne

/-! ## Section 1: General-`k` `polyMulKObj` Lagrange upper bound and supermultiplicativity -/

private lemma polyMulKObj_restrict_diag {K : Type} [Field K] [Infinite K]
    {k : ℕ} (hk : 2 ≤ k) (out : Fin k) (L : Fin k → ℕ)
    (hL : ∀ j : Fin k, j ≠ out → 0 < L j) :
    MME.TensorObj.Restrict (polyMulKObj K out L)
      (MME.TensorObj.diagObj K k (∑ j ∈ Finset.univ.erase out, L j)) := by
  set N : ℕ := ∑ j ∈ Finset.univ.erase out, L j
  rw [polyMulKObj_eq_coordTensor hk out L hL, diagObj_eq_coordTensor (by omega : 0 < k) N,
    coordTensor_restrict_iff]
  let emb : ℕ ↪ K := Infinite.natEmbedding K
  let α : Fin N → K := fun q => emb q.1
  have hα_inj : Set.InjOn α ↑(Finset.univ : Finset (Fin N)) := fun i _ j _ h =>
    Fin.ext (emb.injective h)
  let w : Fin N → Fin N → K := fun q ℓ => (Lagrange.basis Finset.univ α q).coeff ℓ.1
  have hlag : ∀ (deg : ℕ) (hdeg : deg < N) (ℓ : Fin N),
      ∑ q : Fin N, (α q) ^ deg * w q ℓ = if ℓ.1 = deg then 1 else 0 := by
    intro deg hdeg ℓ
    let P : Polynomial K := Polynomial.X ^ deg
    have hPdeg : P.degree < (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_X_pow]
      exact_mod_cast hdeg
    have hinterp : Lagrange.interpolate Finset.univ α (fun q => P.eval (α q)) = P :=
      (Lagrange.eq_interpolate hα_inj hPdeg).symm
    have hcoeff := congrArg (fun p : Polynomial K => p.coeff ℓ.1) hinterp
    simpa only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      P, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow, w] using hcoeff
  let dims : Fin k → ℕ := fun s => if s = out then N else L s
  let M : ∀ s : Fin k, Fin (dims s) → Fin N → K := fun s i q =>
    if hs : s = out then
      w q (⟨i.1, by have := i.2; simpa [dims, hs] using this⟩ : Fin N)
    else (α q) ^ i.1
  refine ⟨M, fun idx => ?_⟩
  have hdeg_lt : ∑ j ∈ Finset.univ.erase out, (idx j).1 < N := by
    have hne : (Finset.univ.erase out).Nonempty := by
      have : (Finset.univ.erase out).card = k - 1 := by simp
      exact Finset.card_pos.mp (by omega)
    exact Finset.sum_lt_sum_of_nonempty hne fun j hj => by
      have hne' : j ≠ out := Finset.ne_of_mem_erase hj
      have h := (idx j).2; simpa [dims, hne'] using h
  have hdiag_sum :
      (∑ idx₂ : Fin k → Fin N,
        (if ∀ s : Fin k, idx₂ s = idx₂ ⟨0, by omega⟩ then (1 : K) else 0) *
          ∏ s : Fin k, M s (idx s) (idx₂ s)) =
      ∑ q : Fin N, ∏ s : Fin k, M s (idx s) q := by
    let diagFun : Fin N → (Fin k → Fin N) := fun q _ => q
    have hfilt : (∑ idx₂ : Fin k → Fin N,
        (if ∀ s : Fin k, idx₂ s = idx₂ ⟨0, by omega⟩ then (1 : K) else 0) *
          ∏ s : Fin k, M s (idx s) (idx₂ s)) =
        ∑ idx₂ ∈ Finset.univ.filter (fun f : Fin k → Fin N => ∀ s, f s = f ⟨0, by omega⟩),
          ∏ s : Fin k, M s (idx s) (idx₂ s) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun f : Fin k → Fin N => ∀ s, f s = f ⟨0, by omega⟩)]
      have h0 : ∑ x ∈ Finset.univ.filter (fun f : Fin k → Fin N => ¬ ∀ s, f s = f ⟨0, by omega⟩),
          (if ∀ s : Fin k, x s = x ⟨0, by omega⟩ then (1 : K) else 0) *
            ∏ s : Fin k, M s (idx s) (x s) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          simp [(Finset.mem_filter.mp hx).2]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
    rw [hfilt]
    symm
    refine Finset.sum_nbij diagFun ?_ ?_ ?_ ?_
    · intro q _; simp [diagFun]
    · intro q₁ _ q₂ _ h; exact congrFun h ⟨0, by omega⟩
    · intro f hf
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact ⟨f ⟨0, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), funext fun s => (hf s).symm⟩
    · intro q _; rfl
  rw [hdiag_sum]
  let outFin : Fin N := ⟨(idx out).1, by have := (idx out).2; simpa [dims] using this⟩
  have hprod_eq : ∀ q : Fin N,
      (∏ s : Fin k, M s (idx s) q) =
      (α q) ^ (∑ j ∈ Finset.univ.erase out, (idx j).1) * w q outFin := by
    intro q
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ out)]
    have hout : M out (idx out) q = w q outFin := by simp [M, outFin]
    have hrest : (∏ s ∈ Finset.univ.erase out, M s (idx s) q) =
        (α q) ^ (∑ j ∈ Finset.univ.erase out, (idx j).1) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun s hs => ?_
      simp [M, Finset.ne_of_mem_erase hs]
    rw [hout, hrest, mul_comm]
  simp_rw [hprod_eq]
  exact (hlag _ hdeg_lt outFin).symm

private lemma polyMulKObj_eval_le_scale_log_sum {K : Type} [Field K] [Infinite K]
    {k : ℕ} (hk : 1 < k) (P : Price K k hk) (out : Fin k) (L : Fin k → ℕ)
    (hL : ∀ j : Fin k, j ≠ out → 0 < L j) :
    P.eval (polyMulKObj K out L) ≤
      P.scale * Real.log ((∑ j ∈ Finset.univ.erase out, L j : ℕ) : ℝ) := by
  have hne : (Finset.univ.erase out).Nonempty := by
    have : (Finset.univ.erase out).card = k - 1 := by simp
    exact Finset.card_pos.mp (by omega)
  obtain ⟨j₀, hj₀⟩ := hne
  have hNpos : 0 < ∑ j ∈ Finset.univ.erase out, L j :=
    lt_of_lt_of_le (hL j₀ (Finset.ne_of_mem_erase hj₀))
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj₀)
  calc P.eval (polyMulKObj K out L)
      ≤ P.eval (MME.TensorObj.diagObj K k (∑ j ∈ Finset.univ.erase out, L j)) :=
        pb_eval_mono P (polyMulKObj_restrict_diag (by omega) out L hL)
          (polyMulKObj_ne_zero (by omega) out L hL)
    _ = P.scale * Real.log ((∑ j ∈ Finset.univ.erase out, L j : ℕ) : ℝ) :=
        pb_eval_diag P hNpos

private lemma max_zero_sum_ge {α : Type*} (A : Finset α) (x : α → ℤ)
    (hx : ∀ j ∈ A, x j ≠ 0) :
    max 0 (∑ j ∈ A, x j) ≤ ∑ j ∈ A, max 0 (x j) ∧
      (∑ j ∈ A, max 0 (x j) = max 0 (∑ j ∈ A, x j) ↔
        ∀ j₁ ∈ A, ∀ j₂ ∈ A, 0 < x j₁ ↔ 0 < x j₂) := by
  have hle : max 0 (∑ j ∈ A, x j) ≤ ∑ j ∈ A, max 0 (x j) := by
    refine max_le (Finset.sum_nonneg fun j _ => le_max_left 0 (x j)) ?_
    exact Finset.sum_le_sum fun j _ => le_max_right 0 (x j)
  refine ⟨hle, ⟨?_, ?_⟩⟩
  · intro heq j₁ hj₁ j₂ hj₂
    suffices h1 : ∀ a ∈ A, ∀ b ∈ A, 0 < x a → 0 < x b by
      exact ⟨h1 j₁ hj₁ j₂ hj₂, h1 j₂ hj₂ j₁ hj₁⟩
    intro a ha b hb hxa
    by_contra hxb
    have hxb_neg : x b < 0 := lt_of_le_of_ne (not_lt.mp hxb) (hx b hb)
    by_cases hsum : 0 < ∑ j ∈ A, x j
    · rw [max_eq_right (le_of_lt hsum)] at heq
      have hdiff : ∑ j ∈ A, (max 0 (x j) - x j) = 0 := by
        rw [Finset.sum_sub_distrib, heq, sub_self]
      have hterm_nn : ∀ j ∈ A, 0 ≤ max 0 (x j) - x j := fun j _ =>
        sub_nonneg.mpr (le_max_right 0 (x j))
      have hb0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff b hb
      have : max 0 (x b) = 0 := max_eq_left (le_of_lt hxb_neg)
      omega
    · rw [max_eq_left (not_lt.mp hsum)] at heq
      have hterm_nn : ∀ j ∈ A, 0 ≤ max 0 (x j) := fun j _ => le_max_left 0 (x j)
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp heq a ha
      have : max 0 (x a) = x a := max_eq_right (le_of_lt hxa)
      omega
  · intro hsame
    rcases A.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
    · simp
    · by_cases hpos : 0 < x j₀
      · have hall : ∀ j ∈ A, 0 < x j := fun j hj => (hsame j hj j₀ hj₀).mpr hpos
        have hsum_pos : 0 ≤ ∑ j ∈ A, x j := Finset.sum_nonneg fun j hj => le_of_lt (hall j hj)
        rw [max_eq_right hsum_pos]
        exact Finset.sum_congr rfl fun j hj => max_eq_right (le_of_lt (hall j hj))
      · have hall : ∀ j ∈ A, x j ≤ 0 := fun j hj =>
          not_lt.mp fun h => hpos ((hsame j hj j₀ hj₀).mp h)
        have hsum_le : ∑ j ∈ A, x j ≤ 0 := Finset.sum_nonpos hall
        rw [max_eq_left hsum_le]
        exact Finset.sum_eq_zero fun j hj => max_eq_left (hall j hj)

private lemma polyMulKObj_supermul {K : Type} [Field K] [Infinite K]
    {k : ℕ} (hk : 1 < k) (P : Price K k hk) (out : Fin k)
    {q : ℕ} (hq : 1 ≤ q) (L : Fin k → ℕ) (hL : ∀ j : Fin k, j ≠ out → 1 ≤ L j) :
    P.scale * Real.log (q : ℝ) + P.eval (polyMulKObj K out L) ≤
      P.eval (polyMulKObj K out (fun j => q * L j)) := by
  let A : Finset (Fin k) := Finset.univ.erase out
  have hA_card : A.card = k - 1 := by simp [A]
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  let S : ℕ := ∑ j ∈ A, L j
  have hqL : ∀ j : Fin k, j ≠ out → 0 < q * L j := fun j hj => Nat.mul_pos (by omega) (hL j hj)
  have hLpos : ∀ j : Fin k, j ≠ out → 0 < L j := fun j hj => hL j hj
  have hSpos : 0 < S := by
    obtain ⟨j₀, hj₀⟩ := hA_ne
    exact lt_of_lt_of_le (hL j₀ (Finset.ne_of_mem_erase hj₀))
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj₀)
  have hqS : ∑ j ∈ A, (q * L j) = q * S := by rw [← Finset.mul_sum]
  let posNat (z : ℤ) : ℕ := (max 0 z).toNat
  let dims : Fin k → ℕ := fun s => if s = out then ∑ j ∈ A, q * L j else q * L s
  let wIn (j : Fin k) (μ : ℕ) : ℕ :=
    ∑ p ∈ Finset.Ico 1 q, posNat (2 * (μ : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))
  let wOut (ℓ : ℕ) : ℕ :=
    ∑ p ∈ Finset.Ico 1 q, posNat (2 * (ℓ : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ)))
  have hexp_ge : ∀ idx : ∀ s : Fin k, Fin (dims s),
      (idx out).1 = ∑ j ∈ A, (idx j).1 →
      wOut (idx out).1 ≤ ∑ j ∈ A, wIn j (idx j).1 := by
    intro idx heq
    simp only [wOut, wIn]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p _ => ?_
    have hsum_z : (∑ j ∈ A, (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
        2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ)) := by
      rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [S, Nat.cast_sum]
    have hnz : ∀ j ∈ A, 2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)) ≠ 0 := fun _ _ => by omega
    have hge := (max_zero_sum_ge A _ hnz).1
    rw [hsum_z] at hge
    have hcast : ((posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ))) : ℤ)) ≤
        ∑ j ∈ A, (posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ))) : ℤ) := by
      simp only [posNat, Int.toNat_of_nonneg (le_max_left 0 _)]
      exact hge
    exact_mod_cast hcast
  have hexp_zero_iff : ∀ idx : ∀ s : Fin k, Fin (dims s),
      (idx out).1 = ∑ j ∈ A, (idx j).1 →
      ((∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1 = 0 ↔
        ∀ j₁ ∈ A, ∀ j₂ ∈ A, (idx j₁).1 / L j₁ = (idx j₂).1 / L j₂) := by
    intro idx heq
    have hge := hexp_ge idx heq
    have hiff0 : (∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1 = 0 ↔
        ∑ j ∈ A, wIn j (idx j).1 = wOut (idx out).1 := by omega
    rw [hiff0]
    simp only [wIn, wOut]
    rw [Finset.sum_comm]
    have hle_p : ∀ p ∈ Finset.Ico 1 q,
        posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ))) ≤
        ∑ j ∈ A, posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ))) := by
      intro p _
      have hsum_z : (∑ j ∈ A, (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
          2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ)) := by
        rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.mul_sum]
        simp only [S, Nat.cast_sum]
      have hnz : ∀ j ∈ A, 2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)) ≠ 0 := fun _ _ => by omega
      have h1 := (max_zero_sum_ge A _ hnz).1
      rw [hsum_z] at h1
      have hcast : ((posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ))) : ℤ)) ≤
          ∑ j ∈ A, (posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ))) : ℤ) := by
        simp only [posNat, Int.toNat_of_nonneg (le_max_left 0 _)]
        exact h1
      exact_mod_cast hcast
    have hsum_eq : (∑ p ∈ Finset.Ico 1 q, ∑ j ∈ A,
          posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
        ∑ p ∈ Finset.Ico 1 q,
          posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ))) ↔
        ∀ p ∈ Finset.Ico 1 q,
          (∑ j ∈ A, posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
          posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ))) := by
      constructor
      · intro h p hp
        exact ((Finset.sum_eq_sum_iff_of_le hle_p).mp h.symm p hp).symm
      · intro h; exact Finset.sum_congr rfl h
    rw [hsum_eq]
    have hp_iff : ∀ p ∈ Finset.Ico 1 q,
        ((∑ j ∈ A, posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
          posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ)))) ↔
        (∀ j₁ ∈ A, ∀ j₂ ∈ A, p ≤ (idx j₁).1 / L j₁ ↔ p ≤ (idx j₂).1 / L j₂) := by
      intro p _
      have hsum_z : (∑ j ∈ A, (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
          2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ)) := by
        rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.mul_sum]
        simp only [S, Nat.cast_sum]
      have hnz : ∀ j ∈ A, 2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)) ≠ 0 := fun _ _ => by omega
      have hnat_int :
          ((∑ j ∈ A, posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
            posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ)))) ↔
          ((∑ j ∈ A, max 0 (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
            max 0 (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ)))) := by
        have h1 : ((∑ j ∈ A, posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ))) : ℕ) : ℤ) =
            ∑ j ∈ A, max 0 (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ))) := by
          push_cast; refine Finset.sum_congr rfl fun j _ => Int.toNat_of_nonneg (le_max_left 0 _)
        have h2 : ((posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ))) : ℕ) : ℤ) =
            max 0 (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ))) :=
          Int.toNat_of_nonneg (le_max_left 0 _)
        rw [← h1, ← h2]; exact Nat.cast_inj.symm
      rw [hnat_int, ← hsum_z, (max_zero_sum_ge A _ hnz).2]
      have hpos_div : ∀ j ∈ A,
          0 < 2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)) ↔ p ≤ (idx j).1 / L j := by
        intro j hj
        have hLj : 0 < L j := hL j (Finset.ne_of_mem_erase hj)
        rw [Nat.le_div_iff_mul_le hLj]
        constructor <;> intro h
        · have : (p : ℤ) * (L j : ℤ) ≤ ((idx j).1 : ℤ) := by omega
          exact_mod_cast this
        · have : (p : ℤ) * (L j : ℤ) ≤ ((idx j).1 : ℤ) := by exact_mod_cast h
          omega
      constructor <;> intro hall j₁ hj₁ j₂ hj₂
      · rw [← hpos_div j₁ hj₁, ← hpos_div j₂ hj₂]; exact hall j₁ hj₁ j₂ hj₂
      · rw [hpos_div j₁ hj₁, hpos_div j₂ hj₂]; exact hall j₁ hj₁ j₂ hj₂
    have hdiv_lt : ∀ j ∈ A, (idx j).1 / L j < q := fun j hj => by
      have hlt := (idx j).2
      simp only [dims, if_neg (Finset.ne_of_mem_erase hj)] at hlt
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (mul_comm q (L j)))
    constructor
    · intro hall j₁ hj₁ j₂ hj₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp : (idx j₂).1 / L j₂ ∈ Finset.Ico 1 q :=
          Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hlt), hdiv_lt j₂ hj₂⟩
        have h := ((hp_iff _ hp).mp (hall _ hp) j₁ hj₁ j₂ hj₂).mpr (le_refl _)
        omega
      · have hp : (idx j₁).1 / L j₁ ∈ Finset.Ico 1 q :=
          Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hgt), hdiv_lt j₁ hj₁⟩
        have h := ((hp_iff _ hp).mp (hall _ hp) j₁ hj₁ j₂ hj₂).mp (le_refl _)
        omega
    · intro heq' p hp
      exact (hp_iff p hp).mpr fun j₁ hj₁ j₂ hj₂ => by rw [heq' j₁ hj₁ j₂ hj₂]
  -- Define polynomial coordinate array for degeneration
  let cPoly : (∀ s : Fin k, Fin (dims s)) → Polynomial K := fun idx =>
    if (idx out).1 = ∑ j ∈ A, (idx j).1 then
      Polynomial.X ^ ((∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1)
    else 0
  have hdegen : ∀ ε : K, ε ≠ 0 →
      MME.TensorObj.Restrict (coordTensor K dims (fun idx => (cPoly idx).eval ε))
        (polyMulKObj K out (fun j => q * L j)) := by
    intro ε hε
    rw [polyMulKObj_eq_coordTensor (by omega) out (fun j => q * L j) hqL]
    refine coordTensor_restrict_diag_scale _ _
      (fun s i => if s = out then (ε⁻¹) ^ (wOut i.1) else ε ^ (wIn s i.1)) fun idx => ?_
    by_cases hcond : (idx out).1 = ∑ j ∈ A, (idx j).1
    · change (cPoly idx).eval ε =
          (if (idx out).1 = ∑ j ∈ A, (idx j).1 then (1 : K) else 0) *
            ∏ s : Fin k, if s = out then (ε⁻¹) ^ (wOut (idx s).1) else ε ^ (wIn s (idx s).1)
      simp only [cPoly, if_pos hcond, Polynomial.eval_pow, Polynomial.eval_X, one_mul]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ out)]
      have hout_w : (if out = out then (ε⁻¹) ^ (wOut (idx out).1) else ε ^ (wIn out (idx out).1)) =
          (ε⁻¹) ^ (wOut (idx out).1) := if_pos rfl
      have hrest_w : (∏ s ∈ A, if s = out then (ε⁻¹) ^ (wOut (idx s).1) else ε ^ (wIn s (idx s).1)) =
          ε ^ (∑ j ∈ A, wIn j (idx j).1) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun s hs => if_neg (Finset.ne_of_mem_erase hs)
      rw [hout_w, hrest_w]
      have hge := hexp_ge idx hcond
      have hadd : ∑ j ∈ A, wIn j (idx j).1 =
          ((∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1) + wOut (idx out).1 := by omega
      calc ε ^ ((∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1)
          = ε ^ ((∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1) *
              ((ε⁻¹ * ε) ^ (wOut (idx out).1)) := by rw [inv_mul_cancel₀ hε, one_pow, mul_one]
        _ = (ε⁻¹) ^ (wOut (idx out).1) *
              (ε ^ ((∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1) * ε ^ (wOut (idx out).1)) := by
            rw [mul_pow]; ring
        _ = (ε⁻¹) ^ (wOut (idx out).1) * ε ^ (∑ j ∈ A, wIn j (idx j).1) := by
            rw [← pow_add, ← hadd]
    · change (cPoly idx).eval ε =
          (if (idx out).1 = ∑ j ∈ A, (idx j).1 then (1 : K) else 0) * _
      simp [cPoly, hcond]
  -- Check `ε = 0` evaluation and restrict `diagObj K k q ⊗ polyMulKObj K out L` into it!
  let c0 : (∀ s : Fin k, Fin (dims s)) → K := fun idx => (cPoly idx).eval 0
  have hc0_eq : ∀ idx : ∀ s : Fin k, Fin (dims s),
      c0 idx = if (idx out).1 = ∑ j ∈ A, (idx j).1 ∧
          ∀ j₁ ∈ A, ∀ j₂ ∈ A, (idx j₁).1 / L j₁ = (idx j₂).1 / L j₂ then 1 else 0 := by
    intro idx
    dsimp only [c0, cPoly]
    by_cases hcond : (idx out).1 = ∑ j ∈ A, (idx j).1
    · simp only [if_pos hcond, Polynomial.eval_pow, Polynomial.eval_X, zero_pow_eq]
      exact if_congr ((hexp_zero_iff idx hcond).trans (by simp [hcond])) rfl rfl
    · simp [hcond]
  -- Restrict `diagObj K k q ⊗ polyMulKObj K out L` to `coordTensor K dims c0`
  let baseDims : Fin k → ℕ := fun s => if s = out then S else L s
  let baseC : (∀ s : Fin k, Fin (baseDims s)) → K :=
    fun idx => if (idx out).1 = ∑ j ∈ A, (idx j).1 then 1 else 0
  let kronTarget := coordTensor K (fun s => q * baseDims s) fun idx =>
    (if ∀ s : Fin k, (finProdFinEquiv.symm (idx s)).1 =
        (finProdFinEquiv.symm (idx ⟨0, by omega⟩)).1 then (1 : K) else 0) *
    baseC (fun s => (finProdFinEquiv.symm (idx s)).2)
  have hkron_iso : MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (MME.TensorObj.diagObj K k q) (polyMulKObj K out L)) kronTarget := by
    rw [diagObj_eq_coordTensor (by omega : 0 < k) q, polyMulKObj_eq_coordTensor (by omega) out L hLpos]
    exact coordTensor_kron_iso _ _
  have hkron_restrict : MME.TensorObj.Restrict kronTarget (coordTensor K dims c0) := by
    rw [coordTensor_restrict_iff]
    have hmul_dims : ∀ s : Fin k, q * baseDims s = dims s := fun s => by
      dsimp only [baseDims, dims]
      split_ifs with hs
      · exact hqS.symm
      · rfl
    refine ⟨fun s i j =>
      let b := (finProdFinEquiv.symm i).1
      let r := (finProdFinEquiv.symm i).2
      if b.1 * baseDims s + r.1 = j.1 then 1 else 0, fun idx₁ => ?_⟩
    let b₀ : Fin k → Fin q := fun s => (finProdFinEquiv.symm (idx₁ s)).1
    let r₀ : ∀ s : Fin k, Fin (baseDims s) := fun s => (finProdFinEquiv.symm (idx₁ s)).2
    have hlt_j : ∀ s : Fin k, (b₀ s).1 * baseDims s + (r₀ s).1 < dims s := fun s => by
      rw [← hmul_dims s]
      have hb := (b₀ s).2; have hr := (r₀ s).2
      nlinarith
    let idx₂₀ : ∀ s : Fin k, Fin (dims s) := fun s => ⟨(b₀ s).1 * baseDims s + (r₀ s).1, hlt_j s⟩
    rw [Finset.sum_eq_single idx₂₀]
    · have hprod1 : (∏ s : Fin k,
          if (b₀ s).1 * baseDims s + (r₀ s).1 = (idx₂₀ s).1 then (1 : K) else 0) = 1 :=
        Finset.prod_eq_one fun s _ => if_pos rfl
      rw [hprod1, mul_one, hc0_eq]
      have hdiv_r0 : ∀ j ∈ A, (idx₂₀ j).1 / L j = (b₀ j).1 := fun j hj => by
        have hne : j ≠ out := Finset.ne_of_mem_erase hj
        have hbd : baseDims j = L j := if_neg hne
        have hr_lt : (r₀ j).1 < L j := by rw [← hbd]; exact (r₀ j).2
        have hmul_eq : (b₀ j).1 * baseDims j + (r₀ j).1 = (b₀ j).1 * L j + (r₀ j).1 := by
          congr 2
        change ((b₀ j).1 * baseDims j + (r₀ j).1) / L j = (b₀ j).1
        rw [hmul_eq, mul_comm, Nat.mul_add_div (hL j hne), Nat.div_eq_of_lt hr_lt, add_zero]
      change (if ∀ s : Fin k, b₀ s = b₀ ⟨0, by omega⟩ then (1 : K) else 0) * baseC r₀ = _
      by_cases hall : ∀ s : Fin k, b₀ s = b₀ ⟨0, by omega⟩
      · have hall_A : ∀ j₁ ∈ A, ∀ j₂ ∈ A, (idx₂₀ j₁).1 / L j₁ = (idx₂₀ j₂).1 / L j₂ :=
          fun j₁ hj₁ j₂ hj₂ => by rw [hdiv_r0 j₁ hj₁, hdiv_r0 j₂ hj₂, hall j₁, hall j₂]
        have hsum_eq : (idx₂₀ out).1 = ∑ j ∈ A, (idx₂₀ j).1 ↔
            (r₀ out).1 = ∑ j ∈ A, (r₀ j).1 := by
          have hout_val : (idx₂₀ out).1 = (b₀ ⟨0, by omega⟩).1 * S + (r₀ out).1 := by
            change (b₀ out).1 * baseDims out + (r₀ out).1 = _
            rw [hall out]; simp [baseDims]
          have hsum_val : (∑ j ∈ A, (idx₂₀ j).1) =
              (b₀ ⟨0, by omega⟩).1 * S + ∑ j ∈ A, (r₀ j).1 := by
            have h1 : (∑ j ∈ A, (idx₂₀ j).1) =
                ∑ j ∈ A, ((b₀ ⟨0, by omega⟩).1 * L j + (r₀ j).1) :=
              Finset.sum_congr rfl fun j hj => by
                change (b₀ j).1 * baseDims j + (r₀ j).1 = _
                rw [hall j]; simp [baseDims, Finset.ne_of_mem_erase hj]
            rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hout_val, hsum_val]; omega
        rw [if_pos hall, one_mul]
        dsimp only [baseC]
        exact if_congr ⟨fun h => ⟨hsum_eq.mpr h, hall_A⟩, fun h => hsum_eq.mp h.1⟩ rfl rfl
      · rw [if_neg hall, zero_mul]
        symm
        apply if_neg
        rintro ⟨hsum_eq, hall_A⟩
        apply hall
        obtain ⟨j₀, hj₀⟩ := hA_ne
        have hall_b_A : ∀ j ∈ A, (b₀ j).1 = (b₀ j₀).1 := fun j hj => by
          rw [← hdiv_r0 j hj, ← hdiv_r0 j₀ hj₀]; exact hall_A j hj j₀ hj₀
        have hout_b : (b₀ out).1 = (b₀ j₀).1 := by
          have hout_val : (idx₂₀ out).1 = (b₀ out).1 * S + (r₀ out).1 := by simp [idx₂₀, baseDims]
          have hsum_val : (∑ j ∈ A, (idx₂₀ j).1) = (b₀ j₀).1 * S + ∑ j ∈ A, (r₀ j).1 := by
            have h1 : (∑ j ∈ A, (idx₂₀ j).1) = ∑ j ∈ A, ((b₀ j₀).1 * L j + (r₀ j).1) :=
              Finset.sum_congr rfl fun j hj => by
                change (b₀ j).1 * baseDims j + (r₀ j).1 = _
                rw [hall_b_A j hj]; simp [baseDims, Finset.ne_of_mem_erase hj]
            rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hr_out_lt : (r₀ out).1 < S := by
            have := (r₀ out).2; simp only [baseDims, ↓reduceIte] at this; exact this
          have hsum_r_lt : ∑ j ∈ A, (r₀ j).1 < S :=
            Finset.sum_lt_sum_of_nonempty ⟨j₀, hj₀⟩ fun j hj => by
              have := (r₀ j).2; simp only [baseDims, if_neg (Finset.ne_of_mem_erase hj)] at this
              exact this
          have heq_div : ((b₀ out).1 * S + (r₀ out).1) / S =
              ((b₀ j₀).1 * S + ∑ j ∈ A, (r₀ j).1) / S := by
            rw [← hout_val, ← hsum_val, hsum_eq]
          rw [mul_comm (b₀ out).1 S, Nat.mul_add_div hSpos, Nat.div_eq_of_lt hr_out_lt, add_zero,
            mul_comm (b₀ j₀).1 S, Nat.mul_add_div hSpos, Nat.div_eq_of_lt hsum_r_lt, add_zero]
            at heq_div
          exact heq_div
        have hall_eq_j0 : ∀ s : Fin k, b₀ s = b₀ j₀ := fun s => by
          apply Fin.ext
          by_cases hs : s = out
          · subst hs; exact hout_b
          · exact hall_b_A s (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)
        intro s; rw [hall_eq_j0 s, hall_eq_j0 ⟨0, by omega⟩]
    · intro idx₂ _ hne
      have hex : ∃ s, (idx₂₀ s).1 ≠ (idx₂ s).1 := by
        by_contra hall; push Not at hall
        exact hne (funext fun s => Fin.ext (hall s).symm)
      obtain ⟨s₀, hs₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hkron_ne : (MME.TensorObj.kron (MME.TensorObj.diagObj K k q) (polyMulKObj K out L)).t ≠ 0 := by
    intro h0
    have hkt_ne : kronTarget.t ≠ 0 := by
      rw [coordTensor_t_ne_zero_iff]
      refine ⟨fun s => ⟨0, Nat.mul_pos (by omega) (by dsimp only [baseDims]; split_ifs with hs; exact hSpos; exact hL s hs)⟩, ?_⟩
      have h0_pair : ∀ s : Fin k, finProdFinEquiv.symm (⟨0, Nat.mul_pos (by omega)
          (by dsimp only [baseDims]; split_ifs with hs; exact hSpos; exact hL s hs)⟩ :
          Fin (q * baseDims s)) = (⟨0, by omega⟩, ⟨0, by dsimp only [baseDims]; split_ifs with hs; exact hSpos; exact hL s hs⟩) := by
        intro s
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        change (0 : ℕ) + baseDims s * 0 = 0
        omega
      simp [h0_pair, baseC]
    obtain ⟨f, hf⟩ := hkron_iso.2
    rw [h0, map_zero] at hf
    exact hkt_ne hf.symm
  have hc0_ne : (coordTensor K dims c0).t ≠ 0 := by
    rw [coordTensor_t_ne_zero_iff]
    let idx0 : ∀ s : Fin k, Fin (dims s) := fun s => ⟨0, by
      dsimp only [dims]
      by_cases hs : s = out
      · rw [if_pos hs, hqS]; exact Nat.mul_pos (by omega) hSpos
      · rw [if_neg hs]; exact hqL s hs⟩
    refine ⟨idx0, ?_⟩
    rw [hc0_eq idx0]; simp [idx0]
  have hstep1 : P.eval (MME.TensorObj.kron (MME.TensorObj.diagObj K k q) (polyMulKObj K out L)) ≤
      P.eval (coordTensor K dims c0) :=
    pb_eval_mono P (hkron_iso.1.trans hkron_restrict) hkron_ne
  have hstep2 : P.eval (coordTensor K dims c0) ≤ P.eval (polyMulKObj K out (fun j => q * L j)) :=
    pb_poly_degen P dims cPoly (polyMulKObj K out (fun j => q * L j))
      (polyMulKObj_ne_zero (by omega) out (fun j => q * L j) hqL) hc0_ne hdegen
  have heval_kron : P.eval (MME.TensorObj.kron (MME.TensorObj.diagObj K k q) (polyMulKObj K out L)) =
      P.scale * Real.log (q : ℝ) + P.eval (polyMulKObj K out L) := by
    rw [pb_eval_kron P (diagObj_ne_zero (by omega : 0 < k) (by omega))
        (polyMulKObj_ne_zero (by omega) out L hLpos),
      pb_eval_diag P (by omega)]
  linarith

private lemma polyMulKObj_diag_lower {K : Type} [Field K] [Infinite K]
    {k : ℕ} (hk : 1 < k) (P : Price K k hk) (out : Fin k) {q : ℕ} (hq : 1 ≤ q) :
    P.scale * Real.log (q : ℝ) ≤ P.eval (polyMulKObj K out (fun _ => q)) := by
  have h := polyMulKObj_supermul hk P out hq (fun _ => 1) (fun _ _ => le_refl 1)
  have h1 : (fun _ : Fin k => q * 1) = fun _ => q := by funext _; exact mul_one q
  rw [h1] at h
  have hnn : 0 ≤ P.eval (polyMulKObj K out (fun _ => 1)) :=
    pb_eval_nonneg P (polyMulKObj_ne_zero (by omega) out (fun _ => 1) (fun _ _ => zero_lt_one))
  linarith

/-! ## Section 2: Part (0) — General-`d` shared-leg sum bound (Lemma 2.1) -/

/-! ### 2.1: Subset prices, subset scales, and subset polynomial multiplication -/

private def subsetEmb {d : ℕ} (B : Finset (Fin d)) : Fin B.card ↪ Fin d :=
  (B.orderEmbOfFin rfl).toEmbedding

private def subsetPrice {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (B : Finset (Fin d)) (hB : 2 ≤ B.card) : Price K B.card (by omega) :=
  Classical.choose (pb_relabel (by omega : 1 < B.card) (subsetEmb B) P)

private lemma subsetPrice_eval {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (B : Finset (Fin d)) (hB : 2 ≤ B.card) (X : MME.TensorObj K B.card) (hX : X.t ≠ 0) :
    (subsetPrice P B hB).eval X = P.eval (relabelObj K (subsetEmb B) X) :=
  (Classical.choose_spec (pb_relabel (by omega : 1 < B.card) (subsetEmb B) P)).2 X hX

private def subsetScale {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (B : Finset (Fin d)) (hB : 2 ≤ B.card) : ℝ :=
  (subsetPrice P B hB).scale

private lemma subsetScale_nonneg {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (B : Finset (Fin d)) (hB : 2 ≤ B.card) : 0 ≤ subsetScale P B hB :=
  pb_scale_nonneg _

private lemma subsetScale_univ {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd) :
    subsetScale P Finset.univ (by simp; omega) = P.scale := by
  have hB : 2 ≤ (Finset.univ : Finset (Fin d)).card := by simp; omega
  let ι := subsetEmb (Finset.univ : Finset (Fin d))
  have hsurj : Function.Surjective ι := fun s => by
    have hrg : s ∈ Set.range ((Finset.univ : Finset (Fin d)).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_univ s
    exact hrg
  have heq2 : (subsetPrice P Finset.univ hB).eval
      (MME.TensorObj.diagObj K (Finset.univ : Finset (Fin d)).card 2) =
      P.eval (MME.TensorObj.diagObj K d 2) := by
    rw [subsetPrice_eval P Finset.univ hB _ (diagObj_ne_zero (by omega) (by omega))]
    have hiso : MME.TensorObj.Isomorphic
        (relabelObj K ι (MME.TensorObj.diagObj K (Finset.univ : Finset (Fin d)).card 2))
        (MME.TensorObj.diagObj K d 2) := by
      rw [diagObj_eq_coordTensor (by omega : 0 < (Finset.univ : Finset (Fin d)).card) 2,
        diagObj_eq_coordTensor (by omega : 0 < d) 2]
      refine (relabelObj_inj_iso_coordTensor ι _ _).trans ?_
      let n' : Fin d → ℕ := fun s => if _ : ∃ a, ι a = s then 2 else 1
      have hn' : ∀ s : Fin d, n' s = 2 := fun s => by
        simp only [n', dif_pos (hsurj s)]
      refine coordTensor_iso_of_equiv (fun s => finCongr (hn' s)) _ _ fun idx => ?_
      refine if_congr ⟨fun hall s => ?_, fun hall a => ?_⟩ rfl rfl
      · obtain ⟨a, rfl⟩ := hsurj s
        obtain ⟨a0, ha0⟩ := hsurj ⟨0, by omega⟩
        apply Fin.ext
        have h1 := congrArg Fin.val (hall a)
        have h2 := congrArg Fin.val (hall a0)
        dsimp only at h1 h2 ⊢
        rw [← ha0]; exact h1.trans h2.symm
      · apply Fin.ext
        have h1 := congrArg Fin.val (hall (ι a))
        have h2 := congrArg Fin.val (hall (ι ⟨0, by omega⟩))
        dsimp only [Fin.val_cast] at h1 h2 ⊢
        exact h1.trans h2.symm
    have hne1 : (relabelObj K ι (MME.TensorObj.diagObj K (Finset.univ : Finset (Fin d)).card 2)).t ≠ 0 := by
      intro h0; obtain ⟨f, hf⟩ := hiso.2; rw [h0, map_zero] at hf
      exact diagObj_ne_zero (by omega) (by omega) hf.symm
    exact pb_eval_iso P hiso hne1 (diagObj_ne_zero (by omega) (by omega))
  rw [pb_eval_diag _ (by omega), pb_eval_diag _ (by omega)] at heq2
  exact mul_right_cancel₀ (ne_of_gt (Real.log_pos (by norm_num))) heq2

private lemma subsetScale_pair {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {y z : Fin d} (hyz : y ≠ z) :
    subsetScale P ({y, z} : Finset (Fin d)) (by simp [hyz]) = P.dist y z := by
  have hB : 2 ≤ ({y, z} : Finset (Fin d)).card := by simp [hyz]
  let B : Finset (Fin d) := {y, z}
  let ι := subsetEmb B
  have hmem_range : ∀ s : Fin d, (∃ a : Fin B.card, ι a = s) ↔ s = y ∨ s = z := by
    intro s
    constructor
    · rintro ⟨a, rfl⟩
      have hm : ι a ∈ B := Finset.orderEmbOfFin_mem B rfl a
      simpa [B] using hm
    · intro hs
      have hm : s ∈ B := by simpa [B] using hs
      have hrg : s ∈ Set.range (B.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hm
      rcases hrg with ⟨a, ha⟩
      exact ⟨a, ha⟩
  have hcard : B.card = 2 := by simp [B, hyz]
  have heq2 : (subsetPrice P B hB).eval (MME.TensorObj.diagObj K B.card 2) =
      P.eval (edgeObj K d y z 2) := by
    rw [subsetPrice_eval P B hB _ (diagObj_ne_zero (by omega) (by omega))]
    have hiso : MME.TensorObj.Isomorphic
        (relabelObj K ι (MME.TensorObj.diagObj K B.card 2)) (edgeObj K d y z 2) := by
      rw [diagObj_eq_coordTensor (by omega : 0 < B.card) 2, edgeObj_eq_coordTensor hyz 2]
      refine (relabelObj_inj_iso_coordTensor ι _ _).trans ?_
      have hn' : ∀ s : Fin d, (if _ : ∃ a : Fin B.card, ι a = s then 2 else 1) =
          (if s = y ∨ s = z then 2 else 1) := fun s => by
        by_cases hs : s = y ∨ s = z
        · rw [dif_pos ((hmem_range s).mpr hs), if_pos hs]
        · rw [dif_neg (fun h => hs ((hmem_range s).mp h)), if_neg hs]
      refine coordTensor_iso_of_equiv (fun s => finCongr (hn' s)) _ _ fun idx => ?_
      obtain ⟨ay, hay⟩ := (hmem_range y).mpr (Or.inl rfl)
      obtain ⟨az, haz⟩ := (hmem_range z).mpr (Or.inr rfl)
      have hay_ne_az : ay ≠ az := fun h => hyz (hay.symm.trans (by rw [h]; exact haz))
      refine if_congr ⟨fun hall => ?_, fun heq a => ?_⟩ rfl rfl
      · have h1 := congrArg Fin.val (hall ay)
        have h2 := congrArg Fin.val (hall az)
        dsimp only at h1 h2
        rw [hay] at h1; rw [haz] at h2
        exact h1.trans h2.symm
      · have hval : ∀ a' : Fin B.card, (idx (ι a')).1 = (idx y).1 := fun a' => by
          have hm : ι a' = y ∨ ι a' = z := (hmem_range (ι a')).mp ⟨a', rfl⟩
          rcases hm with h | h
          · rw [h]
          · rw [h]; exact heq.symm
        apply Fin.ext
        dsimp only
        rw [hval a, hval ⟨0, by omega⟩]
    have hne1 : (relabelObj K ι (MME.TensorObj.diagObj K B.card 2)).t ≠ 0 := by
      intro h0; obtain ⟨f, hf⟩ := hiso.2; rw [h0, map_zero] at hf
      exact edgeObj_ne_zero hyz (by omega) hf.symm
    exact pb_eval_iso P hiso hne1 (edgeObj_ne_zero hyz (by omega))
  rw [pb_eval_diag _ (by omega), pb_eval_edge _ y z (by omega)] at heq2
  exact mul_right_cancel₀ (ne_of_gt (Real.log_pos (by norm_num))) heq2

private def polySubDims {d : ℕ} (B : Finset (Fin d)) (b_out : Fin d) (L : ℕ) (s : Fin d) : ℕ :=
  if s = b_out then (B.card - 1) * L else if s ∈ B then L else 1

private def polySubC (K : Type) [Field K] {d : ℕ} (B : Finset (Fin d)) (b_out : Fin d) (L : ℕ)
    (idx : ∀ s : Fin d, Fin (polySubDims B b_out L s)) : K :=
  if (idx b_out).1 = ∑ j ∈ B.erase b_out, (idx j).1 then 1 else 0

private lemma polySub_ne_zero {K : Type} [Field K] {d : ℕ} (B : Finset (Fin d))
    (hB : 2 ≤ B.card) {b_out : Fin d} {L : ℕ} (hL : 1 ≤ L) :
    (coordTensor K (polySubDims B b_out L) (polySubC K B b_out L)).t ≠ 0 := by
  rw [coordTensor_t_ne_zero_iff]
  refine ⟨fun s => ⟨0, ?_⟩, ?_⟩
  · dsimp only [polySubDims]
    split_ifs
    · exact Nat.mul_pos (by omega) (by omega)
    · omega
    · omega
  · simp [polySubC]

private lemma subsetPolyMul_bounds {K : Type} [Field K] [Infinite K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) (B : Finset (Fin d)) (hB : 2 ≤ B.card)
    {b_out : Fin d} (hb_out : b_out ∈ B) {L : ℕ} (hL : 1 ≤ L) :
    subsetScale P B hB * Real.log (L : ℝ) ≤
      P.eval (coordTensor K (polySubDims B b_out L) (polySubC K B b_out L)) ∧
    P.eval (coordTensor K (polySubDims B b_out L) (polySubC K B b_out L)) ≤
      subsetScale P B hB * Real.log (((B.card - 1) * L : ℕ) : ℝ) := by
  let ι := subsetEmb B
  have hmem_range : ∀ s : Fin d, (∃ a : Fin B.card, ι a = s) ↔ s ∈ B := fun s => by
    constructor
    · rintro ⟨a, rfl⟩; exact Finset.orderEmbOfFin_mem B rfl a
    · intro hs
      have hrg : s ∈ Set.range (B.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hs
      rcases hrg with ⟨a, ha⟩; exact ⟨a, ha⟩
  obtain ⟨outIdx, houtIdx⟩ := (hmem_range b_out).mpr hb_out
  let PM := polyMulKObj K outIdx (fun _ : Fin B.card => L)
  have hPM_ne : PM.t ≠ 0 := polyMulKObj_ne_zero hB outIdx (fun _ => L) (fun _ _ => by omega)
  have hlow : subsetScale P B hB * Real.log (L : ℝ) ≤ (subsetPrice P B hB).eval PM :=
    polyMulKObj_diag_lower (by omega : 1 < B.card) (subsetPrice P B hB) outIdx hL
  have hhi : (subsetPrice P B hB).eval PM ≤
      subsetScale P B hB * Real.log (((B.card - 1) * L : ℕ) : ℝ) := by
    have h := polyMulKObj_eval_le_scale_log_sum (by omega : 1 < B.card) (subsetPrice P B hB)
      outIdx (fun _ => L) (fun _ _ => by omega)
    have hsum : (∑ _j ∈ Finset.univ.erase outIdx, L) = (B.card - 1) * L := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    rwa [hsum] at h
  rw [subsetPrice_eval P B hB PM hPM_ne] at hlow hhi
  have hiso : MME.TensorObj.Isomorphic (relabelObj K ι PM)
      (coordTensor K (polySubDims B b_out L) (polySubC K B b_out L)) := by
    dsimp only [PM]
    rw [polyMulKObj_eq_coordTensor hB outIdx (fun _ => L) (fun _ _ => by omega)]
    refine (relabelObj_inj_iso_coordTensor ι _ _).trans ?_
    have hsum_L : (∑ _j ∈ Finset.univ.erase outIdx, L) = (B.card - 1) * L := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    have hdims : ∀ s : Fin d,
        (if h : ∃ a : Fin B.card, ι a = s then
          if h.choose = outIdx then ∑ _j ∈ Finset.univ.erase outIdx, L else L
        else 1) = polySubDims B b_out L s := by
      intro s
      dsimp only [polySubDims]
      by_cases hsB : s ∈ B
      · have hex : ∃ a : Fin B.card, ι a = s := (hmem_range s).mpr hsB
        rw [dif_pos hex]
        by_cases hso : s = b_out
        · have hch : hex.choose = outIdx := ι.injective (hex.choose_spec.trans (hso.trans houtIdx.symm))
          rw [if_pos hch, if_pos hso, hsum_L]
        · have hch : hex.choose ≠ outIdx := fun h => hso (hex.choose_spec.symm.trans (by rw [h]; exact houtIdx))
          rw [if_neg hch, if_neg hso, if_pos hsB]
      · rw [dif_neg (fun h => hsB ((hmem_range s).mp h)),
          if_neg (fun (h : s = b_out) => hsB (h ▸ hb_out)), if_neg hsB]
    refine coordTensor_iso_of_equiv (fun s => finCongr (hdims s)) _ _ fun idx => ?_
    dsimp only [polySubC]
    have hsum_idx : (∑ j ∈ Finset.univ.erase outIdx, (idx (ι j)).1) =
        ∑ s ∈ B.erase b_out, (finCongr (hdims s) (idx s)).1 := by
      refine Finset.sum_nbij (fun j => ι j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        exact Finset.mem_erase.mpr ⟨fun h => hj (ι.injective (h.trans houtIdx.symm)),
          (hmem_range (ι j)).mp ⟨j, rfl⟩⟩
      · intro j₁ _ j₂ _ h; exact ι.injective h
      · intro s hs
        simp only [Finset.mem_coe, Finset.mem_erase] at hs
        obtain ⟨a, ha⟩ := (hmem_range s).mpr hs.2
        refine ⟨a, ?_, ha⟩
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
        intro h; exact hs.1 (ha.symm.trans (by rw [h]; exact houtIdx))
      · intro j _; rfl
    have hout_eq : (idx (ι outIdx)).1 = (finCongr (hdims b_out) (idx b_out)).1 := by
      rw [houtIdx]; rfl
    exact if_congr (by rw [hout_eq, hsum_idx]) rfl rfl
  have hrel_ne : (relabelObj K ι PM).t ≠ 0 := by
    intro h0; obtain ⟨f, hf⟩ := hiso.2; rw [h0, map_zero] at hf
    exact polySub_ne_zero B hB hL hf.symm
  have heq := pb_eval_iso P hiso hrel_ne (polySub_ne_zero B hB hL)
  rw [← heq]
  exact ⟨hlow, hhi⟩

/-! ### 2.2: `kronPow` of a `coordTensor` -/

private def finFunEquiv (m r : ℕ) : (Fin r → Fin m) ≃ Fin (m ^ r) :=
  Fintype.equivFinOfCardEq (by simp)

private lemma finFunEquiv_symm_cast {m₁ m₂ r : ℕ} (h : m₁ = m₂) (x : Fin (m₁ ^ r)) (t : Fin r) :
    ((finFunEquiv m₂ r).symm (Fin.cast (congrArg (· ^ r) h) x) t).val =
      ((finFunEquiv m₁ r).symm x t).val := by
  subst h; rfl

private lemma finProdFinEquiv_symm_fst_cast {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (x : Fin (a₁ * b₁)) :
    ((finProdFinEquiv.symm (Fin.cast (by rw [ha, hb]) x) : Fin a₂ × Fin b₂).1).val =
      ((finProdFinEquiv.symm x : Fin a₁ × Fin b₁).1).val := by
  subst ha; subst hb; rfl

private lemma finProdFinEquiv_symm_snd_cast {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (x : Fin (a₁ * b₁)) :
    ((finProdFinEquiv.symm (Fin.cast (by rw [ha, hb]) x) : Fin a₂ × Fin b₂).2).val =
      ((finProdFinEquiv.symm x : Fin a₁ × Fin b₁).2).val := by
  subst ha; subst hb; rfl

private lemma finProdFinEquiv_cast_snd {a b₁ b₂ : ℕ} (hb : b₁ = b₂) (x : Fin a) (y : Fin b₁) :
    (finProdFinEquiv (x, Fin.cast hb y) : Fin (a * b₂)).val =
      (finProdFinEquiv (x, y) : Fin (a * b₁)).val := by
  subst hb; rfl

private lemma finProdFinEquiv_symm_one_left {m : ℕ} (x : Fin (1 * m)) :
    ((finProdFinEquiv.symm x : Fin 1 × Fin m).2).val = x.val := by
  have h : (finProdFinEquiv (⟨0, Nat.one_pos⟩, (Fin.cast (one_mul m) x)) : Fin (1 * m)) = x := by
    apply Fin.ext
    simp [finProdFinEquiv]
  rw [← h, Equiv.symm_apply_apply]
  rfl

private lemma coordTensor_kronPow_iso {K : Type} [Field K] {d : ℕ}
    (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K) (r : ℕ) :
    MME.TensorObj.Isomorphic (kronPow (coordTensor K n c) r)
      (coordTensor K (fun s => n s ^ r) fun idx =>
        ∏ t : Fin r, c (fun s => (finFunEquiv (n s) r).symm (idx s) t)) := by
  induction r with
  | zero =>
    let e0 (s : Fin d) : K ≃ₗ[K] (Fin (n s ^ 0) → K) :=
      { toFun := fun x _ => x
        invFun := fun v => v ⟨0, by simp⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun v => by
          ext i
          have hi : i = ⟨0, by simp⟩ := by
            apply Fin.ext; change i.1 = 0; have := i.2; simp at this; omega
          rw [hi] }
    refine iso_of_linearEquivs (X := MME.TensorObj.oneObj)
      (Y := coordTensor K (fun s => n s ^ 0) (fun _ => (1 : K))) e0 ?_
    change PiTensorProduct.map (R := K) (s := fun _ : Fin d => K) (t := finSpace K (fun s => n s ^ 0))
      (fun s => (e0 s).toLinearMap) (tprod K (fun _ : Fin d => (1 : K))) =
      (coordTensor K (fun s => n s ^ 0) (fun _ => (1 : K))).t
    rw [PiTensorProduct.map_tprod]
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod]
    exact Finset.prod_eq_one fun s _ => rfl
  | succ r ih =>
    have hmul := MME.TensorQ.mul_respects_iso ih (MME.TensorObj.Isomorphic.refl (coordTensor K n c))
    refine hmul.trans ((coordTensor_kron_iso _ _).trans ?_)
    let snocEquiv (m : ℕ) : (Fin r → Fin m) × Fin m ≃ (Fin (r + 1) → Fin m) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (Fin.init f, f (Fin.last r))
        left_inv := fun ⟨f, x⟩ => Prod.ext (by simp) (by simp)
        right_inv := fun f => Fin.snoc_init_self f }
    let eS (s : Fin d) : Fin (n s ^ r * n s) ≃ Fin (n s ^ (r + 1)) :=
      (finProdFinEquiv.symm.trans
        (((finFunEquiv (n s) r).symm.prodCongr (Equiv.refl (Fin (n s)))).trans
          ((snocEquiv (n s)).trans (finFunEquiv (n s) (r + 1)))))
    refine coordTensor_iso_of_equiv eS _ _ fun idx => ?_
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun t _ => ?_
      congr 1; funext s
      have h1 : (finFunEquiv (n s) (r + 1)).symm (eS s (idx s)) =
          Fin.snoc ((finFunEquiv (n s) r).symm (finProdFinEquiv.symm (idx s)).1)
            (finProdFinEquiv.symm (idx s)).2 := by
        simp [eS, snocEquiv]
      rw [h1, Fin.snoc_castSucc]
    · congr 1; funext s
      have h1 : (finFunEquiv (n s) (r + 1)).symm (eS s (idx s)) =
          Fin.snoc ((finFunEquiv (n s) r).symm (finProdFinEquiv.symm (idx s)).1)
            (finProdFinEquiv.symm (idx s)).2 := by
        simp [eS, snocEquiv]
      rw [h1, Fin.snoc_last]

/-! ### 2.3: Block-diagonal tensors and downward induction `block_sum_lower` -/

private def blkDims {d : ℕ} (B : Finset (Fin d)) (M : ℕ) (n : Fin d → ℕ) (s : Fin d) : ℕ :=
  if s ∈ B then M * n s else n s

private def blkSplit {d : ℕ} {B : Finset (Fin d)} {M : ℕ} {n : Fin d → ℕ}
    {s : Fin d} (hs : s ∈ B) (x : Fin (blkDims B M n s)) : Fin M × Fin (n s) :=
  finProdFinEquiv.symm (Fin.cast (by simp [blkDims, hs]) x : Fin (M * n s))

private def blkIdx {d : ℕ} (B : Finset (Fin d)) (M : ℕ) (n : Fin d → ℕ)
    (w : Fin M) (idx : ∀ s : Fin d, Fin (n s)) (s : Fin d) : Fin (blkDims B M n s) :=
  if hs : s ∈ B then
    Fin.cast (by simp [blkDims, hs]) (finProdFinEquiv (w, idx s))
  else
    Fin.cast (by simp [blkDims, hs]) (idx s)

private lemma blkSplit_blkIdx {d : ℕ} {B : Finset (Fin d)} {M : ℕ} {n : Fin d → ℕ}
    (w : Fin M) (idx : ∀ s : Fin d, Fin (n s)) {s : Fin d} (hs : s ∈ B) :
    blkSplit hs (blkIdx B M n w idx s) = (w, idx s) := by
  dsimp only [blkSplit, blkIdx]
  rw [dif_pos hs, Equiv.symm_apply_eq]
  exact Fin.ext rfl

private def blkSlice {K : Type} {d : ℕ} (B : Finset (Fin d)) (M : ℕ) (n : Fin d → ℕ)
    (c : (∀ s : Fin d, Fin (blkDims B M n s)) → K) (w : Fin M) :
    (∀ s : Fin d, Fin (n s)) → K :=
  fun idx => c (blkIdx B M n w idx)

private def IsBlockDiag {K : Type} [Zero K] {d : ℕ} (B : Finset (Fin d)) (M : ℕ) (n : Fin d → ℕ)
    (c : (∀ s : Fin d, Fin (blkDims B M n s)) → K) : Prop :=
  ∀ idx : ∀ s : Fin d, Fin (blkDims B M n s), c idx ≠ 0 →
    ∃ w : Fin M, ∀ (s : Fin d) (hs : s ∈ B), (blkSplit hs (idx s)).1 = w

private lemma blk_split_index {d : ℕ} (B : Finset (Fin d)) (M : ℕ) (n : Fin d → ℕ)
    (idx : ∀ s : Fin d, Fin (blkDims B M n s)) (w : Fin M)
    (hw : ∀ (s : Fin d) (hs : s ∈ B), (blkSplit hs (idx s)).1 = w) :
    idx = blkIdx B M n w fun s =>
      if hs : s ∈ B then (blkSplit hs (idx s)).2
      else Fin.cast (by simp [blkDims, hs]) (idx s) := by
  funext s
  dsimp only [blkIdx]
  by_cases hs : s ∈ B
  · rw [dif_pos hs, dif_pos hs]
    apply Fin.ext
    have hpair : (w, (blkSplit hs (idx s)).2) = blkSplit hs (idx s) :=
      Prod.ext (hw s hs).symm rfl
    rw [Fin.val_cast, hpair]
    dsimp only [blkSplit]
    rw [Equiv.apply_symm_apply]; rfl
  · rw [dif_neg hs, dif_neg hs]; exact Fin.ext rfl

private lemma block_sum_lower_base {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) {M : ℕ} (hM : 1 ≤ M) (n : Fin d → ℕ)
    (c : (∀ s : Fin d, Fin (blkDims Finset.univ M n s)) → K)
    (hdiag : IsBlockDiag Finset.univ M n c)
    {nA : Fin d → ℕ} {cA : (∀ s : Fin d, Fin (nA s)) → K}
    (hA_ne : (coordTensor K nA cA).t ≠ 0)
    (hslice : ∀ w : Fin M,
      MME.TensorObj.Restrict (coordTensor K nA cA)
        (coordTensor K n (blkSlice Finset.univ M n c w))) :
    P.eval (coordTensor K nA cA) + P.scale * Real.log (M : ℝ) ≤
      P.eval (coordTensor K (blkDims Finset.univ M n) c) := by
  have hMmat : ∀ w : Fin M, ∃ Mw : ∀ s : Fin d, Fin (nA s) → Fin (n s) → K,
      ∀ idxA, cA idxA = ∑ idx, blkSlice Finset.univ M n c w idx * ∏ s, Mw s (idxA s) (idx s) :=
    fun w => (coordTensor_restrict_iff cA (blkSlice Finset.univ M n c w)).mp (hslice w)
  choose Mw hMw using hMmat
  let kronTgt := coordTensor K (fun s => M * nA s) fun idx =>
    (if ∀ s : Fin d, (finProdFinEquiv.symm (idx s)).1 =
        (finProdFinEquiv.symm (idx ⟨0, by omega⟩)).1 then (1 : K) else 0) *
    cA (fun s => (finProdFinEquiv.symm (idx s)).2)
  have hkron_iso : MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (MME.TensorObj.diagObj K d M) (coordTensor K nA cA)) kronTgt := by
    rw [diagObj_eq_coordTensor (by omega : 0 < d) M]
    exact coordTensor_kron_iso _ _
  have hrestrict : MME.TensorObj.Restrict kronTgt
      (coordTensor K (blkDims Finset.univ M n) c) := by
    rw [coordTensor_restrict_iff]
    let Mat : ∀ s : Fin d, Fin (M * nA s) → Fin (blkDims Finset.univ M n s) → K :=
      fun s i j =>
        let pi := finProdFinEquiv.symm i
        let pj := blkSplit (Finset.mem_univ s) j
        if pi.1 = pj.1 then Mw pi.1 s pi.2 pj.2 else 0
    refine ⟨Mat, fun idx₁ => ?_⟩
    let w₀ : Fin d → Fin M := fun s => (finProdFinEquiv.symm (idx₁ s)).1
    let a₀ : ∀ s : Fin d, Fin (nA s) := fun s => (finProdFinEquiv.symm (idx₁ s)).2
    change (if ∀ s : Fin d, w₀ s = w₀ ⟨0, by omega⟩ then (1 : K) else 0) * cA a₀ = _
    by_cases hall : ∀ s : Fin d, w₀ s = w₀ ⟨0, by omega⟩
    · rw [if_pos hall, one_mul, hMw (w₀ ⟨0, by omega⟩) a₀]
      symm
      let embed (idx : ∀ s : Fin d, Fin (n s)) : ∀ s : Fin d, Fin (blkDims Finset.univ M n s) :=
        blkIdx Finset.univ M n (w₀ ⟨0, by omega⟩) idx
      have hzero_out : ∀ idx₂ : ∀ s : Fin d, Fin (blkDims Finset.univ M n s),
          idx₂ ∉ Finset.univ.image embed →
          c idx₂ * ∏ s : Fin d, Mat s (idx₁ s) (idx₂ s) = 0 := by
        intro idx₂ hnot
        by_cases hc0 : c idx₂ = 0
        · rw [hc0, zero_mul]
        · obtain ⟨w, hw⟩ := hdiag idx₂ hc0
          by_cases hweq : w = w₀ ⟨0, by omega⟩
          · exfalso; apply hnot
            rw [Finset.mem_image]
            refine ⟨fun s => (blkSplit (Finset.mem_univ s) (idx₂ s)).2,
              Finset.mem_univ _, ?_⟩
            have hbl := blk_split_index Finset.univ M n idx₂ w hw
            rw [hweq] at hbl
            exact (show embed (fun s => (blkSplit (Finset.mem_univ s) (idx₂ s)).2) =
                blkIdx Finset.univ M n (w₀ ⟨0, by omega⟩) (fun s => if hs : s ∈ Finset.univ then
                  (blkSplit hs (idx₂ s)).2 else Fin.cast (by simp [blkDims, hs]) (idx₂ s)) by
              funext s; simp only [embed, Finset.mem_univ, ↓reduceDIte]).trans hbl.symm
          · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin d)) ?_)
            dsimp only [Mat]
            have h1 : (finProdFinEquiv.symm (idx₁ ⟨0, by omega⟩)).1 = w₀ ⟨0, by omega⟩ := rfl
            have h2 := hw ⟨0, by omega⟩ (Finset.mem_univ _)
            rw [h1, h2, if_neg (Ne.symm hweq)]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embed))
        (fun x _ hx => hzero_out x hx)]
      rw [Finset.sum_image (fun x _ y _ hxy => by
        funext s
        have hs := congrFun hxy s
        have hval := congrArg (fun z => (blkSplit (Finset.mem_univ s) z).2) hs
        dsimp only [embed] at hval
        rw [blkSplit_blkIdx, blkSplit_blkIdx] at hval
        exact hval)]
      refine Finset.sum_congr rfl fun idx _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun s _ => ?_
      dsimp only [Mat, embed]
      rw [blkSplit_blkIdx]
      change (if w₀ s = w₀ ⟨0, by omega⟩ then Mw (w₀ s) s (a₀ s) (idx s) else 0) = _
      rw [hall s, if_pos rfl]
    · rw [if_neg hall, zero_mul]
      symm
      refine Finset.sum_eq_zero fun idx₂ _ => ?_
      by_cases hc0 : c idx₂ = 0
      · rw [hc0, zero_mul]
      · obtain ⟨w, hw⟩ := hdiag idx₂ hc0
        have hex : ∃ s : Fin d, w₀ s ≠ w := by
          by_contra h; push Not at h
          exact hall fun s => (h s).trans (h ⟨0, by omega⟩).symm
        obtain ⟨s₀, hs₀⟩ := hex
        refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s₀) ?_)
        dsimp only [Mat]
        have h2 := hw s₀ (Finset.mem_univ _)
        change (if w₀ s₀ = _ then _ else 0) = 0
        rw [h2, if_neg hs₀]
  have hkron_ne : (MME.TensorObj.kron (MME.TensorObj.diagObj K d M) (coordTensor K nA cA)).t ≠ 0 := by
    obtain ⟨idxA, hidxA⟩ := (coordTensor_t_ne_zero_iff cA).mp hA_ne
    have hkt_ne : kronTgt.t ≠ 0 := by
      rw [coordTensor_t_ne_zero_iff]
      refine ⟨fun s => finProdFinEquiv (⟨0, by omega⟩, idxA s), ?_⟩
      simp [hidxA]
    intro h0; obtain ⟨f, hf⟩ := hkron_iso.2; rw [h0, map_zero] at hf; exact hkt_ne hf.symm
  have h1 := pb_eval_mono P (hkron_iso.1.trans hrestrict) hkron_ne
  rw [pb_eval_kron P (diagObj_ne_zero (by omega : 0 < d) (by omega)) hA_ne,
    pb_eval_diag P (by omega)] at h1
  linarith

private lemma blk_kronPow_iso {K : Type} [Field K] {d : ℕ}
    (B : Finset (Fin d)) {M : ℕ} (n : Fin d → ℕ)
    (c : (∀ s : Fin d, Fin (blkDims B M n s)) → K)
    (hdiag : IsBlockDiag B M n c)
    {nA : Fin d → ℕ} {cA : (∀ s : Fin d, Fin (nA s)) → K}
    (hslice : ∀ w : Fin M,
      MME.TensorObj.Restrict (coordTensor K nA cA) (coordTensor K n (blkSlice B M n c w)))
    (r : ℕ) :
    ∃ cPow : (∀ s : Fin d, Fin (blkDims B (M ^ r) (fun s => n s ^ r) s)) → K,
      IsBlockDiag B (M ^ r) (fun s => n s ^ r) cPow ∧
      MME.TensorObj.Isomorphic (kronPow (coordTensor K (blkDims B M n) c) r)
        (coordTensor K (blkDims B (M ^ r) (fun s => n s ^ r)) cPow) ∧
      (∀ v : Fin (M ^ r),
        MME.TensorObj.Restrict (kronPow (coordTensor K nA cA) r)
          (coordTensor K (fun s => n s ^ r) (blkSlice B (M ^ r) (fun s => n s ^ r) cPow v))) := by
  let nPow (s : Fin d) : ℕ := n s ^ r
  let eMode (s : Fin d) : Fin (blkDims B M n s ^ r) ≃ Fin (blkDims B (M ^ r) nPow s) :=
    if hs : s ∈ B then
      let e1 : Fin (blkDims B M n s ^ r) ≃ (Fin r → Fin M × Fin (n s)) :=
        (finFunEquiv (blkDims B M n s) r).symm.trans
          (Equiv.piCongrRight fun _ =>
            (finCongr (by simp [blkDims, hs])).trans finProdFinEquiv.symm)
      let e2 : (Fin r → Fin M × Fin (n s)) ≃ (Fin r → Fin M) × (Fin r → Fin (n s)) :=
        Equiv.arrowProdEquivProdArrow _ _ _
      let e3 : (Fin r → Fin M) × (Fin r → Fin (n s)) ≃ Fin (M ^ r * nPow s) :=
        ((finFunEquiv M r).prodCongr (finFunEquiv (n s) r)).trans finProdFinEquiv
      e1.trans (e2.trans (e3.trans (finCongr (by simp [blkDims, hs]))))
    else
      finCongr (by simp [blkDims, hs, nPow])
  let cOrig : (∀ s : Fin d, Fin (blkDims B M n s ^ r)) → K := fun idx =>
    ∏ t : Fin r, c (fun s => (finFunEquiv (blkDims B M n s) r).symm (idx s) t)
  let cPow : (∀ s : Fin d, Fin (blkDims B (M ^ r) nPow s)) → K := fun idx =>
    cOrig (fun s => (eMode s).symm (idx s))
  refine ⟨cPow, ?_, ?_, ?_⟩
  · -- `IsBlockDiag`
    intro idx hnz
    have hprod_nz : ∀ t : Fin r,
        c (fun s => (finFunEquiv (blkDims B M n s) r).symm ((eMode s).symm (idx s)) t) ≠ 0 := by
      intro t ht
      apply hnz
      exact Finset.prod_eq_zero (Finset.mem_univ t) ht
    choose wt hwt using fun t => hdiag _ (hprod_nz t)
    refine ⟨finFunEquiv M r wt, fun s hs => ?_⟩
    apply (finFunEquiv M r).symm.injective
    rw [Equiv.symm_apply_apply]
    funext t
    have hstep := hwt t s hs
    have heval : (blkSplit hs
        ((finFunEquiv (blkDims B M n s) r).symm ((eMode s).symm (idx s)) t)).1 =
        (finFunEquiv M r).symm (blkSplit hs (idx s)).1 t := by
      dsimp only [eMode, blkSplit]; rw [dif_pos hs]
      simp [Equiv.arrowProdEquivProdArrow]
    rw [← heval, hstep]
  · -- `Isomorphic`
    refine (coordTensor_kronPow_iso (blkDims B M n) c r).trans ?_
    exact coordTensor_iso_of_equiv eMode cOrig cPow fun idx => by
      simp [cPow]
  · -- Each slice `v` restricts `kronPow A r`
    intro v
    let wt : Fin r → Fin M := (finFunEquiv M r).symm v
    have hMmat : ∀ w : Fin M, ∃ Mw : ∀ s : Fin d, Fin (nA s) → Fin (n s) → K,
        ∀ idxA, cA idxA = ∑ idx, blkSlice B M n c w idx * ∏ s, Mw s (idxA s) (idx s) :=
      fun w => (coordTensor_restrict_iff cA (blkSlice B M n c w)).mp (hslice w)
    choose Mw hMw using hMmat
    refine (coordTensor_kronPow_iso nA cA r).1.trans ?_
    rw [coordTensor_restrict_iff]
    let Mv : ∀ s : Fin d, Fin (nA s ^ r) → Fin (nPow s) → K := fun s i j =>
      ∏ t : Fin r, Mw (wt t) s ((finFunEquiv (nA s) r).symm i t) ((finFunEquiv (n s) r).symm j t)
    refine ⟨Mv, fun idxA => ?_⟩
    -- Identify `blkSlice B (M^r) nPow cPow v idx = ∏ t, blkSlice B M n c (wt t) (fun s => idx_t s)`!
    have hslice_eq : ∀ idx : ∀ s : Fin d, Fin (nPow s),
        blkSlice B (M ^ r) nPow cPow v idx =
        ∏ t : Fin r, blkSlice B M n c (wt t) (fun s => (finFunEquiv (n s) r).symm (idx s) t) := by
      intro idx
      dsimp only [blkSlice, cPow, cOrig]
      refine Finset.prod_congr rfl fun t _ => ?_
      congr 1; funext s
      dsimp only [blkIdx, eMode]
      by_cases hs : s ∈ B
      · rw [dif_pos hs, dif_pos hs, dif_pos hs]
        have hcast_id : (finCongr (by simp [blkDims, hs] : M ^ r * nPow s = blkDims B (M ^ r) nPow s)).symm
            (Fin.cast (by simp [blkDims, hs]) (finProdFinEquiv (v, idx s))) =
            finProdFinEquiv (v, idx s) := Fin.ext rfl
        simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
        rw [hcast_id, Equiv.symm_apply_apply]
        apply Fin.ext
        simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.arrowProdEquivProdArrow,
          Equiv.piCongrRight, Equiv.coe_fn_symm_mk, Pi.map_apply, Equiv.symm_apply_apply,
          Prod.map_apply, Equiv.symm_trans_apply, Equiv.symm_symm, finCongr_symm, finCongr_apply,
          Fin.val_cast, wt]
      · rw [dif_neg hs, dif_neg hs, dif_neg hs]
        apply Fin.ext
        have hdim : n s = blkDims B M n s := by simp [blkDims, hs]
        have hcast : (finCongr (by simp [blkDims, hs, nPow] : blkDims B M n s ^ r = blkDims B (M ^ r) nPow s)).symm
            (Fin.cast (by simp [blkDims, hs]) (idx s)) =
            Fin.cast (congrArg (· ^ r) hdim) (idx s) := Fin.ext rfl
        rw [hcast, Fin.val_cast]
        exact finFunEquiv_symm_cast hdim (idx s) t
    change _ = ∑ idx : ∀ s : Fin d, Fin (nPow s),
      blkSlice B (M ^ r) nPow cPow v idx * ∏ s : Fin d, Mv s (idxA s) (idx s)
    simp_rw [hslice_eq]
    -- Reindex `∑ idx : ∀ s, Fin (n s ^ r)` via `∀ t : Fin r, ∀ s : Fin d, Fin (n s)`!
    let eAll : (Fin r → ∀ s : Fin d, Fin (n s)) ≃ (∀ s : Fin d, Fin (nPow s)) :=
      { toFun := fun f s => finFunEquiv (n s) r (fun t => f t s)
        invFun := fun idx t s => (finFunEquiv (n s) r).symm (idx s) t
        left_inv := fun f => by funext t s; simp
        right_inv := fun idx => by funext s; exact Equiv.apply_symm_apply (finFunEquiv (n s) r) (idx s) }
    rw [← Equiv.sum_comp eAll]
    have hterm : ∀ f : Fin r → ∀ s : Fin d, Fin (n s),
        (∏ t : Fin r, blkSlice B M n c (wt t) (fun s => (finFunEquiv (n s) r).symm (eAll f s) t)) *
          (∏ s : Fin d, Mv s (idxA s) (eAll f s)) =
        ∏ t : Fin r, (blkSlice B M n c (wt t) (f t) *
          ∏ s : Fin d, Mw (wt t) s ((finFunEquiv (nA s) r).symm (idxA s) t) (f t s)) := by
      intro f
      have hMv : (∏ s : Fin d, Mv s (idxA s) (eAll f s)) =
          ∏ t : Fin r, ∏ s : Fin d,
            Mw (wt t) s ((finFunEquiv (nA s) r).symm (idxA s) t) (f t s) := by
        dsimp only [Mv, eAll]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun s _ => ?_
        simp
      rw [hMv, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      congr 1; congr 1; funext s; simp [eAll]
    simp_rw [hterm]
    trans (∏ t : Fin r, ∑ idx : ∀ s : Fin d, Fin (n s),
        blkSlice B M n c (wt t) idx *
          ∏ s : Fin d, Mw (wt t) s ((finFunEquiv (nA s) r).symm (idxA s) t) (idx s))
    · exact Finset.prod_congr rfl fun t _ => hMw (wt t) _
    · exact Fintype.prod_sum (fun (t : Fin r) (idx : ∀ s : Fin d, Fin (n s)) =>
        blkSlice B M n c (wt t) idx *
          ∏ s : Fin d, Mw (wt t) s ((finFunEquiv (nA s) r).symm (idxA s) t) (idx s))

set_option maxHeartbeats 400000 in
private lemma block_sum_lower_step {K : Type} [Field K] [Infinite K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) (B : Finset (Fin d)) (hB : 2 ≤ B.card) {p : Fin d} (hp : p ∉ B)
    (hIH : ∀ (M' : ℕ), 1 ≤ M' → ∀ (n' : Fin d → ℕ)
      (c' : (∀ s : Fin d, Fin (blkDims (insert p B) M' n' s)) → K),
      IsBlockDiag (insert p B) M' n' c' →
      ∀ (nA' : Fin d → ℕ) (cA' : (∀ s : Fin d, Fin (nA' s)) → K),
        (coordTensor K nA' cA').t ≠ 0 →
        (∀ w : Fin M', MME.TensorObj.Restrict (coordTensor K nA' cA')
          (coordTensor K n' (blkSlice (insert p B) M' n' c' w))) →
        P.eval (coordTensor K nA' cA') +
          subsetScale P (insert p B) (by rw [Finset.card_insert_of_notMem hp]; omega) *
            Real.log (M' : ℝ) ≤
          P.eval (coordTensor K (blkDims (insert p B) M' n') c'))
    {M : ℕ} (hM : 1 ≤ M) (n : Fin d → ℕ)
    (c : (∀ s : Fin d, Fin (blkDims B M n s)) → K)
    (hdiag : IsBlockDiag B M n c)
    {nA : Fin d → ℕ} {cA : (∀ s : Fin d, Fin (nA s)) → K}
    (hA_ne : (coordTensor K nA cA).t ≠ 0)
    (hslice : ∀ w : Fin M,
      MME.TensorObj.Restrict (coordTensor K nA cA) (coordTensor K n (blkSlice B M n c w))) :
    P.eval (coordTensor K nA cA) + subsetScale P B hB * Real.log (M : ℝ) ≤
      P.eval (coordTensor K (blkDims B M n) c) := by
  let B' := insert p B
  have hB'_card : B'.card = B.card + 1 := Finset.card_insert_of_notMem hp
  have hB' : 2 ≤ B'.card := by omega
  obtain ⟨b_out, hb_out⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
  have hB_erase_ne : (B.erase b_out).Nonempty := by
    have : (B.erase b_out).card = B.card - 1 := Finset.card_erase_of_mem hb_out
    exact Finset.card_pos.mp (by omega)
  obtain ⟨b_1, hb_1⟩ := hB_erase_ne
  have hb_1_B : b_1 ∈ B := Finset.mem_of_mem_erase hb_1
  have hb_1_ne : b_1 ≠ b_out := Finset.ne_of_mem_erase hb_1
  have hp_ne_out : p ≠ b_out := fun h => hp (h ▸ hb_out)
  have hp_ne_b1 : p ≠ b_1 := fun h => hp (h ▸ hb_1_B)
  have hb_out_B' : b_out ∈ B' := Finset.mem_insert_of_mem hb_out
  -- For any `r ≥ 1`, prove `r * (P(A) + δ(B) log M) ≤ δ(B') log B.card + r * P(S)`!
  have hstep_r : ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) * (P.eval (coordTensor K nA cA) + subsetScale P B hB * Real.log (M : ℝ)) ≤
        subsetScale P B' hB' * Real.log (B.card : ℝ) +
          (r : ℝ) * P.eval (coordTensor K (blkDims B M n) c) := by
    intro r hr
    set L : ℕ := M ^ r
    have hL : 1 ≤ L := Nat.one_le_pow r M hM
    let nPow (s : Fin d) : ℕ := n s ^ r
    obtain ⟨cPow, hPow_diag, hPow_iso, hPow_slice⟩ :=
      blk_kronPow_iso B n c hdiag hslice r
    -- Tensor `polySub B' b_out L` with `coordTensor K (blkDims B L nPow) cPow`
    let pDims := polySubDims B' b_out L
    let pC := polySubC K B' b_out L
    let bigDims (s : Fin d) : ℕ := pDims s * blkDims B L nPow s
    let bigC : (∀ s : Fin d, Fin (bigDims s)) → K := fun idx =>
      pC (fun s => (finProdFinEquiv.symm (idx s)).1) *
      cPow (fun s => (finProdFinEquiv.symm (idx s)).2)
    have hbig_iso : MME.TensorObj.Isomorphic
        (MME.TensorObj.kron (coordTensor K pDims pC) (coordTensor K (blkDims B L nPow) cPow))
        (coordTensor K bigDims bigC) :=
      coordTensor_kron_iso pC cPow
    -- Define the exponent `((i : ℤ) - (v : ℤ)).natAbs ^ 2` where `i` is at `p` and `v` is the `B`-block at `b_out`!
    let iVal (idx : ∀ s : Fin d, Fin (bigDims s)) : ℕ :=
      ((finProdFinEquiv.symm (idx p)).1).1
    let vVal (idx : ∀ s : Fin d, Fin (bigDims s)) : ℕ :=
      (blkSplit hb_out (finProdFinEquiv.symm (idx b_out)).2).1.1
    let expIV (idx : ∀ s : Fin d, Fin (bigDims s)) : ℕ :=
      ((iVal idx : ℤ) - (vVal idx : ℤ)).natAbs ^ 2
    let cPoly : (∀ s : Fin d, Fin (bigDims s)) → Polynomial K := fun idx =>
      Polynomial.C (bigC idx) * Polynomial.X ^ (expIV idx)
    have hdegen : ∀ ε : K, ε ≠ 0 →
        MME.TensorObj.Restrict (coordTensor K bigDims (fun idx => (cPoly idx).eval ε))
          (coordTensor K bigDims bigC) := by
      intro ε hε
      let wMode (s : Fin d) (q : Fin (bigDims s)) : K :=
        let pq := finProdFinEquiv.symm q
        if s = p then ε ^ (pq.1.1 ^ 2)
        else if hs : s ∈ B then
          let v := (blkSplit hs pq.2).1.1
          if s = b_out then (ε⁻¹) ^ (2 * v * pq.1.1)
          else if s = b_1 then ε ^ (v ^ 2 + 2 * v * pq.1.1)
          else ε ^ (2 * v * pq.1.1)
        else 1
      refine coordTensor_restrict_diag_scale _ _ wMode fun idx => ?_
      simp only [cPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      by_cases h0 : bigC idx = 0
      · rw [h0, zero_mul, zero_mul]
      · congr 1
        have hpC_nz : pC (fun s => (finProdFinEquiv.symm (idx s)).1) ≠ 0 := left_ne_zero_of_mul h0
        have hcPow_nz : cPow (fun s => (finProdFinEquiv.symm (idx s)).2) ≠ 0 := right_ne_zero_of_mul h0
        obtain ⟨v_blk, hv_blk⟩ := hPow_diag _ hcPow_nz
        have hv_eq : vVal idx = v_blk.1 := by
          dsimp only [vVal]; rw [hv_blk b_out hb_out]
        have hsum_deg : ((finProdFinEquiv.symm (idx b_out)).1).1 =
            ∑ s ∈ B'.erase b_out, ((finProdFinEquiv.symm (idx s)).1).1 := by
          dsimp only [pC, polySubC] at hpC_nz
          by_contra hne; exact hpC_nz (if_neg hne)
        -- Split `∏ s : Fin d, wMode s (idx s)` into `B'` and `B'^c`!
        have hprod_B' : (∏ s : Fin d, wMode s (idx s)) = ∏ s ∈ B', wMode s (idx s) := by
          symm
          refine Finset.prod_subset (Finset.subset_univ B') fun s _ hs => ?_
          have hsp : s ≠ p := fun h => hs (h ▸ Finset.mem_insert_self p B)
          have hsB : s ∉ B := fun h => hs (Finset.mem_insert_of_mem h)
          simp [wMode, hsp, hsB]
        rw [hprod_B', Finset.prod_insert hp, ← Finset.mul_prod_erase B _ hb_out,
          ← Finset.mul_prod_erase (B.erase b_out) _ hb_1]
        have hwp : wMode p (idx p) = ε ^ (iVal idx ^ 2) := by simp [wMode, iVal]
        have hwout : wMode b_out (idx b_out) =
            (ε⁻¹) ^ (2 * v_blk.1 * ((finProdFinEquiv.symm (idx b_out)).1).1) := by
          simp only [wMode, if_neg hp_ne_out.symm, dif_pos hb_out, ↓reduceIte, hv_blk b_out hb_out]
        have hwb1 : wMode b_1 (idx b_1) =
            ε ^ (v_blk.1 ^ 2 + 2 * v_blk.1 * ((finProdFinEquiv.symm (idx b_1)).1).1) := by
          simp only [wMode, if_neg hp_ne_b1.symm, dif_pos hb_1_B, if_neg hb_1_ne, ↓reduceIte,
            hv_blk b_1 hb_1_B]
        have hwrest : (∏ s ∈ (B.erase b_out).erase b_1, wMode s (idx s)) =
            ε ^ (∑ s ∈ (B.erase b_out).erase b_1,
              2 * v_blk.1 * ((finProdFinEquiv.symm (idx s)).1).1) := by
          rw [← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_congr rfl fun s hs => ?_
          have hs1 : s ≠ b_1 := Finset.ne_of_mem_erase hs
          have hs' := Finset.mem_of_mem_erase hs
          have hso : s ≠ b_out := Finset.ne_of_mem_erase hs'
          have hsB : s ∈ B := Finset.mem_of_mem_erase hs'
          have hsp : s ≠ p := fun h => hp (h ▸ hsB)
          simp only [wMode, if_neg hsp, dif_pos hsB, if_neg hso, if_neg hs1, hv_blk s hsB]
        rw [hwp, hwout, hwb1, hwrest]
        have hdeg_split : ((finProdFinEquiv.symm (idx b_out)).1).1 =
            iVal idx + ((finProdFinEquiv.symm (idx b_1)).1).1 +
              ∑ s ∈ (B.erase b_out).erase b_1, ((finProdFinEquiv.symm (idx s)).1).1 := by
          rw [hsum_deg]
          have hBerase : B'.erase b_out = insert p (B.erase b_out) := by
            ext s; simp only [B', Finset.mem_erase, Finset.mem_insert]; constructor
            · rintro ⟨h1, rfl | h2⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨h1, h2⟩
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨hp_ne_out, Or.inl rfl⟩
              · exact ⟨h1, Or.inr h2⟩
          rw [hBerase, Finset.sum_insert (fun h => hp (Finset.mem_of_mem_erase h)),
            ← Finset.add_sum_erase (B.erase b_out) _ hb_1]
          dsimp only [iVal]; omega
        set Rsum : ℕ := ∑ s ∈ (B.erase b_out).erase b_1, ((finProdFinEquiv.symm (idx s)).1).1
        have hsum_2v : (∑ s ∈ (B.erase b_out).erase b_1,
            2 * v_blk.1 * ((finProdFinEquiv.symm (idx s)).1).1) = 2 * v_blk.1 * Rsum := by
          rw [← Finset.mul_sum]
        rw [hsum_2v, hdeg_split]
        have hexp_nat : iVal idx ^ 2 + (v_blk.1 ^ 2 + 2 * v_blk.1 * ((finProdFinEquiv.symm (idx b_1)).1).1) +
            2 * v_blk.1 * Rsum =
            expIV idx + 2 * v_blk.1 * (iVal idx + ((finProdFinEquiv.symm (idx b_1)).1).1 + Rsum) := by
          have hsq : ((iVal idx : ℤ) - (v_blk.1 : ℤ)) ^ 2 = (expIV idx : ℤ) := by
            simp only [expIV, hv_eq, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
          have hz : ((iVal idx ^ 2 + (v_blk.1 ^ 2 + 2 * v_blk.1 * ((finProdFinEquiv.symm (idx b_1)).1).1) +
              2 * v_blk.1 * Rsum : ℕ) : ℤ) =
              ((expIV idx + 2 * v_blk.1 * (iVal idx + ((finProdFinEquiv.symm (idx b_1)).1).1 + Rsum) : ℕ) : ℤ) := by
            push_cast; linarith
          exact_mod_cast hz
        calc ε ^ expIV idx
            = ε ^ expIV idx * ((ε⁻¹ * ε) ^ (2 * v_blk.1 *
                (iVal idx + ((finProdFinEquiv.symm (idx b_1)).1).1 + Rsum))) := by
              rw [inv_mul_cancel₀ hε, one_pow, mul_one]
          _ = (ε⁻¹) ^ (2 * v_blk.1 * (iVal idx + ((finProdFinEquiv.symm (idx b_1)).1).1 + Rsum)) *
                (ε ^ expIV idx * ε ^ (2 * v_blk.1 * (iVal idx + ((finProdFinEquiv.symm (idx b_1)).1).1 + Rsum))) := by
              rw [mul_pow]; ring
          _ = (ε⁻¹) ^ (2 * v_blk.1 * (iVal idx + ((finProdFinEquiv.symm (idx b_1)).1).1 + Rsum)) *
                ε ^ (iVal idx ^ 2 + (v_blk.1 ^ 2 + 2 * v_blk.1 * ((finProdFinEquiv.symm (idx b_1)).1).1) +
                  2 * v_blk.1 * Rsum) := by
              rw [← pow_add, ← hexp_nat]
          _ = ε ^ iVal idx ^ 2 *
                ((ε⁻¹) ^ (2 * v_blk.1 * (iVal idx + ((finProdFinEquiv.symm (idx b_1)).1).1 + Rsum)) *
                  (ε ^ (v_blk.1 ^ 2 + 2 * v_blk.1 * ((finProdFinEquiv.symm (idx b_1)).1).1) *
                    ε ^ (2 * v_blk.1 * Rsum))) := by
              rw [pow_add, pow_add]; ring
    -- Repackage `S_0` (`ε = 0` evaluation) as a `B'`-block-diagonal tensor with `L` blocks!
    let c0 : (∀ s : Fin d, Fin (bigDims s)) → K := fun idx => (cPoly idx).eval 0
    have hc0_eq : ∀ idx, c0 idx = if iVal idx = vVal idx then bigC idx else 0 := by
      intro idx
      simp only [c0, cPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, zero_pow_eq]
      have hiff : expIV idx = 0 ↔ iVal idx = vVal idx := by
        simp only [expIV, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
          Int.natAbs_eq_zero, sub_eq_zero, Nat.cast_inj]
      by_cases h : iVal idx = vVal idx
      · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
    -- Base dimensions for `S_0` as a `B'`-block-diagonal tensor:
    -- at `p`: `pDims p = L`, `blkDims B L nPow p = nPow p`, so `bigDims p = L * nPow p` (base `nPow p`);
    -- at `s ∈ B`: `bigDims s = pDims s * (L * nPow s) = L * (pDims s * nPow s)` (base `pDims s * nPow s`);
    -- at `s ∉ B'`: `bigDims s = 1 * nPow s = nPow s` (base `nPow s`)!
    let n0 (s : Fin d) : ℕ := if s ∈ B then pDims s * nPow s else nPow s
    let e0 (s : Fin d) : Fin (bigDims s) ≃ Fin (blkDims B' L n0 s) :=
      if hsp : s = p then
        finCongr (by subst hsp; simp [bigDims, blkDims, pDims, polySubDims, B', hp_ne_out, hp, n0])
      else if hsB : s ∈ B then
        -- `pDims s * (L * nPow s) ≃ L * (pDims s * nPow s)` via `(j, (v, x)) ↦ (v, (j, x))`!
        let e_step : Fin (pDims s * (L * nPow s)) ≃ Fin (L * (pDims s * nPow s)) :=
          (finProdFinEquiv.symm.trans
            (((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans
              ((Equiv.prodAssoc _ _ _).symm.trans
                (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans
                  ((Equiv.prodAssoc _ _ _).trans
                    (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv))))))
        (finCongr (by simp [bigDims, blkDims, hsB])).trans
          (e_step.trans (finCongr (by simp [blkDims, B', hsB, n0])))
      else
        finCongr (by
          have hsB' : s ∉ B' := by simp [B', hsp, hsB]
          simp [bigDims, blkDims, pDims, polySubDims, hsB, hsB', n0,
            show s ≠ b_out from fun h => hsB (h ▸ hb_out)])
    let c0' : (∀ s : Fin d, Fin (blkDims B' L n0 s)) → K := fun idx =>
      c0 (fun s => (e0 s).symm (idx s))
    have hc0'_iso : MME.TensorObj.Isomorphic (coordTensor K bigDims c0)
        (coordTensor K (blkDims B' L n0) c0') :=
      coordTensor_iso_of_equiv e0 c0 c0' fun idx => by simp [c0']
    -- Check `IsBlockDiag B' L n0 c0'`!
    have hc0'_diag : IsBlockDiag B' L n0 c0' := by
      intro idx hnz
      dsimp only [c0'] at hnz
      rw [hc0_eq] at hnz
      by_cases hiv : iVal (fun s => (e0 s).symm (idx s)) = vVal (fun s => (e0 s).symm (idx s))
      · rw [if_pos hiv] at hnz
        obtain ⟨v_blk, hv_blk⟩ := hPow_diag _ (right_ne_zero_of_mul hnz)
        refine ⟨v_blk, fun s hs' => ?_⟩
        by_cases hsp : s = p
        · subst s
          have hv_out : vVal (fun s => (e0 s).symm (idx s)) = v_blk.1 := by
            dsimp only [vVal]; rw [hv_blk b_out hb_out]
          apply Fin.ext
          have hp_cast : (blkSplit hs' (idx p)).1.1 =
              iVal (fun s => (e0 s).symm (idx s)) := by
            dsimp only [blkSplit, iVal, e0]
            rw [dif_pos rfl]
            have hdim_p : L = pDims p := by simp [pDims, polySubDims, B', hp_ne_out]
            have hdim_b : n0 p = blkDims B L nPow p := by simp [n0, blkDims, hp]
            have hcast : (finCongr (by simp [bigDims, pDims, polySubDims, B', hp_ne_out, blkDims, hp, n0] :
                bigDims p = blkDims B' L n0 p)).symm (idx p) =
                Fin.cast (by rw [← hdim_p, ← hdim_b] : L * n0 p = pDims p * blkDims B L nPow p)
                  (Fin.cast (by simp [blkDims, hs']) (idx p)) := Fin.ext rfl
            rw [hcast]
            exact (finProdFinEquiv_symm_fst_cast hdim_p hdim_b _).symm
          rw [hp_cast, hiv, hv_out]
        · have hsB : s ∈ B := by
            simp only [B', Finset.mem_insert] at hs'; rcases hs' with rfl | h; exact absurd rfl hsp; exact h
          have hstep := hv_blk s hsB
          rw [← hstep]
          apply Fin.ext
          dsimp only [blkSplit, e0]; rw [dif_neg hsp, dif_pos hsB]
          have hdim_b : L * nPow s = blkDims B L nPow s := by simp [blkDims, hsB]
          have hdim_n0 : pDims s * nPow s = n0 s := by simp [n0, hsB]
          simp only [Equiv.symm_trans_apply, Equiv.symm_symm, finCongr_symm, finCongr_apply]
          have hcast_mid : ∀ z : Fin (pDims s * (L * nPow s)),
              (Fin.cast (by simp [blkDims, hsB] : blkDims B L nPow s = L * nPow s)
                (finProdFinEquiv.symm (Fin.cast (by simp [bigDims, blkDims, hsB] :
                  pDims s * (L * nPow s) = bigDims s) z)).2) =
              (finProdFinEquiv.symm z).2 := fun z => by
            apply Fin.ext
            rw [Fin.val_cast]
            exact finProdFinEquiv_symm_snd_cast (rfl : pDims s = pDims s) hdim_b z
          rw [hcast_mid]
          simp only [Equiv.symm_symm,
            Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.prodAssoc_symm_apply,
            Equiv.prodAssoc_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
            Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, Equiv.symm_apply_apply,
            Prod.snd_swap]
          have hcast_r : (Fin.cast (by simp [blkDims, B', hsB, n0] :
              blkDims B' L n0 s = L * (pDims s * nPow s)) (idx s)) =
              Fin.cast (by rw [hdim_n0.symm] : L * n0 s = L * (pDims s * nPow s))
                (Fin.cast (by simp [blkDims, hs']) (idx s)) := Fin.ext rfl
          rw [hcast_r]
          exact (finProdFinEquiv_symm_fst_cast (rfl : L = L) hdim_n0.symm _).symm
      · rw [if_neg hiv] at hnz; exact absurd rfl hnz
    -- Target tensor for each slice `v : Fin L`: `polySub B b_out L ⊗ kronPow A r`!
    let pDimsB := polySubDims B b_out L
    let pCB := polySubC K B b_out L
    let tgtDims (s : Fin d) : ℕ := pDimsB s * (nA s ^ r)
    let tgtC : (∀ s : Fin d, Fin (tgtDims s)) → K := fun idx =>
      pCB (fun s => (finProdFinEquiv.symm (idx s)).1) *
      (∏ t : Fin r, cA (fun s => (finFunEquiv (nA s) r).symm (finProdFinEquiv.symm (idx s)).2 t))
    have htgt_iso : MME.TensorObj.Isomorphic
        (MME.TensorObj.kron (coordTensor K pDimsB pCB) (kronPow (coordTensor K nA cA) r))
        (coordTensor K tgtDims tgtC) :=
      (MME.TensorQ.mul_respects_iso (MME.TensorObj.Isomorphic.refl _)
        (coordTensor_kronPow_iso nA cA r)).trans (coordTensor_kron_iso _ _)
    have htgt_ne : (coordTensor K tgtDims tgtC).t ≠ 0 := by
      obtain ⟨idxA, hidxA⟩ := (coordTensor_t_ne_zero_iff cA).mp hA_ne
      obtain ⟨idxP, hidxP⟩ := (coordTensor_t_ne_zero_iff pCB).mp (polySub_ne_zero B hB hL)
      rw [coordTensor_t_ne_zero_iff]
      refine ⟨fun s => finProdFinEquiv (idxP s, finFunEquiv (nA s) r (fun _ => idxA s)), ?_⟩
      simp only [tgtC, Equiv.symm_apply_apply]
      exact mul_ne_zero hidxP (Finset.prod_ne_zero_iff.mpr fun _ _ => hidxA)
    -- Show each slice `v` of `c0'` restricts `coordTensor K tgtDims tgtC`!
    have hc0'_slice : ∀ v : Fin L,
        MME.TensorObj.Restrict (coordTensor K tgtDims tgtC)
          (coordTensor K n0 (blkSlice B' L n0 c0' v)) := by
      intro v
      have hsv := (coordTensor_kronPow_iso nA cA r).2.trans (hPow_slice v)
      rw [coordTensor_restrict_iff] at hsv
      obtain ⟨Mv, hMv⟩ := hsv
      rw [coordTensor_restrict_iff]
      -- Build restriction matrices `Nv s : Fin (tgtDims s) → Fin (n0 s) → K`:
      -- at `s = b_out`: shift `pCB` coordinate `ℓ` by `+ v.1` inside `pDims b_out = B.card * L`!
      -- at `s ∈ B \ {b_out}`: identity on `pDimsB s = L = pDims s`, `Mv s` on `nPow s`!
      -- at `s ∉ B`: `pDimsB s = 1`, `Mv s` on `nPow s`!
      have hpDims_eq_out : pDims b_out = B.card * L := by
        simp [pDims, polySubDims, hB'_card]
      have hpDimsB_eq_out : pDimsB b_out = (B.card - 1) * L := by
        simp [pDimsB, polySubDims]
      let Nv : ∀ s : Fin d, Fin (tgtDims s) → Fin (n0 s) → K := fun s i j =>
        let pi := finProdFinEquiv.symm i
        if hsB : s ∈ B then
          let pj : Fin (pDims s) × Fin (nPow s) :=
            finProdFinEquiv.symm (Fin.cast (by simp [n0, hsB] : n0 s = pDims s * nPow s) j)
          (if s = b_out then (if pi.1.1 + v.1 = pj.1.1 then 1 else 0)
           else (if pi.1.1 = pj.1.1 then 1 else 0)) * Mv s pi.2 pj.2
        else
          Mv s pi.2 (Fin.cast (by simp [n0, hsB, nPow]) j)
      refine ⟨Nv, fun idxT => ?_⟩
      let idxP : ∀ s : Fin d, Fin (pDimsB s) := fun s => (finProdFinEquiv.symm (idxT s)).1
      let idxK : ∀ s : Fin d, Fin (nA s ^ r) := fun s => (finProdFinEquiv.symm (idxT s)).2
      -- Map `idxN : ∀ s, Fin (nPow s)` into `∀ s, Fin (n0 s)` by placing `idxP` (shifted at `b_out`)!
      have hshift_lt : (idxP b_out).1 + v.1 < pDims b_out := by
        have h1 : (idxP b_out).1 < (B.card - 1) * L := by rw [← hpDimsB_eq_out]; exact (idxP b_out).2
        have h2 : v.1 < L := v.2
        rw [hpDims_eq_out]
        have h3 : (B.card - 1) * L + L = B.card * L := by
          have : B.card - 1 + 1 = B.card := by omega
          calc (B.card - 1) * L + L = (B.card - 1 + 1) * L := by ring
            _ = B.card * L := by rw [this]
        omega
      let liftIdx (idxN : ∀ s : Fin d, Fin (nPow s)) : ∀ s : Fin d, Fin (n0 s) := fun s =>
        if hsB : s ∈ B then
          Fin.cast (by simp [n0, hsB] : pDims s * nPow s = n0 s) (finProdFinEquiv
            (if hso : s = b_out then
              (⟨(idxP b_out).1 + v.1, by rw [hso]; exact hshift_lt⟩ : Fin (pDims s))
            else
              ⟨(idxP s).1, by
                have h1 := (idxP s).2
                simp only [pDimsB, polySubDims, hsB, hso, ↓reduceIte] at h1
                simp only [pDims, polySubDims, B', Finset.mem_insert_of_mem hsB, hso, ↓reduceIte]
                exact h1⟩, idxN s))
        else Fin.cast (by simp [n0, hsB] : nPow s = n0 s) (idxN s)
      -- Every `j ∉ image liftIdx` gives `0` in `∏ s, Nv s (idxT s) (j s)`!
      have hzero_j : ∀ j : ∀ s : Fin d, Fin (n0 s),
          j ∉ Finset.univ.image liftIdx →
          blkSlice B' L n0 c0' v j * ∏ s : Fin d, Nv s (idxT s) (j s) = 0 := by
        intro j hnot
        refine mul_eq_zero_of_right _ ?_
        by_contra hprod_nz
        apply hnot
        rw [Finset.mem_image]
        refine ⟨fun s => if hsB : s ∈ B then
            (finProdFinEquiv.symm (Fin.cast (by simp [n0, hsB] : n0 s = pDims s * nPow s) (j s))).2
          else Fin.cast (by simp [n0, hsB] : n0 s = nPow s) (j s), Finset.mem_univ _, ?_⟩
        funext s
        dsimp only [liftIdx]
        by_cases hsB : s ∈ B
        · rw [dif_pos hsB, dif_pos hsB]
          have hNv_nz : Nv s (idxT s) (j s) ≠ 0 :=
            fun h => hprod_nz (Finset.prod_eq_zero (Finset.mem_univ s) h)
          dsimp only [Nv] at hNv_nz
          rw [dif_pos hsB] at hNv_nz
          have hfst_nz := left_ne_zero_of_mul hNv_nz
          apply Fin.ext
          have hpair_eq : (if hso : s = b_out then
                (⟨(idxP b_out).1 + v.1, by rw [hso]; exact hshift_lt⟩ : Fin (pDims s))
              else
                ⟨(idxP s).1, by
                  have h1 := (idxP s).2
                  simp only [pDimsB, polySubDims, hsB, hso, ↓reduceIte] at h1
                  simp only [pDims, polySubDims, B', Finset.mem_insert_of_mem hsB, hso, ↓reduceIte]
                  exact h1⟩,
              (finProdFinEquiv.symm (Fin.cast (by simp [n0, hsB] : n0 s = pDims s * nPow s) (j s))).2) =
              finProdFinEquiv.symm (Fin.cast (by simp [n0, hsB] : n0 s = pDims s * nPow s) (j s)) := by
            refine Prod.ext (Fin.ext ?_) rfl
            by_cases hso : s = b_out
            · subst hso; rw [dif_pos rfl]; rw [if_pos rfl] at hfst_nz
              by_contra hne; exact hfst_nz (if_neg hne)
            · rw [dif_neg hso]; rw [if_neg hso] at hfst_nz
              by_contra hne; exact hfst_nz (if_neg hne)
          rw [Fin.val_cast, hpair_eq, Equiv.apply_symm_apply]; rfl
        · rw [dif_neg hsB, dif_neg hsB]; exact Fin.ext rfl
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image liftIdx))
        (fun j _ hj => hzero_j j hj)]
      rw [Finset.sum_image (fun x _ y _ hxy => by
        funext s
        have hs := congrFun hxy s
        by_cases hsB : s ∈ B
        · have h2 := congrArg (fun z : Fin (n0 s) =>
            (finProdFinEquiv.symm (Fin.cast (by simp [n0, hsB] : n0 s = pDims s * nPow s) z)).2) hs
          simpa [liftIdx, hsB] using h2
        · have h2 := congrArg Fin.val hs
          apply Fin.ext; simpa [liftIdx, hsB] using h2)]
      -- Evaluate `blkSlice B' L n0 c0' v (liftIdx idxN)` and `∏ s, Nv s (idxT s) (liftIdx idxN s)`!
      have hterm_eq : ∀ idxN : ∀ s : Fin d, Fin (nPow s),
          blkSlice B' L n0 c0' v (liftIdx idxN) * ∏ s : Fin d, Nv s (idxT s) (liftIdx idxN s) =
          pCB idxP * (blkSlice B L nPow cPow v idxN * ∏ s : Fin d, Mv s (idxK s) (idxN s)) := by
        intro idxN
        have hNv_prod : (∏ s : Fin d, Nv s (idxT s) (liftIdx idxN s)) =
            ∏ s : Fin d, Mv s (idxK s) (idxN s) := by
          refine Finset.prod_congr rfl fun s _ => ?_
          dsimp only [Nv, liftIdx]
          by_cases hsB : s ∈ B
          · rw [dif_pos hsB, dif_pos hsB]
            have hc : ∀ x : Fin (pDims s * nPow s),
                Fin.cast (by simp [n0, hsB] : n0 s = pDims s * nPow s)
                  (Fin.cast (by simp [n0, hsB] : pDims s * nPow s = n0 s) x) = x :=
              fun _ => Fin.ext rfl
            rw [hc, Equiv.symm_apply_apply]
            by_cases hso : s = b_out
            · subst hso; simp [idxP, idxK]
            · simp [hso, idxP, idxK]
          · rw [dif_neg hsB, dif_neg hsB]
            have hc : Fin.cast (by simp [n0, hsB, nPow] : n0 s = n s ^ r)
                (Fin.cast (by simp [n0, hsB] : nPow s = n0 s) (idxN s)) = idxN s := Fin.ext rfl
            rw [hc]
        have hc0'_val : blkSlice B' L n0 c0' v (liftIdx idxN) =
            pCB idxP * blkSlice B L nPow cPow v idxN := by
          dsimp only [blkSlice, c0']
          rw [hc0_eq]
          let arg : ∀ s : Fin d, Fin (bigDims s) := fun s => (e0 s).symm (blkIdx B' L n0 v (liftIdx idxN) s)
          have harg_p : (finProdFinEquiv.symm (arg p)).1.1 = v.1 ∧
              (finProdFinEquiv.symm (arg p)).2 = Fin.cast (by simp [blkDims, hp]) (idxN p) := by
            dsimp only [arg, e0, blkIdx, liftIdx]
            rw [dif_pos rfl, dif_pos (Finset.mem_insert_self p B), dif_neg hp]
            have hdp : L = pDims p := by simp [pDims, polySubDims, B', hp_ne_out]
            have hdb : nPow p = blkDims B L nPow p := by simp [blkDims, hp]
            have hdn0p : nPow p = n0 p := by simp [n0, hp]
            have hcast : (finCongr (by simp [bigDims, pDims, polySubDims, B', hp_ne_out, blkDims, hp, n0] :
                bigDims p = blkDims B' L n0 p)).symm
                (Fin.cast (by simp [blkDims, B'])
                  (finProdFinEquiv (v, Fin.cast (by simp [n0, hp] : nPow p = n0 p) (idxN p)))) =
                Fin.cast (congrArg₂ (· * ·) hdp hdb : L * nPow p = pDims p * blkDims B L nPow p)
                  (finProdFinEquiv (v, idxN p)) := by
              apply Fin.ext
              simpa [finCongr_symm, finCongr_apply, Fin.val_cast] using
                finProdFinEquiv_cast_snd hdn0p v (idxN p)
            rw [hcast]
            constructor
            · rw [finProdFinEquiv_symm_fst_cast hdp hdb, Equiv.symm_apply_apply]
            · apply Fin.ext; rw [Fin.val_cast, finProdFinEquiv_symm_snd_cast hdp hdb,
                Equiv.symm_apply_apply]
          have harg_B : ∀ (s : Fin d) (hsB : s ∈ B),
              ((finProdFinEquiv.symm (arg s)).1.1 = if s = b_out then (idxP b_out).1 + v.1 else (idxP s).1) ∧
              (finProdFinEquiv.symm (arg s)).2 = blkIdx B L nPow v idxN s := by
            intro s hsB
            have hsp : s ≠ p := fun h => hp (h ▸ hsB)
            have hsB' : s ∈ B' := Finset.mem_insert_of_mem hsB
            let p_coord : Fin (pDims s) :=
              if hso : s = b_out then
                (⟨(idxP b_out).1 + v.1, by rw [hso]; exact hshift_lt⟩ : Fin (pDims s))
              else
                ⟨(idxP s).1, by
                  have h1 := (idxP s).2
                  simp only [pDimsB, polySubDims, hsB, hso, ↓reduceIte] at h1
                  simp only [pDims, polySubDims, B', Finset.mem_insert_of_mem hsB, hso, ↓reduceIte]
                  exact h1⟩
            have hdn0 : pDims s * nPow s = n0 s := by simp [n0, hsB]
            have hdb : L * nPow s = blkDims B L nPow s := by simp [blkDims, hsB]
            have hdin : (finCongr (by simp [blkDims, B', hsB, n0] :
                L * (pDims s * nPow s) = blkDims B' L n0 s)).symm
                (Fin.cast (by simp [blkDims, hsB'])
                  (finProdFinEquiv (v, Fin.cast (by simp [n0, hsB] : pDims s * nPow s = n0 s)
                    (finProdFinEquiv (p_coord, idxN s))))) =
                finProdFinEquiv (v, finProdFinEquiv (p_coord, idxN s)) := by
              apply Fin.ext
              simpa [finCongr_symm, finCongr_apply, Fin.val_cast] using
                finProdFinEquiv_cast_snd hdn0 v (finProdFinEquiv (p_coord, idxN s))
            have harg_eq : arg s =
                Fin.cast (by rw [hdb] : pDims s * (L * nPow s) = pDims s * blkDims B L nPow s)
                  (finProdFinEquiv (p_coord, finProdFinEquiv (v, idxN s))) := by
              dsimp only [arg, e0, blkIdx, liftIdx]
              rw [dif_neg hsp, dif_pos hsB, dif_pos hsB', dif_pos hsB]
              simp only [Equiv.symm_trans_apply]
              have hdin' : (finCongr (by simp [blkDims, B', hsB, n0] :
                  L * (pDims s * nPow s) = blkDims B' L n0 s)).symm
                  (Fin.cast (by simp [blkDims, hsB'])
                    (finProdFinEquiv (v, Fin.cast (by simp [n0, hsB] : pDims s * nPow s = n0 s)
                      (finProdFinEquiv (if hso : s = b_out then
                        (⟨(idxP b_out).1 + v.1, by rw [hso]; exact hshift_lt⟩ : Fin (pDims s))
                      else
                        ⟨(idxP s).1, by
                          have h1 := (idxP s).2
                          simp only [pDimsB, polySubDims, hsB, hso, ↓reduceIte] at h1
                          simp only [pDims, polySubDims, B', Finset.mem_insert_of_mem hsB, hso, ↓reduceIte]
                          exact h1⟩, idxN s))))) =
                  finProdFinEquiv (v, finProdFinEquiv (p_coord, idxN s)) := hdin
              rw [hdin']
              simp only [Equiv.symm_symm, Equiv.symm_apply_apply,
                Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.prodAssoc_symm_apply,
                Equiv.prodAssoc_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
                Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
              exact Fin.ext rfl
            rw [harg_eq]
            constructor
            · rw [finProdFinEquiv_symm_fst_cast (rfl : pDims s = pDims s) hdb, Equiv.symm_apply_apply]
              dsimp only [p_coord]
              split_ifs <;> rfl
            · apply Fin.ext
              rw [finProdFinEquiv_symm_snd_cast (rfl : pDims s = pDims s) hdb, Equiv.symm_apply_apply]
              simp [blkIdx, hsB]
          have harg_out : ∀ (s : Fin d) (hsp : s ≠ p) (hsB : s ∉ B),
              (finProdFinEquiv.symm (arg s)).2 = blkIdx B L nPow v idxN s := by
            intro s hsp hsB
            have hsB' : s ∉ B' := by simp [B', hsp, hsB]
            dsimp only [arg, e0, blkIdx, liftIdx]
            rw [dif_neg hsp, dif_neg hsB, dif_neg hsB', dif_neg hsB, dif_neg hsB]
            apply Fin.ext
            have hdp : 1 = pDims s := by
              simp [pDims, polySubDims, hsB', show s ≠ b_out from fun h => hsB (h ▸ hb_out)]
            have hdb : nPow s = blkDims B L nPow s := by simp [blkDims, hsB]
            have hcast : (finCongr (by simp [bigDims, pDims, polySubDims, hsB',
                show s ≠ b_out from fun h => hsB (h ▸ hb_out), blkDims, hsB, n0] :
                bigDims s = blkDims B' L n0 s)).symm
                (Fin.cast (by simp [blkDims, hsB'])
                  (Fin.cast (by simp [n0, hsB] : nPow s = n0 s) (idxN s))) =
                Fin.cast (by rw [hdp, hdb] : 1 * nPow s = pDims s * blkDims B L nPow s)
                  (Fin.cast (one_mul (nPow s)).symm (idxN s)) := Fin.ext rfl
            rw [hcast, finProdFinEquiv_symm_snd_cast hdp hdb, finProdFinEquiv_symm_one_left]
            rfl
          have hv_eq_v : vVal arg = v.1 := by
            dsimp only [vVal]
            rw [(harg_B b_out hb_out).2, blkSplit_blkIdx]
          have hi_eq_v : iVal arg = v.1 := harg_p.1
          rw [if_pos (hi_eq_v.trans hv_eq_v.symm)]
          dsimp only [bigC]
          congr 1
          · -- `pC (...) = pCB idxP`!
            dsimp only [pC, pCB, polySubC]
            have hBerase : B'.erase b_out = insert p (B.erase b_out) := by
              ext s; simp only [B', Finset.mem_erase, Finset.mem_insert]; constructor
              · rintro ⟨h1, rfl | h2⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨h1, h2⟩
              · rintro (rfl | ⟨h1, h2⟩)
                · exact ⟨hp_ne_out, Or.inl rfl⟩
                · exact ⟨h1, Or.inr h2⟩
            rw [hBerase, Finset.sum_insert (fun h => hp (Finset.mem_of_mem_erase h)), harg_p.1,
              (harg_B b_out hb_out).1, if_pos rfl]
            have hsum_B : (∑ j ∈ B.erase b_out, (finProdFinEquiv.symm (arg j)).1.1) =
                ∑ j ∈ B.erase b_out, (idxP j).1 :=
              Finset.sum_congr rfl fun j hj => by
                rw [(harg_B j (Finset.mem_of_mem_erase hj)).1, if_neg (Finset.ne_of_mem_erase hj)]
            rw [hsum_B]
            exact if_congr (by omega) rfl rfl
          · -- `cPow (...) = cPow (blkIdx B L nPow v idxN)`!
            congr 1; funext s
            by_cases hsp : s = p
            · subst hsp; rw [harg_p.2]; simp [blkIdx, hp]
            · by_cases hsB : s ∈ B
              · exact (harg_B s hsB).2
              · exact harg_out s hsp hsB
        rw [hNv_prod, hc0'_val]; ring
      change _ = ∑ idxN : ∀ s : Fin d, Fin (nPow s),
        blkSlice B' L n0 c0' v (liftIdx idxN) * ∏ s : Fin d, Nv s (idxT s) (liftIdx idxN s)
      simp_rw [hterm_eq, ← Finset.mul_sum]
      change pCB idxP * _ = pCB idxP * ∑ idxN : ∀ s : Fin d, Fin (n s ^ r),
        blkSlice B (M ^ r) (fun s => n s ^ r) cPow v idxN * ∏ s : Fin d, Mv s (idxK s) (idxN s)
      rw [← hMv idxK]
    -- Apply `hIH` to `coordTensor K (blkDims B' L n0) c0'`!
    have hIH_app := hIH L hL n0 c0' hc0'_diag tgtDims tgtC htgt_ne hc0'_slice
    have hbig_ne : (coordTensor K bigDims bigC).t ≠ 0 := by
      intro h0
      have hne_kron : (MME.TensorObj.kron (coordTensor K pDims pC)
          (coordTensor K (blkDims B L nPow) cPow)).t ≠ 0 := by
        obtain ⟨idxP, hidxP⟩ := (coordTensor_t_ne_zero_iff pC).mp (polySub_ne_zero B' hB' hL)
        obtain ⟨idxA, hidxA⟩ := (coordTensor_t_ne_zero_iff cA).mp hA_ne
        have hcPow_ne : (coordTensor K (blkDims B L nPow) cPow).t ≠ 0 := by
          intro hc0
          obtain ⟨f, hf⟩ := (hPow_slice ⟨0, by omega⟩)
          have hslice0 : (coordTensor K nPow (blkSlice B L nPow cPow ⟨0, by omega⟩)).t = 0 := by
            by_contra hne
            obtain ⟨idx, hidx⟩ := (coordTensor_t_ne_zero_iff _).mp hne
            exact (coordTensor_t_ne_zero_iff cPow).mpr ⟨_, hidx⟩ hc0
          rw [hslice0, map_zero] at hf
          obtain ⟨g, hg⟩ := (coordTensor_kronPow_iso nA cA r).2
          rw [← hf, map_zero] at hg
          have hne_k : (coordTensor K (fun s => nA s ^ r) fun idx =>
              ∏ t : Fin r, cA (fun s => (finFunEquiv (nA s) r).symm (idx s) t)).t ≠ 0 := by
            rw [coordTensor_t_ne_zero_iff]
            exact ⟨fun s => finFunEquiv (nA s) r (fun _ => idxA s), by simp [hidxA]⟩
          exact hne_k hg.symm
        obtain ⟨idxC, hidxC⟩ := (coordTensor_t_ne_zero_iff cPow).mp hcPow_ne
        have hbig_ne' : (coordTensor K bigDims bigC).t ≠ 0 := by
          rw [coordTensor_t_ne_zero_iff]
          refine ⟨fun s => finProdFinEquiv (idxP s, idxC s), ?_⟩
          simp only [bigC, Equiv.symm_apply_apply]
          exact mul_ne_zero hidxP hidxC
        exact absurd h0 hbig_ne'
      obtain ⟨f, hf⟩ := hbig_iso.1; rw [h0, map_zero] at hf; exact hne_kron hf.symm
    have hc0_ne : (coordTensor K bigDims c0).t ≠ 0 := by
      intro h0
      obtain ⟨f, hf⟩ := hc0'_iso.2; rw [h0, map_zero] at hf
      have hc0'_ne : (coordTensor K (blkDims B' L n0) c0').t ≠ 0 := by
        intro hc0'
        have hslice0 : (coordTensor K n0 (blkSlice B' L n0 c0' ⟨0, by omega⟩)).t = 0 := by
          by_contra hne
          obtain ⟨idx, hidx⟩ := (coordTensor_t_ne_zero_iff _).mp hne
          exact (coordTensor_t_ne_zero_iff c0').mpr ⟨_, hidx⟩ hc0'
        obtain ⟨g, hg⟩ := hc0'_slice ⟨0, by omega⟩
        rw [hslice0, map_zero] at hg
        exact htgt_ne hg.symm
      exact hc0'_ne hf.symm
    have hc0'_ne : (coordTensor K (blkDims B' L n0) c0').t ≠ 0 := by
      intro hc0'; obtain ⟨f, hf⟩ := hc0'_iso.1; rw [hc0', map_zero] at hf; exact hc0_ne hf.symm
    have hdegen_eval : P.eval (coordTensor K (blkDims B' L n0) c0') ≤
        P.eval (coordTensor K bigDims bigC) := by
      rw [← pb_eval_iso P hc0'_iso hc0_ne hc0'_ne]
      exact pb_poly_degen P bigDims cPoly (coordTensor K bigDims bigC) hbig_ne hc0_ne hdegen
    -- Evaluate `P.eval (coordTensor K tgtDims tgtC)` and `P.eval (coordTensor K bigDims bigC)`!
    have hcPow_ne : (coordTensor K (blkDims B L nPow) cPow).t ≠ 0 := by
      intro hc0
      have h0 : (coordTensor K bigDims bigC).t = 0 := by
        by_contra hne
        obtain ⟨idx, hidx⟩ := (coordTensor_t_ne_zero_iff bigC).mp hne
        exact (coordTensor_t_ne_zero_iff cPow).mpr ⟨_, right_ne_zero_of_mul hidx⟩ hc0
      exact hbig_ne h0
    have hS_ne : (coordTensor K (blkDims B M n) c).t ≠ 0 := by
      intro hS0
      have h0 : (kronPow (coordTensor K (blkDims B M n) c) r).t = 0 := by
        cases r with
        | zero => omega
        | succ r' =>
          show MME.interchange (kronPow (coordTensor K (blkDims B M n) c) r').t
            (coordTensor K (blkDims B M n) c).t = 0
          rw [hS0, map_zero]
      obtain ⟨f, hf⟩ := hPow_iso.2; rw [h0, map_zero] at hf; exact hcPow_ne hf.symm
    have hpow_ne : (kronPow (coordTensor K (blkDims B M n) c) r).t ≠ 0 := by
      intro h0; obtain ⟨f, hf⟩ := hPow_iso.2; rw [h0, map_zero] at hf; exact hcPow_ne hf.symm
    have hApow_ne : (kronPow (coordTensor K nA cA) r).t ≠ 0 := by
      intro h0
      obtain ⟨f, hf⟩ := (coordTensor_kronPow_iso nA cA r).2; rw [h0, map_zero] at hf
      obtain ⟨idxA, hidxA⟩ := (coordTensor_t_ne_zero_iff cA).mp hA_ne
      have hne_k : (coordTensor K (fun s => nA s ^ r) fun idx =>
          ∏ t : Fin r, cA (fun s => (finFunEquiv (nA s) r).symm (idx s) t)).t ≠ 0 := by
        rw [coordTensor_t_ne_zero_iff]
        exact ⟨fun s => finFunEquiv (nA s) r (fun _ => idxA s), by simp [hidxA]⟩
      exact hne_k hf.symm
    have hbig_eval : P.eval (coordTensor K bigDims bigC) =
        P.eval (coordTensor K pDims pC) + (r : ℝ) * P.eval (coordTensor K (blkDims B M n) c) := by
      have hkron_ne' : (MME.TensorObj.kron (coordTensor K pDims pC)
          (coordTensor K (blkDims B L nPow) cPow)).t ≠ 0 := by
        intro h0; obtain ⟨f, hf⟩ := hbig_iso.2; rw [h0, map_zero] at hf; exact hbig_ne hf.symm
      rw [← pb_eval_iso P hbig_iso hkron_ne' hbig_ne,
        pb_eval_kron P (polySub_ne_zero B' hB' hL) hcPow_ne,
        ← pb_eval_iso P hPow_iso hpow_ne hcPow_ne, pb_eval_kronPow P r hS_ne]
    have htgt_eval : P.eval (coordTensor K tgtDims tgtC) =
        P.eval (coordTensor K pDimsB pCB) + (r : ℝ) * P.eval (coordTensor K nA cA) := by
      have hkron_ne' : (MME.TensorObj.kron (coordTensor K pDimsB pCB)
          (kronPow (coordTensor K nA cA) r)).t ≠ 0 := by
        intro h0; obtain ⟨f, hf⟩ := htgt_iso.2; rw [h0, map_zero] at hf; exact htgt_ne hf.symm
      rw [← pb_eval_iso P htgt_iso hkron_ne' htgt_ne,
        pb_eval_kron P (polySub_ne_zero B hB hL) hApow_ne, pb_eval_kronPow P r hA_ne]
    have hPB_low := (subsetPolyMul_bounds P B hB hb_out hL).1
    have hPB'_hi := (subsetPolyMul_bounds P B' hB' hb_out_B' hL).2
    have hlog_mul : Real.log (((B'.card - 1) * L : ℕ) : ℝ) =
        Real.log (B.card : ℝ) + Real.log (L : ℝ) := by
      have hcard_eq : B'.card - 1 = B.card := by omega
      rw [hcard_eq, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (by omega))
        (Nat.cast_ne_zero.mpr (by omega))]
    have hlog_L : Real.log (L : ℝ) = (r : ℝ) * Real.log (M : ℝ) := by
      simp only [L, Nat.cast_pow, Real.log_pow]
    rw [hbig_eval] at hdegen_eval
    rw [htgt_eval] at hIH_app
    rw [hlog_mul] at hPB'_hi
    rw [hlog_L] at hPB_low hIH_app hPB'_hi
    linarith
  -- Divide by `r → ∞`!
  by_contra hlt
  push Not at hlt
  set gap : ℝ := P.eval (coordTensor K nA cA) + subsetScale P B hB * Real.log (M : ℝ) -
      P.eval (coordTensor K (blkDims B M n) c)
  have hgap : 0 < gap := by simp only [gap]; linarith
  set C0 : ℝ := subsetScale P B' hB' * Real.log (B.card : ℝ)
  obtain ⟨r, hr⟩ := exists_nat_gt (max 1 (C0 / gap))
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) < (r : ℝ) := lt_of_le_of_lt (le_max_left _ _) hr
    have : (1 : ℕ) < r := by exact_mod_cast this
    omega
  have hr_gt : C0 / gap < (r : ℝ) := lt_of_le_of_lt (le_max_right _ _) hr
  have hC0_lt : C0 < (r : ℝ) * gap := (div_lt_iff₀ hgap).mp hr_gt
  have hstep := hstep_r r hr1
  have : (r : ℝ) * gap ≤ C0 := by simp only [gap, C0]; linarith
  linarith

private lemma block_sum_lower {K : Type} [Field K] [Infinite K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) :
    ∀ (m : ℕ) (B : Finset (Fin d)) (hB : 2 ≤ B.card), d - B.card = m →
      ∀ {M : ℕ}, 1 ≤ M → ∀ (n : Fin d → ℕ)
        (c : (∀ s : Fin d, Fin (blkDims B M n s)) → K),
        IsBlockDiag B M n c →
        ∀ {nA : Fin d → ℕ} {cA : (∀ s : Fin d, Fin (nA s)) → K},
          (coordTensor K nA cA).t ≠ 0 →
          (∀ w : Fin M, MME.TensorObj.Restrict (coordTensor K nA cA)
            (coordTensor K n (blkSlice B M n c w))) →
          P.eval (coordTensor K nA cA) + subsetScale P B hB * Real.log (M : ℝ) ≤
            P.eval (coordTensor K (blkDims B M n) c) := by
  intro m
  induction m with
  | zero =>
    intro B hB hcard M hM n c hdiag nA cA hA_ne hslice
    have hBeq : B = Finset.univ := Finset.eq_univ_of_card B (by
      have hle : B.card ≤ d := by simpa using B.card_le_univ
      simp only [Fintype.card_fin]; omega)
    subst hBeq
    rw [subsetScale_univ]
    exact block_sum_lower_base P hM n c hdiag hA_ne hslice
  | succ m ih =>
    intro B hB hcard M hM n c hdiag nA cA hA_ne hslice
    have hne_univ : B ≠ Finset.univ := by
      intro h; subst h; simp at hcard
    have hex_p : ∃ p : Fin d, p ∉ B := by
      by_contra hall; push Not at hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨p, hp⟩ := hex_p
    refine block_sum_lower_step P B hB hp ?_ hM n c hdiag hA_ne hslice
    intro M' hM' n' c' hdiag' nA' cA' hA'_ne hslice'
    have hcard' : d - (insert p B).card = m := by
      rw [Finset.card_insert_of_notMem hp]
      have := B.card_le_univ; simp only [Fintype.card_fin] at this; omega
    exact ih (insert p B) (by rw [Finset.card_insert_of_notMem hp]; omega) hcard'
      hM' n' c' hdiag' hA'_ne hslice'

/-! ### 2.4: General-`d` shared-leg sum bound (Lemma 2.1, Part (0)) -/

private lemma le_of_pow_le_const_mul_succ_mul_pow {x y C : ℝ}
    (hy : 0 ≤ y) (hC : 0 < C)
    (h : ∀ n : ℕ, 1 ≤ n → x ^ n ≤ C * ((n + 1 : ℕ) : ℝ) * y ^ n) :
    x ≤ y := by
  by_contra hlt
  push Not at hlt
  by_cases hy0 : y = 0
  · have h1 := h 1 (le_refl 1)
    rw [hy0] at h1 hlt
    simp at h1
    linarith
  · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    set ε : ℝ := (x - y) / y
    have hε_pos : 0 < ε := div_pos (by linarith) hypos
    have h1ε : 1 + ε = x / y := by
      simp only [ε]; field_simp [ne_of_gt hypos]; ring
    obtain ⟨k, hk⟩ := exists_nat_gt (max 1 ((3 * C) / ε ^ 2))
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
      have : (1 : ℕ) < k := by exact_mod_cast this
      omega
    have hk_gt : (3 * C) / ε ^ 2 < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hstep := h (2 * k) (by omega)
    have hyn_pos : 0 < y ^ (2 * k) := pow_pos hypos (2 * k)
    have hdiv : (1 + ε) ^ (2 * k) ≤ C * ((2 * k + 1 : ℕ) : ℝ) := by
      rw [h1ε, div_pow, div_le_iff₀ hyn_pos]
      exact hstep
    have hbern : 1 + (k : ℝ) * ε ≤ (1 + ε) ^ k :=
      one_add_mul_le_pow (by linarith) k
    have hsq : ((k : ℝ) * ε) ^ 2 ≤ (1 + ε) ^ (2 * k) := by
      have hpos1 : 0 ≤ (k : ℝ) * ε := by positivity
      have hle1 : (k : ℝ) * ε ≤ (1 + ε) ^ k := by linarith
      calc ((k : ℝ) * ε) ^ 2
          ≤ ((1 + ε) ^ k) ^ 2 := by nlinarith
        _ = (1 + ε) ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hbig : C * ((2 * k + 1 : ℕ) : ℝ) < ((k : ℝ) * ε) ^ 2 := by
      have hmul : 3 * C < (k : ℝ) * ε ^ 2 :=
        (div_lt_iff₀ (pow_pos hε_pos 2)).mp hk_gt
      have hlin : ((2 * k + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) := by
        have hnat : 2 * k + 1 ≤ 3 * k := by omega
        exact_mod_cast hnat
      have h1 : C * ((2 * k + 1 : ℕ) : ℝ) ≤ (k : ℝ) * (3 * C) := by
        have := mul_le_mul_of_nonneg_left hlin (le_of_lt hC)
        linarith
      have h2 : (k : ℝ) * (3 * C) < (k : ℝ) * ((k : ℝ) * ε ^ 2) :=
        mul_lt_mul_of_pos_left hmul hk_pos
      calc C * ((2 * k + 1 : ℕ) : ℝ)
          ≤ (k : ℝ) * (3 * C) := h1
        _ < (k : ℝ) * ((k : ℝ) * ε ^ 2) := h2
        _ = ((k : ℝ) * ε) ^ 2 := by ring
    linarith

private lemma tensorCoord_map_update {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (s₀ : Fin d) (f : finSpace K n s₀ →ₗ[K] finSpace K n s₀)
    (T : PiTensorProduct K (finSpace K n)) (idx : ∀ s : Fin d, Fin (n s)) :
    tensorCoord (PiTensorProduct.map
      (Function.update (fun s : Fin d => (LinearMap.id : finSpace K n s →ₗ[K] finSpace K n s)) s₀ f) T) idx =
      ∑ j : Fin (n s₀), tensorCoord T (Function.update idx s₀ j) * f (Pi.single j (1 : K)) (idx s₀) := by
  have hT : T = (coordTensor K n (tensorCoord T)).t :=
    coordTensor_ext_t fun idx => (tprod_basis_coord (tensorCoord T) idx).symm
  conv_lhs => rw [hT]
  change (constantBaseRingEquiv (Fin d) K)
    (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
      (PiTensorProduct.map
        (Function.update (fun s : Fin d => (LinearMap.id : finSpace K n s →ₗ[K] finSpace K n s)) s₀ f)
        (∑ idx' : ∀ s : Fin d, Fin (n s),
          tensorCoord T idx' • tprod K (s := finSpace K n) (fun s => Pi.single (idx' s) (1 : K))))) = _
  rw [map_sum, map_sum, map_sum]
  have hterm : ∀ idx' : ∀ s : Fin d, Fin (n s),
      (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (PiTensorProduct.map
          (Function.update (fun s : Fin d => (LinearMap.id : finSpace K n s →ₗ[K] finSpace K n s)) s₀ f)
          (tensorCoord T idx' • tprod K (s := finSpace K n) (fun s => Pi.single (idx' s) (1 : K))))) =
      if ∀ s : Fin d, s ≠ s₀ → idx' s = idx s then
        tensorCoord T idx' * f (Pi.single (idx' s₀) (1 : K)) (idx s₀)
      else 0 := by
    intro idx'
    simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
      LinearMap.proj_apply, smul_eq_mul]
    by_cases hall : ∀ s : Fin d, s ≠ s₀ → idx' s = idx s
    · rw [if_pos hall]
      congr 1
      rw [Finset.prod_eq_single s₀]
      · simp
      · intro s _ hs
        simp [Function.update_of_ne hs, Pi.single_eq_same, hall s hs]
      · intro h; exact absurd (Finset.mem_univ s₀) h
    · rw [if_neg hall]
      have hex : ∃ s : Fin d, s ≠ s₀ ∧ idx' s ≠ idx s := by
        by_contra h; push Not at h; exact hall h
      obtain ⟨s, hs, hne⟩ := hex
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s) ?_)
      simp [Function.update_of_ne hs, Pi.single_eq_of_ne (Ne.symm hne)]
  simp_rw [hterm]
  let embed (j : Fin (n s₀)) : ∀ s : Fin d, Fin (n s) := Function.update idx s₀ j
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embed))]
  · rw [Finset.sum_image (fun j₁ _ j₂ _ h => by
      have := congrFun h s₀; simpa [embed] using this)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [if_pos (fun s hs => by simp [embed, hs])]
    simp [embed]
  · intro idx' _ hnot
    rw [if_neg]
    intro hall; apply hnot
    rw [Finset.mem_image]
    refine ⟨idx' s₀, Finset.mem_univ _, ?_⟩
    funext s
    by_cases hs : s = s₀
    · subst hs; simp [embed]
    · simp [embed, Function.update_of_ne hs, hall s hs]

private lemma map_update_sum {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ} {ι : Type*}
    (S : Finset ι) (s₀ : Fin d) (f : ι → finSpace K n s₀ →ₗ[K] finSpace K n s₀)
    (T : PiTensorProduct K (finSpace K n)) :
    PiTensorProduct.map
      (Function.update (fun s : Fin d => (LinearMap.id : finSpace K n s →ₗ[K] finSpace K n s))
        s₀ (∑ b ∈ S, f b)) T =
    ∑ b ∈ S, PiTensorProduct.map
      (Function.update (fun s : Fin d => (LinearMap.id : finSpace K n s →ₗ[K] finSpace K n s))
        s₀ (f b)) T := by
  apply coordTensor_ext_t; intro idx
  change tensorCoord _ idx = tensorCoord _ idx
  rw [tensorCoord_map_update]
  have hR : tensorCoord (∑ b ∈ S, PiTensorProduct.map
      (Function.update (fun s : Fin d => (LinearMap.id : finSpace K n s →ₗ[K] finSpace K n s))
        s₀ (f b)) T) idx =
      ∑ b ∈ S, tensorCoord (PiTensorProduct.map
        (Function.update (fun s : Fin d => (LinearMap.id : finSpace K n s →ₗ[K] finSpace K n s))
          s₀ (f b)) T) idx := by
    dsimp only [tensorCoord]; rw [map_sum, map_sum]
  rw [hR]
  simp_rw [tensorCoord_map_update]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.sum_apply, Finset.sum_apply, Finset.mul_sum]

private lemma map_pair_restrict_block2 {K : Type} [Field K] {d : ℕ}
    (y z : Fin d) (hyz : y ≠ z) (n : Fin d → ℕ)
    (T₀ T₁ : PiTensorProduct K (finSpace K n))
    (py₀ py₁ : finSpace K n y →ₗ[K] finSpace K n y)
    (pz₀ pz₁ : finSpace K n z →ₗ[K] finSpace K n z)
    (hy00 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y py₀) T₀ = T₀)
    (hy01 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y py₁) T₀ = 0)
    (hy10 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y py₀) T₁ = 0)
    (hy11 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y py₁) T₁ = T₁)
    (hz00 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) z pz₀) T₀ = T₀)
    (hz01 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) z pz₁) T₀ = 0)
    (hz10 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) z pz₀) T₁ = 0)
    (hz11 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) z pz₁) T₁ = T₁) :
    let B : Finset (Fin d) := {y, z}
    let c2 : (∀ s : Fin d, Fin (blkDims B 2 n s)) → K := fun idx =>
      if (blkSplit (by simp [B] : y ∈ B) (idx y)).1 = (blkSplit (by simp [B] : z ∈ B) (idx z)).1 then
        let b := (blkSplit (by simp [B] : y ∈ B) (idx y)).1
        let orig : ∀ s : Fin d, Fin (n s) := fun s =>
          if hs : s ∈ B then (blkSplit hs (idx s)).2 else Fin.cast (by simp [blkDims, hs]) (idx s)
        if b = 0 then tensorCoord T₀ orig else tensorCoord T₁ orig
      else 0
    IsBlockDiag B 2 n c2 ∧
    blkSlice B 2 n c2 0 = tensorCoord T₀ ∧
    blkSlice B 2 n c2 1 = tensorCoord T₁ ∧
    MME.TensorObj.Restrict (coordTensor K (blkDims B 2 n) c2) (mkFinObj K n (T₀ + T₁)) := by
  intro B c2
  have hyB : y ∈ B := by simp [B]
  have hzB : z ∈ B := by simp [B]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `IsBlockDiag B 2 n c2`
    intro idx hnz
    by_cases heq : (blkSplit hyB (idx y)).1 = (blkSplit hzB (idx z)).1
    · refine ⟨(blkSplit hyB (idx y)).1, fun s hs => ?_⟩
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · rfl
      · exact heq.symm
    · dsimp only [c2] at hnz; rw [if_neg heq] at hnz; exact absurd rfl hnz
  · -- `blkSlice 0 = tensorCoord T₀`
    funext idx; dsimp only [blkSlice, c2]
    rw [blkSplit_blkIdx, blkSplit_blkIdx, if_pos rfl, if_pos rfl]
    congr 1; funext s
    by_cases hs : s ∈ B
    · rw [dif_pos hs, blkSplit_blkIdx]
    · rw [dif_neg hs]; dsimp only [blkIdx]; rw [dif_neg hs]; exact Fin.ext rfl
  · -- `blkSlice 1 = tensorCoord T₁`
    funext idx; dsimp only [blkSlice, c2]
    rw [blkSplit_blkIdx, blkSplit_blkIdx, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0)]
    congr 1; funext s
    by_cases hs : s ∈ B
    · rw [dif_pos hs, blkSplit_blkIdx]
    · rw [dif_neg hs]; dsimp only [blkIdx]; rw [dif_neg hs]; exact Fin.ext rfl
  · -- `Restrict (coordTensor c2) (mkFinObj (T₀ + T₁))`
    let f : ∀ s : Fin d, finSpace K n s →ₗ[K] finSpace K (blkDims B 2 n) s := fun s =>
      if hsy : s = y then
        { toFun := fun v k =>
            let pk := blkSplit (by rw [hsy]; exact hyB) k
            if pk.1 = 0 then py₀ (hsy ▸ v) (hsy ▸ pk.2) else py₁ (hsy ▸ v) (hsy ▸ pk.2)
          map_add' := fun u v => by subst hsy; ext k; dsimp only; split_ifs with h <;> simp [h]
          map_smul' := fun a v => by subst hsy; ext k; dsimp only; split_ifs with h <;> simp [h] }
      else if hsz : s = z then
        { toFun := fun v k =>
            let pk := blkSplit (by rw [hsz]; exact hzB) k
            if pk.1 = 0 then pz₀ (hsz ▸ v) (hsz ▸ pk.2) else pz₁ (hsz ▸ v) (hsz ▸ pk.2)
          map_add' := fun u v => by subst hsz; ext k; dsimp only; split_ifs with h <;> simp [h]
          map_smul' := fun a v => by subst hsz; ext k; dsimp only; split_ifs with h <;> simp [h] }
      else
        { toFun := fun v k => v (Fin.cast (by simp [blkDims, B, hsy, hsz]) k)
          map_add' := fun u v => by ext k; rfl
          map_smul' := fun a v => by ext k; rfl }
    refine ⟨f, ?_⟩
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord]
    change (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (PiTensorProduct.map f (T₀ + T₁))) = c2 idx
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    let by_ : Fin 2 := (blkSplit hyB (idx y)).1
    let bz_ : Fin 2 := (blkSplit hzB (idx z)).1
    let orig : ∀ s : Fin d, Fin (n s) := fun s =>
      if hs : s ∈ B then (blkSplit hs (idx s)).2 else Fin.cast (by simp [blkDims, hs]) (idx s)
    let py_sel : finSpace K n y →ₗ[K] finSpace K n y := if by_ = 0 then py₀ else py₁
    let pz_sel : finSpace K n z →ₗ[K] finSpace K n z := if bz_ = 0 then pz₀ else pz₁
    have hcomp_eq : (fun s : Fin d => (LinearMap.proj (idx s)).comp (f s)) =
        (fun s : Fin d =>
          ((LinearMap.proj (orig s)).comp
            (Function.update (fun _ : Fin d => LinearMap.id) y py_sel s)).comp
            (Function.update (fun _ : Fin d => LinearMap.id) z pz_sel s)) := by
      funext s; ext v
      by_cases hsy : s = y
      · subst hsy
        simp only [f, orig, py_sel, by_, hyB, dif_pos rfl, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.proj_apply, LinearMap.coe_mk, AddHom.coe_mk, Function.update_self,
          Function.update_of_ne hyz, LinearMap.id_apply]
        split_ifs <;> rfl
      · by_cases hsz : s = z
        · subst hsz
          have hne_sy : s ≠ y := Ne.symm hyz
          simp only [f, orig, pz_sel, bz_, hzB, dif_neg hne_sy, dite_true, LinearMap.coe_comp,
            Function.comp_apply, LinearMap.proj_apply, Function.update_self,
            Function.update_of_ne hne_sy, LinearMap.id_apply]
          change (if (blkSplit hzB (idx s)).1 = 0 then pz₀ _ (blkSplit hzB (idx s)).2
            else pz₁ _ (blkSplit hzB (idx s)).2) = _
          split_ifs <;> simp
        · have hsB : s ∉ B := by simp [B, hsy, hsz]
          simp only [f, orig, dif_neg hsy, dif_neg hsz, dif_neg hsB, LinearMap.coe_comp,
            Function.comp_apply, LinearMap.proj_apply, LinearMap.coe_mk, AddHom.coe_mk,
            Function.update_of_ne hsy, Function.update_of_ne hsz, LinearMap.id_apply]
    rw [hcomp_eq, PiTensorProduct.map_comp, PiTensorProduct.map_comp,
      LinearMap.comp_apply, LinearMap.comp_apply, map_add, map_add, map_add, map_add]
    have hfin2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
    have hT0 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y py_sel)
        (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) z pz_sel) T₀) =
        if by_ = 0 ∧ bz_ = 0 then T₀ else 0 := by
      dsimp only [py_sel, pz_sel]
      rcases hfin2 by_ with h1 | h1 <;> rcases hfin2 bz_ with h2 | h2 <;>
        simp [h1, h2, hy00, hy01, hz00, hz01]
    have hT1 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y py_sel)
        (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) z pz_sel) T₁) =
        if by_ = 1 ∧ bz_ = 1 then T₁ else 0 := by
      dsimp only [py_sel, pz_sel]
      rcases hfin2 by_ with h1 | h1 <;> rcases hfin2 bz_ with h2 | h2 <;>
        simp [h1, h2, hy10, hy11, hz10, hz11]
    rw [hT0, hT1]
    change (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (orig s))
        (if by_ = 0 ∧ bz_ = 0 then T₀ else 0)) +
      (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (orig s))
        (if by_ = 1 ∧ bz_ = 1 then T₁ else 0)) =
      if by_ = bz_ then if by_ = 0 then tensorCoord T₀ orig else tensorCoord T₁ orig else 0
    rcases hfin2 by_ with h1 | h1 <;> rcases hfin2 bz_ with h2 | h2
    · rw [h1, h2]; simp [tensorCoord]
    · rw [h1, h2]; simp
    · rw [h1, h2]; simp
    · rw [h1, h2]; simp [tensorCoord]

private lemma card_weight_words (N r : ℕ) :
    Fintype.card { w : Fin N → Fin 2 // (Finset.univ.filter (fun t => w t = 0)).card = r } =
      N.choose r := by
  let e : { w : Fin N → Fin 2 // (Finset.univ.filter (fun t => w t = 0)).card = r } ≃
      { S : Finset (Fin N) // S.card = r } :=
    { toFun := fun ⟨w, hw⟩ => ⟨Finset.univ.filter (fun t => w t = 0), hw⟩
      invFun := fun ⟨S, hS⟩ => ⟨fun t => if t ∈ S then 0 else 1, by
        have : Finset.univ.filter (fun t => (if t ∈ S then (0 : Fin 2) else 1) = 0) = S := by
          ext t; simp
        rw [this]; exact hS⟩
      left_inv := fun ⟨w, hw⟩ => by
        apply Subtype.ext; funext t
        have hfin2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
        rcases hfin2 (w t) with h | h <;> simp [h]
      right_inv := fun ⟨S, hS⟩ => by
        apply Subtype.ext; ext t; simp }
  rw [Fintype.card_congr e]
  have hcoe : Fintype.card { S : Finset (Fin N) // S.card = r } =
      (Finset.powersetCard r (Finset.univ : Finset (Fin N))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
        invFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_powersetCard.mp hS).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcoe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma blk2_kronPow {K : Type} [Field K] {d : ℕ} (B : Finset (Fin d))
    (n : Fin d → ℕ) (c2 : (∀ s : Fin d, Fin (blkDims B 2 n s)) → K)
    (c₀ c₁ : (∀ s : Fin d, Fin (n s)) → K)
    (hc2_diag : IsBlockDiag B 2 n c2)
    (hc2_s0 : blkSlice B 2 n c2 0 = c₀)
    (hc2_s1 : blkSlice B 2 n c2 1 = c₁)
    (N : ℕ) :
    ∃ cPow : (∀ s : Fin d, Fin (blkDims B (2 ^ N) (fun s => n s ^ N) s)) → K,
      IsBlockDiag B (2 ^ N) (fun s => n s ^ N) cPow ∧
      MME.TensorObj.Isomorphic (kronPow (coordTensor K (blkDims B 2 n) c2) N)
        (coordTensor K (blkDims B (2 ^ N) (fun s => n s ^ N)) cPow) ∧
      (∀ (v : Fin (2 ^ N)) (idx : ∀ s : Fin d, Fin (n s ^ N)),
        blkSlice B (2 ^ N) (fun s => n s ^ N) cPow v idx =
        ∏ t : Fin N,
          (if (finFunEquiv 2 N).symm v t = 0 then c₀ else c₁)
            (fun s => (finFunEquiv (n s) N).symm (idx s) t)) := by
  let nPow (s : Fin d) : ℕ := n s ^ N
  let eMode (s : Fin d) : Fin (blkDims B 2 n s ^ N) ≃ Fin (blkDims B (2 ^ N) nPow s) :=
    if hs : s ∈ B then
      let e1 : Fin (blkDims B 2 n s ^ N) ≃ (Fin N → Fin 2 × Fin (n s)) :=
        (finFunEquiv (blkDims B 2 n s) N).symm.trans
          (Equiv.piCongrRight fun _ =>
            (finCongr (by simp [blkDims, hs])).trans finProdFinEquiv.symm)
      let e2 : (Fin N → Fin 2 × Fin (n s)) ≃ (Fin N → Fin 2) × (Fin N → Fin (n s)) :=
        Equiv.arrowProdEquivProdArrow _ _ _
      let e3 : (Fin N → Fin 2) × (Fin N → Fin (n s)) ≃ Fin (2 ^ N * nPow s) :=
        ((finFunEquiv 2 N).prodCongr (finFunEquiv (n s) N)).trans finProdFinEquiv
      e1.trans (e2.trans (e3.trans (finCongr (by simp [blkDims, hs]))))
    else finCongr (by simp [blkDims, hs, nPow])
  let cOrig : (∀ s : Fin d, Fin (blkDims B 2 n s ^ N)) → K := fun idx =>
    ∏ t : Fin N, c2 (fun s => (finFunEquiv (blkDims B 2 n s) N).symm (idx s) t)
  let cPow : (∀ s : Fin d, Fin (blkDims B (2 ^ N) nPow s)) → K := fun idx =>
    cOrig (fun s => (eMode s).symm (idx s))
  refine ⟨cPow, ?_, ?_, ?_⟩
  · intro idx hnz
    have hprod_nz : ∀ t : Fin N,
        c2 (fun s => (finFunEquiv (blkDims B 2 n s) N).symm ((eMode s).symm (idx s)) t) ≠ 0 := by
      intro t ht; exact hnz (Finset.prod_eq_zero (Finset.mem_univ t) ht)
    choose wt hwt using fun t => hc2_diag _ (hprod_nz t)
    refine ⟨finFunEquiv 2 N wt, fun s hs => ?_⟩
    apply (finFunEquiv 2 N).symm.injective
    rw [Equiv.symm_apply_apply]; funext t
    have hstep := hwt t s hs
    have heval : (blkSplit hs
        ((finFunEquiv (blkDims B 2 n s) N).symm ((eMode s).symm (idx s)) t)).1 =
        (finFunEquiv 2 N).symm (blkSplit hs (idx s)).1 t := by
      dsimp only [eMode, blkSplit]; rw [dif_pos hs]
      simp [Equiv.arrowProdEquivProdArrow]
    rw [← heval, hstep]
  · exact (coordTensor_kronPow_iso (blkDims B 2 n) c2 N).trans
      (coordTensor_iso_of_equiv eMode cOrig cPow fun _ => by simp [cPow])
  · intro v idx
    dsimp only [blkSlice, cPow, cOrig]
    refine Finset.prod_congr rfl fun t _ => ?_
    have hidx_eq : (fun s : Fin d =>
        (finFunEquiv (blkDims B 2 n s) N).symm ((eMode s).symm (blkIdx B (2 ^ N) nPow v idx s)) t) =
        blkIdx B 2 n ((finFunEquiv 2 N).symm v t) (fun s => (finFunEquiv (n s) N).symm (idx s) t) := by
      funext s; dsimp only [blkIdx, eMode]
      by_cases hs : s ∈ B
      · rw [dif_pos hs, dif_pos hs, dif_pos hs]
        have hcast_id : (finCongr (by simp [blkDims, hs] : 2 ^ N * nPow s = blkDims B (2 ^ N) nPow s)).symm
            (Fin.cast (by simp [blkDims, hs] : 2 ^ N * nPow s = blkDims B (2 ^ N) nPow s)
              (finProdFinEquiv (v, idx s))) =
            finProdFinEquiv (v, idx s) := Fin.ext rfl
        simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
        rw [hcast_id, Equiv.symm_apply_apply]
        apply Fin.ext
        simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.arrowProdEquivProdArrow,
          Equiv.piCongrRight, Equiv.coe_fn_symm_mk, Pi.map_apply, Equiv.symm_apply_apply,
          Prod.map_apply, Equiv.symm_trans_apply, Equiv.symm_symm, finCongr_symm, finCongr_apply,
          Fin.val_cast]
      · rw [dif_neg hs, dif_neg hs, dif_neg hs]
        apply Fin.ext
        have hdim : n s = blkDims B 2 n s := by simp [blkDims, hs]
        have hcast : (finCongr (by simp [blkDims, hs, nPow] : blkDims B 2 n s ^ N = blkDims B (2 ^ N) nPow s)).symm
            (Fin.cast (by simp [blkDims, hs] : nPow s = blkDims B (2 ^ N) nPow s) (idx s)) =
            Fin.cast (congrArg (· ^ N) hdim) (idx s) := Fin.ext rfl
        rw [hcast, Fin.val_cast]
        exact finFunEquiv_symm_cast hdim (idx s) t
    rw [hidx_eq]
    have hfin2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
    rcases hfin2 ((finFunEquiv 2 N).symm v t) with hb | hb
    · rw [hb, if_pos rfl]; exact congrFun hc2_s0 _
    · rw [hb, if_neg (by decide)]; exact congrFun hc2_s1 _

private lemma blk2_weight_extract {K : Type} [Field K] {d : ℕ} (B : Finset (Fin d))
    {y : Fin d} (hyB : y ∈ B) (n : Fin d → ℕ)
    (c₀ c₁ : (∀ s : Fin d, Fin (n s)) → K) (N r : ℕ) (hr : r ≤ N)
    (cPow : (∀ s : Fin d, Fin (blkDims B (2 ^ N) (fun s => n s ^ N) s)) → K)
    (hcPow_diag : IsBlockDiag B (2 ^ N) (fun s => n s ^ N) cPow)
    (hcPow_slice : ∀ (v : Fin (2 ^ N)) (idx : ∀ s : Fin d, Fin (n s ^ N)),
      blkSlice B (2 ^ N) (fun s => n s ^ N) cPow v idx =
      ∏ t : Fin N,
        (if (finFunEquiv 2 N).symm v t = 0 then c₀ else c₁)
          (fun s => (finFunEquiv (n s) N).symm (idx s) t)) :
    let nPow := fun s => n s ^ N
    let nA := fun s => n s ^ r * n s ^ (N - r)
    let cA : (∀ s : Fin d, Fin (nA s)) → K := fun idx =>
      (∏ t : Fin r, c₀ (fun s => (finFunEquiv (n s) r).symm (finProdFinEquiv.symm (idx s)).1 t)) *
      (∏ t : Fin (N - r), c₁ (fun s => (finFunEquiv (n s) (N - r)).symm (finProdFinEquiv.symm (idx s)).2 t))
    ∃ cW : (∀ s : Fin d, Fin (blkDims B (N.choose r) nPow s)) → K,
      IsBlockDiag B (N.choose r) nPow cW ∧
      MME.TensorObj.Restrict (coordTensor K (blkDims B (N.choose r) nPow) cW)
        (coordTensor K (blkDims B (2 ^ N) nPow) cPow) ∧
      (∀ u : Fin (N.choose r),
        MME.TensorObj.Restrict (coordTensor K nA cA)
          (coordTensor K nPow (blkSlice B (N.choose r) nPow cW u))) := by
  intro nPow nA cA
  let W := { w : Fin N → Fin 2 // (Finset.univ.filter (fun t => w t = 0)).card = r }
  let M : ℕ := N.choose r
  let eW : W ≃ Fin M := Fintype.equivFinOfCardEq (card_weight_words N r)
  let blkOf : Fin M → Fin (2 ^ N) := fun u => finFunEquiv 2 N (eW.symm u).1
  have hblkOf_inj : Function.Injective blkOf := fun u₁ u₂ h =>
    eW.symm.injective (Subtype.ext ((finFunEquiv 2 N).injective h))
  let mapIdx (idx : ∀ s : Fin d, Fin (blkDims B M nPow s)) :
      ∀ s : Fin d, Fin (blkDims B (2 ^ N) nPow s) := fun s =>
    if hs : s ∈ B then
      Fin.cast (by simp [blkDims, hs]) (finProdFinEquiv (blkOf (blkSplit hs (idx s)).1, (blkSplit hs (idx s)).2))
    else Fin.cast (by simp [blkDims, hs]) (idx s)
  have hsplit_map : ∀ (idx : ∀ s : Fin d, Fin (blkDims B M nPow s)) (s : Fin d) (hs : s ∈ B),
      blkSplit hs (mapIdx idx s) = (blkOf (blkSplit hs (idx s)).1, (blkSplit hs (idx s)).2) := by
    intro idx s hs
    dsimp only [mapIdx, blkSplit]; rw [dif_pos hs, Equiv.symm_apply_eq]; exact Fin.ext rfl
  let cW : (∀ s : Fin d, Fin (blkDims B M nPow s)) → K := fun idx => cPow (mapIdx idx)
  refine ⟨cW, ?_, ?_, ?_⟩
  · -- `IsBlockDiag`
    intro idx hnz
    obtain ⟨v, hv⟩ := hcPow_diag (mapIdx idx) hnz
    refine ⟨(blkSplit hyB (idx y)).1, fun s hs => ?_⟩
    apply hblkOf_inj
    have h1 := hv s hs
    have h2 := hv y hyB
    rw [hsplit_map idx s hs] at h1
    rw [hsplit_map idx y hyB] at h2
    exact h1.trans h2.symm
  · -- `Restrict`
    rw [coordTensor_restrict_iff]
    let Mat : ∀ s : Fin d, Fin (blkDims B M nPow s) → Fin (blkDims B (2 ^ N) nPow s) → K :=
      fun s i j =>
        if hs : s ∈ B then
          let pi := blkSplit hs i
          let pj := blkSplit hs j
          if blkOf pi.1 = pj.1 ∧ pi.2 = pj.2 then 1 else 0
        else
          if i.1 = j.1 then 1 else 0
    refine ⟨Mat, fun idx₁ => ?_⟩
    rw [Finset.sum_eq_single (mapIdx idx₁)]
    · have hprod1 : (∏ s : Fin d, Mat s (idx₁ s) (mapIdx idx₁ s)) = 1 := by
        refine Finset.prod_eq_one fun s _ => ?_
        dsimp only [Mat]
        by_cases hs : s ∈ B
        · rw [dif_pos hs, hsplit_map idx₁ s hs, if_pos ⟨rfl, rfl⟩]
        · simp [mapIdx, hs]
      rw [hprod1, mul_one]
    · intro idx₂ _ hne
      have hex : ∃ s : Fin d, idx₂ s ≠ mapIdx idx₁ s := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨s₀, hs₀⟩ := hex
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s₀) ?_)
      dsimp only [Mat]
      by_cases hs : s₀ ∈ B
      · rw [dif_pos hs, if_neg]
        rintro ⟨h1, h2⟩; apply hs₀
        apply Fin.ext; dsimp only [mapIdx]; rw [dif_pos hs, Fin.val_cast]
        have hpair : (blkOf (blkSplit hs (idx₁ s₀)).1, (blkSplit hs (idx₁ s₀)).2) = blkSplit hs (idx₂ s₀) :=
          Prod.ext h1 h2
        rw [hpair]; dsimp only [blkSplit]; rw [Equiv.apply_symm_apply]; rfl
      · rw [dif_neg hs, if_neg]
        intro hval; apply hs₀; apply Fin.ext
        dsimp only [mapIdx]; rw [dif_neg hs, Fin.val_cast]; exact hval.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- Each slice `u : Fin M` restricts `cA`
    intro u
    let w : Fin N → Fin 2 := (eW.symm u).1
    have hw_card : (Finset.univ.filter (fun t => w t = 0)).card = r := (eW.symm u).2
    let S0 : Finset (Fin N) := Finset.univ.filter (fun t => w t = 0)
    let S1 : Finset (Fin N) := Finset.univ.filter (fun t => w t ≠ 0)
    have hS1_card : S1.card = N - r := by
      have hunion : S0 ∪ S1 = Finset.univ := by ext t; simp [S0, S1, em]
      have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hw_card] at hsum; omega
    let e0 : Fin r ≃ { t : Fin N // t ∈ S0 } :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hw_card)).symm
    let e1 : Fin (N - r) ≃ { t : Fin N // t ∈ S1 } :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hS1_card)).symm
    let σ : Fin r ⊕ Fin (N - r) ≃ Fin N :=
      { toFun := Sum.elim (fun a => (e0 a).1) (fun b => (e1 b).1)
        invFun := fun t =>
          if ht : t ∈ S0 then Sum.inl (e0.symm ⟨t, ht⟩)
          else Sum.inr (e1.symm ⟨t, by simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht⟩)
        left_inv := fun x => by
          cases x with
          | inl a => simp [(e0 a).2]
          | inr b =>
            have hnot : (e1 b).1 ∉ S0 := by
              have hb := (e1 b).2
              simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb
            simp [dif_neg hnot]
        right_inv := fun t => by
          by_cases ht : t ∈ S0
          · simp [dif_pos ht]
          · simp [dif_neg ht] }
    have hσ_0 : ∀ a : Fin r, w (σ (Sum.inl a)) = 0 := fun a => by
      have ha := (e0 a).2; simp only [S0, Finset.mem_filter] at ha; exact ha.2
    have hσ_1 : ∀ b : Fin (N - r), w (σ (Sum.inr b)) ≠ 0 := fun b => by
      have hb := (e1 b).2; simp only [S1, Finset.mem_filter] at hb; exact hb.2
    let eModeU (s : Fin d) : Fin (nA s) ≃ Fin (nPow s) :=
      finProdFinEquiv.symm.trans
        ((((finFunEquiv (n s) r).symm).prodCongr ((finFunEquiv (n s) (N - r)).symm)).trans
          ((Equiv.sumArrowEquivProdArrow (Fin r) (Fin (N - r)) (Fin (n s))).symm.trans
            ((Equiv.arrowCongr σ (Equiv.refl (Fin (n s)))).trans (finFunEquiv (n s) N))))
    refine (coordTensor_iso_of_equiv eModeU cA (blkSlice B M nPow cW u) fun idx => ?_).1
    symm
    have hsl : blkSlice B M nPow cW u (fun s => eModeU s (idx s)) =
        blkSlice B (2 ^ N) nPow cPow (blkOf u) (fun s => eModeU s (idx s)) := by
      dsimp only [blkSlice, cW, mapIdx]
      congr 1; funext s
      by_cases hs : s ∈ B
      · rw [dif_pos hs, blkSplit_blkIdx]; dsimp only [blkIdx]; rw [dif_pos hs]
      · rw [dif_neg hs]; dsimp only [blkIdx]; rw [dif_neg hs, dif_neg hs]; exact Fin.ext rfl
    rw [hsl, hcPow_slice]
    have hw_eq : (finFunEquiv 2 N).symm (blkOf u) = w := Equiv.symm_apply_apply _ _
    simp_rw [hw_eq]
    rw [← Equiv.prod_comp σ, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      rw [if_pos (hσ_0 a)]
      congr 1; funext s
      dsimp only [eModeU]
      simp [Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]; rfl
    · refine Finset.prod_congr rfl fun b _ => ?_
      rw [if_neg (hσ_1 b)]
      congr 1; funext s
      dsimp only [eModeU]
      simp [Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]; rfl

private lemma shared_leg_binary_inf {K : Type} [Field K] [Infinite K] {d : ℕ} {hd : 2 < d}
    (P : Price K d (by omega)) (y z : Fin d) (hyz : y ≠ z) (hdyz : 0 < P.dist y z)
    (n : Fin d → ℕ) (T₀ T₁ : PiTensorProduct K (finSpace K n))
    (hT₀ : T₀ ≠ 0) (hT₁ : T₁ ≠ 0)
    (py₀ py₁ : finSpace K n y →ₗ[K] finSpace K n y)
    (pz₀ pz₁ : finSpace K n z →ₗ[K] finSpace K n z)
    (hy00 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y py₀) T₀ = T₀)
    (hy01 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y py₁) T₀ = 0)
    (hy10 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y py₀) T₁ = 0)
    (hy11 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y py₁) T₁ = T₁)
    (hz00 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) z pz₀) T₀ = T₀)
    (hz01 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) z pz₁) T₀ = 0)
    (hz10 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) z pz₀) T₁ = 0)
    (hz11 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) z pz₁) T₁ = T₁) :
    Real.exp (P.eval (mkFinObj K n T₀) / P.dist y z) +
      Real.exp (P.eval (mkFinObj K n T₁) / P.dist y z) ≤
      Real.exp (P.eval (mkFinObj K n (T₀ + T₁)) / P.dist y z) := by
  let B : Finset (Fin d) := {y, z}
  have hB_card : B.card = 2 := by simp [B, hyz]
  have hB : 2 ≤ B.card := by omega
  have hyB : y ∈ B := by simp [B]
  let c₀ := tensorCoord T₀
  let c₁ := tensorCoord T₁
  let c2 : (∀ s : Fin d, Fin (blkDims B 2 n s)) → K := fun idx =>
    if (blkSplit (by simp [B] : y ∈ B) (idx y)).1 = (blkSplit (by simp [B] : z ∈ B) (idx z)).1 then
      let b := (blkSplit (by simp [B] : y ∈ B) (idx y)).1
      let orig : ∀ s : Fin d, Fin (n s) := fun s =>
        if hs : s ∈ B then (blkSplit hs (idx s)).2 else Fin.cast (by simp [blkDims, hs]) (idx s)
      if b = 0 then tensorCoord T₀ orig else tensorCoord T₁ orig
    else 0
  have hblk2 := map_pair_restrict_block2 y z hyz n T₀ T₁ py₀ py₁ pz₀ pz₁
    hy00 hy01 hy10 hy11 hz00 hz01 hz10 hz11
  have hc2_diag : IsBlockDiag B 2 n c2 := hblk2.1
  have hc2_s0 : blkSlice B 2 n c2 0 = c₀ := hblk2.2.1
  have hc2_s1 : blkSlice B 2 n c2 1 = c₁ := hblk2.2.2.1
  have hc2_res : MME.TensorObj.Restrict (coordTensor K (blkDims B 2 n) c2) (mkFinObj K n (T₀ + T₁)) :=
    hblk2.2.2.2
  have hS2_ne : (coordTensor K (blkDims B 2 n) c2).t ≠ 0 := by
    have h0 : (coordTensor K n c₀).t ≠ 0 := by rw [← coordTensor_eq_mkFinObj T₀]; exact hT₀
    obtain ⟨idx, hidx⟩ := (coordTensor_t_ne_zero_iff c₀).mp h0
    rw [coordTensor_t_ne_zero_iff]
    refine ⟨blkIdx B 2 n 0 idx, ?_⟩
    have : c2 (blkIdx B 2 n 0 idx) = c₀ idx := congrFun hc2_s0 idx
    rw [this]; exact hidx
  have hS2_le : P.eval (coordTensor K (blkDims B 2 n) c2) ≤ P.eval (mkFinObj K n (T₀ + T₁)) :=
    pb_eval_mono P hc2_res hS2_ne
  set dyz := P.dist y z
  set x₀ := Real.exp (P.eval (mkFinObj K n T₀) / dyz)
  set x₁ := Real.exp (P.eval (mkFinObj K n T₁) / dyz)
  set yval := Real.exp (P.eval (coordTensor K (blkDims B 2 n) c2) / dyz)
  have hbinom_term : ∀ (N r : ℕ), 1 ≤ N → r ≤ N →
      (N.choose r : ℝ) * x₀ ^ r * x₁ ^ (N - r) ≤ yval ^ N := by
    intro N r hN hr
    let nPow (s : Fin d) : ℕ := n s ^ N
    let M : ℕ := N.choose r
    have hM : 1 ≤ M := Nat.choose_pos hr
    obtain ⟨cPow, hcPow_diag, hcPow_iso, hcPow_slice⟩ :=
      blk2_kronPow B n c2 c₀ c₁ hc2_diag hc2_s0 hc2_s1 N
    obtain ⟨cW, hcW_diag, hcW_res, hcW_slice⟩ :=
      blk2_weight_extract B hyB n c₀ c₁ N r hr cPow hcPow_diag hcPow_slice
    let nA (s : Fin d) : ℕ := n s ^ r * n s ^ (N - r)
    let cA : (∀ s : Fin d, Fin (nA s)) → K := fun idx =>
      (∏ t : Fin r, c₀ (fun s => (finFunEquiv (n s) r).symm (finProdFinEquiv.symm (idx s)).1 t)) *
      (∏ t : Fin (N - r), c₁ (fun s => (finFunEquiv (n s) (N - r)).symm (finProdFinEquiv.symm (idx s)).2 t))
    have hA_iso : MME.TensorObj.Isomorphic
        (MME.TensorObj.kron (kronPow (mkFinObj K n T₀) r) (kronPow (mkFinObj K n T₁) (N - r)))
        (coordTensor K nA cA) := by
      rw [coordTensor_eq_mkFinObj T₀, coordTensor_eq_mkFinObj T₁]
      exact (MME.TensorQ.mul_respects_iso (coordTensor_kronPow_iso n c₀ r)
        (coordTensor_kronPow_iso n c₁ (N - r))).trans (coordTensor_kron_iso _ _)
    have hA_ne : (coordTensor K nA cA).t ≠ 0 := by
      have h0 : (coordTensor K n c₀).t ≠ 0 := by rw [← coordTensor_eq_mkFinObj T₀]; exact hT₀
      have h1 : (coordTensor K n c₁).t ≠ 0 := by rw [← coordTensor_eq_mkFinObj T₁]; exact hT₁
      obtain ⟨idx0, hidx0⟩ := (coordTensor_t_ne_zero_iff c₀).mp h0
      obtain ⟨idx1, hidx1⟩ := (coordTensor_t_ne_zero_iff c₁).mp h1
      rw [coordTensor_t_ne_zero_iff]
      refine ⟨fun s => finProdFinEquiv (finFunEquiv (n s) r (fun _ => idx0 s),
        finFunEquiv (n s) (N - r) (fun _ => idx1 s)), ?_⟩
      simp only [cA, Equiv.symm_apply_apply]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => hidx0)
        (Finset.prod_ne_zero_iff.mpr fun _ _ => hidx1)
    have hlow := block_sum_lower P (d - B.card) B hB rfl hM nPow cW hcW_diag hA_ne hcW_slice
    have hsub_pair : subsetScale P B hB = dyz := subsetScale_pair P hyz
    rw [hsub_pair] at hlow
    have hW_ne : (coordTensor K (blkDims B M nPow) cW).t ≠ 0 := by
      intro h0
      have hsl0 : (coordTensor K nPow (blkSlice B M nPow cW ⟨0, by omega⟩)).t = 0 := by
        by_contra hne
        obtain ⟨idx, hidx⟩ := (coordTensor_t_ne_zero_iff _).mp hne
        exact (coordTensor_t_ne_zero_iff cW).mpr ⟨_, hidx⟩ h0
      obtain ⟨f, hf⟩ := hcW_slice ⟨0, by omega⟩
      rw [hsl0, map_zero] at hf; exact hA_ne hf.symm
    have hW_le_pow : P.eval (coordTensor K (blkDims B M nPow) cW) ≤
        (N : ℝ) * P.eval (coordTensor K (blkDims B 2 n) c2) := by
      have h1 := pb_eval_mono P (hcW_res.trans hcPow_iso.2) hW_ne
      rw [pb_eval_kronPow P N hS2_ne] at h1
      exact h1
    have hA_eval : P.eval (coordTensor K nA cA) =
        (r : ℝ) * P.eval (mkFinObj K n T₀) + ((N - r : ℕ) : ℝ) * P.eval (mkFinObj K n T₁) := by
      have hk0_ne : (kronPow (mkFinObj K n T₀) r).t ≠ 0 := by
        intro h0; obtain ⟨f, hf⟩ := hA_iso.2
        have hk : (MME.TensorObj.kron (kronPow (mkFinObj K n T₀) r) (kronPow (mkFinObj K n T₁) (N - r))).t = 0 := by
          show MME.interchange (kronPow (mkFinObj K n T₀) r).t _ = 0; rw [h0, map_zero]; rfl
        rw [hk, map_zero] at hf; exact hA_ne hf.symm
      have hk1_ne : (kronPow (mkFinObj K n T₁) (N - r)).t ≠ 0 := by
        intro h0; obtain ⟨f, hf⟩ := hA_iso.2
        have hk : (MME.TensorObj.kron (kronPow (mkFinObj K n T₀) r) (kronPow (mkFinObj K n T₁) (N - r))).t = 0 := by
          show MME.interchange _ (kronPow (mkFinObj K n T₁) (N - r)).t = 0; rw [h0, map_zero]
        rw [hk, map_zero] at hf; exact hA_ne hf.symm
      have hkk_ne : (MME.TensorObj.kron (kronPow (mkFinObj K n T₀) r) (kronPow (mkFinObj K n T₁) (N - r))).t ≠ 0 := by
        intro h0; obtain ⟨f, hf⟩ := hA_iso.2; rw [h0, map_zero] at hf; exact hA_ne hf.symm
      rw [← pb_eval_iso P hA_iso hkk_ne hA_ne, pb_eval_kron P hk0_ne hk1_ne,
        pb_eval_kronPow P r hT₀, pb_eval_kronPow P (N - r) hT₁]
    rw [hA_eval] at hlow
    have hlog_ineq : (r : ℝ) * (P.eval (mkFinObj K n T₀) / dyz) +
        ((N - r : ℕ) : ℝ) * (P.eval (mkFinObj K n T₁) / dyz) + Real.log (M : ℝ) ≤
        (N : ℝ) * (P.eval (coordTensor K (blkDims B 2 n) c2) / dyz) := by
      have hcomb := hlow.trans hW_le_pow
      have hdiv := div_le_div_of_nonneg_right hcomb (le_of_lt hdyz)
      have hL : ((r : ℝ) * P.eval (mkFinObj K n T₀) +
          ((N - r : ℕ) : ℝ) * P.eval (mkFinObj K n T₁) + dyz * Real.log (M : ℝ)) / dyz =
          (r : ℝ) * (P.eval (mkFinObj K n T₀) / dyz) +
          ((N - r : ℕ) : ℝ) * (P.eval (mkFinObj K n T₁) / dyz) + Real.log (M : ℝ) := by
        field_simp [ne_of_gt hdyz]
      have hR : ((N : ℝ) * P.eval (coordTensor K (blkDims B 2 n) c2)) / dyz =
          (N : ℝ) * (P.eval (coordTensor K (blkDims B 2 n) c2) / dyz) := by ring
      rw [hL, hR] at hdiv; exact hdiv
    have hexp := Real.exp_le_exp.mpr hlog_ineq
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by exact_mod_cast (by omega : 0 < M))] at hexp
    have hcomm : x₀ ^ r * x₁ ^ (N - r) * (M : ℝ) = (M : ℝ) * x₀ ^ r * x₁ ^ (N - r) := by ring
    simpa only [x₀, x₁, yval, hcomm] using hexp
  have hsum_le : x₀ + x₁ ≤ yval := by
    refine le_of_pow_le_const_mul_succ_mul_pow (le_of_lt (Real.exp_pos _)) zero_lt_one fun N hN => ?_
    rw [one_mul, add_pow]
    have hle : (∑ r ∈ Finset.range (N + 1), x₀ ^ r * x₁ ^ (N - r) * (N.choose r : ℝ)) ≤
        ∑ _r ∈ Finset.range (N + 1), yval ^ N :=
      Finset.sum_le_sum fun r hr => by
        have hr' : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have := hbinom_term N r hN hr'
        linarith
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hle
  have hyval_le : yval ≤ Real.exp (P.eval (mkFinObj K n (T₀ + T₁)) / dyz) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hS2_le (le_of_lt hdyz))
  exact hsum_le.trans hyval_le

private lemma shared_leg_fin_inf {K : Type} [Field K] [Infinite K] {d : ℕ} {hd : 2 < d}
    (P : Price K d (by omega)) (y z : Fin d) (hyz : y ≠ z) (hdyz : 0 < P.dist y z)
    (n : Fin d → ℕ) :
    ∀ {m : ℕ} (T : Fin m → PiTensorProduct K (finSpace K n)),
      (∀ b : Fin m, T b ≠ 0) →
      ∀ (py : Fin m → finSpace K n y →ₗ[K] finSpace K n y)
        (pz : Fin m → finSpace K n z →ₗ[K] finSpace K n z),
      (∀ b b' : Fin m, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y (py b')) (T b) =
        if b' = b then T b else 0) →
      (∀ b b' : Fin m, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) z (pz b')) (T b) =
        if b' = b then T b else 0) →
      ∑ b : Fin m, Real.exp (P.eval (mkFinObj K n (T b)) / P.dist y z) ≤
        Real.exp (P.eval (mkFinObj K n (∑ b : Fin m, T b)) / P.dist y z) := by
  intro m
  induction m with
  | zero =>
    intro T _ _ _ _ _
    simp [le_of_lt (Real.exp_pos _)]
  | succ m ih =>
    intro T hT_ne py pz hpy hpz
    cases m with
    | zero =>
      simp
    | succ m' =>
      let T_head : PiTensorProduct K (finSpace K n) := ∑ b : Fin (m' + 1), T b.castSucc
      let T_last : PiTensorProduct K (finSpace K n) := T (Fin.last (m' + 1))
      let py_head : finSpace K n y →ₗ[K] finSpace K n y := ∑ b : Fin (m' + 1), py b.castSucc
      let py_last : finSpace K n y →ₗ[K] finSpace K n y := py (Fin.last (m' + 1))
      let pz_head : finSpace K n z →ₗ[K] finSpace K n z := ∑ b : Fin (m' + 1), pz b.castSucc
      let pz_last : finSpace K n z →ₗ[K] finSpace K n z := pz (Fin.last (m' + 1))
      have hhead_ne : T_head ≠ 0 := by
        intro h0
        have happ := congrArg (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y (py 0))) h0
        rw [map_zero, map_sum] at happ
        have hsum : (∑ b : Fin (m' + 1),
            PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y (py 0)) (T b.castSucc)) = T 0 := by
          rw [Finset.sum_eq_single (0 : Fin (m' + 1))]
          · simpa using hpy 0 0
          · intro b _ hb
            have hne : (0 : Fin (m' + 2)) ≠ b.castSucc := fun h => hb (Fin.ext (by
              have := congrArg Fin.val h; simpa using this.symm))
            simpa [hne] using hpy b.castSucc 0
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum] at happ
        exact hT_ne 0 happ
      have hy00 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y py_head) T_head = T_head := by
        rw [map_update_sum]
        refine (Finset.sum_congr rfl fun b' _ => ?_).trans rfl
        rw [map_sum]
        rw [Finset.sum_eq_single b']
        · simpa using hpy b'.castSucc b'.castSucc
        · intro b _ hb
          have hne : b'.castSucc ≠ b.castSucc := fun h => hb (Fin.castSucc_injective _ h).symm
          simpa [hne] using hpy b.castSucc b'.castSucc
        · intro h; exact absurd (Finset.mem_univ _) h
      have hy01 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y py_last) T_head = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : Fin.last (m' + 1) ≠ b.castSucc := Fin.castSucc_ne_last b |>.symm
        simpa [py_last, hne] using hpy b.castSucc (Fin.last (m' + 1))
      have hy10 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y py_head) T_last = 0 := by
        rw [map_update_sum]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : b.castSucc ≠ Fin.last (m' + 1) := Fin.castSucc_ne_last b
        simpa [T_last, hne] using hpy (Fin.last (m' + 1)) b.castSucc
      have hy11 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y py_last) T_last = T_last := by
        simpa [py_last, T_last] using hpy (Fin.last (m' + 1)) (Fin.last (m' + 1))
      have hz00 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) z pz_head) T_head = T_head := by
        rw [map_update_sum]
        refine (Finset.sum_congr rfl fun b' _ => ?_).trans rfl
        rw [map_sum]
        rw [Finset.sum_eq_single b']
        · simpa using hpz b'.castSucc b'.castSucc
        · intro b _ hb
          have hne : b'.castSucc ≠ b.castSucc := fun h => hb (Fin.castSucc_injective _ h).symm
          simpa [hne] using hpz b.castSucc b'.castSucc
        · intro h; exact absurd (Finset.mem_univ _) h
      have hz01 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) z pz_last) T_head = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : Fin.last (m' + 1) ≠ b.castSucc := Fin.castSucc_ne_last b |>.symm
        simpa [pz_last, hne] using hpz b.castSucc (Fin.last (m' + 1))
      have hz10 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) z pz_head) T_last = 0 := by
        rw [map_update_sum]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : b.castSucc ≠ Fin.last (m' + 1) := Fin.castSucc_ne_last b
        simpa [T_last, hne] using hpz (Fin.last (m' + 1)) b.castSucc
      have hz11 : PiTensorProduct.map (Function.update (fun _ => LinearMap.id) z pz_last) T_last = T_last := by
        simpa [pz_last, T_last] using hpz (Fin.last (m' + 1)) (Fin.last (m' + 1))
      have hbin := shared_leg_binary_inf (hd := hd) P y z hyz hdyz n T_head T_last
        hhead_ne (hT_ne (Fin.last (m' + 1))) py_head py_last pz_head pz_last
        hy00 hy01 hy10 hy11 hz00 hz01 hz10 hz11
      have hih := ih (fun b => T b.castSucc) (fun b => hT_ne b.castSucc)
        (fun b => py b.castSucc) (fun b => pz b.castSucc)
        (fun b b' => by
          have := hpy b.castSucc b'.castSucc
          by_cases h : b' = b
          · subst h; simpa using this
          · have hne : b'.castSucc ≠ b.castSucc := fun hc => h (Fin.castSucc_injective _ hc)
            simpa [h, hne] using this)
        (fun b b' => by
          have := hpz b.castSucc b'.castSucc
          by_cases h : b' = b
          · subst h; simpa using this
          · have hne : b'.castSucc ≠ b.castSucc := fun hc => h (Fin.castSucc_injective _ hc)
            simpa [h, hne] using this)
      have hsum_T : (∑ b : Fin (m' + 2), T b) = T_head + T_last := Fin.sum_univ_castSucc T
      rw [Fin.sum_univ_castSucc, hsum_T]
      exact (add_le_add hih (le_refl _)).trans hbin

private lemma shared_leg_fin_all_fields {K : Type} [Field K] {d : ℕ} (hd : 2 < d)
    (P : Price K d (by omega)) (y z : Fin d) (hyz : y ≠ z) (hdyz : 0 < P.dist y z)
    (n : Fin d → ℕ) {m : ℕ} (T : Fin m → PiTensorProduct K (finSpace K n))
    (hT_ne : ∀ b : Fin m, T b ≠ 0)
    (py : Fin m → finSpace K n y →ₗ[K] finSpace K n y)
    (pz : Fin m → finSpace K n z →ₗ[K] finSpace K n z)
    (hpy : ∀ b b' : Fin m,
      PiTensorProduct.map
        (Function.update (fun s : Fin d => (LinearMap.id : finSpace K n s →ₗ[K] finSpace K n s))
          y (py b')) (T b) = if b' = b then T b else 0)
    (hpz : ∀ b b' : Fin m,
      PiTensorProduct.map
        (Function.update (fun s : Fin d => (LinearMap.id : finSpace K n s →ₗ[K] finSpace K n s))
          z (pz b')) (T b) = if b' = b then T b else 0) :
    ∑ b : Fin m, Real.exp (P.eval (mkFinObj K n (T b)) / P.dist y z) ≤
      Real.exp (P.eval (mkFinObj K n (∑ b : Fin m, T b)) / P.dist y z) := by
  cases m with
  | zero => simp [le_of_lt (Real.exp_pos _)]
  | succ m' =>
    have : Infinite (RatFunc K) := ratFunc_infinite K
    obtain ⟨P_L, _, hdist_L, heval_L⟩ := price_extend_ratFunc P
    let φ : K →+* RatFunc K := algebraMap K (RatFunc K)
    let TL : Fin (m' + 1) → PiTensorProduct (RatFunc K) (finSpace (RatFunc K) n) :=
      fun b => (coordTensor (RatFunc K) n (φ ∘ tensorCoord (T b))).t
    let liftMap {s : Fin d} (f : finSpace K n s →ₗ[K] finSpace K n s) :
        finSpace (RatFunc K) n s →ₗ[RatFunc K] finSpace (RatFunc K) n s :=
      { toFun := fun v i => ∑ j : Fin (n s), φ (f (Pi.single j (1 : K)) i) * v j
        map_add' := fun u v => by ext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a v => by
          ext i; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring }
    have hTL_ne : ∀ b : Fin (m' + 1), TL b ≠ 0 := by
      intro b
      have h0 : (coordTensor K n (tensorCoord (T b))).t ≠ 0 := by
        rw [← coordTensor_eq_mkFinObj (T b)]; exact hT_ne b
      obtain ⟨idx, hidx⟩ := (coordTensor_t_ne_zero_iff (tensorCoord (T b))).mp h0
      exact (coordTensor_t_ne_zero_iff (φ ∘ tensorCoord (T b))).mpr ⟨idx, by simp [φ, hidx]⟩
    have hlift_map : ∀ (s₀ : Fin d) (f : finSpace K n s₀ →ₗ[K] finSpace K n s₀)
        (b : Fin (m' + 1)) (idx : ∀ s : Fin d, Fin (n s)),
        tensorCoord (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) s₀ (liftMap f)) (TL b)) idx =
        φ (tensorCoord (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) s₀ f) (T b)) idx) := by
      intro s₀ f b idx
      rw [tensorCoord_map_update, tensorCoord_map_update, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      have hc1 : tensorCoord (TL b) (Function.update idx s₀ j) = φ (tensorCoord (T b) (Function.update idx s₀ j)) :=
        tprod_basis_coord (φ ∘ tensorCoord (T b)) (Function.update idx s₀ j)
      have hc2 : liftMap f (Pi.single j (1 : RatFunc K)) (idx s₀) = φ (f (Pi.single j (1 : K)) (idx s₀)) := by
        dsimp only [liftMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hc1, hc2]
    have hpyL : ∀ b b' : Fin (m' + 1),
        PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y (liftMap (py b'))) (TL b) =
        if b' = b then TL b else 0 := by
      intro b b'; apply coordTensor_ext_t; intro idx
      change tensorCoord _ idx = tensorCoord _ idx
      rw [hlift_map, hpy b b']
      by_cases h : b' = b
      · rw [if_pos h, if_pos h]; exact (tprod_basis_coord (φ ∘ tensorCoord (T b)) idx).symm
      · rw [if_neg h, if_neg h]; dsimp only [tensorCoord]; simp
    have hpzL : ∀ b b' : Fin (m' + 1),
        PiTensorProduct.map (Function.update (fun _ => LinearMap.id) z (liftMap (pz b'))) (TL b) =
        if b' = b then TL b else 0 := by
      intro b b'; apply coordTensor_ext_t; intro idx
      change tensorCoord _ idx = tensorCoord _ idx
      rw [hlift_map, hpz b b']
      by_cases h : b' = b
      · rw [if_pos h, if_pos h]; exact (tprod_basis_coord (φ ∘ tensorCoord (T b)) idx).symm
      · rw [if_neg h, if_neg h]; dsimp only [tensorCoord]; simp
    have hsum_ne : (∑ b : Fin (m' + 1), T b) ≠ 0 := by
      intro h0
      have happ := congrArg (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y (py 0))) h0
      rw [map_zero, map_sum] at happ
      have hsum : (∑ b : Fin (m' + 1),
          PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y (py 0)) (T b)) = T 0 := by
        rw [Finset.sum_eq_single 0]
        · simpa using hpy 0 0
        · intro b _ hb; simpa [Ne.symm hb] using hpy b 0
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum] at happ; exact hT_ne 0 happ
    have hbound := shared_leg_fin_inf (hd := hd) P_L y z hyz (by rw [hdist_L]; exact hdyz) n TL
      hTL_ne (fun b => liftMap (py b)) (fun b => liftMap (pz b)) hpyL hpzL
    rw [hdist_L] at hbound
    have hev_b : ∀ b : Fin (m' + 1),
        P_L.eval (mkFinObj (RatFunc K) n (TL b)) = P.eval (mkFinObj K n (T b)) := by
      intro b
      rw [coordTensor_eq_mkFinObj (T b)]
      exact heval_L n (tensorCoord (T b)) (by rw [← coordTensor_eq_mkFinObj (T b)]; exact hT_ne b)
    have hsum_TL : mkFinObj (RatFunc K) n (∑ b : Fin (m' + 1), TL b) =
        coordTensor (RatFunc K) n (φ ∘ tensorCoord (∑ b : Fin (m' + 1), T b)) := by
      apply mkFinObj_eq_of_t_eq; apply coordTensor_ext_t; intro idx
      rw [tprod_basis_coord_sum]
      change tensorCoord (∑ b : Fin (m' + 1), TL b) idx = φ (tensorCoord (∑ b : Fin (m' + 1), T b) idx)
      have hL : tensorCoord (∑ b : Fin (m' + 1), TL b) idx = ∑ b : Fin (m' + 1), tensorCoord (TL b) idx := by
        dsimp only [tensorCoord]; rw [map_sum, map_sum]
      have hR : tensorCoord (∑ b : Fin (m' + 1), T b) idx = ∑ b : Fin (m' + 1), tensorCoord (T b) idx := by
        dsimp only [tensorCoord]; rw [map_sum, map_sum]
      rw [hL, hR, map_sum]
      exact Finset.sum_congr rfl fun b _ => tprod_basis_coord (φ ∘ tensorCoord (T b)) idx
    have hev_sum : P_L.eval (mkFinObj (RatFunc K) n (∑ b : Fin (m' + 1), TL b)) =
        P.eval (mkFinObj K n (∑ b : Fin (m' + 1), T b)) := by
      rw [hsum_TL, coordTensor_eq_mkFinObj (∑ b : Fin (m' + 1), T b)]
      exact heval_L n (tensorCoord (∑ b : Fin (m' + 1), T b))
        (by rw [← coordTensor_eq_mkFinObj]; exact hsum_ne)
    simp_rw [hev_b] at hbound
    rw [hev_sum] at hbound
    exact hbound

/-! ## Section 3: Polynomial multiplication profiles, filtration, concavity, and tripling -/

/-! ### 3.1: Generic continuity from monotonicity and log-homogeneity -/

private lemma continuousOn_of_mono_logHom {k : ℕ} (hk : 0 < k) {f : (Fin k → ℝ) → ℝ} {D : ℝ}
    (hmono : ∀ t t' : Fin k → ℝ, (∀ j, 0 < t j) → (∀ j, t j ≤ t' j) → f t ≤ f t')
    (hhom : ∀ t : Fin k → ℝ, (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
      f (fun j => lam * t j) = f t + D * Real.log lam) :
    ContinuousOn f { t : Fin k → ℝ | ∀ j, 0 < t j } := by
  have hD_nn : 0 ≤ D := by
    have h1 := hmono (fun _ => 1) (fun _ => 2) (fun _ => zero_lt_one) (fun _ => by norm_num)
    have h2 := hhom (fun _ => 1) (fun _ => zero_lt_one) 2 (by norm_num)
    have heq : (fun _ : Fin k => (2 : ℝ) * 1) = (fun _ => (2 : ℝ)) := by funext _; ring
    rw [heq] at h2
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let mt : ℝ := Finset.univ.inf' hne t
  have hmt_pos : 0 < mt := (Finset.lt_inf'_iff hne).mpr fun j _ => ht j
  have hmt_le : ∀ j : Fin k, mt ≤ t j := fun j => Finset.inf'_le t (Finset.mem_univ j)
  let η : ℝ := min (1 / 2) (ε / (2 * (D + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_eps : 2 * D * η < ε := by
    have h1 : η ≤ ε / (2 * (D + 1)) := min_le_right _ _
    have h2 : 2 * (D + 1) * η ≤ ε := (le_div_iff₀' (by linarith : 0 < 2 * (D + 1))).mp h1
    nlinarith
  refine ⟨η * mt, mul_pos hη_pos hmt_pos, fun t' ht' hdist => ?_⟩
  have hlo : ∀ j : Fin k, (1 - η) * t j ≤ t' j := fun j => by
    have hd : dist (t' j) (t j) < η * mt := lt_of_le_of_lt (dist_le_pi_dist t' t j) hdist
    rw [Real.dist_eq, abs_lt] at hd
    have hmtj : η * mt ≤ η * t j := mul_le_mul_of_nonneg_left (hmt_le j) (le_of_lt hη_pos)
    linarith
  have hhi : ∀ j : Fin k, t' j ≤ (1 + η) * t j := fun j => by
    have hd : dist (t' j) (t j) < η * mt := lt_of_le_of_lt (dist_le_pi_dist t' t j) hdist
    rw [Real.dist_eq, abs_lt] at hd
    have hmtj : η * mt ≤ η * t j := mul_le_mul_of_nonneg_left (hmt_le j) (le_of_lt hη_pos)
    linarith
  have h1m_pos : 0 < 1 - η := by linarith
  have h1p_pos : 0 < 1 + η := by linarith
  have hlow_f : f t + D * Real.log (1 - η) ≤ f t' := by
    rw [← hhom t ht (1 - η) h1m_pos]
    exact hmono _ _ (fun j => mul_pos h1m_pos (ht j)) hlo
  have hhi_f : f t' ≤ f t + D * Real.log (1 + η) := by
    rw [← hhom t ht (1 + η) h1p_pos]
    exact hmono _ _ ht' hhi
  have hlog_hi : Real.log (1 + η) ≤ η := by
    have := Real.log_le_sub_one_of_pos h1p_pos; linarith
  have hlog_lo : -(2 * η) ≤ Real.log (1 - η) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1m_pos)
    rw [Real.log_inv] at h1
    have hinv : (1 - η)⁻¹ - 1 ≤ 2 * η := by
      have heq : (1 - η)⁻¹ - 1 = η / (1 - η) := by field_simp [ne_of_gt h1m_pos]; ring
      rw [heq, div_le_iff₀ h1m_pos]
      nlinarith
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : -(2 * D * η) ≤ D * Real.log (1 - η) := by nlinarith
    linarith
  · have : D * Real.log (1 + η) ≤ D * η := by nlinarith
    linarith

/-! ### 3.2: Definition and properties of `polyProf H ℓ t` -/

private def polyProfSet {K : Type} [Field K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (ℓ : Fin k) (t : Fin k → ℝ) : Set ℝ :=
  { r : ℝ | ∃ N : ℕ, 1 ≤ N ∧ (∀ j : Fin k, j ≠ ℓ → 1 ≤ ⌊(N : ℝ) * t j⌋₊) ∧
      r = Price.eval (some H) (polyMulKObj K ℓ (fun j => ⌊(N : ℝ) * t j⌋₊)) -
        H.scale * Real.log (N : ℝ) }

private def polyProf {K : Type} [Field K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (ℓ : Fin k) (t : Fin k → ℝ) : ℝ :=
  sSup (polyProfSet H ℓ t)

private lemma polyProfSet_nonempty {K : Type} [Field K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (ℓ : Fin k) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j) :
    (polyProfSet H ℓ t).Nonempty := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨ℓ, Finset.mem_univ _⟩
  let mt : ℝ := Finset.univ.inf' hne t
  have hmt_pos : 0 < mt := (Finset.lt_inf'_iff hne).mpr fun j _ => ht j
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (1 / mt))
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    have : (1 : ℕ) < N := by exact_mod_cast this
    omega
  refine ⟨_, N, hN1, fun j _ => ?_, rfl⟩
  refine Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr ?_).ne'
  have hmtj : mt ≤ t j := Finset.inf'_le t (Finset.mem_univ j)
  have h1 : 1 / mt < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have h2 : 1 < (N : ℝ) * mt := (div_lt_iff₀ hmt_pos).mp h1
  have h3 : (N : ℝ) * mt ≤ (N : ℝ) * t j := mul_le_mul_of_nonneg_left hmtj (by positivity)
  linarith

private lemma polyProfSet_bddAbove {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (ℓ : Fin k) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j) :
    ∀ r ∈ polyProfSet H ℓ t, r ≤ H.scale * Real.log (∑ j ∈ Finset.univ.erase ℓ, t j) := by
  rintro r ⟨N, hN, hfloor, hr⟩
  rw [hr]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsum_pos : (0 : ℝ) < ∑ j ∈ Finset.univ.erase ℓ, t j := by
    have hne : (Finset.univ.erase ℓ : Finset (Fin k)).Nonempty := by
      have hcard : 1 ≤ (Finset.univ.erase ℓ : Finset (Fin k)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ ℓ), Finset.card_univ, Fintype.card_fin]; omega
      exact Finset.card_pos.mp hcard
    exact Finset.sum_pos (fun j _ => ht j) hne
  have hle := polyMulKObj_eval_le_scale_log_sum hk (some H) ℓ
    (fun j => ⌊(N : ℝ) * t j⌋₊) (fun j hj => by have := hfloor j hj; omega)
  have hsum_le : ((∑ j ∈ Finset.univ.erase ℓ, ⌊(N : ℝ) * t j⌋₊ : ℕ) : ℝ) ≤
      (N : ℝ) * ∑ j ∈ Finset.univ.erase ℓ, t j := by
    rw [Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => Nat.floor_le (by positivity [ht j])
  have hsum_fl_pos : (0 : ℝ) < ((∑ j ∈ Finset.univ.erase ℓ, ⌊(N : ℝ) * t j⌋₊ : ℕ) : ℝ) := by
    have hne : (Finset.univ.erase ℓ : Finset (Fin k)).Nonempty := by
      have hcard : 1 ≤ (Finset.univ.erase ℓ : Finset (Fin k)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ ℓ), Finset.card_univ, Fintype.card_fin]; omega
      exact Finset.card_pos.mp hcard
    obtain ⟨j0, hj0⟩ := hne
    have h1 : 1 ≤ ∑ j ∈ Finset.univ.erase ℓ, ⌊(N : ℝ) * t j⌋₊ :=
      le_trans (hfloor j0 (Finset.ne_of_mem_erase hj0))
        (Finset.single_le_sum (f := fun j => ⌊(N : ℝ) * t j⌋₊) (fun _ _ => Nat.zero_le _) hj0)
    exact_mod_cast (by omega : 0 < ∑ j ∈ Finset.univ.erase ℓ, ⌊(N : ℝ) * t j⌋₊)
  have hlog_le : Real.log ((∑ j ∈ Finset.univ.erase ℓ, ⌊(N : ℝ) * t j⌋₊ : ℕ) : ℝ) ≤
      Real.log (N : ℝ) + Real.log (∑ j ∈ Finset.univ.erase ℓ, t j) := by
    rw [← Real.log_mul (ne_of_gt hNpos) (ne_of_gt hsum_pos)]
    exact Real.log_le_log hsum_fl_pos hsum_le
  have hsc_pos : 0 < H.scale := H.scale_pos
  have hsc_eq : Price.scale (some H) = H.scale := rfl
  rw [hsc_eq] at hle
  nlinarith

private lemma polyProf_le_scale_log_sum {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (ℓ : Fin k) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j) :
    polyProf H ℓ t ≤ H.scale * Real.log (∑ j ∈ Finset.univ.erase ℓ, t j) :=
  csSup_le (polyProfSet_nonempty H ℓ ht) (polyProfSet_bddAbove H ℓ ht)

private lemma polyProf_tendsto {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (ℓ : Fin k) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j) :
    Tendsto (fun N : ℕ =>
      Price.eval (some H) (polyMulKObj K ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
        H.scale * Real.log (N : ℝ)) atTop (𝓝 (polyProf H ℓ t)) := by
  have hne := polyProfSet_nonempty H ℓ ht
  have hbdd : BddAbove (polyProfSet H ℓ t) := ⟨_, polyProfSet_bddAbove H ℓ ht⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r₀, ⟨N₀, hN₀, hfl₀, rfl⟩, hr₀⟩ := exists_lt_of_lt_csSup hne (show polyProf H ℓ t - ε / 2 < polyProf H ℓ t by linarith)
  have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨ℓ, Finset.mem_univ _⟩
  let mt : ℝ := Finset.univ.inf' hne_fin t
  have hmt_pos : 0 < mt := (Finset.lt_inf'_iff hne_fin).mpr fun j _ => ht j
  obtain ⟨Q, hQ⟩ := exists_nat_gt (max 1 (2 * H.scale / ε))
  have hQ1 : 1 ≤ Q := by
    have : (1 : ℝ) < (Q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hQ
    have : (1 : ℕ) < Q := by exact_mod_cast this
    omega
  obtain ⟨N_fl, hN_fl⟩ := exists_nat_gt (1 / mt)
  refine ⟨max (max 1 N_fl) (N₀ * Q), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_left 1 N_fl) (le_max_left _ _)) hN
  have hN_gt_fl : N_fl ≤ N := le_trans (le_trans (le_max_right 1 N_fl) (le_max_left _ _)) hN
  have hN_ge_Q : N₀ * Q ≤ N := le_trans (le_max_right _ _) hN
  have hflN : ∀ j : Fin k, j ≠ ℓ → 1 ≤ ⌊(N : ℝ) * t j⌋₊ := fun j _ => by
    refine Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr ?_).ne'
    have hmtj : mt ≤ t j := Finset.inf'_le t (Finset.mem_univ j)
    have h1 : 1 / mt < (N : ℝ) := lt_of_lt_of_le hN_fl (by exact_mod_cast hN_gt_fl)
    have h2 : 1 < (N : ℝ) * mt := (div_lt_iff₀ hmt_pos).mp h1
    have h3 : (N : ℝ) * mt ≤ (N : ℝ) * t j := mul_le_mul_of_nonneg_left hmtj (by positivity)
    linarith
  have hmax_eq : Price.eval (some H) (polyMulKObj K ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) =
      Price.eval (some H) (polyMulKObj K ℓ (fun j => ⌊(N : ℝ) * t j⌋₊)) := by
    have hiso := polyMulKObj_congr_iso (K := K) (hk := by omega) (out := ℓ)
      (L₁ := fun j => max 1 ⌊(N : ℝ) * t j⌋₊) (L₂ := fun j => ⌊(N : ℝ) * t j⌋₊)
      (fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
      (fun j hj => by simp [max_eq_right (hflN j hj)])
    exact pb_eval_iso (some H) hiso
      (polyMulKObj_ne_zero (by omega) ℓ _ (fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)))
      (polyMulKObj_ne_zero (by omega) ℓ _ (fun j hj => by have := hflN j hj; omega))
  rw [hmax_eq]
  have hupper : Price.eval (some H) (polyMulKObj K ℓ (fun j => ⌊(N : ℝ) * t j⌋₊)) -
      H.scale * Real.log (N : ℝ) ≤ polyProf H ℓ t :=
    le_csSup hbdd ⟨N, hN1, hflN, rfl⟩
  -- Lower bound via `q = N / N₀ ≥ Q`:
  set q : ℕ := N / N₀
  have hq_ge_Q : Q ≤ q := by
    exact (Nat.le_div_iff_mul_le (by omega : 0 < N₀)).mpr (by rw [mul_comm]; exact hN_ge_Q)
  have hq1 : 1 ≤ q := le_trans hQ1 hq_ge_Q
  have hqN0_le : q * N₀ ≤ N := by
    rw [mul_comm]; exact Nat.mul_div_le N N₀
  have hN_lt : N < (q + 1) * N₀ := by
    have h1 := Nat.lt_div_mul_add (a := N) (b := N₀) (by omega : 0 < N₀)
    have hq_def : N / N₀ = q := rfl
    rw [hq_def] at h1
    have h2 : q * N₀ + N₀ = (q + 1) * N₀ := by ring
    omega
  have hmono_L : ∀ j : Fin k, j ≠ ℓ → q * ⌊(N₀ : ℝ) * t j⌋₊ ≤ ⌊(N : ℝ) * t j⌋₊ := fun j _ => by
    refine Nat.le_floor ?_
    rw [Nat.cast_mul]
    have hfl_le : (⌊(N₀ : ℝ) * t j⌋₊ : ℝ) ≤ (N₀ : ℝ) * t j := Nat.floor_le (by positivity [ht j])
    have hqN : ((q : ℝ) * (N₀ : ℝ)) ≤ (N : ℝ) := by exact_mod_cast hqN0_le
    nlinarith [ht j]
  have hqL0_pos : ∀ j : Fin k, j ≠ ℓ → 0 < q * ⌊(N₀ : ℝ) * t j⌋₊ := fun j hj =>
    Nat.mul_pos (by omega) (by have := hfl₀ j hj; omega)
  have hmon := pb_eval_mono (some H)
    (polyMulKObj_mono (K := K) (hk := by omega) ℓ hqL0_pos hmono_L)
    (polyMulKObj_ne_zero (by omega) ℓ _ hqL0_pos)
  have hsup := polyMulKObj_supermul hk (some H) ℓ hq1 (fun j => ⌊(N₀ : ℝ) * t j⌋₊) hfl₀
  have hsc_eq : Price.scale (some H) = H.scale := rfl
  rw [hsc_eq] at hsup
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_ratio : Real.log (N : ℝ) - Real.log (N₀ : ℝ) - Real.log (q : ℝ) ≤ 1 / (q : ℝ) := by
    have h1 : Real.log (N : ℝ) - Real.log (N₀ : ℝ) - Real.log (q : ℝ) =
        Real.log ((N : ℝ) / ((q : ℝ) * (N₀ : ℝ))) := by
      rw [Real.log_div (ne_of_gt hN_pos) (ne_of_gt (mul_pos hq_pos hN0_pos)),
        Real.log_mul (ne_of_gt hq_pos) (ne_of_gt hN0_pos)]
      ring
    rw [h1]
    have hle1 := Real.log_le_sub_one_of_pos (div_pos hN_pos (mul_pos hq_pos hN0_pos))
    have hratio : (N : ℝ) / ((q : ℝ) * (N₀ : ℝ)) - 1 ≤ 1 / (q : ℝ) := by
      have hN_le' : (N : ℝ) ≤ ((q : ℝ) + 1) * (N₀ : ℝ) := by exact_mod_cast le_of_lt hN_lt
      have hdiv : (N : ℝ) / ((q : ℝ) * (N₀ : ℝ)) ≤ ((q : ℝ) + 1) / (q : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos hq_pos hN0_pos) hq_pos]; nlinarith
      have heq : ((q : ℝ) + 1) / (q : ℝ) - 1 = 1 / (q : ℝ) := by field_simp [ne_of_gt hq_pos]; ring
      linarith
    linarith
  have hH_div_q : H.scale * (1 / (q : ℝ)) < ε / 2 := by
    have h1 : 2 * H.scale / ε < (q : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hQ)
      (by exact_mod_cast hq_ge_Q)
    have h2 : 2 * H.scale < (q : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    rw [mul_one_div, div_lt_iff₀ hq_pos]; linarith
  have hlow : polyProf H ℓ t - ε <
      Price.eval (some H) (polyMulKObj K ℓ (fun j => ⌊(N : ℝ) * t j⌋₊)) -
        H.scale * Real.log (N : ℝ) := by
    have h1 : H.scale * (Real.log (N : ℝ) - Real.log (N₀ : ℝ) - Real.log (q : ℝ)) ≤
        H.scale * (1 / (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_ratio (le_of_lt H.scale_pos)
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma polyProf_indep_out {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (ℓ : Fin k) {t t' : Fin k → ℝ}
    (ht : ∀ j, 0 < t j) (ht' : ∀ j, 0 < t' j) (heq : ∀ j, j ≠ ℓ → t j = t' j) :
    polyProf H ℓ t = polyProf H ℓ t' := by
  have h1 := polyProf_tendsto H ℓ ht
  have h2 := polyProf_tendsto H ℓ ht'
  have hseq : ∀ N : ℕ,
      Price.eval (some H) (polyMulKObj K ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) - H.scale * Real.log (N : ℝ) =
      Price.eval (some H) (polyMulKObj K ℓ (fun j => max 1 ⌊(N : ℝ) * t' j⌋₊)) - H.scale * Real.log (N : ℝ) := by
    intro N; congr 1
    have hiso := polyMulKObj_congr_iso (K := K) (hk := by omega) (out := ℓ)
      (L₁ := fun j => max 1 ⌊(N : ℝ) * t j⌋₊) (L₂ := fun j => max 1 ⌊(N : ℝ) * t' j⌋₊)
      (fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
      (fun j hj => by rw [heq j hj])
    exact pb_eval_iso (some H) hiso
      (polyMulKObj_ne_zero (by omega) ℓ _ (fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)))
      (polyMulKObj_ne_zero (by omega) ℓ _ (fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)))
  simp_rw [hseq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma polyProf_mono {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (ℓ : Fin k) {t t' : Fin k → ℝ}
    (ht : ∀ j, 0 < t j) (hle : ∀ j, t j ≤ t' j) :
    polyProf H ℓ t ≤ polyProf H ℓ t' := by
  have ht' : ∀ j, 0 < t' j := fun j => lt_of_lt_of_le (ht j) (hle j)
  refine le_of_tendsto_of_tendsto (polyProf_tendsto H ℓ ht) (polyProf_tendsto H ℓ ht') ?_
  filter_upwards with N
  have hL : ∀ j : Fin k, j ≠ ℓ → max 1 ⌊(N : ℝ) * t j⌋₊ ≤ max 1 ⌊(N : ℝ) * t' j⌋₊ := fun j _ =>
    max_le_max_left 1 (Nat.floor_mono (mul_le_mul_of_nonneg_left (hle j) (Nat.cast_nonneg N)))
  have hmon := pb_eval_mono (some H)
    (polyMulKObj_mono (K := K) (hk := by omega) ℓ (fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)) hL)
    (polyMulKObj_ne_zero (by omega) ℓ _ (fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)))
  linarith

private lemma polyProf_hom_rat {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (ℓ : Fin k) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    polyProf H ℓ (fun j => ((p : ℝ) / (q : ℝ)) * t j) =
      polyProf H ℓ t + H.scale * Real.log ((p : ℝ) / (q : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have ht' : ∀ j, 0 < ((p : ℝ) / (q : ℝ)) * t j := fun j => mul_pos (div_pos hp_pos hq_pos) (ht j)
  have hq_atTop : Tendsto (fun n : ℕ => q * n) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b; refine ⟨b, fun n hn => by nlinarith⟩
  have hp_atTop : Tendsto (fun n : ℕ => p * n) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b; refine ⟨b, fun n hn => by nlinarith⟩
  have hL := (polyProf_tendsto H ℓ ht').comp hq_atTop
  have hR : Tendsto (fun n : ℕ =>
      (Price.eval (some H) (polyMulKObj K ℓ (fun j => max 1 ⌊((p * n : ℕ) : ℝ) * t j⌋₊)) -
        H.scale * Real.log ((p * n : ℕ) : ℝ)) + H.scale * Real.log ((p : ℝ) / (q : ℝ)))
      atTop (𝓝 (polyProf H ℓ t + H.scale * Real.log ((p : ℝ) / (q : ℝ)))) :=
    ((polyProf_tendsto H ℓ ht).comp hp_atTop).add tendsto_const_nhds
  have hL' : Tendsto (fun n : ℕ =>
      (Price.eval (some H) (polyMulKObj K ℓ (fun j => max 1 ⌊((p * n : ℕ) : ℝ) * t j⌋₊)) -
        H.scale * Real.log ((p * n : ℕ) : ℝ)) + H.scale * Real.log ((p : ℝ) / (q : ℝ)))
      atTop (𝓝 (polyProf H ℓ (fun j => ((p : ℝ) / (q : ℝ)) * t j))) := by
    refine hL.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hmul : ∀ j : Fin k, ((q * n : ℕ) : ℝ) * (((p : ℝ) / (q : ℝ)) * t j) = ((p * n : ℕ) : ℝ) * t j := fun j => by
      push_cast; field_simp [ne_of_gt hq_pos]
    simp only [Function.comp_apply, hmul]
    rw [Nat.cast_mul, Nat.cast_mul,
      Real.log_mul (ne_of_gt hq_pos) (ne_of_gt hn_pos),
      Real.log_mul (ne_of_gt hp_pos) (ne_of_gt hn_pos),
      Real.log_div (ne_of_gt hp_pos) (ne_of_gt hq_pos)]
    ring
  exact tendsto_nhds_unique hL' hR

private lemma polyProf_hom {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (ℓ : Fin k) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j)
    {lam : ℝ} (hlam : 0 < lam) :
    polyProf H ℓ (fun j => lam * t j) = polyProf H ℓ t + H.scale * Real.log lam := by
  have hle_of_rat : ∀ ε : ℝ, 0 < ε →
      polyProf H ℓ (fun j => lam * t j) ≤ polyProf H ℓ t + H.scale * Real.log lam + ε ∧
      polyProf H ℓ t + H.scale * Real.log lam - ε ≤ polyProf H ℓ (fun j => lam * t j) := by
    intro ε hε
    have hcont : ContinuousAt (fun x : ℝ => H.scale * Real.log x) lam :=
      continuousAt_const.mul (Real.continuousAt_log (ne_of_gt hlam))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    let lo : ℝ := max (lam / 2) (lam - δ)
    let hi : ℝ := lam + δ
    obtain ⟨q1, hq1_lo, hq1_hi⟩ := exists_rat_btwn (show lo < lam by
      simp only [lo]; exact max_lt (by linarith) (by linarith))
    obtain ⟨q2, hq2_lo, hq2_hi⟩ := exists_rat_btwn (show lam < hi by simp only [hi]; linarith)
    have hq1_pos : (0 : ℚ) < q1 := by
      have : (0 : ℝ) < (q1 : ℝ) := lt_trans (lt_of_lt_of_le (by linarith) (le_max_left _ _)) hq1_lo
      exact_mod_cast this
    have hq2_pos : (0 : ℚ) < q2 := by
      have : (0 : ℝ) < (q2 : ℝ) := lt_trans hlam hq2_lo
      exact_mod_cast this
    have hq1_eq : (q1 : ℝ) = (q1.num.toNat : ℝ) / (q1.den : ℝ) := by
      rw [Rat.cast_def]
      have hnum : 0 < q1.num := Rat.num_pos.mpr hq1_pos
      have : (q1.num.toNat : ℝ) = (q1.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_lt hnum)
      rw [this]
    have hq2_eq : (q2 : ℝ) = (q2.num.toNat : ℝ) / (q2.den : ℝ) := by
      rw [Rat.cast_def]
      have hnum : 0 < q2.num := Rat.num_pos.mpr hq2_pos
      have : (q2.num.toNat : ℝ) = (q2.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_lt hnum)
      rw [this]
    have h1_hom : polyProf H ℓ (fun j => (q1 : ℝ) * t j) = polyProf H ℓ t + H.scale * Real.log (q1 : ℝ) := by
      rw [hq1_eq]
      exact polyProf_hom_rat H ℓ ht (by have := Rat.num_pos.mpr hq1_pos; omega) q1.pos
    have h2_hom : polyProf H ℓ (fun j => (q2 : ℝ) * t j) = polyProf H ℓ t + H.scale * Real.log (q2 : ℝ) := by
      rw [hq2_eq]
      exact polyProf_hom_rat H ℓ ht (by have := Rat.num_pos.mpr hq2_pos; omega) q2.pos
    have hmono1 : polyProf H ℓ (fun j => (q1 : ℝ) * t j) ≤ polyProf H ℓ (fun j => lam * t j) :=
      polyProf_mono H ℓ (fun j => mul_pos (by exact_mod_cast hq1_pos) (ht j))
        (fun j => mul_le_mul_of_nonneg_right (le_of_lt hq1_hi) (le_of_lt (ht j)))
    have hmono2 : polyProf H ℓ (fun j => lam * t j) ≤ polyProf H ℓ (fun j => (q2 : ℝ) * t j) :=
      polyProf_mono H ℓ (fun j => mul_pos hlam (ht j))
        (fun j => mul_le_mul_of_nonneg_right (le_of_lt hq2_lo) (le_of_lt (ht j)))
    have hd1 : dist (H.scale * Real.log (q1 : ℝ)) (H.scale * Real.log lam) < ε := by
      apply hδ; rw [Real.dist_eq, abs_lt]
      have : lam - δ < (q1 : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1_lo
      constructor <;> linarith
    have hd2 : dist (H.scale * Real.log (q2 : ℝ)) (H.scale * Real.log lam) < ε := by
      apply hδ; rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    rw [Real.dist_eq, abs_lt] at hd1 hd2
    constructor <;> linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (hle_of_rat ((polyProf H ℓ t + H.scale * Real.log lam - polyProf H ℓ (fun j => lam * t j)) / 2)
      (by linarith)).2
    linarith
  · have := (hle_of_rat ((polyProf H ℓ (fun j => lam * t j) - (polyProf H ℓ t + H.scale * Real.log lam)) / 2)
      (by linarith)).1
    linarith

private lemma polyProf_continuousOn {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (ℓ : Fin k) :
    ContinuousOn (polyProf H ℓ) { t : Fin k → ℝ | ∀ j, 0 < t j } :=
  continuousOn_of_mono_logHom (by omega)
    (fun _ _ ht hle => polyProf_mono H ℓ ht hle)
    (fun _ ht _ hlam => polyProf_hom H ℓ ht hlam)

private lemma polyProf_ge_finite {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (ℓ : Fin k) (L : Fin k → ℕ) (hL : ∀ j, 0 < L j) :
    Price.eval (some H) (polyMulKObj K ℓ L) ≤ polyProf H ℓ (fun j => (L j : ℝ)) := by
  have ht : ∀ j, 0 < (L j : ℝ) := fun j => by exact_mod_cast hL j
  have hbdd : BddAbove (polyProfSet H ℓ (fun j => (L j : ℝ))) := ⟨_, polyProfSet_bddAbove H ℓ ht⟩
  have hmem : Price.eval (some H) (polyMulKObj K ℓ L) ∈ polyProfSet H ℓ (fun j => (L j : ℝ)) := by
    refine ⟨1, le_refl 1, fun j _ => by simp; exact hL j, ?_⟩
    simp only [Nat.cast_one, one_mul, Nat.floor_natCast, Real.log_one, mul_zero, sub_zero]
  exact le_csSup hbdd hmem

private lemma polyProf_relabel_perm {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (σ : Equiv.Perm (Fin k))
    (hσ : ∀ X : MME.TensorObj K k, X.t ≠ 0 →
      Price.eval (some H) (relabelObj K σ X) = Price.eval (some H) X)
    (ℓ : Fin k) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j) :
    polyProf H (σ ℓ) (t ∘ σ.symm) = polyProf H ℓ t := by
  have ht' : ∀ j, 0 < (t ∘ σ.symm) j := fun j => ht (σ.symm j)
  have h1 := polyProf_tendsto H (σ ℓ) ht'
  have h2 := polyProf_tendsto H ℓ ht
  have hseq : ∀ N : ℕ,
      Price.eval (some H) (polyMulKObj K (σ ℓ) (fun j => max 1 ⌊(N : ℝ) * (t ∘ σ.symm) j⌋₊)) -
        H.scale * Real.log (N : ℝ) =
      Price.eval (some H) (polyMulKObj K ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
        H.scale * Real.log (N : ℝ) := by
    intro N; congr 1
    let L : Fin k → ℕ := fun j => max 1 ⌊(N : ℝ) * t j⌋₊
    have hLpos : ∀ j : Fin k, j ≠ ℓ → 0 < L j := fun _ _ =>
      lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
    have hLpos' : ∀ j : Fin k, j ≠ σ ℓ → 0 < (L ∘ σ.symm) j := fun _ _ =>
      lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
    have hiso := polyMulKObj_relabel_perm_iso (K := K) (hk := by omega) σ ℓ L hLpos
    have hrel_ne : (relabelObj K σ (polyMulKObj K ℓ L)).t ≠ 0 := by
      intro h0; obtain ⟨f, hf⟩ := hiso.2; rw [h0, map_zero] at hf
      exact polyMulKObj_ne_zero (by omega) (σ ℓ) (L ∘ σ.symm) hLpos' hf.symm
    have heq1 := pb_eval_iso (some H) hiso hrel_ne
      (polyMulKObj_ne_zero (by omega) (σ ℓ) (L ∘ σ.symm) hLpos')
    have heq2 := hσ (polyMulKObj K ℓ L) (polyMulKObj_ne_zero (by omega) ℓ L hLpos)
    exact heq1.symm.trans heq2
  simp_rw [hseq] at h1
  exact tendsto_nhds_unique h1 h2

/-! ### 3.3: General `m`-block filtration degeneration on `coordTensor` -/

private lemma filtration_split_coord {K : Type} [Field K] [Infinite K] {d : ℕ} (hd : 2 < d)
    (P : Price K d (by omega)) (y z : Fin d) (hyz : y ≠ z) (hdyz : 0 < P.dist y z)
    (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K)
    (hc_ne : (coordTensor K n c).t ≠ 0)
    (m : ℕ) (hm : 1 ≤ m)
    (coarseY : Fin (n y) → ℕ) (coarseZ : Fin (n z) → ℕ)
    (fineY : Fin (n y) → Fin m) (fineZ : Fin (n z) → Fin m)
    (hfilt : ∀ idx, c idx ≠ 0 → coarseZ (idx z) ≤ coarseY (idx y))
    (hdiag : ∀ idx, c idx ≠ 0 → coarseZ (idx z) = coarseY (idx y) → fineY (idx y) = fineZ (idx z))
    (hcb_ne : ∀ b : Fin m,
      (coordTensor K n (fun idx =>
        if coarseZ (idx z) = coarseY (idx y) ∧ fineY (idx y) = b ∧ fineZ (idx z) = b
        then c idx else 0)).t ≠ 0) :
    ∑ b : Fin m,
      Real.exp (P.eval (coordTensor K n (fun idx =>
        if coarseZ (idx z) = coarseY (idx y) ∧ fineY (idx y) = b ∧ fineZ (idx z) = b
        then c idx else 0)) / P.dist y z) ≤
      Real.exp (P.eval (coordTensor K n c) / P.dist y z) := by
  let c_b (b : Fin m) : (∀ s : Fin d, Fin (n s)) → K := fun idx =>
    if coarseZ (idx z) = coarseY (idx y) ∧ fineY (idx y) = b ∧ fineZ (idx z) = b then c idx else 0
  let cPoly : (∀ s : Fin d, Fin (n s)) → Polynomial K := fun idx =>
    Polynomial.C (c idx) * Polynomial.X ^ (coarseY (idx y) - coarseZ (idx z))
  have hdegen : ∀ ε : K, ε ≠ 0 →
      MME.TensorObj.Restrict (coordTensor K n (fun idx => Polynomial.eval ε (cPoly idx)))
        (coordTensor K n c) := by
    intro ε hε
    let w : ∀ s : Fin d, Fin (n s) → K := fun s k =>
      if hsy : s = y then ε ^ coarseY (hsy ▸ k)
      else if hsz : s = z then (ε⁻¹) ^ coarseZ (hsz ▸ k)
      else 1
    refine coordTensor_restrict_diag_scale _ c w fun idx => ?_
    have hprod : (∏ s : Fin d, w s (idx s)) = ε ^ coarseY (idx y) * (ε⁻¹) ^ coarseZ (idx z) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_univ z⟩)]
      have hrest : (∏ s ∈ (Finset.univ.erase y).erase z, w s (idx s)) = 1 :=
        Finset.prod_eq_one fun s hs => by
          have hsz : s ≠ z := (Finset.mem_erase.mp hs).1
          have hsy : s ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
          simp [w, hsy, hsz]
      rw [hrest, mul_one]
      have hwy : w y (idx y) = ε ^ coarseY (idx y) := by simp [w]
      have hwz : w z (idx z) = (ε⁻¹) ^ coarseZ (idx z) := by simp [w, hyz.symm]
      rw [hwy, hwz]
    rw [hprod]
    simp only [cPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hc0 : c idx = 0
    · simp [hc0]
    · have hle : coarseZ (idx z) ≤ coarseY (idx y) := hfilt idx hc0
      congr 1
      have hpow : ε ^ coarseY (idx y) = ε ^ (coarseY (idx y) - coarseZ (idx z)) * ε ^ coarseZ (idx z) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hpow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hε, one_pow, mul_one]
  let c0 : (∀ s : Fin d, Fin (n s)) → K := fun idx => Polynomial.eval 0 (cPoly idx)
  have hc0_eq : ∀ idx, c0 idx = ∑ b : Fin m, c_b b idx := by
    intro idx
    dsimp only [c0, cPoly, c_b]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hc0 : c idx = 0
    · simp [hc0]
    · have hle : coarseZ (idx z) ≤ coarseY (idx y) := hfilt idx hc0
      by_cases heq : coarseZ (idx z) = coarseY (idx y)
      · have hsub : coarseY (idx y) - coarseZ (idx z) = 0 := by omega
        rw [hsub, pow_zero, mul_one]
        have hf : fineY (idx y) = fineZ (idx z) := hdiag idx hc0 heq
        symm
        rw [Finset.sum_eq_single (fineY (idx y))]
        · simp [heq, hf]
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hsub : coarseY (idx y) - coarseZ (idx z) ≠ 0 := by omega
        rw [zero_pow hsub, mul_zero]
        symm; exact Finset.sum_eq_zero fun b _ => by simp [heq]
  let Tb (b : Fin m) : PiTensorProduct K (finSpace K n) := (coordTensor K n (c_b b)).t
  have hc0_t_eq : (coordTensor K n c0).t = ∑ b : Fin m, Tb b := by
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord, hc0_eq idx]
    change _ = (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
      (∑ b : Fin m, Tb b))
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun b _ => (tprod_basis_coord (c_b b) idx).symm
  have hc0_ne : (coordTensor K n c0).t ≠ 0 := by
    obtain ⟨idx, hidx⟩ := (coordTensor_t_ne_zero_iff (c_b ⟨0, by omega⟩)).mp (hcb_ne ⟨0, by omega⟩)
    rw [coordTensor_t_ne_zero_iff]
    refine ⟨idx, ?_⟩
    dsimp only [c_b] at hidx
    split_ifs at hidx with h
    · rw [hc0_eq idx, Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)]
      · simp [c_b, h, hidx]
      · intro b _ hb; simp [c_b, h.2.1, Ne.symm hb]
      · intro hm0; exact absurd (Finset.mem_univ _) hm0
    · exact absurd rfl hidx
  have hdegen_le : P.eval (coordTensor K n c0) ≤ P.eval (coordTensor K n c) :=
    pb_poly_degen P n cPoly (coordTensor K n c) hc_ne hc0_ne hdegen
  -- Apply `shared_leg_fin_all_fields` to `Tb`!
  let py : Fin m → finSpace K n y →ₗ[K] finSpace K n y := fun b' =>
    { toFun := fun v k => if fineY k = b' then v k else 0
      map_add' := fun u v => by ext k; split_ifs with h <;> simp [h]
      map_smul' := fun a v => by ext k; split_ifs with h <;> simp [h] }
  let pz : Fin m → finSpace K n z →ₗ[K] finSpace K n z := fun b' =>
    { toFun := fun v k => if fineZ k = b' then v k else 0
      map_add' := fun u v => by ext k; split_ifs with h <;> simp [h]
      map_smul' := fun a v => by ext k; split_ifs with h <;> simp [h] }
  have hpy : ∀ b b' : Fin m,
      PiTensorProduct.map (Function.update (fun _ => LinearMap.id) y (py b')) (Tb b) =
        if b' = b then Tb b else 0 := by
    intro b b'; apply coordTensor_ext_t; intro idx
    change tensorCoord _ idx = tensorCoord _ idx
    rw [tensorCoord_map_update]
    have hsum_single : (∑ j : Fin (n y), tensorCoord (Tb b) (Function.update idx y j) *
        py b' (Pi.single j (1 : K)) (idx y)) =
        if fineY (idx y) = b' then c_b b idx else 0 := by
      rw [Finset.sum_eq_single (idx y)]
      · have htc : tensorCoord (Tb b) (Function.update idx y (idx y)) = c_b b idx := by
          rw [Function.update_eq_self]; exact tprod_basis_coord (c_b b) idx
        rw [htc]
        dsimp only [py, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs <;> simp
      · intro j _ hj
        dsimp only [py, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs <;> simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_single]
    by_cases hbb : b' = b
    · subst hbb; rw [if_pos rfl]
      have htc : tensorCoord (Tb b') idx = c_b b' idx := tprod_basis_coord (c_b b') idx
      rw [htc]; dsimp only [c_b]
      split_ifs with h1 h2 <;> simp_all
    · rw [if_neg hbb]
      have h0 : tensorCoord (0 : PiTensorProduct K (finSpace K n)) idx = 0 := by
        dsimp only [tensorCoord]; simp
      rw [h0]; dsimp only [c_b]
      split_ifs with h1 h2
      · exfalso; exact hbb (h1.symm.trans h2.2.1)
      · rfl
      · rfl
  have hpz : ∀ b b' : Fin m,
      PiTensorProduct.map (Function.update (fun _ => LinearMap.id) z (pz b')) (Tb b) =
        if b' = b then Tb b else 0 := by
    intro b b'; apply coordTensor_ext_t; intro idx
    change tensorCoord _ idx = tensorCoord _ idx
    rw [tensorCoord_map_update]
    have hsum_single : (∑ j : Fin (n z), tensorCoord (Tb b) (Function.update idx z j) *
        pz b' (Pi.single j (1 : K)) (idx z)) =
        if fineZ (idx z) = b' then c_b b idx else 0 := by
      rw [Finset.sum_eq_single (idx z)]
      · have htc : tensorCoord (Tb b) (Function.update idx z (idx z)) = c_b b idx := by
          rw [Function.update_eq_self]; exact tprod_basis_coord (c_b b) idx
        rw [htc]
        dsimp only [pz, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs <;> simp
      · intro j _ hj
        dsimp only [pz, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs <;> simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_single]
    by_cases hbb : b' = b
    · subst hbb; rw [if_pos rfl]
      have htc : tensorCoord (Tb b') idx = c_b b' idx := tprod_basis_coord (c_b b') idx
      rw [htc]; dsimp only [c_b]
      split_ifs with h1 h2 <;> simp_all
    · rw [if_neg hbb]
      have h0 : tensorCoord (0 : PiTensorProduct K (finSpace K n)) idx = 0 := by
        dsimp only [tensorCoord]; simp
      rw [h0]; dsimp only [c_b]
      split_ifs with h1 h2
      · exfalso; exact hbb (h1.symm.trans h2.2.2)
      · rfl
      · rfl
  have hshared := shared_leg_fin_all_fields hd P y z hyz hdyz n Tb hcb_ne py pz hpy hpz
  have hobj_b : ∀ b : Fin m, mkFinObj K n (Tb b) = coordTensor K n (c_b b) := fun _ => rfl
  have hobj_sum : mkFinObj K n (∑ b : Fin m, Tb b) = coordTensor K n c0 :=
    mkFinObj_eq_of_t_eq hc0_t_eq.symm
  simp_rw [hobj_b] at hshared
  rw [hobj_sum] at hshared
  exact hshared.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hdegen_le (le_of_lt hdyz)))

/-! ### 3.4: General-`k` midpoint concavity and 3-block cut for `polyMulKObj` -/

private lemma polyMulKObj_midpoint_bound {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (i ℓ : Fin k) (hiℓ : i ≠ ℓ)
    (hd : 0 < Price.dist (some H) i ℓ) (L : Fin k → ℕ)
    (hL : ∀ j : Fin k, j ≠ ℓ → 0 < L j) {r : ℕ} (hrm : r < L i) :
    Real.exp (Price.eval (some H) (polyMulKObj K ℓ (Function.update L i (L i - r))) /
        Price.dist (some H) i ℓ) +
      Real.exp (Price.eval (some H) (polyMulKObj K ℓ (Function.update L i (L i + r))) /
        Price.dist (some H) i ℓ) ≤
      2 * Real.exp (Price.eval (some H) (polyMulKObj K ℓ L) / Price.dist (some H) i ℓ) := by
  let m : ℕ := L i
  let S : Finset (Fin k) := (Finset.univ.erase ℓ).erase i
  let n' : ℕ := ∑ j ∈ S, L j
  have hi_mem : i ∈ Finset.univ.erase ℓ := Finset.mem_erase.mpr ⟨hiℓ, Finset.mem_univ i⟩
  have hsum_L : (∑ j ∈ Finset.univ.erase ℓ, L j) = m + n' := by
    rw [← Finset.add_sum_erase _ _ hi_mem]
  have hsum_upd : ∀ m' : ℕ, (∑ j ∈ Finset.univ.erase ℓ, Function.update L i m' j) = m' + n' := by
    intro m'
    rw [← Finset.add_sum_erase _ _ hi_mem, Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  have hn'_pos : 0 < n' := by
    have hcard : 1 ≤ S.card := by
      dsimp only [S]
      rw [Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem (Finset.mem_univ ℓ),
        Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨j0, hj0⟩ := Finset.card_pos.mp hcard
    exact lt_of_lt_of_le (hL j0 (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj0)))
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj0)
  -- Express `polyMulKObj K ℓ L ⊗ edgeObj K k i ℓ 2` as `coordTensor K srcDims srcC`:
  let pDims : Fin k → ℕ := fun s => if s = ℓ then ∑ j ∈ Finset.univ.erase ℓ, L j else L s
  let pC : (∀ s : Fin k, Fin (pDims s)) → K := fun idx =>
    if (idx ℓ).1 = ∑ j ∈ Finset.univ.erase ℓ, (idx j).1 then 1 else 0
  let eDims : Fin k → ℕ := fun s => if s = i ∨ s = ℓ then 2 else 1
  let eC : (∀ s : Fin k, Fin (eDims s)) → K := fun idx =>
    if (idx i).1 = (idx ℓ).1 then 1 else 0
  let srcDims : Fin k → ℕ := fun s => pDims s * eDims s
  let srcC : (∀ s : Fin k, Fin (srcDims s)) → K := fun idx =>
    pC (fun s => (finProdFinEquiv.symm (idx s)).1) * eC (fun s => (finProdFinEquiv.symm (idx s)).2)
  have hsrc_iso : MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (polyMulKObj K ℓ L) (edgeObj K k i ℓ 2))
      (coordTensor K srcDims srcC) := by
    rw [polyMulKObj_eq_coordTensor (by omega) ℓ L hL, edgeObj_eq_coordTensor hiℓ 2]
    exact coordTensor_kron_iso pC eC
  -- Build target dimensions `(m - r) + (m + r)` at `i`, `(n' + (m - r)) + (n' + (m + r))` at `ℓ`, `L s` elsewhere!
  let tgtDims : Fin k → ℕ := fun s =>
    if s = i then (m - r) + (m + r)
    else if s = ℓ then (n' + (m - r)) + (n' + (m + r))
    else L s
  let Mat : ∀ s : Fin k, Fin (tgtDims s) → Fin (srcDims s) → K := fun s u v =>
    let pv := finProdFinEquiv.symm v
    if hsi : s = i then
      if u.1 < m - r then
        if pv.2.1 = 0 then (if pv.1.1 = u.1 then 1 else 0)
        else (if pv.1.1 = u.1 + r then 1 else 0)
      else
        let ku := u.1 - (m - r)
        if pv.2.1 = 0 then (if m ≤ ku ∧ pv.1.1 + r = ku then 1 else 0)
        else (if ku < m ∧ pv.1.1 = ku then -1 else 0)
    else if hsℓ : s = ℓ then
      if u.1 < n' + (m - r) then
        if pv.2.1 = 0 then (if pv.1.1 = u.1 then 1 else 0) else 0
      else
        let ku := u.1 - (n' + (m - r))
        if pv.2.1 = 0 then (if r ≤ ku ∧ pv.1.1 + r = ku then 1 else 0)
        else (if ku < n' + m ∧ pv.1.1 = ku then -1 else 0)
    else
      if pv.1.1 = u.1 then 1 else 0
  let tgtC : (∀ s : Fin k, Fin (tgtDims s)) → K := fun idx₁ =>
    ∑ idx₂ : ∀ s : Fin k, Fin (srcDims s), srcC idx₂ * ∏ s : Fin k, Mat s (idx₁ s) (idx₂ s)
  have htgt_res : MME.TensorObj.Restrict (coordTensor K tgtDims tgtC) (coordTensor K srcDims srcC) :=
    (coordTensor_restrict_iff tgtC srcC).mpr ⟨Mat, fun _ => rfl⟩
  -- Helper: evaluate `tgtC idx₁` by simplifying the sum over `idx₂`!
  -- For fixed `idx₁`, let `Sval := ∑ j ∈ S, (idx₁ j).1 < n'`.
  have hSval_lt : ∀ idx₁ : ∀ s : Fin k, Fin (tgtDims s),
      (∑ j ∈ S, (idx₁ j).1) < n' := by
    intro idx₁
    have hcard : 1 ≤ S.card := by
      dsimp only [S]
      rw [Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem (Finset.mem_univ ℓ),
        Finset.card_univ, Fintype.card_fin]; omega
    have hlt_each : ∀ j ∈ S, (idx₁ j).1 < L j := fun j hj => by
      have hj1 : j ≠ i := Finset.ne_of_mem_erase hj
      have hj2 : j ≠ ℓ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      have h := (idx₁ j).2; simp [tgtDims, hj1, hj2] at h; exact h
    obtain ⟨j0, hj0⟩ := Finset.card_pos.mp hcard
    calc (∑ j ∈ S, (idx₁ j).1)
        = (idx₁ j0).1 + ∑ j ∈ S.erase j0, (idx₁ j).1 := (Finset.add_sum_erase _ _ hj0).symm
      _ < L j0 + ∑ j ∈ S.erase j0, L j := by
        have h1 := hlt_each j0 hj0
        have h2 : (∑ j ∈ S.erase j0, (idx₁ j).1) ≤ ∑ j ∈ S.erase j0, L j :=
          Finset.sum_le_sum fun j hj => le_of_lt (hlt_each j (Finset.mem_of_mem_erase hj))
        omega
      _ = n' := Finset.add_sum_erase _ _ hj0
  -- Evaluate `tgtC idx₁` on `(b_i, b_ℓ) ∈ {(0, 0), (0, 1), (1, 1)}`!
  have hpe_i : pDims i = m := by simp [pDims, hiℓ, m]
  have hpe_ℓ : pDims ℓ = m + n' := by simp [pDims, hsum_L]
  have he_i : eDims i = 2 := by simp [eDims]
  have he_ℓ : eDims ℓ = 2 := by simp [eDims]
  -- Simplify `tgtC idx₁`: only `idx₂` with `(idx₂ s).1 = idx₁ s` for `s ∈ S`, `(idx₂ i).2 = (idx₂ ℓ).2 = b`,
  -- and `(idx₂ ℓ).1 = (idx₂ i).1 + Sval` can contribute!
  have htgt_eval : ∀ idx₁ : ∀ s : Fin k, Fin (tgtDims s),
      let Sval := ∑ j ∈ S, (idx₁ j).1
      let u := (idx₁ i).1
      let w := (idx₁ ℓ).1
      tgtC idx₁ =
        ∑ b : Fin 2, ∑ j : Fin m,
          if hlt : j.1 + Sval < m + n' then
            Mat i (idx₁ i) (finProdFinEquiv (⟨j.1, by rw [hpe_i]; exact j.2⟩, ⟨b.1, by rw [he_i]; exact b.2⟩)) *
            Mat ℓ (idx₁ ℓ) (finProdFinEquiv (⟨j.1 + Sval, by rw [hpe_ℓ]; exact hlt⟩, ⟨b.1, by rw [he_ℓ]; exact b.2⟩))
          else 0 := by
    intro idx₁ Sval u w
    dsimp only [tgtC]
    -- Reindex/subset the sum over `idx₂` to pairs `(b : Fin 2, j : Fin m)` with `j + Sval < m + n'`!
    let mkIdx (b : Fin 2) (j : Fin m) (hlt : j.1 + Sval < m + n') : ∀ s : Fin k, Fin (srcDims s) := fun s =>
      if hsi : s = i then
        finProdFinEquiv (⟨j.1, by rw [hsi, hpe_i]; exact j.2⟩, ⟨b.1, by rw [hsi, he_i]; exact b.2⟩)
      else if hsℓ : s = ℓ then
        finProdFinEquiv (⟨j.1 + Sval, by rw [hsℓ, hpe_ℓ]; exact hlt⟩, ⟨b.1, by rw [hsℓ, he_ℓ]; exact b.2⟩)
      else
        have hlt_s : (idx₁ s).1 < pDims s := by
          have := (idx₁ s).2; simp [tgtDims, pDims, hsi, hsℓ] at this ⊢; exact this
        have he1 : 0 < eDims s := by simp [eDims, hsi, hsℓ]
        finProdFinEquiv (⟨(idx₁ s).1, hlt_s⟩, ⟨0, he1⟩)
    let pairs := Finset.univ.filter fun p : Fin 2 × Fin m => p.2.1 + Sval < m + n'
    let toIdx (p : Fin 2 × Fin m) : ∀ s : Fin k, Fin (srcDims s) :=
      if h : p.2.1 + Sval < m + n' then mkIdx p.1 p.2 h else fun s =>
        have hpos : 0 < srcDims s := by
          have hp : 0 < pDims s := by
            dsimp only [pDims]; split_ifs with h1
            · rw [hsum_L]; omega
            · exact hL s h1
          have he : 0 < eDims s := by dsimp only [eDims]; split_ifs <;> omega
          exact Nat.mul_pos hp he
        ⟨0, hpos⟩
    have hzero_out : ∀ idx₂ : ∀ s : Fin k, Fin (srcDims s),
        idx₂ ∉ pairs.image toIdx → srcC idx₂ * ∏ s : Fin k, Mat s (idx₁ s) (idx₂ s) = 0 := by
      intro idx₂ hnot
      by_contra hnz
      have hsrc_nz := left_ne_zero_of_mul hnz
      have hmat_nz := right_ne_zero_of_mul hnz
      have hpC_nz := left_ne_zero_of_mul hsrc_nz
      have heC_nz := right_ne_zero_of_mul hsrc_nz
      have heq_b : (finProdFinEquiv.symm (idx₂ i)).2.1 = (finProdFinEquiv.symm (idx₂ ℓ)).2.1 := by
        dsimp only [eC] at heC_nz; by_contra h; exact heC_nz (if_neg h)
      have heq_sum : (finProdFinEquiv.symm (idx₂ ℓ)).1.1 =
          ∑ j ∈ Finset.univ.erase ℓ, (finProdFinEquiv.symm (idx₂ j)).1.1 := by
        dsimp only [pC] at hpC_nz; by_contra h; exact hpC_nz (if_neg h)
      have hS_eq : ∀ s ∈ S, (finProdFinEquiv.symm (idx₂ s)).1.1 = (idx₁ s).1 := fun s hs => by
        have hsi : s ≠ i := Finset.ne_of_mem_erase hs
        have hsℓ : s ≠ ℓ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs)
        have hms : Mat s (idx₁ s) (idx₂ s) ≠ 0 :=
          fun h0 => hmat_nz (Finset.prod_eq_zero (Finset.mem_univ s) h0)
        dsimp only [Mat] at hms
        rw [dif_neg hsi, dif_neg hsℓ] at hms
        by_contra h; exact hms (if_neg h)
      have hℓ_val : (finProdFinEquiv.symm (idx₂ ℓ)).1.1 = (finProdFinEquiv.symm (idx₂ i)).1.1 + Sval := by
        rw [heq_sum, ← Finset.add_sum_erase _ _ hi_mem]
        congr 1; exact Finset.sum_congr rfl fun s hs => hS_eq s hs
      let b0 : Fin 2 := ⟨(finProdFinEquiv.symm (idx₂ i)).2.1, by rw [← he_i]; exact (finProdFinEquiv.symm (idx₂ i)).2.2⟩
      let j0 : Fin m := ⟨(finProdFinEquiv.symm (idx₂ i)).1.1, by rw [← hpe_i]; exact (finProdFinEquiv.symm (idx₂ i)).1.2⟩
      have hlt0 : j0.1 + Sval < m + n' := by
        rw [← hℓ_val, ← hpe_ℓ]; exact (finProdFinEquiv.symm (idx₂ ℓ)).1.2
      apply hnot; rw [Finset.mem_image]
      refine ⟨(b0, j0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt0⟩, ?_⟩
      dsimp only [toIdx]; rw [dif_pos hlt0]
      funext s; apply finProdFinEquiv.symm.injective
      dsimp only [mkIdx]
      by_cases hsi : s = i
      · subst hsi; rw [dif_pos rfl, Equiv.symm_apply_apply]
      · by_cases hsℓ : s = ℓ
        · subst hsℓ; rw [dif_neg hsi, dif_pos rfl, Equiv.symm_apply_apply]
          exact Prod.ext (Fin.ext hℓ_val.symm) (Fin.ext heq_b)
        · rw [dif_neg hsi, dif_neg hsℓ, Equiv.symm_apply_apply]
          have hsS : s ∈ S := Finset.mem_erase.mpr ⟨hsi, Finset.mem_erase.mpr ⟨hsℓ, Finset.mem_univ s⟩⟩
          have he1 : eDims s = 1 := by simp [eDims, hsi, hsℓ]
          refine Prod.ext (Fin.ext (hS_eq s hsS).symm) (Fin.ext ?_)
          have := (finProdFinEquiv.symm (idx₂ s)).2.2; omega
    rw [← Finset.sum_subset (Finset.subset_univ (pairs.image toIdx)) (fun x _ hx => hzero_out x hx)]
    rw [Finset.sum_image (fun p1 hp1 p2 hp2 heq => by
      have h1 : p1.2.1 + Sval < m + n' := (Finset.mem_filter.mp hp1).2
      have h2 : p2.2.1 + Sval < m + n' := (Finset.mem_filter.mp hp2).2
      have hi_eq := congrArg (fun f => finProdFinEquiv.symm (f i)) heq
      dsimp only [toIdx, mkIdx] at hi_eq
      rw [dif_pos h1, dif_pos h2, dif_pos rfl, dif_pos rfl, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hi_eq
      exact Prod.ext (Fin.ext (congrArg (fun q => q.2.1) hi_eq)) (Fin.ext (congrArg (fun q => q.1.1) hi_eq)))]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : j.1 + Sval < m + n'
    · rw [if_pos hlt, dif_pos hlt]
      dsimp only [toIdx]; rw [dif_pos hlt]
      have hsrc1 : srcC (mkIdx b j hlt) = 1 := by
        dsimp only [srcC, pC, eC]
        have h1 : (finProdFinEquiv.symm (mkIdx b j hlt ℓ)).1.1 =
            ∑ s ∈ Finset.univ.erase ℓ, (finProdFinEquiv.symm (mkIdx b j hlt s)).1.1 := by
          rw [← Finset.add_sum_erase _ _ hi_mem]
          dsimp only [mkIdx, Sval, S]
          rw [dif_neg hiℓ.symm, dif_pos rfl, dif_pos rfl, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          dsimp only
          congr 1
          refine Finset.sum_congr rfl fun s hs => ?_
          have hsi : s ≠ i := Finset.ne_of_mem_erase hs
          have hsℓ : s ≠ ℓ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs)
          rw [dif_neg hsi, dif_neg hsℓ, Equiv.symm_apply_apply]
        have h2 : (finProdFinEquiv.symm (mkIdx b j hlt i)).2.1 =
            (finProdFinEquiv.symm (mkIdx b j hlt ℓ)).2.1 := by
          dsimp only [mkIdx]; rw [dif_pos rfl, dif_neg hiℓ.symm, dif_pos rfl,
            Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rw [if_pos h1, if_pos h2, mul_one]
      rw [hsrc1, one_mul]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hiℓ.symm, Finset.mem_univ ℓ⟩)]
      have hrest : (∏ s ∈ (Finset.univ.erase i).erase ℓ, Mat s (idx₁ s) (mkIdx b j hlt s)) = 1 :=
        Finset.prod_eq_one fun s hs => by
          have hsℓ : s ≠ ℓ := (Finset.mem_erase.mp hs).1
          have hsi : s ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
          dsimp only [Mat, mkIdx]
          rw [dif_neg hsi, dif_neg hsℓ, dif_neg hsi, dif_neg hsℓ, Equiv.symm_apply_apply, if_pos rfl]
      rw [hrest, mul_one]
      dsimp only [mkIdx]
      rw [dif_pos rfl, dif_neg hiℓ.symm, dif_pos rfl]
    · rw [if_neg hlt, dif_neg hlt]
  -- Evaluate `tgtC` on the 3 blocks `(0,0)`, `(0,1)`, `(1,1)`!
  have hblk00 : ∀ idx₁ : ∀ s : Fin k, Fin (tgtDims s),
      (idx₁ i).1 < m - r → (idx₁ ℓ).1 < n' + (m - r) →
      tgtC idx₁ = if (idx₁ ℓ).1 = (idx₁ i).1 + ∑ j ∈ S, (idx₁ j).1 then 1 else 0 := by
    intro idx₁ hui huℓ
    rw [htgt_eval idx₁]
    have hSlt := hSval_lt idx₁
    rw [Fin.sum_univ_two]
    have hb1 : (∑ j : Fin m, if hlt : j.1 + ∑ s ∈ S, (idx₁ s).1 < m + n' then
        Mat i (idx₁ i) (finProdFinEquiv (⟨j.1, by rw [hpe_i]; exact j.2⟩, ⟨(1 : Fin 2).1, by rw [he_i]; exact (1 : Fin 2).2⟩)) *
        Mat ℓ (idx₁ ℓ) (finProdFinEquiv (⟨j.1 + ∑ s ∈ S, (idx₁ s).1, by rw [hpe_ℓ]; exact hlt⟩, ⟨(1 : Fin 2).1, by rw [he_ℓ]; exact (1 : Fin 2).2⟩))
        else 0) = 0 := Finset.sum_eq_zero fun j _ => by
      split_ifs with hlt
      · dsimp only [Mat]; rw [dif_neg hiℓ.symm, dif_pos rfl, if_pos huℓ, Equiv.symm_apply_apply]; simp
      · rfl
    rw [hb1, add_zero]
    rw [Finset.sum_eq_single (⟨(idx₁ i).1, by omega⟩ : Fin m)]
    · have hlt : (idx₁ i).1 + ∑ s ∈ S, (idx₁ s).1 < m + n' := by omega
      rw [dif_pos hlt]
      simp only [Mat, dif_neg hiℓ.symm, if_pos hui, if_pos huℓ, Equiv.symm_apply_apply,
        Fin.val_mk, Fin.val_zero, ↓reduceDIte, ↓reduceIte, one_mul]
      exact if_congr eq_comm rfl rfl
    · intro j _ hj
      split_ifs with hlt
      · simp only [Mat, if_pos hui, Equiv.symm_apply_apply, Fin.val_mk, Fin.val_zero, ↓reduceDIte, ↓reduceIte]
        have hne : j.1 ≠ (idx₁ i).1 := fun h => hj (Fin.ext h)
        rw [if_neg hne, zero_mul]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hblk01 : ∀ idx₁ : ∀ s : Fin k, Fin (tgtDims s),
      (idx₁ i).1 < m - r → n' + (m - r) ≤ (idx₁ ℓ).1 → tgtC idx₁ = 0 := by
    intro idx₁ hui huℓ
    rw [htgt_eval idx₁]
    have hSlt := hSval_lt idx₁
    rw [Fin.sum_univ_two]
    have hb0 : (∑ j : Fin m, if hlt : j.1 + ∑ s ∈ S, (idx₁ s).1 < m + n' then
        Mat i (idx₁ i) (finProdFinEquiv (⟨j.1, by rw [hpe_i]; exact j.2⟩, ⟨(0 : Fin 2).1, by rw [he_i]; exact (0 : Fin 2).2⟩)) *
        Mat ℓ (idx₁ ℓ) (finProdFinEquiv (⟨j.1 + ∑ s ∈ S, (idx₁ s).1, by rw [hpe_ℓ]; exact hlt⟩, ⟨(0 : Fin 2).1, by rw [he_ℓ]; exact (0 : Fin 2).2⟩))
        else 0) = if (idx₁ i).1 + ∑ s ∈ S, (idx₁ s).1 + r = (idx₁ ℓ).1 - (n' + (m - r)) then 1 else 0 := by
      rw [Finset.sum_eq_single (⟨(idx₁ i).1, by omega⟩ : Fin m)]
      · have hlt : (idx₁ i).1 + ∑ s ∈ S, (idx₁ s).1 < m + n' := by omega
        rw [dif_pos hlt]
        simp only [Mat, dif_neg hiℓ.symm, if_pos hui, if_neg (show ¬(idx₁ ℓ).1 < n' + (m - r) by omega),
          Equiv.symm_apply_apply, Fin.val_mk, Fin.val_zero, ↓reduceDIte, ↓reduceIte, one_mul]
        exact if_congr ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩ rfl rfl
      · intro j _ hj
        split_ifs with hlt
        · simp only [Mat, if_pos hui, Equiv.symm_apply_apply, Fin.val_mk, Fin.val_zero, ↓reduceDIte, ↓reduceIte]
          have hne : j.1 ≠ (idx₁ i).1 := fun h => hj (Fin.ext h)
          rw [if_neg hne, zero_mul]
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    have hb1 : (∑ j : Fin m, if hlt : j.1 + ∑ s ∈ S, (idx₁ s).1 < m + n' then
        Mat i (idx₁ i) (finProdFinEquiv (⟨j.1, by rw [hpe_i]; exact j.2⟩, ⟨(1 : Fin 2).1, by rw [he_i]; exact (1 : Fin 2).2⟩)) *
        Mat ℓ (idx₁ ℓ) (finProdFinEquiv (⟨j.1 + ∑ s ∈ S, (idx₁ s).1, by rw [hpe_ℓ]; exact hlt⟩, ⟨(1 : Fin 2).1, by rw [he_ℓ]; exact (1 : Fin 2).2⟩))
        else 0) = if (idx₁ i).1 + ∑ s ∈ S, (idx₁ s).1 + r = (idx₁ ℓ).1 - (n' + (m - r)) then -1 else 0 := by
      rw [Finset.sum_eq_single (⟨(idx₁ i).1 + r, by omega⟩ : Fin m)]
      · have hlt : (idx₁ i).1 + r + ∑ s ∈ S, (idx₁ s).1 < m + n' := by omega
        rw [dif_pos hlt]
        simp only [Mat, dif_neg hiℓ.symm, if_pos hui, if_neg (show ¬(idx₁ ℓ).1 < n' + (m - r) by omega),
          Equiv.symm_apply_apply, Fin.val_mk, Fin.val_one, one_ne_zero, ↓reduceDIte, ↓reduceIte, one_mul]
        exact if_congr ⟨fun h => by omega, fun h => ⟨by omega, by omega⟩⟩ rfl rfl
      · intro j _ hj
        split_ifs with hlt
        · simp only [Mat, if_pos hui, Equiv.symm_apply_apply, Fin.val_mk, Fin.val_one, one_ne_zero,
            ↓reduceDIte, ↓reduceIte]
          have hne : j.1 ≠ (idx₁ i).1 + r := fun h => hj (Fin.ext h)
          rw [if_neg hne, zero_mul]
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hb0, hb1]; split_ifs <;> ring
  have hblk11 : ∀ idx₁ : ∀ s : Fin k, Fin (tgtDims s),
      m - r ≤ (idx₁ i).1 → n' + (m - r) ≤ (idx₁ ℓ).1 →
      tgtC idx₁ = if (idx₁ ℓ).1 - (n' + (m - r)) = ((idx₁ i).1 - (m - r)) + ∑ j ∈ S, (idx₁ j).1 then 1 else 0 := by
    intro idx₁ hui huℓ
    rw [htgt_eval idx₁]
    have hSlt := hSval_lt idx₁
    set ku := (idx₁ i).1 - (m - r)
    set kw := (idx₁ ℓ).1 - (n' + (m - r))
    have hku_lt : ku < m + r := by
      have := (idx₁ i).2; simp [tgtDims] at this; omega
    rw [Fin.sum_univ_two]
    by_cases hkum : ku < m
    · -- Only `b = 1` with `j = ku` contributes (`(-1)*(-1) = 1`)!
      have hb0 : (∑ j : Fin m, if hlt : j.1 + ∑ s ∈ S, (idx₁ s).1 < m + n' then
          Mat i (idx₁ i) (finProdFinEquiv (⟨j.1, by rw [hpe_i]; exact j.2⟩, ⟨(0 : Fin 2).1, by rw [he_i]; exact (0 : Fin 2).2⟩)) *
          Mat ℓ (idx₁ ℓ) (finProdFinEquiv (⟨j.1 + ∑ s ∈ S, (idx₁ s).1, by rw [hpe_ℓ]; exact hlt⟩, ⟨(0 : Fin 2).1, by rw [he_ℓ]; exact (0 : Fin 2).2⟩))
          else 0) = 0 := Finset.sum_eq_zero fun j _ => by
        split_ifs with hlt
        · simp only [Mat, if_neg (show ¬(idx₁ i).1 < m - r by omega),
            Equiv.symm_apply_apply, Fin.val_mk, Fin.val_zero, ↓reduceDIte, ↓reduceIte]
          have : ¬(m ≤ ku ∧ j.1 + r = ku) := fun h => by omega
          rw [if_neg this, zero_mul]
        · rfl
      rw [hb0, zero_add]
      rw [Finset.sum_eq_single (⟨ku, hkum⟩ : Fin m)]
      · have hlt : ku + ∑ s ∈ S, (idx₁ s).1 < m + n' := by omega
        rw [dif_pos hlt]
        simp only [Mat, dif_neg hiℓ.symm, if_neg (show ¬(idx₁ i).1 < m - r by omega),
          if_neg (show ¬(idx₁ ℓ).1 < n' + (m - r) by omega), Equiv.symm_apply_apply,
          Fin.val_mk, Fin.val_one, one_ne_zero, ↓reduceDIte, ↓reduceIte]
        rw [if_pos ⟨hkum, rfl⟩]
        by_cases heq : kw = ku + ∑ s ∈ S, (idx₁ s).1
        · rw [if_pos ⟨by omega, heq.symm⟩, if_pos heq]; ring
        · rw [if_neg (fun h => heq h.2.symm), if_neg heq]; ring
      · intro j _ hj
        split_ifs with hlt
        · simp only [Mat, if_neg (show ¬(idx₁ i).1 < m - r by omega),
            Equiv.symm_apply_apply, Fin.val_mk, Fin.val_one, one_ne_zero, ↓reduceDIte, ↓reduceIte]
          have hne : ¬(ku < m ∧ j.1 = ku) := fun h => hj (Fin.ext h.2)
          rw [if_neg hne, zero_mul]
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · -- Only `b = 0` with `j = ku - r` contributes (`1*1 = 1`)!
      have hb1 : (∑ j : Fin m, if hlt : j.1 + ∑ s ∈ S, (idx₁ s).1 < m + n' then
          Mat i (idx₁ i) (finProdFinEquiv (⟨j.1, by rw [hpe_i]; exact j.2⟩, ⟨(1 : Fin 2).1, by rw [he_i]; exact (1 : Fin 2).2⟩)) *
          Mat ℓ (idx₁ ℓ) (finProdFinEquiv (⟨j.1 + ∑ s ∈ S, (idx₁ s).1, by rw [hpe_ℓ]; exact hlt⟩, ⟨(1 : Fin 2).1, by rw [he_ℓ]; exact (1 : Fin 2).2⟩))
          else 0) = 0 := Finset.sum_eq_zero fun j _ => by
        split_ifs with hlt
        · simp only [Mat, if_neg (show ¬(idx₁ i).1 < m - r by omega),
            Equiv.symm_apply_apply, Fin.val_mk, Fin.val_one, one_ne_zero, ↓reduceDIte, ↓reduceIte]
          have : ¬(ku < m ∧ j.1 = ku) := fun h => hkum h.1
          rw [if_neg this, zero_mul]
        · rfl
      rw [hb1, add_zero]
      rw [Finset.sum_eq_single (⟨ku - r, by omega⟩ : Fin m)]
      · have hlt : (ku - r) + ∑ s ∈ S, (idx₁ s).1 < m + n' := by omega
        rw [dif_pos hlt]
        simp only [Mat, dif_neg hiℓ.symm, if_neg (show ¬(idx₁ i).1 < m - r by omega),
          if_neg (show ¬(idx₁ ℓ).1 < n' + (m - r) by omega), Equiv.symm_apply_apply,
          Fin.val_mk, Fin.val_zero, ↓reduceDIte, ↓reduceIte]
        rw [if_pos ⟨by omega, by omega⟩, one_mul]
        exact if_congr ⟨fun h => by omega, fun h => ⟨by omega, by omega⟩⟩ rfl rfl
      · intro j _ hj
        split_ifs with hlt
        · simp only [Mat, if_neg (show ¬(idx₁ i).1 < m - r by omega),
            Equiv.symm_apply_apply, Fin.val_mk, Fin.val_zero, ↓reduceDIte, ↓reduceIte]
          have hne : ¬(m ≤ ku ∧ j.1 + r = ku) := fun h => hj (Fin.ext (by dsimp only; omega))
          rw [if_neg hne, zero_mul]
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
  -- Apply `filtration_split_coord` with `m = 2`!
  let fineY : Fin (tgtDims i) → Fin 2 := fun u => if u.1 < m - r then 0 else 1
  let fineZ : Fin (tgtDims ℓ) → Fin 2 := fun w => if w.1 < n' + (m - r) then 0 else 1
  let coarseY : Fin (tgtDims i) → ℕ := fun u => (fineY u).1
  let coarseZ : Fin (tgtDims ℓ) → ℕ := fun w => (fineZ w).1
  have hfilt : ∀ idx, tgtC idx ≠ 0 → coarseZ (idx ℓ) ≤ coarseY (idx i) := by
    intro idx hnz
    dsimp only [coarseY, coarseZ, fineY, fineZ]
    by_cases h1 : (idx i).1 < m - r
    · by_cases h2 : (idx ℓ).1 < n' + (m - r)
      · simp [h1, h2]
      · exfalso; exact hnz (hblk01 idx h1 (by omega))
    · simp only [if_neg h1]; split_ifs <;> decide
  have hdiag : ∀ idx, tgtC idx ≠ 0 → coarseZ (idx ℓ) = coarseY (idx i) → fineY (idx i) = fineZ (idx ℓ) :=
    fun idx _ heq => Fin.ext heq.symm
  let c_b (b : Fin 2) : (∀ s : Fin k, Fin (tgtDims s)) → K := fun idx =>
    if coarseZ (idx ℓ) = coarseY (idx i) ∧ fineY (idx i) = b ∧ fineZ (idx ℓ) = b then tgtC idx else 0
  -- Restrict `polyMulKObj K ℓ (update L i (m - r))` to `c_b 0` and `update L i (m + r)` to `c_b 1`!
  have hres0 : MME.TensorObj.Restrict (polyMulKObj K ℓ (Function.update L i (m - r)))
      (coordTensor K tgtDims (c_b 0)) := by
    have hL0 : ∀ j : Fin k, j ≠ ℓ → 0 < Function.update L i (m - r) j := fun j hj => by
      by_cases hji : j = i
      · subst hji; simp [m]; omega
      · rw [Function.update_of_ne hji]; exact hL j hj
    rw [polyMulKObj_eq_coordTensor (by omega) ℓ _ hL0, coordTensor_restrict_iff]
    refine ⟨fun s a b => if a.1 = b.1 then 1 else 0, fun idx₁ => ?_⟩
    let embed : ∀ s : Fin k, Fin (tgtDims s) := fun s =>
      if hsi : s = i then ⟨(idx₁ s).1, by
        have := (idx₁ s).2; simp [tgtDims, hsi, hiℓ] at this ⊢; omega⟩
      else if hsℓ : s = ℓ then ⟨(idx₁ s).1, by
        have := (idx₁ s).2; simp [tgtDims, hsℓ, hiℓ.symm, hsum_upd] at this ⊢; omega⟩
      else ⟨(idx₁ s).1, by
        have := (idx₁ s).2; simp [tgtDims, hsi, hsℓ] at this ⊢; exact this⟩
    rw [Finset.sum_eq_single embed]
    · have hprod1 : (∏ s : Fin k, if (idx₁ s).1 = (embed s).1 then (1 : K) else 0) = 1 :=
        Finset.prod_eq_one fun s _ => by
          dsimp only [embed]; by_cases hsi : s = i
          · simp [hsi]
          · by_cases hsℓ : s = ℓ
            · subst hsℓ; simp [hsi]
            · simp [hsi, hsℓ]
      rw [hprod1, mul_one]
      have hui : (embed i).1 < m - r := by
        dsimp only [embed]; rw [dif_pos rfl]; have := (idx₁ i).2; simp [hiℓ] at this; exact this
      have huℓ : (embed ℓ).1 < n' + (m - r) := by
        dsimp only [embed]; rw [dif_neg hiℓ.symm, dif_pos rfl]; dsimp only
        have := (idx₁ ℓ).2; simp [hsum_upd] at this; omega
      have hc0 : c_b 0 embed = tgtC embed := by
        dsimp only [c_b, coarseY, coarseZ, fineY, fineZ]; rw [if_pos ⟨by simp [hui, huℓ], by simp [hui], by simp [huℓ]⟩]
      rw [hc0, hblk00 embed hui huℓ]
      have hsum_eq : (∑ j ∈ Finset.univ.erase ℓ, (idx₁ j).1) = (embed i).1 + ∑ j ∈ S, (embed j).1 := by
        rw [← Finset.add_sum_erase _ _ hi_mem]
        congr 1
        · dsimp only [embed]; rw [dif_pos rfl]
        · refine Finset.sum_congr rfl fun s hs => ?_
          dsimp only [embed]; rw [dif_neg (Finset.ne_of_mem_erase hs),
            dif_neg (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs))]
      have hℓ_eq : (embed ℓ).1 = (idx₁ ℓ).1 := by dsimp only [embed]; rw [dif_neg hiℓ.symm, dif_pos rfl]
      rw [hℓ_eq, hsum_eq]
    · intro idx₂ _ hne
      have hex : ∃ s, idx₂ s ≠ embed s := by by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨s₀, hs₀⟩ := hex
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s₀) ?_)
      dsimp only; rw [if_neg]; intro h; apply hs₀; apply Fin.ext
      dsimp only [embed]; split_ifs <;> exact h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have hres1 : MME.TensorObj.Restrict (polyMulKObj K ℓ (Function.update L i (m + r)))
      (coordTensor K tgtDims (c_b 1)) := by
    have hL1 : ∀ j : Fin k, j ≠ ℓ → 0 < Function.update L i (m + r) j := fun j hj => by
      by_cases hji : j = i
      · subst hji; simp [m]; omega
      · rw [Function.update_of_ne hji]; exact hL j hj
    rw [polyMulKObj_eq_coordTensor (by omega) ℓ _ hL1, coordTensor_restrict_iff]
    refine ⟨fun s a b =>
      if s = i then (if a.1 + (m - r) = b.1 then 1 else 0)
      else if s = ℓ then (if a.1 + (n' + (m - r)) = b.1 then 1 else 0)
      else (if a.1 = b.1 then 1 else 0), fun idx₁ => ?_⟩
    let embed : ∀ s : Fin k, Fin (tgtDims s) := fun s =>
      if hsi : s = i then ⟨(idx₁ s).1 + (m - r), by
        have := (idx₁ s).2; simp [tgtDims, hsi, hiℓ] at this ⊢; omega⟩
      else if hsℓ : s = ℓ then ⟨(idx₁ s).1 + (n' + (m - r)), by
        have := (idx₁ s).2; simp [tgtDims, hsℓ, hiℓ.symm, hsum_upd] at this ⊢; omega⟩
      else ⟨(idx₁ s).1, by
        have := (idx₁ s).2; simp [tgtDims, hsi, hsℓ] at this ⊢; exact this⟩
    rw [Finset.sum_eq_single embed]
    · have hprod1 : (∏ s : Fin k,
          (if s = i then (if (idx₁ s).1 + (m - r) = (embed s).1 then (1 : K) else 0)
           else if s = ℓ then (if (idx₁ s).1 + (n' + (m - r)) = (embed s).1 then 1 else 0)
           else (if (idx₁ s).1 = (embed s).1 then 1 else 0))) = 1 :=
        Finset.prod_eq_one fun s _ => by
          by_cases hsi : s = i
          · subst hsi; simp [embed]
          · by_cases hsℓ : s = ℓ
            · subst hsℓ; simp [embed, hsi]
            · simp [embed, hsi, hsℓ]
      rw [hprod1, mul_one]
      have hui : m - r ≤ (embed i).1 := by dsimp only [embed]; rw [dif_pos rfl]; dsimp only; omega
      have huℓ : n' + (m - r) ≤ (embed ℓ).1 := by
        dsimp only [embed]; rw [dif_neg hiℓ.symm, dif_pos rfl]; dsimp only; omega
      have hc1 : c_b 1 embed = tgtC embed := by
        dsimp only [c_b, coarseY, coarseZ, fineY, fineZ]
        rw [if_pos ⟨by simp [show ¬(embed i).1 < m - r by omega, show ¬(embed ℓ).1 < n' + (m - r) by omega],
          by simp [show ¬(embed i).1 < m - r by omega], by simp [show ¬(embed ℓ).1 < n' + (m - r) by omega]⟩]
      rw [hc1, hblk11 embed hui huℓ]
      have hsum_eq : (∑ j ∈ Finset.univ.erase ℓ, (idx₁ j).1) = ((embed i).1 - (m - r)) + ∑ j ∈ S, (embed j).1 := by
        rw [← Finset.add_sum_erase _ _ hi_mem]
        congr 1
        · dsimp only [embed]; rw [dif_pos rfl]; simp
        · refine Finset.sum_congr rfl fun s hs => ?_
          dsimp only [embed]; rw [dif_neg (Finset.ne_of_mem_erase hs),
            dif_neg (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs))]
      have hℓ_eq : (embed ℓ).1 - (n' + (m - r)) = (idx₁ ℓ).1 := by
        dsimp only [embed]; rw [dif_neg hiℓ.symm, dif_pos rfl]; simp
      rw [hℓ_eq, hsum_eq]
    · intro idx₂ _ hne
      have hex : ∃ s, idx₂ s ≠ embed s := by by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨s₀, hs₀⟩ := hex
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s₀) ?_)
      dsimp only
      by_cases hsi : s₀ = i
      · subst hsi; rw [if_pos rfl, if_neg]
        intro h; apply hs₀; apply Fin.ext; dsimp only [embed]; rw [dif_pos rfl]; exact h.symm
      · by_cases hsℓ : s₀ = ℓ
        · subst hsℓ; rw [if_neg hsi, if_pos rfl, if_neg]
          intro h; apply hs₀; apply Fin.ext; dsimp only [embed]; rw [dif_neg hsi, dif_pos rfl]; exact h.symm
        · rw [if_neg hsi, if_neg hsℓ, if_neg]
          intro h; apply hs₀; apply Fin.ext; dsimp only [embed]; rw [dif_neg hsi, dif_neg hsℓ]; exact h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have hM0_ne : (polyMulKObj K ℓ (Function.update L i (m - r))).t ≠ 0 :=
    polyMulKObj_ne_zero (by omega) ℓ _ fun j hj => by
      by_cases hji : j = i
      · subst hji; simp [m]; omega
      · rw [Function.update_of_ne hji]; exact hL j hj
  have hM1_ne : (polyMulKObj K ℓ (Function.update L i (m + r))).t ≠ 0 :=
    polyMulKObj_ne_zero (by omega) ℓ _ fun j hj => by
      by_cases hji : j = i
      · subst hji; simp [m]; omega
      · rw [Function.update_of_ne hji]; exact hL j hj
  have hcb_ne : ∀ b : Fin 2, (coordTensor K tgtDims (c_b b)).t ≠ 0 := by
    intro b
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases hfin2 b with rfl | rfl
    · intro h0; obtain ⟨f, hf⟩ := hres0; rw [h0, map_zero] at hf; exact hM0_ne hf.symm
    · intro h0; obtain ⟨f, hf⟩ := hres1; rw [h0, map_zero] at hf; exact hM1_ne hf.symm
  have htgt_ne : (coordTensor K tgtDims tgtC).t ≠ 0 := by
    obtain ⟨idx, hidx⟩ := (coordTensor_t_ne_zero_iff (c_b 0)).mp (hcb_ne 0)
    rw [coordTensor_t_ne_zero_iff]; refine ⟨idx, ?_⟩
    dsimp only [c_b] at hidx
    split_ifs at hidx
    · exact hidx
    · exact absurd rfl hidx
  have hsplit := filtration_split_coord hk (some H) i ℓ hiℓ hd tgtDims tgtC htgt_ne 2 (by omega)
    coarseY coarseZ fineY fineZ hfilt hdiag hcb_ne
  rw [Fin.sum_univ_two] at hsplit
  have hle0 : Price.eval (some H) (polyMulKObj K ℓ (Function.update L i (m - r))) ≤
      Price.eval (some H) (coordTensor K tgtDims (c_b 0)) := pb_eval_mono (some H) hres0 hM0_ne
  have hle1 : Price.eval (some H) (polyMulKObj K ℓ (Function.update L i (m + r))) ≤
      Price.eval (some H) (coordTensor K tgtDims (c_b 1)) := pb_eval_mono (some H) hres1 hM1_ne
  have hle_src : Price.eval (some H) (coordTensor K tgtDims tgtC) ≤
      Price.eval (some H) (polyMulKObj K ℓ L) + Price.dist (some H) i ℓ * Real.log 2 := by
    have h1 := pb_eval_mono (some H) (htgt_res.trans hsrc_iso.2) htgt_ne
    rw [pb_eval_kron (some H) (polyMulKObj_ne_zero (by omega) ℓ L hL) (edgeObj_ne_zero hiℓ (by omega))] at h1
    have hedge : Price.eval (some H) (edgeObj K k i ℓ 2) = Price.dist (some H) i ℓ * Real.log 2 := by
      unfold Price.dist; field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    rw [hedge] at h1; exact h1
  have hexp_src : Real.exp (Price.eval (some H) (coordTensor K tgtDims tgtC) / Price.dist (some H) i ℓ) ≤
      2 * Real.exp (Price.eval (some H) (polyMulKObj K ℓ L) / Price.dist (some H) i ℓ) := by
    have hdiv : Price.eval (some H) (coordTensor K tgtDims tgtC) / Price.dist (some H) i ℓ ≤
        Price.eval (some H) (polyMulKObj K ℓ L) / Price.dist (some H) i ℓ + Real.log 2 := by
      have := div_le_div_of_nonneg_right hle_src (le_of_lt hd)
      have heq : (Price.eval (some H) (polyMulKObj K ℓ L) + Price.dist (some H) i ℓ * Real.log 2) /
          Price.dist (some H) i ℓ =
          Price.eval (some H) (polyMulKObj K ℓ L) / Price.dist (some H) i ℓ + Real.log 2 := by
        field_simp [ne_of_gt hd]
      linarith
    calc Real.exp (Price.eval (some H) (coordTensor K tgtDims tgtC) / Price.dist (some H) i ℓ)
        ≤ Real.exp (Price.eval (some H) (polyMulKObj K ℓ L) / Price.dist (some H) i ℓ + Real.log 2) :=
          Real.exp_le_exp.mpr hdiv
      _ = Real.exp (Price.eval (some H) (polyMulKObj K ℓ L) / Price.dist (some H) i ℓ) * Real.exp (Real.log 2) :=
          Real.exp_add _ _
      _ = 2 * Real.exp (Price.eval (some H) (polyMulKObj K ℓ L) / Price.dist (some H) i ℓ) := by
          rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring
  calc Real.exp (Price.eval (some H) (polyMulKObj K ℓ (Function.update L i (m - r))) / Price.dist (some H) i ℓ) +
        Real.exp (Price.eval (some H) (polyMulKObj K ℓ (Function.update L i (m + r))) / Price.dist (some H) i ℓ)
      ≤ Real.exp (Price.eval (some H) (coordTensor K tgtDims (c_b 0)) / Price.dist (some H) i ℓ) +
        Real.exp (Price.eval (some H) (coordTensor K tgtDims (c_b 1)) / Price.dist (some H) i ℓ) :=
        add_le_add (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hle0 (le_of_lt hd)))
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hle1 (le_of_lt hd)))
    _ ≤ Real.exp (Price.eval (some H) (coordTensor K tgtDims tgtC) / Price.dist (some H) i ℓ) := hsplit
    _ ≤ 2 * Real.exp (Price.eval (some H) (polyMulKObj K ℓ L) / Price.dist (some H) i ℓ) := hexp_src

private lemma polyMulKObj_three_block_bound {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (i ℓ : Fin k) (hiℓ : i ≠ ℓ)
    (hd : 0 < Price.dist (some H) i ℓ) (L : Fin k → ℕ)
    (hL : ∀ j : Fin k, j ≠ ℓ → 0 < L j) {m : ℕ} (hm : 0 < m) :
    let n' := ∑ j ∈ (Finset.univ.erase ℓ).erase i, L j
    2 * Real.exp (Price.eval (some H) (polyMulKObj K ℓ (Function.update L i m)) /
          Price.dist (some H) i ℓ) +
      Real.exp (Price.eval (some H) (polyMulKObj K i (Function.update L ℓ m)) /
          Price.dist (some H) i ℓ) ≤
      Real.exp (Price.eval (some H) (polyMulKObj K ℓ (Function.update L i (3 * m + n'))) /
          Price.dist (some H) i ℓ) := by
  intro n'
  let S : Finset (Fin k) := (Finset.univ.erase ℓ).erase i
  have hi_mem : i ∈ Finset.univ.erase ℓ := Finset.mem_erase.mpr ⟨hiℓ, Finset.mem_univ i⟩
  have hℓ_mem : ℓ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hiℓ.symm, Finset.mem_univ ℓ⟩
  have hS_sym : (Finset.univ.erase i).erase ℓ = S := by
    ext j; simp [S, and_comm]
  have hS_card : 1 ≤ S.card := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem (Finset.mem_univ ℓ),
      Finset.card_univ, Fintype.card_fin]; omega
  have hsum_upd_ℓ : ∀ m' : ℕ, (∑ j ∈ Finset.univ.erase ℓ, Function.update L i m' j) = m' + n' := by
    intro m'
    rw [← Finset.add_sum_erase _ _ hi_mem, Function.update_self]
    congr 1; exact Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  have hsum_upd_i : (∑ j ∈ Finset.univ.erase i, Function.update L ℓ m j) = m + n' := by
    rw [← Finset.add_sum_erase _ _ hℓ_mem, Function.update_self, hS_sym]
    congr 1; exact Finset.sum_congr rfl fun j hj =>
      Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) _ _
  let L3 := Function.update L i (3 * m + n')
  have hL3 : ∀ j : Fin k, j ≠ ℓ → 0 < L3 j := fun j hj => by
    by_cases hji : j = i
    · subst hji; simp [L3]; omega
    · simp [L3, Function.update_of_ne hji, hL j hj]
  let dims : Fin k → ℕ := fun s => if s = ℓ then ∑ j ∈ Finset.univ.erase ℓ, L3 j else L3 s
  let c : (∀ s : Fin k, Fin (dims s)) → K := fun idx =>
    if (idx ℓ).1 = ∑ j ∈ Finset.univ.erase ℓ, (idx j).1 then 1 else 0
  have hM3_eq : polyMulKObj K ℓ L3 = coordTensor K dims c :=
    polyMulKObj_eq_coordTensor (by omega) ℓ L3 hL3
  have hM3_ne : (coordTensor K dims c).t ≠ 0 := by
    rw [← hM3_eq]; exact polyMulKObj_ne_zero (by omega) ℓ L3 hL3
  have hdim_i : dims i = 3 * m + n' := by simp [dims, hiℓ, L3]
  have hdim_ℓ : dims ℓ = (3 * m + n') + n' := by simp [dims, L3, hsum_upd_ℓ]
  have hSval_lt : ∀ idx : ∀ s : Fin k, Fin (dims s), (∑ j ∈ S, (idx j).1) < n' := by
    intro idx
    have hlt_each : ∀ j ∈ S, (idx j).1 < L j := fun j hj => by
      have hj1 : j ≠ i := Finset.ne_of_mem_erase hj
      have hj2 : j ≠ ℓ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      have h := (idx j).2; simp [dims, L3, hj1, hj2] at h; exact h
    obtain ⟨j0, hj0⟩ := Finset.card_pos.mp hS_card
    calc (∑ j ∈ S, (idx j).1)
        = (idx j0).1 + ∑ j ∈ S.erase j0, (idx j).1 := (Finset.add_sum_erase _ _ hj0).symm
      _ < L j0 + ∑ j ∈ S.erase j0, L j := by
        have h1 := hlt_each j0 hj0
        have h2 : (∑ j ∈ S.erase j0, (idx j).1) ≤ ∑ j ∈ S.erase j0, L j :=
          Finset.sum_le_sum fun j hj => le_of_lt (hlt_each j (Finset.mem_of_mem_erase hj))
        omega
      _ = n' := Finset.add_sum_erase _ _ hj0
  let fineY : Fin (dims i) → Fin 3 := fun u =>
    if u.1 < m then 0 else if u.1 < 2 * m + n' then 1 else 2
  let fineZ : Fin (dims ℓ) → Fin 3 := fun w =>
    if w.1 < m + n' then 0 else if w.1 < 2 * m + n' then 1 else 2
  let coarseY : Fin (dims i) → ℕ := fun u => if fineY u = 1 then 1 else 0
  let coarseZ : Fin (dims ℓ) → ℕ := fun w => if fineZ w = 1 then 1 else 0
  have hsum_idx : ∀ idx : ∀ s : Fin k, Fin (dims s),
      (∑ j ∈ Finset.univ.erase ℓ, (idx j).1) = (idx i).1 + ∑ j ∈ S, (idx j).1 :=
    fun idx => (Finset.add_sum_erase _ _ hi_mem).symm
  have hfilt : ∀ idx, c idx ≠ 0 → coarseZ (idx ℓ) ≤ coarseY (idx i) := by
    intro idx hnz
    have heq : (idx ℓ).1 = (idx i).1 + ∑ j ∈ S, (idx j).1 := by
      dsimp only [c] at hnz; rw [hsum_idx] at hnz; by_contra h; exact hnz (if_neg h)
    have hSlt := hSval_lt idx
    dsimp only [coarseY, coarseZ, fineY, fineZ]
    by_cases h1 : (idx i).1 < m
    · have hw : (idx ℓ).1 < m + n' := by omega
      simp [h1, hw]
    · by_cases h2 : (idx i).1 < 2 * m + n'
      · simp only [if_neg h1, if_pos h2, ↓reduceIte]; split_ifs <;> omega
      · have hw : ¬(idx ℓ).1 < 2 * m + n' := by omega
        have hw0 : ¬(idx ℓ).1 < m + n' := by omega
        simp [h1, h2, hw, hw0]
  have hdiag : ∀ idx, c idx ≠ 0 → coarseZ (idx ℓ) = coarseY (idx i) → fineY (idx i) = fineZ (idx ℓ) := by
    intro idx hnz hce
    have heq : (idx ℓ).1 = (idx i).1 + ∑ j ∈ S, (idx j).1 := by
      dsimp only [c] at hnz; rw [hsum_idx] at hnz; by_contra h; exact hnz (if_neg h)
    have hSlt := hSval_lt idx
    dsimp only [coarseY, coarseZ, fineY, fineZ] at hce ⊢
    by_cases h1 : (idx i).1 < m
    · have hw : (idx ℓ).1 < m + n' := by omega
      simp [h1, hw]
    · by_cases h2 : (idx i).1 < 2 * m + n'
      · simp only [if_neg h1, if_pos h2, ↓reduceIte] at hce ⊢
        by_cases hw1 : (idx ℓ).1 < m + n'
        · simp [hw1] at hce
        · by_cases hw2 : (idx ℓ).1 < 2 * m + n'
          · simp [hw1, hw2]
          · simp [hw1, hw2] at hce
      · have hw1 : ¬(idx ℓ).1 < m + n' := by omega
        have hw2 : ¬(idx ℓ).1 < 2 * m + n' := by omega
        simp [h1, h2, hw1, hw2]
  let c_b (b : Fin 3) : (∀ s : Fin k, Fin (dims s)) → K := fun idx =>
    if coarseZ (idx ℓ) = coarseY (idx i) ∧ fineY (idx i) = b ∧ fineZ (idx ℓ) = b then c idx else 0
  have hLm_ℓ : ∀ j : Fin k, j ≠ ℓ → 0 < Function.update L i m j := fun j hj => by
    by_cases hji : j = i
    · subst hji; simpa using hm
    · rw [Function.update_of_ne hji]; exact hL j hj
  have hLm_i : ∀ j : Fin k, j ≠ i → 0 < Function.update L ℓ m j := fun j hj => by
    by_cases hjℓ : j = ℓ
    · subst hjℓ; simpa using hm
    · rw [Function.update_of_ne hjℓ]; exact hL j hjℓ
  -- Block 0 restricts `M_ℓ(update L i m)`
  have hres0 : MME.TensorObj.Restrict (polyMulKObj K ℓ (Function.update L i m))
      (coordTensor K dims (c_b 0)) := by
    rw [polyMulKObj_eq_coordTensor (by omega) ℓ _ hLm_ℓ, coordTensor_restrict_iff]
    refine ⟨fun s a b => if a.1 = b.1 then 1 else 0, fun idx₁ => ?_⟩
    let embed : ∀ s : Fin k, Fin (dims s) := fun s =>
      if hsi : s = i then ⟨(idx₁ s).1, by
        have := (idx₁ s).2; simp [hsi, hdim_i, hiℓ] at this ⊢; omega⟩
      else if hsℓ : s = ℓ then ⟨(idx₁ s).1, by
        have := (idx₁ s).2; simp [hsℓ, hdim_ℓ, hsum_upd_ℓ] at this ⊢; omega⟩
      else ⟨(idx₁ s).1, by
        have := (idx₁ s).2; simp [dims, L3, hsi, hsℓ] at this ⊢; exact this⟩
    rw [Finset.sum_eq_single embed]
    · have hprod1 : (∏ s : Fin k, if (idx₁ s).1 = (embed s).1 then (1 : K) else 0) = 1 :=
        Finset.prod_eq_one fun s _ => by
          dsimp only [embed]; by_cases hsi : s = i
          · simp [hsi]
          · by_cases hsℓ : s = ℓ
            · subst hsℓ; simp [hsi]
            · simp [hsi, hsℓ]
      rw [hprod1, mul_one]
      have hui : (embed i).1 < m := by
        dsimp only [embed]; rw [dif_pos rfl]; have := (idx₁ i).2; simp [hiℓ] at this; exact this
      have huℓ : (embed ℓ).1 < m + n' := by
        dsimp only [embed]; rw [dif_neg hiℓ.symm, dif_pos rfl]
        have := (idx₁ ℓ).2; simp [hsum_upd_ℓ] at this; exact this
      have hc0 : c_b 0 embed = c embed := by
        dsimp only [c_b, coarseY, coarseZ, fineY, fineZ]
        rw [if_pos ⟨by simp [hui, huℓ], by simp [hui], by simp [huℓ]⟩]
      rw [hc0]; dsimp only [c]
      have hℓ_eq : (embed ℓ).1 = (idx₁ ℓ).1 := by dsimp only [embed]; rw [dif_neg hiℓ.symm, dif_pos rfl]
      have hsum_eq : (∑ j ∈ Finset.univ.erase ℓ, (embed j).1) = ∑ j ∈ Finset.univ.erase ℓ, (idx₁ j).1 :=
        Finset.sum_congr rfl fun s hs => by
          dsimp only [embed]; by_cases hsi : s = i
          · simp [hsi]
          · simp [hsi, Finset.ne_of_mem_erase hs]
      rw [hℓ_eq, hsum_eq]
    · intro idx₂ _ hne
      have hex : ∃ s, idx₂ s ≠ embed s := by by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨s₀, hs₀⟩ := hex
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s₀) ?_)
      dsimp only; rw [if_neg]; intro h; apply hs₀; apply Fin.ext
      dsimp only [embed]; split_ifs <;> exact h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Block 2 restricts `M_ℓ(update L i m)`
  have hres2 : MME.TensorObj.Restrict (polyMulKObj K ℓ (Function.update L i m))
      (coordTensor K dims (c_b 2)) := by
    rw [polyMulKObj_eq_coordTensor (by omega) ℓ _ hLm_ℓ, coordTensor_restrict_iff]
    refine ⟨fun s a b =>
      if s = i ∨ s = ℓ then (if a.1 + (2 * m + n') = b.1 then 1 else 0)
      else (if a.1 = b.1 then 1 else 0), fun idx₁ => ?_⟩
    let embed : ∀ s : Fin k, Fin (dims s) := fun s =>
      if hsi : s = i then ⟨(idx₁ s).1 + (2 * m + n'), by
        have := (idx₁ s).2; simp [hsi, hdim_i, hiℓ] at this ⊢; omega⟩
      else if hsℓ : s = ℓ then ⟨(idx₁ s).1 + (2 * m + n'), by
        have := (idx₁ s).2; simp [hsℓ, hdim_ℓ, hsum_upd_ℓ] at this ⊢; omega⟩
      else ⟨(idx₁ s).1, by
        have := (idx₁ s).2; simp [dims, L3, hsi, hsℓ] at this ⊢; exact this⟩
    rw [Finset.sum_eq_single embed]
    · have hprod1 : (∏ s : Fin k,
          (if s = i ∨ s = ℓ then (if (idx₁ s).1 + (2 * m + n') = (embed s).1 then (1 : K) else 0)
           else (if (idx₁ s).1 = (embed s).1 then 1 else 0))) = 1 :=
        Finset.prod_eq_one fun s _ => by
          by_cases hsi : s = i
          · subst hsi; simp [embed]
          · by_cases hsℓ : s = ℓ
            · subst hsℓ; simp [embed, hsi]
            · simp [embed, hsi, hsℓ]
      rw [hprod1, mul_one]
      have hui : 2 * m + n' ≤ (embed i).1 := by dsimp only [embed]; rw [dif_pos rfl]; dsimp only; omega
      have huℓ : 2 * m + n' ≤ (embed ℓ).1 := by
        dsimp only [embed]; rw [dif_neg hiℓ.symm, dif_pos rfl]; dsimp only; omega
      have hc2 : c_b 2 embed = c embed := by
        dsimp only [c_b, coarseY, coarseZ, fineY, fineZ]
        rw [if_pos ⟨by simp [show ¬(embed i).1 < m by omega, show ¬(embed i).1 < 2 * m + n' by omega,
            show ¬(embed ℓ).1 < m + n' by omega, show ¬(embed ℓ).1 < 2 * m + n' by omega],
          by simp [show ¬(embed i).1 < m by omega, show ¬(embed i).1 < 2 * m + n' by omega],
          by simp [show ¬(embed ℓ).1 < m + n' by omega, show ¬(embed ℓ).1 < 2 * m + n' by omega]⟩]
      rw [hc2]; dsimp only [c]
      have hℓ_eq : (embed ℓ).1 = (idx₁ ℓ).1 + (2 * m + n') := by
        dsimp only [embed]; rw [dif_neg hiℓ.symm, dif_pos rfl]
      have hsum_eq : (∑ j ∈ Finset.univ.erase ℓ, (embed j).1) =
          (∑ j ∈ Finset.univ.erase ℓ, (idx₁ j).1) + (2 * m + n') := by
        rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hi_mem]
        have hi_eq : (embed i).1 = (idx₁ i).1 + (2 * m + n') := by dsimp only [embed]; rw [dif_pos rfl]
        have hS_eq : (∑ j ∈ S, (embed j).1) = ∑ j ∈ S, (idx₁ j).1 :=
          Finset.sum_congr rfl fun s hs => by
            dsimp only [embed]; rw [dif_neg (Finset.ne_of_mem_erase hs),
              dif_neg (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs))]
        rw [hi_eq, hS_eq]; dsimp only [S]; omega
      rw [hℓ_eq, hsum_eq]
      exact if_congr (by omega) rfl rfl
    · intro idx₂ _ hne
      have hex : ∃ s, idx₂ s ≠ embed s := by by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨s₀, hs₀⟩ := hex
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s₀) ?_)
      dsimp only
      by_cases hsi : s₀ = i
      · subst hsi; rw [if_pos (Or.inl rfl), if_neg]
        intro h; apply hs₀; apply Fin.ext; dsimp only [embed]; rw [dif_pos rfl]; exact h.symm
      · by_cases hsℓ : s₀ = ℓ
        · subst hsℓ; rw [if_pos (Or.inr rfl), if_neg]
          intro h; apply hs₀; apply Fin.ext; dsimp only [embed]; rw [dif_neg hsi, dif_pos rfl]; exact h.symm
        · rw [if_neg (by simp [hsi, hsℓ]), if_neg]
          intro h; apply hs₀; apply Fin.ext; dsimp only [embed]; rw [dif_neg hsi, dif_neg hsℓ]; exact h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Block 1 restricts `M_i(update L ℓ m)` via reversal `x ↦ 2*m + n' - 1 - x` at `i` and `ℓ`!
  have hres1 : MME.TensorObj.Restrict (polyMulKObj K i (Function.update L ℓ m))
      (coordTensor K dims (c_b 1)) := by
    rw [polyMulKObj_eq_coordTensor (by omega) i _ hLm_i, coordTensor_restrict_iff]
    refine ⟨fun s a b =>
      if s = i ∨ s = ℓ then (if a.1 + b.1 + 1 = 2 * m + n' then 1 else 0)
      else (if a.1 = b.1 then 1 else 0), fun idx₁ => ?_⟩
    let embed : ∀ s : Fin k, Fin (dims s) := fun s =>
      if hsi : s = i then ⟨2 * m + n' - 1 - (idx₁ s).1, by
        have := (idx₁ s).2; simp [hsi, hdim_i, hsum_upd_i] at this ⊢; omega⟩
      else if hsℓ : s = ℓ then ⟨2 * m + n' - 1 - (idx₁ s).1, by
        have := (idx₁ s).2; simp [hsℓ, hdim_ℓ, hiℓ.symm] at this ⊢; omega⟩
      else ⟨(idx₁ s).1, by
        have := (idx₁ s).2; simp [dims, L3, hsi, hsℓ] at this ⊢; exact this⟩
    have hi_lt : (idx₁ i).1 < m + n' := by have := (idx₁ i).2; simp [hsum_upd_i] at this; exact this
    have hℓ_lt : (idx₁ ℓ).1 < m := by have := (idx₁ ℓ).2; simp [hiℓ.symm] at this; exact this
    rw [Finset.sum_eq_single embed]
    · have hprod1 : (∏ s : Fin k,
          (if s = i ∨ s = ℓ then (if (idx₁ s).1 + (embed s).1 + 1 = 2 * m + n' then (1 : K) else 0)
           else (if (idx₁ s).1 = (embed s).1 then 1 else 0))) = 1 :=
        Finset.prod_eq_one fun s _ => by
          by_cases hsi : s = i
          · subst hsi
            have h1 : (embed s).1 = 2 * m + n' - 1 - (idx₁ s).1 := by dsimp only [embed]; rw [dif_pos rfl]
            rw [if_pos (Or.inl rfl), h1, if_pos (by omega)]
          · by_cases hsℓ : s = ℓ
            · subst hsℓ
              have h1 : (embed s).1 = 2 * m + n' - 1 - (idx₁ s).1 := by
                dsimp only [embed]; rw [dif_neg hsi, dif_pos rfl]
              rw [if_pos (Or.inr rfl), h1, if_pos (by omega)]
            · simp [embed, hsi, hsℓ]
      rw [hprod1, mul_one]
      have hi_eq : (embed i).1 = 2 * m + n' - 1 - (idx₁ i).1 := by dsimp only [embed]; rw [dif_pos rfl]
      have hℓ_eq : (embed ℓ).1 = 2 * m + n' - 1 - (idx₁ ℓ).1 := by
        dsimp only [embed]; rw [dif_neg hiℓ.symm, dif_pos rfl]
      have hui1 : m ≤ (embed i).1 := by omega
      have hui2 : (embed i).1 < 2 * m + n' := by omega
      have huℓ1 : m + n' ≤ (embed ℓ).1 := by omega
      have huℓ2 : (embed ℓ).1 < 2 * m + n' := by omega
      have hc1 : c_b 1 embed = c embed := by
        dsimp only [c_b, coarseY, coarseZ, fineY, fineZ]
        rw [if_pos ⟨by simp [show ¬(embed i).1 < m by omega, hui2, show ¬(embed ℓ).1 < m + n' by omega, huℓ2],
          by simp [show ¬(embed i).1 < m by omega, hui2],
          by simp [show ¬(embed ℓ).1 < m + n' by omega, huℓ2]⟩]
      rw [hc1]; dsimp only [c]
      have hL_sum : (∑ j ∈ Finset.univ.erase i, (idx₁ j).1) = (idx₁ ℓ).1 + ∑ j ∈ S, (idx₁ j).1 := by
        rw [← Finset.add_sum_erase _ _ hℓ_mem, hS_sym]
      have hS_eq : (∑ j ∈ S, (embed j).1) = ∑ j ∈ S, (idx₁ j).1 :=
        Finset.sum_congr rfl fun s hs => by
          dsimp only [embed]; rw [dif_neg (Finset.ne_of_mem_erase hs),
            dif_neg (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs))]
      exact if_congr (by rw [hsum_idx embed, hL_sum, hS_eq, hi_eq, hℓ_eq]; omega) rfl rfl
    · intro idx₂ _ hne
      have hex : ∃ s, idx₂ s ≠ embed s := by by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨s₀, hs₀⟩ := hex
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s₀) ?_)
      dsimp only
      by_cases hsi : s₀ = i
      · subst hsi; rw [if_pos (Or.inl rfl), if_neg]
        intro h; apply hs₀; apply Fin.ext; dsimp only [embed]; rw [dif_pos rfl]; dsimp only; omega
      · by_cases hsℓ : s₀ = ℓ
        · subst hsℓ; rw [if_pos (Or.inr rfl), if_neg]
          intro h; apply hs₀; apply Fin.ext; dsimp only [embed]; rw [dif_neg hsi, dif_pos rfl]; dsimp only; omega
        · rw [if_neg (by simp [hsi, hsℓ]), if_neg]
          intro h; apply hs₀; apply Fin.ext; dsimp only [embed]; rw [dif_neg hsi, dif_neg hsℓ]; exact h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have hMℓ_ne : (polyMulKObj K ℓ (Function.update L i m)).t ≠ 0 := polyMulKObj_ne_zero (by omega) ℓ _ hLm_ℓ
  have hMi_ne : (polyMulKObj K i (Function.update L ℓ m)).t ≠ 0 := polyMulKObj_ne_zero (by omega) i _ hLm_i
  have hcb_ne : ∀ b : Fin 3, (coordTensor K dims (c_b b)).t ≠ 0 := by
    intro b
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hfin3 b with rfl | rfl | rfl
    · intro h0; obtain ⟨f, hf⟩ := hres0; rw [h0, map_zero] at hf; exact hMℓ_ne hf.symm
    · intro h0; obtain ⟨f, hf⟩ := hres1; rw [h0, map_zero] at hf; exact hMi_ne hf.symm
    · intro h0; obtain ⟨f, hf⟩ := hres2; rw [h0, map_zero] at hf; exact hMℓ_ne hf.symm
  have hsplit := filtration_split_coord hk (some H) i ℓ hiℓ hd dims c hM3_ne 3 (by omega)
    coarseY coarseZ fineY fineZ hfilt hdiag hcb_ne
  rw [Fin.sum_univ_three] at hsplit
  rw [← hM3_eq] at hsplit
  have hle0 := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pb_eval_mono (some H) hres0 hMℓ_ne) (le_of_lt hd))
  have hle1 := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pb_eval_mono (some H) hres1 hMi_ne) (le_of_lt hd))
  have hle2 := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pb_eval_mono (some H) hres2 hMℓ_ne) (le_of_lt hd))
  linarith

/-! ### 3.5: Concavity of `exp(P_ℓ(update t i s) / d(i, ℓ))` and tripling analysis -/

private lemma concaveOn_of_continuous_midpoint {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioi 0))
    (hmid : ∀ x y : ℝ, 0 < x → 0 < y → f x + f y ≤ 2 * f ((x + y) / 2)) :
    ∀ {x y θ : ℝ}, 0 < x → 0 < y → 0 ≤ θ → θ ≤ 1 →
      (1 - θ) * f x + θ * f y ≤ f ((1 - θ) * x + θ * y) := by
  have hdyadic : ∀ (n k : ℕ), k ≤ 2 ^ n → ∀ {x y : ℝ}, 0 < x → 0 < y →
      let θ : ℝ := (k : ℝ) / (2 ^ n : ℝ)
      (1 - θ) * f x + θ * f y ≤ f ((1 - θ) * x + θ * y) := by
    intro n
    induction n with
    | zero =>
      intro k hk x y _ _
      dsimp only
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> simp
    | succ n ih =>
      intro k hk x y hx hy
      dsimp only
      have h2n : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      by_cases hke : Even k
      · rcases hke with ⟨m, rfl⟩
        have hm : m ≤ 2 ^ n := by omega
        have heq : ((m + m : ℕ) : ℝ) / (2 ^ (n + 1) : ℝ) = (m : ℝ) / (2 ^ n : ℝ) := by
          push_cast [pow_succ]; field_simp [ne_of_gt h2n]; ring
        rw [heq]; exact ih m hm hx hy
      · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hke
        have hm1 : m ≤ 2 ^ n := by omega
        have hm2 : m + 1 ≤ 2 ^ n := by omega
        set θ₁ : ℝ := (m : ℝ) / (2 ^ n : ℝ)
        set θ₂ : ℝ := ((m + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)
        set θ : ℝ := ((2 * m + 1 : ℕ) : ℝ) / (2 ^ (n + 1) : ℝ)
        have hθ_mid : θ = (θ₁ + θ₂) / 2 := by
          simp only [θ, θ₁, θ₂]; push_cast [pow_succ]; field_simp [ne_of_gt h2n]; ring
        have hp1 : 0 < (1 - θ₁) * x + θ₁ * y := by
          have h0 : 0 ≤ θ₁ := by positivity
          have h1 : θ₁ ≤ 1 := (div_le_one h2n).mpr (by exact_mod_cast hm1)
          have hmin : min x y ≤ (1 - θ₁) * x + θ₁ * y := by nlinarith [min_le_left x y, min_le_right x y]
          linarith [lt_min hx hy]
        have hp2 : 0 < (1 - θ₂) * x + θ₂ * y := by
          have h0 : 0 ≤ θ₂ := by positivity
          have h1 : θ₂ ≤ 1 := (div_le_one h2n).mpr (by exact_mod_cast hm2)
          have hmin : min x y ≤ (1 - θ₂) * x + θ₂ * y := by nlinarith [min_le_left x y, min_le_right x y]
          linarith [lt_min hx hy]
        have hmid_pt : (((1 - θ₁) * x + θ₁ * y) + ((1 - θ₂) * x + θ₂ * y)) / 2 =
            (1 - θ) * x + θ * y := by rw [hθ_mid]; ring
        have h1 := ih m hm1 hx hy
        have h2 := ih (m + 1) hm2 hx hy
        dsimp only at h1 h2
        have h3 := hmid _ _ hp1 hp2
        rw [hmid_pt, hθ_mid] at h3
        have hlin : (1 - (θ₁ + θ₂) / 2) * f x + (θ₁ + θ₂) / 2 * f y =
            ((1 - θ₁) * f x + θ₁ * f y + ((1 - θ₂) * f x + θ₂ * f y)) / 2 := by ring
        rw [hθ_mid, hlin]; linarith
  intro x y θ hx hy hθ0 hθ1
  let seq : ℕ → ℝ := fun n => (⌊(2 ^ n : ℝ) * θ⌋₊ : ℝ) / (2 ^ n : ℝ)
  have hseq_tendsto : Tendsto seq atTop (𝓝 θ) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hlo : (2 ^ n : ℝ) * θ - 1 < (⌊(2 ^ n : ℝ) * θ⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one ((2 ^ n : ℝ) * θ); linarith
    have hhi : (⌊(2 ^ n : ℝ) * θ⌋₊ : ℝ) ≤ (2 ^ n : ℝ) * θ := Nat.floor_le (by positivity)
    have h1 : seq n ≤ θ := (div_le_iff₀ h2n_pos).mpr (by linarith)
    have h2 : θ - 1 / (2 ^ n : ℝ) < seq n := by
      have : θ - 1 / (2 ^ n : ℝ) = ((2 ^ n : ℝ) * θ - 1) / (2 ^ n : ℝ) := by
        field_simp [ne_of_gt h2n_pos]
      rw [this]
      exact div_lt_div_of_pos_right hlo h2n_pos
    have hpow : (n : ℝ) < (2 ^ n : ℝ) := by
      have : n < 2 ^ n := Nat.lt_two_pow_self
      exact_mod_cast this
    have hinv : 1 / (2 ^ n : ℝ) < ε := by
      rw [div_lt_iff₀ h2n_pos]
      have h1' : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
      have h2' := (div_lt_iff₀ hε).mp h1'
      nlinarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hpt_pos : 0 < (1 - θ) * x + θ * y := by
    have hmin : min x y ≤ (1 - θ) * x + θ * y := by nlinarith [min_le_left x y, min_le_right x y]
    linarith [lt_min hx hy]
  have hL : Tendsto (fun n => (1 - seq n) * f x + seq n * f y) atTop
      (𝓝 ((1 - θ) * f x + θ * f y)) :=
    ((tendsto_const_nhds.sub hseq_tendsto).mul_const _).add (hseq_tendsto.mul_const _)
  have hR : Tendsto (fun n => f ((1 - seq n) * x + seq n * y)) atTop
      (𝓝 (f ((1 - θ) * x + θ * y))) :=
    (hcont.continuousAt (Ioi_mem_nhds hpt_pos)).tendsto.comp
      (((tendsto_const_nhds.sub hseq_tendsto).mul_const x).add (hseq_tendsto.mul_const y))
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards with n
  have hle_k : ⌊(2 ^ n : ℝ) * θ⌋₊ ≤ 2 ^ n := by
    refine Nat.floor_le_of_le ?_
    have : (2 ^ n : ℝ) * θ ≤ (2 ^ n : ℝ) * 1 := mul_le_mul_of_nonneg_left hθ1 (by positivity)
    simpa using this
  exact hdyadic n ⌊(2 ^ n : ℝ) * θ⌋₊ hle_k hx hy

private lemma concave_tripling_analysis {f g : ℝ → ℝ}
    (hf_pos : ∀ t > 0, 0 < f t) (hg_pos : ∀ t > 0, 0 < g t)
    (hf_conc : ∀ {x y θ : ℝ}, 0 < x → 0 < y → 0 ≤ θ → θ ≤ 1 →
      (1 - θ) * f x + θ * f y ≤ f ((1 - θ) * x + θ * y))
    (hg_conc : ∀ {x y θ : ℝ}, 0 < x → 0 < y → 0 ≤ θ → θ ≤ 1 →
      (1 - θ) * g x + θ * g y ≤ g ((1 - θ) * x + θ * y))
    (hf_trip : ∀ t > 0, 2 * f t + g t ≤ f (3 * t + 1))
    (hg_trip : ∀ t > 0, 2 * g t + f t ≤ g (3 * t + 1)) :
    let σf := sInf { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = f t / t }
    let σg := sInf { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = g t / t }
    let βf := sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = f t - σf * t } / σf
    let βg := sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = g t - σg * t } / σg
    0 < σf ∧ σg = σf ∧ Tendsto (fun t => f t / t) atTop (𝓝 σf) ∧
      0 ≤ βf ∧ βf + βg ≤ 1 ∧
      (∀ t > 0, f t ≤ σf * (t + βf)) ∧
      (∀ t > 0, ∀ h > 0, h * t * σf ≤ f ((1 + h) * t) - f t) := by
  intro σf σg βf βg
  have hslope_props : ∀ (h : ℝ → ℝ),
      (∀ t > 0, 0 < h t) →
      (∀ {x y θ : ℝ}, 0 < x → 0 < y → 0 ≤ θ → θ ≤ 1 →
        (1 - θ) * h x + θ * h y ≤ h ((1 - θ) * x + θ * y)) →
      let σ := sInf { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = h t / t }
      (∀ t > 0, σ ≤ h t / t) ∧
      Tendsto (fun t => h t / t) atTop (𝓝 σ) ∧
      (∀ s t : ℝ, 0 < s → s < t → σ * (t - s) ≤ h t - h s) := by
    intro h hh_pos hh_conc σ
    have hbdd : BddBelow { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = h t / t } :=
      ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact le_of_lt (div_pos (hh_pos t ht) ht)⟩
    have hle_all : ∀ t > 0, σ ≤ h t / t := fun t ht => csInf_le hbdd ⟨t, ht, rfl⟩
    have hsec_anti : ∀ {x y z : ℝ}, 0 < x → x < y → y < z →
        (h z - h y) / (z - y) ≤ (h y - h x) / (y - x) := by
      intro x y z hx hxy hyz
      set θ := (y - x) / (z - x)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
      have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hy_eq : (1 - θ) * x + θ * z = y := by
        simp only [θ]; field_simp [ne_of_gt (by linarith : 0 < z - x)]; ring
      have hc := @hh_conc x z θ hx (by linarith) hθ0 hθ1
      rw [hy_eq] at hc
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hmul : (z - x) * ((1 - θ) * h x + θ * h z) ≤ (z - x) * h y :=
        mul_le_mul_of_nonneg_left hc (by linarith)
      have hexp : (z - x) * ((1 - θ) * h x + θ * h z) = (z - y) * h x + (y - x) * h z := by
        simp only [θ]; field_simp [ne_of_gt (by linarith : 0 < z - x)]; ring
      linarith
    have hdiv_anti : ∀ {s t : ℝ}, 0 < s → s < t → h t / t ≤ h s / s := by
      intro s t hs hst
      by_contra hlt
      push Not at hlt
      have hgap : 0 < s * h t - t * h s := by
        rw [div_lt_div_iff₀ hs (by linarith)] at hlt; linarith
      set ε := min (s / 2) ((s * h t - t * h s) / (2 * h t))
      have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hgap (by linarith [hh_pos t (by linarith)]))
      have hεs : ε < s := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      set θ := (s - ε) / (t - ε)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
      have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hs_eq : (1 - θ) * ε + θ * t = s := by
        simp only [θ]; field_simp [ne_of_gt (by linarith : 0 < t - ε)]; ring
      have hc := @hh_conc ε t θ hε_pos (by linarith) hθ0 hθ1
      rw [hs_eq] at hc
      have hpos_first : 0 ≤ (1 - θ) * h ε := mul_nonneg (by linarith) (le_of_lt (hh_pos ε hε_pos))
      have hθht : θ * h t ≤ h s := by linarith
      have hmul : (s - ε) * h t ≤ (t - ε) * h s := by
        have hθht' : (s - ε) * h t / (t - ε) ≤ h s := by
          simpa only [θ, div_mul_eq_mul_div] using hθht
        have hle := (div_le_iff₀ (by linarith : 0 < t - ε)).mp hθht'
        linarith
      have hε_le : ε * h t ≤ (s * h t - t * h s) / 2 := by
        have h1 : ε ≤ (s * h t - t * h s) / (2 * h t) := min_le_right _ _
        have h2 := (le_div_iff₀ (show 0 < 2 * h t by linarith [hh_pos t (by linarith)])).mp h1
        linarith
      have hεhs : 0 < ε * h s := mul_pos hε_pos (hh_pos s hs)
      linarith
    have htend : Tendsto (fun t => h t / t) atTop (𝓝 σ) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hne : { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = h t / t }.Nonempty := ⟨h 1 / 1, 1, zero_lt_one, rfl⟩
      obtain ⟨r₀, ⟨t₀, ht₀, rfl⟩, hr₀⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right σ hε)
      refine ⟨t₀ + 1, fun t ht => ?_⟩
      have ht_pos : 0 < t := by linarith
      have h1 : σ ≤ h t / t := hle_all t ht_pos
      have h2 : h t / t ≤ h t₀ / t₀ := hdiv_anti ht₀ (by linarith)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hsec_ge : ∀ s t : ℝ, 0 < s → s < t → σ * (t - s) ≤ h t - h s := by
      intro s t hs hst
      rw [← le_div_iff₀ (by linarith : 0 < t - s)]
      have hlim_z : Tendsto (fun z : ℝ => (h z - h t) / (z - t)) atTop (𝓝 σ) := by
        have h1 : Tendsto (fun z : ℝ => (h z / z - h t / z) / (1 - t / z)) atTop (𝓝 ((σ - 0) / (1 - 0))) := by
          refine (htend.sub (tendsto_const_nhds.div_atTop tendsto_id)).div
            (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
        simp only [sub_zero, div_one] at h1
        refine h1.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (max t 1)] with z hz
        have hz_pos : 0 < z := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_right t 1) hz)
        have hzt : t < z := lt_of_le_of_lt (le_max_left t 1) hz
        field_simp [ne_of_gt hz_pos, ne_of_gt (by linarith : 0 < z - t)]
      refine le_of_tendsto hlim_z ?_
      filter_upwards [Filter.eventually_gt_atTop t] with z hz
      exact hsec_anti hs hst hz
    exact ⟨hle_all, htend, hsec_ge⟩
  obtain ⟨hf_le, hf_lim, hf_sec⟩ := hslope_props f hf_pos hf_conc
  obtain ⟨hg_le, hg_lim, hg_sec⟩ := hslope_props g hg_pos hg_conc
  have hσ_le : ∀ (h₁ h₂ : ℝ → ℝ) (σ₁ σ₂ : ℝ),
      Tendsto (fun t => h₁ t / t) atTop (𝓝 σ₁) →
      Tendsto (fun t => h₂ t / t) atTop (𝓝 σ₂) →
      (∀ t > 0, 2 * h₁ t + h₂ t ≤ h₁ (3 * t + 1)) → σ₂ ≤ σ₁ := by
    intro h₁ h₂ σ₁ σ₂ hl₁ hl₂ htr
    have hL : Tendsto (fun t => (2 * h₁ t + h₂ t) / (3 * t + 1)) atTop
        (𝓝 ((2 * σ₁ + σ₂) / 3)) := by
      have h1 : Tendsto (fun t => (2 * (h₁ t / t) + h₂ t / t) / (3 + 1 / t)) atTop
          (𝓝 ((2 * σ₁ + σ₂) / (3 + 0))) :=
        (((hl₁.const_mul 2).add hl₂).div
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num))
      simp only [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      field_simp [ne_of_gt ht, ne_of_gt (by linarith : 0 < 3 * t + 1)]
    have hR : Tendsto (fun t => h₁ (3 * t + 1) / (3 * t + 1)) atTop (𝓝 σ₁) :=
      hl₁.comp ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3)).atTop_add tendsto_const_nhds)
    have hle : (2 * σ₁ + σ₂) / 3 ≤ σ₁ := by
      refine le_of_tendsto_of_tendsto hL hR ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      exact div_le_div_of_nonneg_right (htr t ht) (by linarith)
    linarith
  have hσ_eq : σg = σf :=
    le_antisymm (hσ_le f g σf σg hf_lim hg_lim hf_trip) (hσ_le g f σg σf hg_lim hf_lim hg_trip)
  have hG_bound : ∀ t > 0, (f t + g t) / (t + 1 / 2) ≤ 2 * σf := by
    intro t ht
    let seq : ℕ → ℝ := fun k => (t + 1 / 2) * (3 : ℝ) ^ k - 1 / 2
    have hseq_pos : ∀ k, 0 < seq k := by
      intro k
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      simp only [seq]; nlinarith
    have hseq_step : ∀ k, seq (k + 1) = 3 * seq k + 1 := by
      intro k; simp only [seq, pow_succ]; ring
    have hmono_k : ∀ k, (f t + g t) / (t + 1 / 2) ≤ (f (seq k) + g (seq k)) / (seq k + 1 / 2) := by
      intro k
      induction k with
      | zero => simp [seq]
      | succ k ih =>
        have hstep := add_le_add (hf_trip (seq k) (hseq_pos k)) (hg_trip (seq k) (hseq_pos k))
        have h3 : 3 * (f (seq k) + g (seq k)) ≤ f (seq (k + 1)) + g (seq (k + 1)) := by
          rw [hseq_step k]; linarith
        have hden : seq (k + 1) + 1 / 2 = 3 * (seq k + 1 / 2) := by rw [hseq_step k]; ring
        have hstep_div : (f (seq k) + g (seq k)) / (seq k + 1 / 2) ≤
            (f (seq (k + 1)) + g (seq (k + 1))) / (seq (k + 1) + 1 / 2) := by
          rw [hden, div_le_div_iff₀ (by linarith [hseq_pos k]) (by linarith [hseq_pos k])]
          nlinarith [hseq_pos k]
        exact ih.trans hstep_div
    have hseq_atTop : Tendsto seq atTop atTop := by
      have hpow : Tendsto (fun k : ℕ => (3 : ℝ) ^ k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      exact (hpow.const_mul_atTop (by linarith)).atTop_add tendsto_const_nhds
    have hG_lim : Tendsto (fun s => (f s + g s) / (s + 1 / 2)) atTop (𝓝 (2 * σf)) := by
      have h1 : Tendsto (fun s => (f s / s + g s / s) / (1 + 1 / (2 * s))) atTop
          (𝓝 ((σf + σg) / (1 + 0))) := by
        refine (hf_lim.add hg_lim).div
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))) (by norm_num)
      rw [hσ_eq, add_zero, div_one, ← two_mul] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
      field_simp [ne_of_gt hs, ne_of_gt (by linarith : 0 < s + 1 / 2)]
    exact ge_of_tendsto (hG_lim.comp hseq_atTop) (Filter.Eventually.of_forall hmono_k)
  have hσ_pos : 0 < σf := by
    have h1 := hG_bound 1 zero_lt_one
    have hf1 := hf_pos 1 zero_lt_one
    have hg1 := hg_pos 1 zero_lt_one
    have hpos : 0 < (f 1 + g 1) / (1 + 1 / 2) := div_pos (by linarith) (by norm_num)
    linarith
  have hdiff_sum : ∀ t > 0, (f t - σf * t) + (g t - σf * t) ≤ σf := by
    intro t ht
    have h := hG_bound t ht
    rw [div_le_iff₀ (by linarith : 0 < t + 1 / 2)] at h
    linarith
  have hdiff_f_nn : ∀ t > 0, 0 ≤ f t - σf * t := fun t ht => by
    have := (le_div_iff₀ ht).mp (hf_le t ht); linarith
  have hdiff_g_nn : ∀ t > 0, 0 ≤ g t - σg * t := fun t ht => by
    have := (le_div_iff₀ ht).mp (hg_le t ht); linarith
  have hdiff_f_mono : ∀ {s t : ℝ}, 0 < s → s ≤ t → f s - σf * s ≤ f t - σf * t := by
    intro s t hs hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_refl _
    · have := hf_sec s t hs hlt; linarith
  have hdiff_g_mono : ∀ {s t : ℝ}, 0 < s → s ≤ t → g s - σg * s ≤ g t - σg * t := by
    intro s t hs hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_refl _
    · have := hg_sec s t hs hlt; linarith
  have hSf_bdd : BddAbove { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = f t - σf * t } := by
    refine ⟨σf, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h1 := hdiff_sum t ht
    have h2 := hdiff_g_nn t ht
    rw [hσ_eq] at h2
    linarith
  have hSg_bdd : BddAbove { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = g t - σg * t } := by
    refine ⟨σf, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h1 := hdiff_sum t ht
    have h2 := hdiff_f_nn t ht
    rw [hσ_eq]; linarith
  have hSf_ne : { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = f t - σf * t }.Nonempty := ⟨_, 1, zero_lt_one, rfl⟩
  have hSg_ne : { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = g t - σg * t }.Nonempty := ⟨_, 1, zero_lt_one, rfl⟩
  have hβf_nn : 0 ≤ βf :=
    div_nonneg (le_trans (hdiff_f_nn 1 zero_lt_one) (le_csSup hSf_bdd ⟨1, zero_lt_one, rfl⟩))
      (le_of_lt hσ_pos)
  have hβ_sum : βf + βg ≤ 1 := by
    simp only [βf, βg, hσ_eq, ← add_div]
    rw [div_le_one hσ_pos]
    have h1 : ∀ a ∈ { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = f t - σf * t },
        ∀ b ∈ { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = g t - σf * t }, a + b ≤ σf := by
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
      set T := max t₁ t₂
      have hT : 0 < T := lt_of_lt_of_le ht₁ (le_max_left _ _)
      have m1 := hdiff_f_mono ht₁ (le_max_left t₁ t₂)
      have m2 : g t₂ - σf * t₂ ≤ g T - σf * T := by
        simpa [hσ_eq] using hdiff_g_mono ht₂ (le_max_right t₁ t₂)
      have hs := hdiff_sum T hT
      linarith
    have hsup1 : sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = f t - σf * t } ≤
        σf - sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = g t - σf * t } := by
      refine csSup_le hSf_ne fun a ha => ?_
      have hsub : sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = g t - σf * t } ≤ σf - a := by
        refine csSup_le (by simpa [hσ_eq] using hSg_ne) fun b hb => ?_
        linarith [h1 a ha b hb]
      linarith
    linarith
  have hupper : ∀ t > 0, f t ≤ σf * (t + βf) := by
    intro t ht
    have hle : f t - σf * t ≤ sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = f t - σf * t } :=
      le_csSup hSf_bdd ⟨t, ht, rfl⟩
    have hmul : σf * βf = sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = f t - σf * t } :=
      mul_div_cancel₀ _ (ne_of_gt hσ_pos)
    linarith
  have hsec_low : ∀ t > 0, ∀ h > 0, h * t * σf ≤ f ((1 + h) * t) - f t := by
    intro t ht h hh
    have hstep := hf_sec t ((1 + h) * t) ht (by nlinarith)
    have heq : (1 + h) * t - t = h * t := by ring
    rw [heq] at hstep
    linarith
  exact ⟨hσ_pos, hσ_eq, hf_lim, hβf_nn, hβ_sum, hupper, hsec_low⟩

private lemma polyProf_update_continuousOn {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (i ℓ : Fin k) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j) :
    ContinuousOn (fun s : ℝ => polyProf H ℓ (Function.update t i s)) (Set.Ioi (0 : ℝ)) := by
  have hupd_cont : Continuous (fun s : ℝ => Function.update t i s) := by
    rw [continuous_pi_iff]
    intro j
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; exact continuous_id
    · simpa [Function.update_of_ne hji] using continuous_const
  refine (polyProf_continuousOn H ℓ).comp hupd_cont.continuousOn ?_
  intro s hs j
  by_cases hji : j = i
  · subst hji; simpa using hs
  · rw [Function.update_of_ne hji]; exact ht j

private lemma polyProf_exp_midpoint_concave {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (i ℓ : Fin k) (hiℓ : i ≠ ℓ)
    (hd : 0 < Price.dist (some H) i ℓ) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.exp (polyProf H ℓ (Function.update t i x) / Price.dist (some H) i ℓ) +
      Real.exp (polyProf H ℓ (Function.update t i y) / Price.dist (some H) i ℓ) ≤
      2 * Real.exp (polyProf H ℓ (Function.update t i ((x + y) / 2)) / Price.dist (some H) i ℓ) := by
  have hlt_case : ∀ {a b : ℝ}, 0 < a → a < b →
      Real.exp (polyProf H ℓ (Function.update t i a) / Price.dist (some H) i ℓ) +
        Real.exp (polyProf H ℓ (Function.update t i b) / Price.dist (some H) i ℓ) ≤
        2 * Real.exp (polyProf H ℓ (Function.update t i ((a + b) / 2)) / Price.dist (some H) i ℓ) := by
    intro a b ha hab
    set mid := (a + b) / 2
    set δ := (b - a) / 2
    have hmid_pos : 0 < mid := by dsimp only [mid]; linarith
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have heps_bound : ∀ ε : ℝ, 0 < ε → ε < a →
        Real.exp (polyProf H ℓ (Function.update t i (a - ε)) / Price.dist (some H) i ℓ) +
          Real.exp (polyProf H ℓ (Function.update t i (b - ε)) / Price.dist (some H) i ℓ) ≤
          2 * Real.exp (polyProf H ℓ (Function.update t i mid) / Price.dist (some H) i ℓ) := by
      intro ε hε hεa
      have hae_pos : 0 < a - ε := by linarith
      have hbe_pos : 0 < b - ε := by linarith
      have htu : ∀ s > 0, ∀ j, 0 < Function.update t i s j := fun s hs j => by
        by_cases hji : j = i
        · subst hji; simpa using hs
        · rw [Function.update_of_ne hji]; exact ht j
      have hlim_a := (Real.continuous_exp.continuousAt.tendsto.comp
        ((polyProf_tendsto H ℓ (htu (a - ε) hae_pos)).div_const (Price.dist (some H) i ℓ)))
      have hlim_b := (Real.continuous_exp.continuousAt.tendsto.comp
        ((polyProf_tendsto H ℓ (htu (b - ε) hbe_pos)).div_const (Price.dist (some H) i ℓ)))
      have hlim_m := (Real.continuous_exp.continuousAt.tendsto.comp
        ((polyProf_tendsto H ℓ (htu mid hmid_pos)).div_const (Price.dist (some H) i ℓ)))
      refine le_of_tendsto_of_tendsto (hlim_a.add hlim_b) (hlim_m.const_mul 2) ?_
      obtain ⟨N0, hN0⟩ := exists_nat_gt (max (max (2 / ε) (2 / a)) (max (1 / (a - ε)) (1 / mid)))
      filter_upwards [Filter.eventually_ge_atTop (max 1 N0)] with N hN
      have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
      have hN_gt : max (max (2 / ε) (2 / a)) (max (1 / (a - ε)) (1 / mid)) < (N : ℝ) :=
        lt_of_lt_of_le hN0 (by exact_mod_cast le_trans (le_max_right _ _) hN)
      have hN_eps : 2 / ε < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN_gt
      have hN_a : 2 / a < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN_gt
      have hN_ae : 1 / (a - ε) < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN_gt
      have hN_mid : 1 / mid < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN_gt
      have h2_le_Neps : 2 ≤ (N : ℝ) * ε := le_of_lt ((div_lt_iff₀ hε).mp hN_eps)
      have h2_le_Na : 2 ≤ (N : ℝ) * a := le_of_lt ((div_lt_iff₀ ha).mp hN_a)
      have h1_le_Nae : 1 ≤ (N : ℝ) * (a - ε) := le_of_lt ((div_lt_iff₀ hae_pos).mp hN_ae)
      have h1_le_Nmid : 1 ≤ (N : ℝ) * mid := le_of_lt ((div_lt_iff₀ hmid_pos).mp hN_mid)
      let LN : Fin k → ℕ := fun j => max 1 ⌊(N : ℝ) * Function.update t i mid j⌋₊
      have hLN_pos : ∀ j : Fin k, j ≠ ℓ → 0 < LN j := fun _ _ =>
        lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
      have hLNi : LN i = ⌊(N : ℝ) * mid⌋₊ := by
        dsimp only [LN]; rw [Function.update_self]
        exact max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr h1_le_Nmid).ne')
      let rN : ℕ := ⌊(N : ℝ) * δ⌋₊
      have hrN_lt : rN < LN i := by
        rw [hLNi]
        have h1 : (rN : ℝ) ≤ (N : ℝ) * δ := Nat.floor_le (by positivity)
        have h2 : (N : ℝ) * mid - 1 < (⌊(N : ℝ) * mid⌋₊ : ℝ) := by
          have := Nat.lt_floor_add_one ((N : ℝ) * mid); linarith
        have h3 : (rN : ℝ) < (⌊(N : ℝ) * mid⌋₊ : ℝ) := by
          have : (N : ℝ) * mid - (N : ℝ) * δ = (N : ℝ) * a := by simp only [mid, δ]; ring
          linarith
        exact_mod_cast h3
      have hmid_step := polyMulKObj_midpoint_bound hk H i ℓ hiℓ hd LN hLN_pos hrN_lt
      have hle_a : ∀ j : Fin k, j ≠ ℓ →
          max 1 ⌊(N : ℝ) * Function.update t i (a - ε) j⌋₊ ≤ Function.update LN i (LN i - rN) j := by
        intro j _
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self, hLNi]
          have h1 : 1 ≤ ⌊(N : ℝ) * (a - ε)⌋₊ :=
            Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr h1_le_Nae).ne'
          rw [max_eq_right h1]
          have hfl_a : (⌊(N : ℝ) * (a - ε)⌋₊ : ℝ) ≤ (N : ℝ) * (a - ε) := Nat.floor_le (by positivity)
          have hfl_r : (rN : ℝ) ≤ (N : ℝ) * δ := Nat.floor_le (by positivity)
          have hfl_m : (N : ℝ) * mid - 1 < (⌊(N : ℝ) * mid⌋₊ : ℝ) := by
            have := Nat.lt_floor_add_one ((N : ℝ) * mid); linarith
          have hreal : (⌊(N : ℝ) * (a - ε)⌋₊ : ℝ) + (rN : ℝ) ≤ (⌊(N : ℝ) * mid⌋₊ : ℝ) := by
            have : (N : ℝ) * mid - (N : ℝ) * δ = (N : ℝ) * a := by simp only [mid, δ]; ring
            linarith
          have hnat : ⌊(N : ℝ) * (a - ε)⌋₊ + rN ≤ ⌊(N : ℝ) * mid⌋₊ := by exact_mod_cast hreal
          omega
        · simp [Function.update_of_ne hji, LN]
      have hle_b : ∀ j : Fin k, j ≠ ℓ →
          max 1 ⌊(N : ℝ) * Function.update t i (b - ε) j⌋₊ ≤ Function.update LN i (LN i + rN) j := by
        intro j _
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self, hLNi]
          have h1 : 1 ≤ ⌊(N : ℝ) * (b - ε)⌋₊ :=
            Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by nlinarith : 1 ≤ (N : ℝ) * (b - ε))).ne'
          rw [max_eq_right h1]
          have hfl_b : (⌊(N : ℝ) * (b - ε)⌋₊ : ℝ) ≤ (N : ℝ) * (b - ε) := Nat.floor_le (by positivity)
          have hfl_r : (N : ℝ) * δ - 1 < (rN : ℝ) := by
            have := Nat.lt_floor_add_one ((N : ℝ) * δ); linarith
          have hfl_m : (N : ℝ) * mid - 1 < (⌊(N : ℝ) * mid⌋₊ : ℝ) := by
            have := Nat.lt_floor_add_one ((N : ℝ) * mid); linarith
          have hreal : (⌊(N : ℝ) * (b - ε)⌋₊ : ℝ) ≤ (⌊(N : ℝ) * mid⌋₊ : ℝ) + (rN : ℝ) := by
            have : (N : ℝ) * mid + (N : ℝ) * δ = (N : ℝ) * b := by simp only [mid, δ]; ring
            linarith
          exact_mod_cast hreal
        · simp [Function.update_of_ne hji, LN]
      have hmon_a := pb_eval_mono (some H)
        (polyMulKObj_mono (K := K) (hk := by omega) ℓ
          (fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)) hle_a)
        (polyMulKObj_ne_zero (by omega) ℓ _ (fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)))
      have hmon_b := pb_eval_mono (some H)
        (polyMulKObj_mono (K := K) (hk := by omega) ℓ
          (fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)) hle_b)
        (polyMulKObj_ne_zero (by omega) ℓ _ (fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)))
      have hcomb : Real.exp (Price.eval (some H) (polyMulKObj K ℓ (fun j => max 1 ⌊(N : ℝ) * Function.update t i (a - ε) j⌋₊)) /
            Price.dist (some H) i ℓ) +
          Real.exp (Price.eval (some H) (polyMulKObj K ℓ (fun j => max 1 ⌊(N : ℝ) * Function.update t i (b - ε) j⌋₊)) /
            Price.dist (some H) i ℓ) ≤
          2 * Real.exp (Price.eval (some H) (polyMulKObj K ℓ LN) / Price.dist (some H) i ℓ) :=
        (add_le_add (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hmon_a (le_of_lt hd)))
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hmon_b (le_of_lt hd)))).trans hmid_step
      let sc : ℝ := Real.exp (-(H.scale * Real.log (N : ℝ) / Price.dist (some H) i ℓ))
      have hsc_pos : 0 < sc := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt hsc_pos)
      have hrew : ∀ u : ℝ, Real.exp (u / Price.dist (some H) i ℓ) * sc =
          Real.exp ((u - H.scale * Real.log (N : ℝ)) / Price.dist (some H) i ℓ) := fun u => by
        dsimp only [sc]; rw [← Real.exp_add]; congr 1; ring
      simpa only [Function.comp_apply, add_mul, mul_assoc, hrew] using hmul
    -- Let `ε = a / (n + 2) → 0` using continuity of `polyProf`!
    let eps : ℕ → ℝ := fun n => a / ((n + 2 : ℕ) : ℝ)
    have heps_t0 : Tendsto eps atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).congr fun n => by
          push_cast; ring)
    have hcont := polyProf_update_continuousOn H i ℓ ht
    have hLa : Tendsto (fun n => Real.exp (polyProf H ℓ (Function.update t i (a - eps n)) / Price.dist (some H) i ℓ))
        atTop (𝓝 (Real.exp (polyProf H ℓ (Function.update t i a) / Price.dist (some H) i ℓ))) := by
      have ha_lim : Tendsto (fun n => a - eps n) atTop (𝓝 a) := by
        simpa using tendsto_const_nhds.sub heps_t0
      exact Real.continuous_exp.continuousAt.tendsto.comp
        (((hcont.continuousAt (Ioi_mem_nhds ha)).tendsto.comp ha_lim).div_const _)
    have hLb : Tendsto (fun n => Real.exp (polyProf H ℓ (Function.update t i (b - eps n)) / Price.dist (some H) i ℓ))
        atTop (𝓝 (Real.exp (polyProf H ℓ (Function.update t i b) / Price.dist (some H) i ℓ))) := by
      have hb_lim : Tendsto (fun n => b - eps n) atTop (𝓝 b) := by
        simpa using tendsto_const_nhds.sub heps_t0
      exact Real.continuous_exp.continuousAt.tendsto.comp
        (((hcont.continuousAt (Ioi_mem_nhds (by linarith))).tendsto.comp hb_lim).div_const _)
    refine le_of_tendsto (hLa.add hLb) ?_
    filter_upwards with n
    have hden : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    have hpos : 0 < eps n := div_pos ha (by linarith)
    have hlt_a : eps n < a := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    exact heps_bound (eps n) hpos hlt_a
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hlt_case hx hxy
  · have : (x + x) / 2 = x := by ring
    rw [this]; linarith
  · have h := hlt_case hy hyx
    have : (y + x) / 2 = (x + y) / 2 := by ring
    rw [this] at h; linarith

private lemma polyProf_exp_concaveOn {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (i ℓ : Fin k) (hiℓ : i ≠ ℓ)
    (hd : 0 < Price.dist (some H) i ℓ) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ))
      (fun s => Real.exp (polyProf H ℓ (Function.update t i s) / Price.dist (some H) i ℓ)) := by
  have hcont : ContinuousOn
      (fun s => Real.exp (polyProf H ℓ (Function.update t i s) / Price.dist (some H) i ℓ))
      (Set.Ioi (0 : ℝ)) :=
    Real.continuous_exp.comp_continuousOn
      ((polyProf_update_continuousOn H i ℓ ht).div_const (Price.dist (some H) i ℓ))
  refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy a b ha hb hab => ?_⟩
  have ha_eq : a = 1 - b := by linarith
  rw [ha_eq]
  simpa only [smul_eq_mul] using concaveOn_of_continuous_midpoint hcont
    (fun u v hu hv => polyProf_exp_midpoint_concave hk H i ℓ hiℓ hd ht hu hv)
    hx hy hb (by linarith)

/-! ### 3.6: Normalized 1D functions `polyF`, asymptotic `polyCAsymp`, and intercepts `polyBeta` -/

private def polyS {k : ℕ} (i ℓ : Fin k) (t : Fin k → ℝ) : ℝ :=
  ∑ j ∈ (Finset.univ.erase ℓ).erase i, t j

private lemma polyS_symm {k : ℕ} (i ℓ : Fin k) (t : Fin k → ℝ) :
    polyS i ℓ t = polyS ℓ i t := by
  dsimp only [polyS]
  congr 1; ext j; simp [and_comm]

private lemma polyS_pos {k : ℕ} (hk : 2 < k) (i ℓ : Fin k) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j) :
    0 < polyS i ℓ t := by
  have hne : ((Finset.univ.erase ℓ).erase i : Finset (Fin k)).Nonempty := by
    have hcard : 1 ≤ ((Finset.univ.erase ℓ).erase i : Finset (Fin k)).card := by
      have h1 : ((Finset.univ.erase ℓ).erase i : Finset (Fin k)).card ≥
          (Finset.univ.erase ℓ : Finset (Fin k)).card - 1 := Finset.pred_card_le_card_erase
      have h2 : (Finset.univ.erase ℓ : Finset (Fin k)).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ ℓ), Finset.card_univ, Fintype.card_fin]
      omega
    exact Finset.card_pos.mp hcard
  exact Finset.sum_pos (fun j _ => ht j) hne

private def polyF {K : Type} [Field K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (i ℓ : Fin k) (t : Fin k → ℝ) (v : ℝ) : ℝ :=
  Real.exp (polyProf H ℓ (Function.update t i (v * polyS i ℓ t)) / Price.dist (some H) i ℓ)

private def polySigma {K : Type} [Field K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (i ℓ : Fin k) (t : Fin k → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ v : ℝ, 0 < v ∧ r = polyF H i ℓ t v / v }

private def polyCAsymp {K : Type} [Field K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (i ℓ : Fin k) (t : Fin k → ℝ) : ℝ :=
  Price.dist (some H) i ℓ * Real.log (polySigma H i ℓ t / polyS i ℓ t)

private def polyBeta {K : Type} [Field K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (i ℓ : Fin k) (t : Fin k → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ v : ℝ, 0 < v ∧ r = polyF H i ℓ t v - polySigma H i ℓ t * v } /
    polySigma H i ℓ t

private lemma polyF_tripling {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (i ℓ : Fin k) (hiℓ : i ≠ ℓ)
    (hd : 0 < Price.dist (some H) i ℓ) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j)
    {v : ℝ} (hv : 0 < v) :
    2 * polyF H i ℓ t v + polyF H ℓ i t v ≤ polyF H i ℓ t (3 * v + 1) := by
  have hSpos : 0 < polyS i ℓ t := polyS_pos hk i ℓ ht
  have hd_symm : Price.dist (some H) ℓ i = Price.dist (some H) i ℓ := pb_dist_symm (some H) ℓ i
  have htu_i : ∀ s > 0, ∀ j, 0 < Function.update t i s j := fun s hs j => by
    by_cases hji : j = i
    · subst hji; simpa using hs
    · rw [Function.update_of_ne hji]; exact ht j
  have htu_ℓ : ∀ s > 0, ∀ j, 0 < Function.update t ℓ s j := fun s hs j => by
    by_cases hjℓ : j = ℓ
    · subst hjℓ; simpa using hs
    · rw [Function.update_of_ne hjℓ]; exact ht j
  have hlim1 : Tendsto (fun N : ℕ =>
      Real.exp ((Price.eval (some H) (polyMulKObj K ℓ
        (fun j => max 1 ⌊(N : ℝ) * Function.update t i (v * polyS i ℓ t) j⌋₊)) -
        H.scale * Real.log (N : ℝ)) / Price.dist (some H) i ℓ))
      atTop (𝓝 (polyF H i ℓ t v)) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      ((polyProf_tendsto H ℓ (htu_i (v * polyS i ℓ t) (mul_pos hv hSpos))).div_const _)
  have hlim2 : Tendsto (fun N : ℕ =>
      Real.exp ((Price.eval (some H) (polyMulKObj K i
        (fun j => max 1 ⌊(N : ℝ) * Function.update t ℓ (v * polyS i ℓ t) j⌋₊)) -
        H.scale * Real.log (N : ℝ)) / Price.dist (some H) i ℓ))
      atTop (𝓝 (polyF H ℓ i t v)) := by
    have hF_eq : polyF H ℓ i t v =
        Real.exp (polyProf H i (Function.update t ℓ (v * polyS i ℓ t)) / Price.dist (some H) i ℓ) := by
      dsimp only [polyF]; rw [polyS_symm, hd_symm]
    rw [hF_eq]
    exact Real.continuous_exp.continuousAt.tendsto.comp
      ((polyProf_tendsto H i (htu_ℓ (v * polyS i ℓ t) (mul_pos hv hSpos))).div_const _)
  have hlim3 : Tendsto (fun N : ℕ =>
      Real.exp ((Price.eval (some H) (polyMulKObj K ℓ
        (fun j => max 1 ⌊(N : ℝ) * Function.update t i ((3 * v + 1) * polyS i ℓ t) j⌋₊)) -
        H.scale * Real.log (N : ℝ)) / Price.dist (some H) i ℓ))
      atTop (𝓝 (polyF H i ℓ t (3 * v + 1))) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      ((polyProf_tendsto H ℓ (htu_i ((3 * v + 1) * polyS i ℓ t) (mul_pos (by linarith) hSpos))).div_const _)
  refine le_of_tendsto_of_tendsto ((hlim1.const_mul 2).add hlim2) hlim3 ?_
  have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨ℓ, Finset.mem_univ _⟩
  let mt : ℝ := Finset.univ.inf' hne_fin t
  have hmt_pos : 0 < mt := (Finset.lt_inf'_iff hne_fin).mpr fun j _ => ht j
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max (1 / mt) (1 / (v * polyS i ℓ t)))
  filter_upwards [Filter.eventually_ge_atTop (max 1 N0)] with N hN
  have hN_gt : max (1 / mt) (1 / (v * polyS i ℓ t)) < (N : ℝ) :=
    lt_of_lt_of_le hN0 (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hfl_t : ∀ j : Fin k, 1 ≤ ⌊(N : ℝ) * t j⌋₊ := fun j => by
    refine Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr ?_).ne'
    have h1 : 1 < (N : ℝ) * mt := (div_lt_iff₀ hmt_pos).mp (lt_of_le_of_lt (le_max_left _ _) hN_gt)
    have h2 : mt ≤ t j := Finset.inf'_le t (Finset.mem_univ j)
    nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
  have hfl_v : 1 ≤ ⌊(N : ℝ) * (v * polyS i ℓ t)⌋₊ := by
    refine Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr ?_).ne'
    exact le_of_lt ((div_lt_iff₀ (mul_pos hv hSpos)).mp (lt_of_le_of_lt (le_max_right _ _) hN_gt))
  let LN : Fin k → ℕ := fun j => max 1 ⌊(N : ℝ) * t j⌋₊
  let mN : ℕ := max 1 ⌊(N : ℝ) * (v * polyS i ℓ t)⌋₊
  have hLN_pos : ∀ j : Fin k, j ≠ ℓ → 0 < LN j := fun _ _ =>
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hmN_pos : 0 < mN := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hstep := polyMulKObj_three_block_bound hk H i ℓ hiℓ hd LN hLN_pos hmN_pos
  dsimp only at hstep
  have hupd_ℓ_eq : Function.update LN i mN =
      fun j => max 1 ⌊(N : ℝ) * Function.update t i (v * polyS i ℓ t) j⌋₊ := by
    funext j; by_cases hji : j = i
    · subst hji; simp [mN]
    · simp [LN, Function.update_of_ne hji]
  have hupd_i_eq : Function.update LN ℓ mN =
      fun j => max 1 ⌊(N : ℝ) * Function.update t ℓ (v * polyS i ℓ t) j⌋₊ := by
    funext j; by_cases hjℓ : j = ℓ
    · subst hjℓ; simp [mN]
    · simp [LN, Function.update_of_ne hjℓ]
  rw [hupd_ℓ_eq, hupd_i_eq] at hstep
  -- Compare `3 * mN + ∑_{j ∈ S} LN j ≤ max 1 ⌊N * ((3*v + 1) * polyS i ℓ t)⌋₊`!
  have hle_top : ∀ j : Fin k, j ≠ ℓ →
      Function.update LN i (3 * mN + ∑ s ∈ (Finset.univ.erase ℓ).erase i, LN s) j ≤
        max 1 ⌊(N : ℝ) * Function.update t i ((3 * v + 1) * polyS i ℓ t) j⌋₊ := by
    intro j _
    by_cases hji : j = i
    · subst j; simp only [Function.update_self]
      refine le_trans ?_ (le_max_right 1 _)
      refine Nat.le_floor ?_
      have hm_eq : mN = ⌊(N : ℝ) * (v * polyS i ℓ t)⌋₊ := max_eq_right hfl_v
      have hLN_eq : ∀ s : Fin k, LN s = ⌊(N : ℝ) * t s⌋₊ := fun s => max_eq_right (hfl_t s)
      rw [hm_eq]
      simp_rw [hLN_eq]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
      have h1 : (⌊(N : ℝ) * (v * polyS i ℓ t)⌋₊ : ℝ) ≤ (N : ℝ) * (v * polyS i ℓ t) := Nat.floor_le (by positivity)
      have h2 : (∑ s ∈ (Finset.univ.erase ℓ).erase i, (⌊(N : ℝ) * t s⌋₊ : ℝ)) ≤
          ∑ s ∈ (Finset.univ.erase ℓ).erase i, (N : ℝ) * t s :=
        Finset.sum_le_sum fun s _ => Nat.floor_le (by positivity [ht s])
      have h3 : (∑ s ∈ (Finset.univ.erase ℓ).erase i, (N : ℝ) * t s) = (N : ℝ) * polyS i ℓ t := by
        rw [← Finset.mul_sum]; rfl
      have h4 : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rw [h4]
      have h5 : (N : ℝ) * ((3 * v + 1) * polyS i ℓ t) =
          3 * ((N : ℝ) * (v * polyS i ℓ t)) + (N : ℝ) * polyS i ℓ t := by ring
      linarith
    · simp [Function.update_of_ne hji, LN]
  have hL3_pos : ∀ j : Fin k, j ≠ ℓ → 0 < Function.update LN i (3 * mN + ∑ s ∈ (Finset.univ.erase ℓ).erase i, LN s) j := by
    intro j hj; by_cases hji : j = i
    · subst j; simp; omega
    · rw [Function.update_of_ne hji]; exact hLN_pos j hj
  have hmon := pb_eval_mono (some H)
    (polyMulKObj_mono (K := K) (hk := by omega) ℓ hL3_pos hle_top)
    (polyMulKObj_ne_zero (by omega) ℓ _ hL3_pos)
  have hcomb := hstep.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hmon (le_of_lt hd)))
  let sc : ℝ := Real.exp (-(H.scale * Real.log (N : ℝ) / Price.dist (some H) i ℓ))
  have hsc_pos : 0 < sc := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt hsc_pos)
  have hrew : ∀ u : ℝ, Real.exp (u / Price.dist (some H) i ℓ) * sc =
      Real.exp ((u - H.scale * Real.log (N : ℝ)) / Price.dist (some H) i ℓ) := fun u => by
    dsimp only [sc]; rw [← Real.exp_add]; congr 1; ring
  simpa only [Function.comp_apply, add_mul, mul_assoc, hrew] using hmul

private lemma polyF_analysis {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (i ℓ : Fin k) (hiℓ : i ≠ ℓ)
    (hd : 0 < Price.dist (some H) i ℓ) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j) :
    0 < polySigma H i ℓ t ∧
    polySigma H ℓ i t = polySigma H i ℓ t ∧
    Tendsto (fun v => polyF H i ℓ t v / v) atTop (𝓝 (polySigma H i ℓ t)) ∧
    0 ≤ polyBeta H i ℓ t ∧
    polyBeta H i ℓ t + polyBeta H ℓ i t ≤ 1 ∧
    (∀ v > 0, polyF H i ℓ t v ≤ polySigma H i ℓ t * (v + polyBeta H i ℓ t)) ∧
    (∀ v > 0, ∀ h > 0, h * v * polySigma H i ℓ t ≤ polyF H i ℓ t ((1 + h) * v) - polyF H i ℓ t v) := by
  have hSpos : 0 < polyS i ℓ t := polyS_pos hk i ℓ ht
  have hd_symm : Price.dist (some H) ℓ i = Price.dist (some H) i ℓ := pb_dist_symm (some H) ℓ i
  have hd' : 0 < Price.dist (some H) ℓ i := by rw [hd_symm]; exact hd
  have hconc_f : ∀ {x y θ : ℝ}, 0 < x → 0 < y → 0 ≤ θ → θ ≤ 1 →
      (1 - θ) * polyF H i ℓ t x + θ * polyF H i ℓ t y ≤ polyF H i ℓ t ((1 - θ) * x + θ * y) := by
    intro x y θ hx hy hθ0 hθ1
    have hc := (polyProf_exp_concaveOn hk H i ℓ hiℓ hd ht).2
      (mul_pos hx hSpos) (mul_pos hy hSpos) (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
    have hlin : (1 - θ) * (x * polyS i ℓ t) + θ * (y * polyS i ℓ t) = ((1 - θ) * x + θ * y) * polyS i ℓ t := by ring
    simpa only [polyF, smul_eq_mul, hlin] using hc
  have hconc_g : ∀ {x y θ : ℝ}, 0 < x → 0 < y → 0 ≤ θ → θ ≤ 1 →
      (1 - θ) * polyF H ℓ i t x + θ * polyF H ℓ i t y ≤ polyF H ℓ i t ((1 - θ) * x + θ * y) := by
    intro x y θ hx hy hθ0 hθ1
    have hSpos' : 0 < polyS ℓ i t := polyS_pos hk ℓ i ht
    have hc := (polyProf_exp_concaveOn hk H ℓ i hiℓ.symm hd' ht).2
      (mul_pos hx hSpos') (mul_pos hy hSpos') (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
    have hlin : (1 - θ) * (x * polyS ℓ i t) + θ * (y * polyS ℓ i t) = ((1 - θ) * x + θ * y) * polyS ℓ i t := by ring
    simpa only [polyF, smul_eq_mul, hlin] using hc
  exact concave_tripling_analysis
    (fun _ _ => Real.exp_pos _) (fun _ _ => Real.exp_pos _)
    hconc_f hconc_g
    (fun _ hv => polyF_tripling hk H i ℓ hiℓ hd ht hv)
    (fun _ hv => polyF_tripling hk H ℓ i hiℓ.symm hd' ht hv)

private lemma polyCAsymp_tendsto {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (i ℓ : Fin k) (hiℓ : i ≠ ℓ)
    (hd : 0 < Price.dist (some H) i ℓ) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j) :
    Tendsto (fun m : ℝ => polyProf H ℓ (Function.update t i m) - Price.dist (some H) i ℓ * Real.log m)
      atTop (𝓝 (polyCAsymp H i ℓ t)) := by
  have hSpos : 0 < polyS i ℓ t := polyS_pos hk i ℓ ht
  obtain ⟨hσ_pos, _, hlim, _, _, _, _⟩ := polyF_analysis hk H i ℓ hiℓ hd ht
  have hdiv_atTop : Tendsto (fun m : ℝ => m / polyS i ℓ t) atTop atTop :=
    tendsto_id.atTop_div_const hSpos
  have h1 : Tendsto (fun m : ℝ => polyF H i ℓ t (m / polyS i ℓ t) / (m / polyS i ℓ t) / polyS i ℓ t)
      atTop (𝓝 (polySigma H i ℓ t / polyS i ℓ t)) :=
    (hlim.comp hdiv_atTop).div_const (polyS i ℓ t)
  have hlog : Tendsto (fun m : ℝ =>
      Price.dist (some H) i ℓ * Real.log (polyF H i ℓ t (m / polyS i ℓ t) / (m / polyS i ℓ t) / polyS i ℓ t))
      atTop (𝓝 (polyCAsymp H i ℓ t)) :=
    (Real.continuousAt_log (ne_of_gt (div_pos hσ_pos hSpos))).tendsto.comp h1 |>.const_mul _
  refine hlog.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with m hm
  have hms : (m / polyS i ℓ t) * polyS i ℓ t = m := div_mul_cancel₀ m (ne_of_gt hSpos)
  have hden : (m / polyS i ℓ t) * polyS i ℓ t = m := hms
  have harg : polyF H i ℓ t (m / polyS i ℓ t) / (m / polyS i ℓ t) / polyS i ℓ t =
      Real.exp (polyProf H ℓ (Function.update t i m) / Price.dist (some H) i ℓ) / m := by
    dsimp only [polyF]; rw [hms, div_div, hden]
  rw [harg, Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hm), Real.log_exp]
  field_simp [ne_of_gt hd]

private lemma polyCAsymp_symm {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (i ℓ : Fin k) (hiℓ : i ≠ ℓ)
    (hd : 0 < Price.dist (some H) i ℓ) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j) :
    polyCAsymp H i ℓ t = polyCAsymp H ℓ i t := by
  have hσ := (polyF_analysis hk H i ℓ hiℓ hd ht).2.1
  dsimp only [polyCAsymp]
  rw [pb_dist_symm (some H) i ℓ, polyS_symm i ℓ t, hσ]

private lemma polyCAsymp_indep {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (i ℓ : Fin k) (hiℓ : i ≠ ℓ)
    (hd : 0 < Price.dist (some H) i ℓ) {t t' : Fin k → ℝ}
    (ht : ∀ j, 0 < t j) (ht' : ∀ j, 0 < t' j)
    (heq : ∀ j, j ≠ i → j ≠ ℓ → t j = t' j) :
    polyCAsymp H i ℓ t = polyCAsymp H i ℓ t' := by
  have h1 := polyCAsymp_tendsto hk H i ℓ hiℓ hd ht
  have h2 := polyCAsymp_tendsto hk H i ℓ hiℓ hd ht'
  have h1' : Tendsto (fun m : ℝ => polyProf H ℓ (Function.update t' i m) - Price.dist (some H) i ℓ * Real.log m)
      atTop (𝓝 (polyCAsymp H i ℓ t)) := by
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with m hm
    congr 1
    refine polyProf_indep_out H ℓ (fun j => by by_cases h : j = i <;> simp [h, hm, ht])
      (fun j => by by_cases h : j = i <;> simp [h, hm, ht']) fun j hj => ?_
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, heq j hji hj]
  exact tendsto_nhds_unique h1' h2

private lemma polyCAsymp_mono {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (i ℓ : Fin k) (hiℓ : i ≠ ℓ)
    (hd : 0 < Price.dist (some H) i ℓ) {t t' : Fin k → ℝ}
    (ht : ∀ j, 0 < t j) (hle : ∀ j, t j ≤ t' j) :
    polyCAsymp H i ℓ t ≤ polyCAsymp H i ℓ t' := by
  have ht' : ∀ j, 0 < t' j := fun j => lt_of_lt_of_le (ht j) (hle j)
  refine le_of_tendsto_of_tendsto (polyCAsymp_tendsto hk H i ℓ hiℓ hd ht)
    (polyCAsymp_tendsto hk H i ℓ hiℓ hd ht') ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with m hm
  have hmon := polyProf_mono H ℓ (t := Function.update t i m) (t' := Function.update t' i m)
    (fun j => by by_cases h : j = i <;> simp [h, hm, ht])
    (fun j => by by_cases h : j = i <;> simp [h, hle])
  linarith

private lemma polyCAsymp_hom {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (i ℓ : Fin k) (hiℓ : i ≠ ℓ)
    (hd : 0 < Price.dist (some H) i ℓ) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j)
    {lam : ℝ} (hlam : 0 < lam) :
    polyCAsymp H i ℓ (fun j => lam * t j) =
      polyCAsymp H i ℓ t + (H.scale - Price.dist (some H) i ℓ) * Real.log lam := by
  have ht' : ∀ j, 0 < lam * t j := fun j => mul_pos hlam (ht j)
  have hL := (polyCAsymp_tendsto hk H i ℓ hiℓ hd ht').comp (tendsto_id.const_mul_atTop hlam)
  have hR : Tendsto (fun m : ℝ =>
      (polyProf H ℓ (Function.update t i m) - Price.dist (some H) i ℓ * Real.log m) +
        (H.scale - Price.dist (some H) i ℓ) * Real.log lam)
      atTop (𝓝 (polyCAsymp H i ℓ t + (H.scale - Price.dist (some H) i ℓ) * Real.log lam)) :=
    (polyCAsymp_tendsto hk H i ℓ hiℓ hd ht).add tendsto_const_nhds
  have hL' : Tendsto (fun m : ℝ =>
      (polyProf H ℓ (Function.update t i m) - Price.dist (some H) i ℓ * Real.log m) +
        (H.scale - Price.dist (some H) i ℓ) * Real.log lam)
      atTop (𝓝 (polyCAsymp H i ℓ (fun j => lam * t j))) := by
    refine hL.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with m hm
    simp only [Function.comp_apply, id_eq]
    have hupd : Function.update (fun j => lam * t j) i (lam * m) =
        fun j => lam * Function.update t i m j := by
      funext j; by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji]
    rw [hupd, polyProf_hom H ℓ (fun j => by by_cases h : j = i <;> simp [h, hm, ht]) hlam,
      Real.log_mul (ne_of_gt hlam) (ne_of_gt hm)]
    ring
  exact tendsto_nhds_unique hL' hR

private lemma polyCAsymp_continuousOn {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (i ℓ : Fin k) (hiℓ : i ≠ ℓ)
    (hd : 0 < Price.dist (some H) i ℓ) :
    ContinuousOn (polyCAsymp H i ℓ) { t : Fin k → ℝ | ∀ j, 0 < t j } :=
  continuousOn_of_mono_logHom (by omega)
    (fun _ _ ht hle => polyCAsymp_mono hk H i ℓ hiℓ hd ht hle)
    (fun _ ht _ hlam => polyCAsymp_hom hk H i ℓ hiℓ hd ht hlam)

private lemma polyBeta_bounds_and_upper {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (i ℓ : Fin k) (hiℓ : i ≠ ℓ)
    (hd : 0 < Price.dist (some H) i ℓ) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j) :
    0 ≤ polyBeta H i ℓ t ∧
    polyBeta H i ℓ t + polyBeta H ℓ i t ≤ 1 ∧
    polyProf H ℓ t ≤ polyCAsymp H i ℓ t +
      Price.dist (some H) i ℓ *
        Real.log (t i + polyBeta H i ℓ t * ∑ j ∈ (Finset.univ.erase i).erase ℓ, t j) := by
  have hSpos : 0 < polyS i ℓ t := polyS_pos hk i ℓ ht
  obtain ⟨hσ_pos, _, _, hβ_nn, hβ_sum, hupper, _⟩ := polyF_analysis hk H i ℓ hiℓ hd ht
  refine ⟨hβ_nn, hβ_sum, ?_⟩
  let v0 : ℝ := t i / polyS i ℓ t
  have hv0_pos : 0 < v0 := div_pos (ht i) hSpos
  have hup := hupper v0 hv0_pos
  have hv0_eq : v0 * polyS i ℓ t = t i := div_mul_cancel₀ (t i) (ne_of_gt hSpos)
  have hF0 : polyF H i ℓ t v0 = Real.exp (polyProf H ℓ t / Price.dist (some H) i ℓ) := by
    dsimp only [polyF]; rw [hv0_eq, Function.update_eq_self]
  rw [hF0] at hup
  have hS_eq : (∑ j ∈ (Finset.univ.erase i).erase ℓ, t j) = polyS i ℓ t := (polyS_symm i ℓ t).symm
  rw [hS_eq]
  have hrhs_eq : polySigma H i ℓ t * (v0 + polyBeta H i ℓ t) =
      (polySigma H i ℓ t / polyS i ℓ t) * (t i + polyBeta H i ℓ t * polyS i ℓ t) := by
    dsimp only [v0]; field_simp [ne_of_gt hSpos]
  rw [hrhs_eq] at hup
  have hpos_arg : 0 < t i + polyBeta H i ℓ t * polyS i ℓ t := by nlinarith [ht i]
  have hlog := Real.log_le_log (Real.exp_pos _) hup
  rw [Real.log_exp, Real.log_mul (ne_of_gt (div_pos hσ_pos hSpos)) (ne_of_gt hpos_arg)] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hd)
  have hL : Price.dist (some H) i ℓ * (polyProf H ℓ t / Price.dist (some H) i ℓ) = polyProf H ℓ t :=
    mul_div_cancel₀ _ (ne_of_gt hd)
  dsimp only [polyCAsymp]
  linarith

private lemma polyProf_secant_lower {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (i ℓ : Fin k) (hiℓ : i ≠ ℓ)
    (hd : 0 < Price.dist (some H) i ℓ) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j)
    {h : ℝ} (hh : 0 < h) :
    Price.dist (some H) i ℓ *
      Real.log (1 + h * t i * Real.exp ((polyCAsymp H i ℓ t - polyProf H ℓ t) / Price.dist (some H) i ℓ)) ≤
      polyProf H ℓ (Function.update t i ((1 + h) * t i)) - polyProf H ℓ t := by
  have hSpos : 0 < polyS i ℓ t := polyS_pos hk i ℓ ht
  obtain ⟨hσ_pos, _, _, _, _, _, hsec⟩ := polyF_analysis hk H i ℓ hiℓ hd ht
  let v0 : ℝ := t i / polyS i ℓ t
  have hv0_pos : 0 < v0 := div_pos (ht i) hSpos
  have hstep := hsec v0 hv0_pos h hh
  have hv0_eq : v0 * polyS i ℓ t = t i := div_mul_cancel₀ (t i) (ne_of_gt hSpos)
  have hF0 : polyF H i ℓ t v0 = Real.exp (polyProf H ℓ t / Price.dist (some H) i ℓ) := by
    dsimp only [polyF]; rw [hv0_eq, Function.update_eq_self]
  have hF1 : polyF H i ℓ t ((1 + h) * v0) =
      Real.exp (polyProf H ℓ (Function.update t i ((1 + h) * t i)) / Price.dist (some H) i ℓ) := by
    dsimp only [polyF]; rw [mul_assoc, hv0_eq]
  rw [hF0, hF1] at hstep
  have hσ_exp : polySigma H i ℓ t / polyS i ℓ t =
      Real.exp (polyCAsymp H i ℓ t / Price.dist (some H) i ℓ) := by
    dsimp only [polyCAsymp]
    rw [mul_div_cancel_left₀ _ (ne_of_gt hd), Real.exp_log (div_pos hσ_pos hSpos)]
  have hA : h * v0 * polySigma H i ℓ t =
      h * t i * Real.exp (polyCAsymp H i ℓ t / Price.dist (some H) i ℓ) := by
    rw [← hσ_exp]; dsimp only [v0]; ring
  rw [hA] at hstep
  have hexp_pos : 0 < Real.exp (polyProf H ℓ t / Price.dist (some H) i ℓ) := Real.exp_pos _
  have hdiv : 1 + h * t i * Real.exp ((polyCAsymp H i ℓ t - polyProf H ℓ t) / Price.dist (some H) i ℓ) ≤
      Real.exp ((polyProf H ℓ (Function.update t i ((1 + h) * t i)) - polyProf H ℓ t) / Price.dist (some H) i ℓ) := by
    have h1 : Real.exp (polyProf H ℓ t / Price.dist (some H) i ℓ) +
        h * t i * Real.exp (polyCAsymp H i ℓ t / Price.dist (some H) i ℓ) ≤
        Real.exp (polyProf H ℓ (Function.update t i ((1 + h) * t i)) / Price.dist (some H) i ℓ) := by linarith
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hexp_pos)
    have hL : (Real.exp (polyProf H ℓ t / Price.dist (some H) i ℓ) +
        h * t i * Real.exp (polyCAsymp H i ℓ t / Price.dist (some H) i ℓ)) /
        Real.exp (polyProf H ℓ t / Price.dist (some H) i ℓ) =
        1 + h * t i * Real.exp ((polyCAsymp H i ℓ t - polyProf H ℓ t) / Price.dist (some H) i ℓ) := by
      rw [add_div, div_self (ne_of_gt hexp_pos), mul_div_assoc, ← Real.exp_sub, sub_div]
    have hR : Real.exp (polyProf H ℓ (Function.update t i ((1 + h) * t i)) / Price.dist (some H) i ℓ) /
        Real.exp (polyProf H ℓ t / Price.dist (some H) i ℓ) =
        Real.exp ((polyProf H ℓ (Function.update t i ((1 + h) * t i)) - polyProf H ℓ t) / Price.dist (some H) i ℓ) := by
      rw [← Real.exp_sub, sub_div]
    rw [hL, hR] at h2; exact h2
  have hpos_lhs : 0 < 1 + h * t i * Real.exp ((polyCAsymp H i ℓ t - polyProf H ℓ t) / Price.dist (some H) i ℓ) := by
    positivity [ht i]
  have hlog := Real.log_le_log hpos_lhs hdiv
  rw [Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hd)
  rwa [mul_div_cancel₀ _ (ne_of_gt hd)] at hmul

private lemma edgeObj_relabel_perm_iso {K : Type} [Field K] {k : ℕ}
    (σ : Equiv.Perm (Fin k)) {i ℓ : Fin k} (hiℓ : i ≠ ℓ) (q : ℕ) :
    MME.TensorObj.Isomorphic (relabelObj K σ (edgeObj K k i ℓ q))
      (edgeObj K k (σ i) (σ ℓ) q) := by
  have hiℓ' : σ i ≠ σ ℓ := fun h => hiℓ (σ.injective h)
  rw [edgeObj_eq_coordTensor hiℓ q, edgeObj_eq_coordTensor hiℓ' q]
  refine (relabelObj_perm_iso_coordTensor σ _ _).trans ?_
  have hdims : ∀ s : Fin k,
      (if σ.symm s = i ∨ σ.symm s = ℓ then q else 1) = (if s = σ i ∨ s = σ ℓ then q else 1) := by
    intro s; refine if_congr ?_ rfl rfl
    constructor
    · rintro (h | h)
      · left; exact σ.symm_apply_eq.mp h
      · right; exact σ.symm_apply_eq.mp h
    · rintro (rfl | rfl) <;> simp
  exact coordTensor_iso_of_equiv (fun s => finCongr (hdims s)) _ _ fun idx => by
    simp only [finCongr_apply, Fin.val_cast]

private lemma dist_relabel_perm {K : Type} [Field K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (σ : Equiv.Perm (Fin k))
    (hσ : ∀ X : MME.TensorObj K k, X.t ≠ 0 →
      Price.eval (some H) (relabelObj K σ X) = Price.eval (some H) X)
    (i ℓ : Fin k) :
    Price.dist (some H) (σ i) (σ ℓ) = Price.dist (some H) i ℓ := by
  by_cases hiℓ : i = ℓ
  · subst hiℓ
    rw [(SimpleOmega94.price_basics.2.2.1 K hk (some H)).1 (σ i),
      (SimpleOmega94.price_basics.2.2.1 K hk (some H)).1 i]
  · unfold Price.dist; congr 1
    have hiso := edgeObj_relabel_perm_iso (K := K) σ hiℓ 2
    have hiℓ' : σ i ≠ σ ℓ := fun h => hiℓ (σ.injective h)
    have hrel_ne : (relabelObj K σ (edgeObj K k i ℓ 2)).t ≠ 0 := by
      intro h0; obtain ⟨f, hf⟩ := hiso.2; rw [h0, map_zero] at hf
      exact edgeObj_ne_zero hiℓ' (by omega) hf.symm
    exact (pb_eval_iso (some H) hiso hrel_ne (edgeObj_ne_zero hiℓ' (by omega))).symm.trans
      (hσ (edgeObj K k i ℓ 2) (edgeObj_ne_zero hiℓ (by omega)))

private lemma polyCAsymp_relabel_perm {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (σ : Equiv.Perm (Fin k))
    (hσ : ∀ X : MME.TensorObj K k, X.t ≠ 0 →
      Price.eval (some H) (relabelObj K σ X) = Price.eval (some H) X)
    (i ℓ : Fin k) (hiℓ : i ≠ ℓ) (hd : 0 < Price.dist (some H) i ℓ)
    {t : Fin k → ℝ} (ht : ∀ j, 0 < t j) :
    polyCAsymp H (σ i) (σ ℓ) (t ∘ σ.symm) = polyCAsymp H i ℓ t := by
  have hiℓ' : σ i ≠ σ ℓ := fun h => hiℓ (σ.injective h)
  have hd_eq : Price.dist (some H) (σ i) (σ ℓ) = Price.dist (some H) i ℓ :=
    dist_relabel_perm H σ hσ i ℓ
  have hd' : 0 < Price.dist (some H) (σ i) (σ ℓ) := by rw [hd_eq]; exact hd
  have ht' : ∀ j, 0 < (t ∘ σ.symm) j := fun j => ht (σ.symm j)
  have h1 := polyCAsymp_tendsto hk H (σ i) (σ ℓ) hiℓ' hd' ht'
  have h2 := polyCAsymp_tendsto hk H i ℓ hiℓ hd ht
  have h1' : Tendsto (fun m : ℝ => polyProf H ℓ (Function.update t i m) - Price.dist (some H) i ℓ * Real.log m)
      atTop (𝓝 (polyCAsymp H (σ i) (σ ℓ) (t ∘ σ.symm))) := by
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with m hm
    have hupd : Function.update (t ∘ σ.symm) (σ i) m = Function.update t i m ∘ σ.symm := by
      funext j; by_cases hj : j = σ i
      · subst hj; simp
      · have hj' : σ.symm j ≠ i := fun h => hj (by simpa [h] using (σ.apply_symm_apply j).symm)
        simp [Function.update_of_ne hj, Function.update_of_ne hj']
    rw [hupd, polyProf_relabel_perm H σ hσ ℓ (fun j => by by_cases h : j = i <;> simp [h, hm, ht]), hd_eq]
  exact tendsto_nhds_unique h1' h2

private lemma polyBeta_relabel_perm {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (σ : Equiv.Perm (Fin k))
    (hσ : ∀ X : MME.TensorObj K k, X.t ≠ 0 →
      Price.eval (some H) (relabelObj K σ X) = Price.eval (some H) X)
    (i ℓ : Fin k) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j) :
    polyBeta H (σ i) (σ ℓ) (t ∘ σ.symm) = polyBeta H i ℓ t := by
  have hS_eq : polyS (σ i) (σ ℓ) (t ∘ σ.symm) = polyS i ℓ t := by
    dsimp only [polyS]
    refine Finset.sum_nbij (fun j => σ.symm j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
      exact ⟨fun h => hj.1 (by simpa [h] using (σ.apply_symm_apply j).symm),
        fun h => hj.2 (by simpa [h] using (σ.apply_symm_apply j).symm)⟩
    · intro j₁ _ j₂ _ h; exact σ.symm.injective h
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hj
      refine ⟨σ j, ?_, σ.symm_apply_apply j⟩
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => hj.1 (σ.injective h), fun h => hj.2 (σ.injective h)⟩
    · intro j _; rfl
  have hF_eq : ∀ v : ℝ, 0 < v → polyF H (σ i) (σ ℓ) (t ∘ σ.symm) v = polyF H i ℓ t v := by
    intro v hv
    dsimp only [polyF]
    rw [hS_eq, dist_relabel_perm H σ hσ i ℓ]
    have hupd : Function.update (t ∘ σ.symm) (σ i) (v * polyS i ℓ t) =
        Function.update t i (v * polyS i ℓ t) ∘ σ.symm := by
      funext j; by_cases hj : j = σ i
      · subst hj; simp
      · have hj' : σ.symm j ≠ i := fun h => hj (by simpa [h] using (σ.apply_symm_apply j).symm)
        simp [Function.update_of_ne hj, Function.update_of_ne hj']
    rw [hupd, polyProf_relabel_perm H σ hσ ℓ
      (fun j => by by_cases h : j = i <;> simp [h, mul_pos hv (polyS_pos hk i ℓ ht), ht])]
  have hσ_eq : polySigma H (σ i) (σ ℓ) (t ∘ σ.symm) = polySigma H i ℓ t := by
    dsimp only [polySigma]; congr 1; ext r
    exact ⟨fun ⟨v, hv, hr⟩ => ⟨v, hv, by rw [← hF_eq v hv]; exact hr⟩,
      fun ⟨v, hv, hr⟩ => ⟨v, hv, by rw [hF_eq v hv]; exact hr⟩⟩
  dsimp only [polyBeta]; rw [hσ_eq]; congr 2; ext r
  exact ⟨fun ⟨v, hv, hr⟩ => ⟨v, hv, by rw [← hF_eq v hv]; exact hr⟩,
    fun ⟨v, hv, hr⟩ => ⟨v, hv, by rw [hF_eq v hv]; exact hr⟩⟩

/-! ## Section 4: Telescoping Euler bound, `$k$-star` bound, near-contact rigidity, and explicit `k = 3` bound -/

/-! ### 4.1: `(k - 1)`-step telescoping Euler inequality -/

private lemma euler_ineq {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega))
    (hdist_pos : ∀ i j : Fin k, i ≠ j → 0 < Price.dist (some H) i j)
    (ℓ : Fin k) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j) :
    ∑ i ∈ Finset.univ.erase ℓ,
      Price.dist (some H) i ℓ * t i *
        Real.exp ((polyCAsymp H i ℓ t - polyProf H ℓ t) / Price.dist (some H) i ℓ) ≤ H.scale := by
  let L : List (Fin k) := (Finset.univ.erase ℓ).toList
  have hL_nd : L.Nodup := Finset.nodup_toList _
  have hL_mem : ∀ j : Fin k, j ∈ L ↔ j ≠ ℓ := fun j => by
    simp [L]
  let tm (m : ℕ) (h : ℝ) : Fin k → ℝ := fun j =>
    if j ∈ L.take m then (1 + h) * t j else t j
  have htm_pos : ∀ (m : ℕ) {h : ℝ}, 0 < h → ∀ j : Fin k, 0 < tm m h j := by
    intro m h hh j
    dsimp only [tm]; split_ifs
    · exact mul_pos (by linarith) (ht j)
    · exact ht j
  -- Rewrite LHS as sum over `m : Fin L.length`!
  have hLHS_eq : (∑ i ∈ Finset.univ.erase ℓ,
        Price.dist (some H) i ℓ * t i *
          Real.exp ((polyCAsymp H i ℓ t - polyProf H ℓ t) / Price.dist (some H) i ℓ)) =
      ∑ m : Fin L.length,
        Price.dist (some H) L[m.1] ℓ * t L[m.1] *
          Real.exp ((polyCAsymp H L[m.1] ℓ t - polyProf H ℓ t) / Price.dist (some H) L[m.1] ℓ) := by
    symm
    refine Finset.sum_nbij (fun m : Fin L.length => L[m.1]) ?_ ?_ ?_ ?_
    · intro m _
      exact Finset.mem_erase.mpr ⟨(hL_mem L[m.1]).mp (List.getElem_mem m.2), Finset.mem_univ _⟩
    · intro m₁ _ m₂ _ h
      exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hi
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((hL_mem i).mpr hi)
      exact ⟨⟨idx, hidx⟩, Finset.mem_coe.mpr (Finset.mem_univ _), hget⟩
    · intro m _; rfl
  rw [hLHS_eq]
  -- For any `h > 0`, prove `∑ m : Fin L.length, d * (A_m(h) / (1 + h * A_m(h))) ≤ H.scale`!
  let A (m : Fin L.length) (h : ℝ) : ℝ :=
    t L[m.1] * Real.exp ((polyCAsymp H L[m.1] ℓ (tm m.1 h) - polyProf H ℓ (tm m.1 h)) /
      Price.dist (some H) L[m.1] ℓ)
  have hstep_h : ∀ h : ℝ, 0 < h →
      ∑ m : Fin L.length, Price.dist (some H) L[m.1] ℓ * (A m h / (1 + h * A m h)) ≤ H.scale := by
    intro h hh
    have hstep_m : ∀ m : Fin L.length,
        h * (Price.dist (some H) L[m.1] ℓ * (A m h / (1 + h * A m h))) ≤
          polyProf H ℓ (tm (m.1 + 1) h) - polyProf H ℓ (tm m.1 h) := by
      intro m
      let im : Fin k := L[m.1]
      have him_ne : im ≠ ℓ := (hL_mem im).mp (List.getElem_mem m.2)
      have hnot_mem : im ∉ L.take m.1 := by
        intro hmem
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
        have hj_lt : j < m.1 := by
          have := List.length_take_le m.1 L; omega
        rw [List.getElem_take] at hget
        have hEq := (List.Nodup.getElem_inj_iff hL_nd).mp hget
        omega
      have hupd_eq : tm (m.1 + 1) h = Function.update (tm m.1 h) im ((1 + h) * tm m.1 h im) := by
        funext j
        have htake : L.take (m.1 + 1) = L.take m.1 ++ [im] := List.take_succ_eq_append_getElem m.2
        by_cases hj : j = im
        · subst hj
          simp [tm, htake, hnot_mem]
        · simp [tm, htake, hj]
      have htm_im : tm m.1 h im = t im := by dsimp only [tm]; rw [if_neg hnot_mem]
      have hsec := polyProf_secant_lower hk H im ℓ him_ne (hdist_pos im ℓ him_ne)
        (htm_pos m.1 hh) hh
      rw [← hupd_eq, htm_im] at hsec
      have hA_pos : 0 < A m h := mul_pos (ht im) (Real.exp_pos _)
      have hlog_ge : (h * A m h) / (1 + h * A m h) ≤ Real.log (1 + h * A m h) := by
        have h1p : 0 < 1 + h * A m h := by positivity
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1p)
        rw [Real.log_inv] at h1
        have heq : 1 - (1 + h * A m h)⁻¹ = (h * A m h) / (1 + h * A m h) := by
          field_simp [ne_of_gt h1p]; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlog_ge (le_of_lt (hdist_pos im ℓ him_ne))
      have hrew : h * (Price.dist (some H) im ℓ * (A m h / (1 + h * A m h))) =
          Price.dist (some H) im ℓ * ((h * A m h) / (1 + h * A m h)) := by ring
      have hsec' : Price.dist (some H) im ℓ * Real.log (1 + h * A m h) ≤
          polyProf H ℓ (tm (m.1 + 1) h) - polyProf H ℓ (tm m.1 h) := by
        simpa only [A, im, mul_assoc] using hsec
      rw [hrew]
      exact hmul.trans hsec'
    have hsum_le : ∑ m : Fin L.length, h * (Price.dist (some H) L[m.1] ℓ * (A m h / (1 + h * A m h))) ≤
        ∑ m : Fin L.length, (polyProf H ℓ (tm (m.1 + 1) h) - polyProf H ℓ (tm m.1 h)) :=
      Finset.sum_le_sum fun m _ => hstep_m m
    have htele : (∑ m : Fin L.length, (polyProf H ℓ (tm (m.1 + 1) h) - polyProf H ℓ (tm m.1 h))) =
        polyProf H ℓ (tm L.length h) - polyProf H ℓ (tm 0 h) := by
      rw [Fin.sum_univ_eq_sum_range (fun m => polyProf H ℓ (tm (m + 1) h) - polyProf H ℓ (tm m h))]
      exact Finset.sum_range_sub (fun m => polyProf H ℓ (tm m h)) L.length
    have htm0 : tm 0 h = t := by funext j; simp [tm]
    have htmEnd : polyProf H ℓ (tm L.length h) = polyProf H ℓ (fun j => (1 + h) * t j) := by
      refine polyProf_indep_out H ℓ (htm_pos L.length hh) (fun j => mul_pos (by linarith) (ht j)) fun j hj => ?_
      dsimp only [tm]; rw [List.take_length, if_pos ((hL_mem j).mpr hj)]
    rw [htele, htm0, htmEnd, polyProf_hom H ℓ ht (by linarith : 0 < 1 + h),
      add_sub_cancel_left, ← Finset.mul_sum] at hsum_le
    have hlog_le : Real.log (1 + h) ≤ h := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + h); linarith
    have hR : H.scale * Real.log (1 + h) ≤ h * H.scale := by
      have := mul_le_mul_of_nonneg_left hlog_le (le_of_lt H.scale_pos); linarith
    have hcomb := hsum_le.trans hR
    exact le_of_mul_le_mul_left hcomb hh
  -- Send `h = 1 / (n + 1 : ℝ) → 0`!
  let hn : ℕ → ℝ := fun n => 1 / ((n + 1 : ℕ) : ℝ)
  have hhn_pos : ∀ n : ℕ, 0 < hn n := fun n => div_pos zero_lt_one (by exact_mod_cast Nat.succ_pos n)
  have hhn_t0 : Tendsto hn atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).congr fun n => by
        push_cast; ring)
  have hterm_lim : ∀ m : Fin L.length,
      Tendsto (fun n : ℕ => Price.dist (some H) L[m.1] ℓ * (A m (hn n) / (1 + hn n * A m (hn n))))
        atTop (𝓝 (Price.dist (some H) L[m.1] ℓ * t L[m.1] *
          Real.exp ((polyCAsymp H L[m.1] ℓ t - polyProf H ℓ t) / Price.dist (some H) L[m.1] ℓ))) := by
    intro m
    let im : Fin k := L[m.1]
    have him_ne : im ≠ ℓ := (hL_mem im).mp (List.getElem_mem m.2)
    have htm_lim : Tendsto (fun n : ℕ => tm m.1 (hn n)) atTop (𝓝 t) := by
      rw [tendsto_pi_nhds]; intro j
      dsimp only [tm]; split_ifs
      · simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hhn_t0).mul_const (t j))
      · exact tendsto_const_nhds
    have hopen : IsOpen { u : Fin k → ℝ | ∀ j, 0 < u j } := by
      have heq : { u : Fin k → ℝ | ∀ j, 0 < u j } = ⋂ j : Fin k, (fun u : Fin k → ℝ => u j) ⁻¹' Set.Ioi 0 := by
        ext u; simp
      rw [heq]; exact isOpen_iInter_of_finite fun j => isOpen_Ioi.preimage (continuous_apply j)
    have hP_lim : Tendsto (fun n : ℕ => polyProf H ℓ (tm m.1 (hn n))) atTop (𝓝 (polyProf H ℓ t)) :=
      ((polyProf_continuousOn H ℓ).continuousAt (hopen.mem_nhds ht)).tendsto.comp htm_lim
    have hc_lim : Tendsto (fun n : ℕ => polyCAsymp H im ℓ (tm m.1 (hn n))) atTop (𝓝 (polyCAsymp H im ℓ t)) :=
      ((polyCAsymp_continuousOn hk H im ℓ him_ne (hdist_pos im ℓ him_ne)).continuousAt
        (hopen.mem_nhds ht)).tendsto.comp htm_lim
    have hA_lim : Tendsto (fun n : ℕ => A m (hn n)) atTop
        (𝓝 (t im * Real.exp ((polyCAsymp H im ℓ t - polyProf H ℓ t) / Price.dist (some H) im ℓ))) :=
      (Real.continuous_exp.continuousAt.tendsto.comp ((hc_lim.sub hP_lim).div_const _)).const_mul _
    have hfrac : Tendsto (fun n : ℕ => A m (hn n) / (1 + hn n * A m (hn n))) atTop
        (𝓝 ((t im * Real.exp ((polyCAsymp H im ℓ t - polyProf H ℓ t) / Price.dist (some H) im ℓ)) / (1 + 0 * _))) :=
      hA_lim.div (tendsto_const_nhds.add (hhn_t0.mul hA_lim)) (by simp)
    simp only [zero_mul, add_zero, div_one] at hfrac
    simpa only [mul_assoc] using hfrac.const_mul (Price.dist (some H) im ℓ)
  have hsum_lim := tendsto_finsetSum Finset.univ fun m _ => hterm_lim m
  exact le_of_tendsto hsum_lim (Filter.Eventually.of_forall fun n => hstep_h (hn n) (hhn_pos n))

/-! ### 4.2: Elementary non-calculus inequalities -/

private lemma inv_one_add_mul_exp_ge {r s : ℝ} (hr_lo : -1 < r) (hr_hi : r ≤ 1) (hs : 0 ≤ s) :
    1 - r + r ^ 2 / 2 + s / 2 ≤ (1 + r)⁻¹ * Real.exp s := by
  have h1r : 0 < 1 + r := by linarith
  have hexp : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have h1 : (1 + r) * (1 - r + r ^ 2 / 2 + s / 2) ≤ 1 + s := by
    have hsq : 0 ≤ r ^ 2 * (1 - r) / 2 := by nlinarith [sq_nonneg r]
    have hs1 : (1 + r) * (s / 2) ≤ s := by nlinarith
    nlinarith
  have h2 : 1 - r + r ^ 2 / 2 + s / 2 ≤ (1 + r)⁻¹ * (1 + s) := by
    rw [inv_mul_eq_div, le_div_iff₀ h1r]; linarith
  exact h2.trans (mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (le_of_lt h1r)))

private lemma sub_log_one_add_bounds {r η : ℝ} (hη : 0 < η) (h1r : η ≤ 1 + r) :
    0 ≤ r - Real.log (1 + r) ∧ r - Real.log (1 + r) ≤ r ^ 2 / η := by
  have h1r_pos : 0 < 1 + r := lt_of_lt_of_le hη h1r
  have hlo : Real.log (1 + r) ≤ r := by linarith [Real.log_le_sub_one_of_pos h1r_pos]
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1r_pos)
  rw [Real.log_inv] at hinv
  have hhi : r - Real.log (1 + r) ≤ r ^ 2 / (1 + r) := by
    have heq : r + ((1 + r)⁻¹ - 1) = r ^ 2 / (1 + r) := by field_simp [ne_of_gt h1r_pos]; ring
    linarith
  have hdiv : r ^ 2 / (1 + r) ≤ r ^ 2 / η :=
    div_le_div_of_nonneg_left (sq_nonneg r) hη h1r
  exact ⟨by linarith, hhi.trans hdiv⟩

private lemma abs_log_one_add_le_two_mul {r : ℝ} (hr : |r| ≤ 1 / 2) :
    |Real.log (1 + r)| ≤ 2 * |r| := by
  rw [abs_le] at hr ⊢
  have h1r : (1 / 2 : ℝ) ≤ 1 + r := by linarith
  have h1r_pos : 0 < 1 + r := by linarith
  have hhi : Real.log (1 + r) ≤ r := by linarith [Real.log_le_sub_one_of_pos h1r_pos]
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1r_pos)
  rw [Real.log_inv] at hinv
  have hlo : -Real.log (1 + r) ≤ 2 * |r| := by
    have heq : (1 + r)⁻¹ - 1 = (-r) / (1 + r) := by field_simp [ne_of_gt h1r_pos]; ring
    have hle : (-r) / (1 + r) ≤ |r| / (1 / 2) := by
      calc (-r) / (1 + r) ≤ |r| / (1 + r) := div_le_div_of_nonneg_right (neg_le_abs r) (le_of_lt h1r_pos)
        _ ≤ |r| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg r) (by norm_num) h1r
    linarith
  constructor
  · linarith
  · linarith [le_abs_self r, abs_nonneg r]

/-! ### 4.3: Star weight identities, `(eq:kstar-euler)`, `(eq:kstar-sum)`, and `Δ_k ≥ 0` -/

private noncomputable def starHk {k : ℕ} (a : Fin k → ℝ) : ℝ :=
  (∑ i : Fin k, (a i)⁻¹)⁻¹

private noncomputable def starDk {k : ℕ} (a : Fin k → ℝ) : ℝ :=
  (∑ i : Fin k, a i) - ((k : ℝ) - 2) ^ 2 * starHk a

private noncomputable def starU {k : ℕ} (a : Fin k → ℝ) : Fin k → ℝ :=
  fun i => 1 - ((k : ℝ) - 2) * starHk a / a i

private noncomputable def starZ {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (a : Fin k → ℝ) (i ℓ : Fin k) : ℝ :=
  Price.dist (some H) i ℓ * (2 - starU a i - starU a ℓ) *
    (polyBeta H i ℓ (starU a) - a ℓ / (a i + a ℓ))

private noncomputable def starR {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (a : Fin k → ℝ) (i ℓ : Fin k) : ℝ :=
  starZ H a i ℓ / Price.dist (some H) i ℓ

private noncomputable def starE {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (H : ScalePrice K k hk) (a : Fin k → ℝ) (i ℓ : Fin k) : ℝ :=
  polyCAsymp H i ℓ (starU a) + Price.dist (some H) i ℓ * Real.log (1 + starR H a i ℓ) -
    polyProf H ℓ (starU a)

private lemma star_identities {k : ℕ} (hk : 2 < k) (a : Fin k → ℝ) (ha : ∀ i : Fin k, 0 < a i) :
    0 < starHk a ∧
    (∑ i : Fin k, starU a i) = 2 ∧
    (∀ ℓ : Fin k, ∑ i ∈ Finset.univ.erase ℓ, (a i + a ℓ) * starU a i = starDk a) ∧
    (∀ i ℓ : Fin k, i ≠ ℓ → ∑ j ∈ (Finset.univ.erase i).erase ℓ, starU a j = 2 - starU a i - starU a ℓ) ∧
    (∀ i ℓ : Fin k, i ≠ ℓ → starU a i + (a ℓ / (a i + a ℓ)) * (2 - starU a i - starU a ℓ) = 1) := by
  have hsum_inv_pos : 0 < ∑ i : Fin k, (a i)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (ha i)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hHk_pos : 0 < starHk a := inv_pos.mpr hsum_inv_pos
  have hHk_mul : starHk a * ∑ i : Fin k, (a i)⁻¹ = 1 := inv_mul_cancel₀ (ne_of_gt hsum_inv_pos)
  have hsum_u : (∑ i : Fin k, starU a i) = 2 := by
    dsimp only [starU]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2 : (∑ i : Fin k, ((k : ℝ) - 2) * starHk a / a i) = ((k : ℝ) - 2) * (starHk a * ∑ i : Fin k, (a i)⁻¹) := by
      simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum]
    rw [h2, hHk_mul]; ring
  have hsum_du : ∀ ℓ : Fin k, ∑ i ∈ Finset.univ.erase ℓ, (a i + a ℓ) * starU a i = starDk a := by
    intro ℓ
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin k))
      (fun i => (a i + a ℓ) * starU a i) (Finset.mem_univ ℓ)
    have htot : (∑ i : Fin k, (a i + a ℓ) * starU a i) = (∑ i : Fin k, a i * starU a i) + a ℓ * ∑ i : Fin k, starU a i := by
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hau : (∑ i : Fin k, a i * starU a i) = (∑ i : Fin k, a i) - (k : ℝ) * (((k : ℝ) - 2) * starHk a) := by
      have hterm : ∀ i : Fin k, a i * starU a i = a i - ((k : ℝ) - 2) * starHk a := fun i => by
        dsimp only [starU]; field_simp [ne_of_gt (ha i)]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hself : (a ℓ + a ℓ) * starU a ℓ = 2 * a ℓ - 2 * (((k : ℝ) - 2) * starHk a) := by
      dsimp only [starU]; field_simp [ne_of_gt (ha ℓ)]; ring
    dsimp only [starDk]
    rw [htot, hau, hsum_u, hself] at hsplit
    linarith
  have hsum_S : ∀ i ℓ : Fin k, i ≠ ℓ → ∑ j ∈ (Finset.univ.erase i).erase ℓ, starU a j = 2 - starU a i - starU a ℓ := by
    intro i ℓ hiℓ
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin k)) (starU a) (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase (Finset.univ.erase i) (starU a) (Finset.mem_erase.mpr ⟨hiℓ.symm, Finset.mem_univ ℓ⟩)
    linarith
  have hβstar : ∀ i ℓ : Fin k, i ≠ ℓ → starU a i + (a ℓ / (a i + a ℓ)) * (2 - starU a i - starU a ℓ) = 1 := by
    intro i ℓ _
    have h2u : 2 - starU a i - starU a ℓ = ((k : ℝ) - 2) * starHk a * ((a i + a ℓ) / (a i * a ℓ)) := by
      dsimp only [starU]; field_simp [ne_of_gt (ha i), ne_of_gt (ha ℓ)]; ring
    rw [h2u]
    dsimp only [starU]
    field_simp [ne_of_gt (ha i), ne_of_gt (ha ℓ), ne_of_gt (add_pos (ha i) (ha ℓ))]
    ring
  exact ⟨hHk_pos, hsum_u, hsum_du, hsum_S, hβstar⟩

private lemma kstar_master_bounds {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (a : Fin k → ℝ)
    (ha : ∀ i : Fin k, 0 < a i)
    (hdist : ∀ i j : Fin k, i ≠ j → Price.dist (some H) i j = a i + a j)
    (hu_pos : ∀ i : Fin k, 0 < starU a i) :
    (∀ i ℓ : Fin k, i ≠ ℓ → 0 ≤ starE H a i ℓ) ∧
    (∀ i ℓ : Fin k, i ≠ ℓ → starU a i ≤ 1 + starR H a i ℓ ∧ starR H a i ℓ ≤ 1 - starU a ℓ) ∧
    (∀ i ℓ : Fin k, i ≠ ℓ → starZ H a i ℓ + starZ H a ℓ i ≤ 0) ∧
    (∀ ℓ : Fin k,
      -(∑ i ∈ Finset.univ.erase ℓ, starU a i * starZ H a i ℓ) +
        ∑ i ∈ Finset.univ.erase ℓ,
          starU a i * (starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) + starE H a i ℓ / 2) ≤
        H.scale - starDk a) ∧
    ((1 / 2) * (∑ ℓ : Fin k, ∑ i ∈ Finset.univ.erase ℓ,
        starU a ℓ * starU a i * (-starZ H a i ℓ - starZ H a ℓ i)) +
      ∑ ℓ : Fin k, ∑ i ∈ Finset.univ.erase ℓ,
        starU a ℓ * starU a i * (starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) + starE H a i ℓ / 2) ≤
      2 * (H.scale - starDk a)) ∧
    0 ≤ H.scale - starDk a := by
  obtain ⟨_, hsum_u, hsum_du, hsum_S, hβstar_id⟩ := star_identities hk a ha
  have hd_pos : ∀ i j : Fin k, i ≠ j → 0 < Price.dist (some H) i j := fun i j hij => by
    rw [hdist i j hij]; exact add_pos (ha i) (ha j)
  have h1r_eq : ∀ i ℓ : Fin k, i ≠ ℓ →
      1 + starR H a i ℓ = starU a i + polyBeta H i ℓ (starU a) * ∑ j ∈ (Finset.univ.erase i).erase ℓ, starU a j := by
    intro i ℓ hiℓ
    rw [hsum_S i ℓ hiℓ]
    have hr_eq : starR H a i ℓ = (2 - starU a i - starU a ℓ) * (polyBeta H i ℓ (starU a) - a ℓ / (a i + a ℓ)) := by
      dsimp only [starR, starZ]; field_simp [ne_of_gt (hd_pos i ℓ hiℓ)]
    rw [hr_eq]
    have h1 := hβstar_id i ℓ hiℓ
    linarith
  have hE_nn : ∀ i ℓ : Fin k, i ≠ ℓ → 0 ≤ starE H a i ℓ := by
    intro i ℓ hiℓ
    have hup := (polyBeta_bounds_and_upper hk H i ℓ hiℓ (hd_pos i ℓ hiℓ) hu_pos).2.2
    rw [← h1r_eq i ℓ hiℓ] at hup
    dsimp only [starE]; linarith
  have h2u_pos : ∀ i ℓ : Fin k, i ≠ ℓ → 0 < 2 - starU a i - starU a ℓ := fun i ℓ hiℓ => by
    rw [← hsum_S i ℓ hiℓ]
    have hS : ∑ j ∈ (Finset.univ.erase i).erase ℓ, starU a j = polyS ℓ i (starU a) := rfl
    rw [hS]; exact polyS_pos hk ℓ i hu_pos
  have hr_bounds : ∀ i ℓ : Fin k, i ≠ ℓ → starU a i ≤ 1 + starR H a i ℓ ∧ starR H a i ℓ ≤ 1 - starU a ℓ := by
    intro i ℓ hiℓ
    obtain ⟨hβ_nn, hβ_sum, _⟩ := polyBeta_bounds_and_upper hk H i ℓ hiℓ (hd_pos i ℓ hiℓ) hu_pos
    obtain ⟨hβ_nn', _, _⟩ := polyBeta_bounds_and_upper hk H ℓ i hiℓ.symm (hd_pos ℓ i hiℓ.symm) hu_pos
    have hβ_le1 : polyBeta H i ℓ (starU a) ≤ 1 := by linarith
    have h2p := h2u_pos i ℓ hiℓ
    have h1r : 1 + starR H a i ℓ = starU a i + polyBeta H i ℓ (starU a) * (2 - starU a i - starU a ℓ) := by
      rw [h1r_eq i ℓ hiℓ, hsum_S i ℓ hiℓ]
    constructor
    · nlinarith
    · nlinarith
  have hz_sum_le : ∀ i ℓ : Fin k, i ≠ ℓ → starZ H a i ℓ + starZ H a ℓ i ≤ 0 := by
    intro i ℓ hiℓ
    have hβ_sum := (polyBeta_bounds_and_upper hk H i ℓ hiℓ (hd_pos i ℓ hiℓ) hu_pos).2.1
    have hβs_sum : a ℓ / (a i + a ℓ) + a i / (a ℓ + a i) = 1 := by
      rw [show a ℓ + a i = a i + a ℓ by ring]
      field_simp [ne_of_gt (add_pos (ha i) (ha ℓ))]; ring
    have hd_symm : Price.dist (some H) ℓ i = Price.dist (some H) i ℓ := pb_dist_symm (some H) ℓ i
    have h2u : 2 - starU a ℓ - starU a i = 2 - starU a i - starU a ℓ := by ring
    have heq : starZ H a i ℓ + starZ H a ℓ i =
        Price.dist (some H) i ℓ * (2 - starU a i - starU a ℓ) *
          (polyBeta H i ℓ (starU a) + polyBeta H ℓ i (starU a) - 1) := by
      dsimp only [starZ]; rw [hd_symm, h2u, ← mul_add]
      congr 1; linarith
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt (hd_pos i ℓ hiℓ)) (le_of_lt (h2u_pos i ℓ hiℓ)))
      (by linarith)
  have heuler : ∀ ℓ : Fin k,
      -(∑ i ∈ Finset.univ.erase ℓ, starU a i * starZ H a i ℓ) +
        ∑ i ∈ Finset.univ.erase ℓ,
          starU a i * (starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) + starE H a i ℓ / 2) ≤
        H.scale - starDk a := by
    intro ℓ
    have heul := euler_ineq hk H hd_pos ℓ hu_pos
    have hterm_ge : ∀ i ∈ Finset.univ.erase ℓ,
        Price.dist (some H) i ℓ * starU a i - starU a i * starZ H a i ℓ +
          starU a i * (starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) + starE H a i ℓ / 2) ≤
        Price.dist (some H) i ℓ * starU a i *
          Real.exp ((polyCAsymp H i ℓ (starU a) - polyProf H ℓ (starU a)) / Price.dist (some H) i ℓ) := by
      intro i hi
      have hiℓ : i ≠ ℓ := Finset.ne_of_mem_erase hi
      have hd := hd_pos i ℓ hiℓ
      obtain ⟨hr_lo, hr_hi⟩ := hr_bounds i ℓ hiℓ
      have h1r_pos : 0 < 1 + starR H a i ℓ := lt_of_lt_of_le (hu_pos i) hr_lo
      have hexp_eq : Real.exp ((polyCAsymp H i ℓ (starU a) - polyProf H ℓ (starU a)) / Price.dist (some H) i ℓ) =
          (1 + starR H a i ℓ)⁻¹ * Real.exp (starE H a i ℓ / Price.dist (some H) i ℓ) := by
        have hdiff : (polyCAsymp H i ℓ (starU a) - polyProf H ℓ (starU a)) / Price.dist (some H) i ℓ =
            -Real.log (1 + starR H a i ℓ) + starE H a i ℓ / Price.dist (some H) i ℓ := by
          dsimp only [starE]; field_simp [ne_of_gt hd]; ring
        rw [hdiff, Real.exp_add, Real.exp_neg, Real.exp_log h1r_pos]
      rw [hexp_eq]
      have hineq := inv_one_add_mul_exp_ge (r := starR H a i ℓ) (s := starE H a i ℓ / Price.dist (some H) i ℓ)
        (by linarith [hu_pos i]) (by linarith [hu_pos ℓ]) (div_nonneg (hE_nn i ℓ hiℓ) (le_of_lt hd))
      have hmul := mul_le_mul_of_nonneg_left hineq (mul_nonneg (le_of_lt hd) (le_of_lt (hu_pos i)))
      have hL : Price.dist (some H) i ℓ * starU a i *
          (1 - starR H a i ℓ + starR H a i ℓ ^ 2 / 2 + starE H a i ℓ / Price.dist (some H) i ℓ / 2) =
          Price.dist (some H) i ℓ * starU a i - starU a i * starZ H a i ℓ +
            starU a i * (starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) + starE H a i ℓ / 2) := by
        dsimp only [starR]; field_simp [ne_of_gt hd]; ring
      linarith
    have hsum_ge := (Finset.sum_le_sum hterm_ge).trans heul
    have hdu_eq : (∑ i ∈ Finset.univ.erase ℓ, Price.dist (some H) i ℓ * starU a i) = starDk a := by
      rw [← hsum_du ℓ]
      exact Finset.sum_congr rfl fun i hi => by rw [hdist i ℓ (Finset.ne_of_mem_erase hi)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hdu_eq] at hsum_ge
    linarith
  have hsum_master :
      (1 / 2) * (∑ ℓ : Fin k, ∑ i ∈ Finset.univ.erase ℓ,
          starU a ℓ * starU a i * (-starZ H a i ℓ - starZ H a ℓ i)) +
        ∑ ℓ : Fin k, ∑ i ∈ Finset.univ.erase ℓ,
          starU a ℓ * starU a i * (starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) + starE H a i ℓ / 2) ≤
        2 * (H.scale - starDk a) := by
    have hmul_sum : ∑ ℓ : Fin k, starU a ℓ * (-(∑ i ∈ Finset.univ.erase ℓ, starU a i * starZ H a i ℓ) +
        ∑ i ∈ Finset.univ.erase ℓ,
          starU a i * (starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) + starE H a i ℓ / 2)) ≤
        ∑ ℓ : Fin k, starU a ℓ * (H.scale - starDk a) :=
      Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (heuler ℓ) (le_of_lt (hu_pos ℓ))
    have hR : (∑ ℓ : Fin k, starU a ℓ * (H.scale - starDk a)) = 2 * (H.scale - starDk a) := by
      rw [← Finset.sum_mul, hsum_u]
    rw [hR] at hmul_sum
    have hsym_sum : (∑ ℓ : Fin k, ∑ i ∈ Finset.univ.erase ℓ, starU a ℓ * starU a i * (-starZ H a i ℓ)) =
        (1 / 2) * (∑ ℓ : Fin k, ∑ i ∈ Finset.univ.erase ℓ,
          starU a ℓ * starU a i * (-starZ H a i ℓ - starZ H a ℓ i)) := by
      let f (ℓ i : Fin k) : ℝ := if i = ℓ then 0 else starU a ℓ * starU a i * (-starZ H a i ℓ)
      have h1 : (∑ ℓ : Fin k, ∑ i ∈ Finset.univ.erase ℓ, starU a ℓ * starU a i * (-starZ H a i ℓ)) =
          ∑ ℓ : Fin k, ∑ i : Fin k, f ℓ i :=
        Finset.sum_congr rfl fun ℓ _ => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ)]
          simp only [f, ↓reduceIte, zero_add]
          exact Finset.sum_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]
      have h2 : (∑ ℓ : Fin k, ∑ i : Fin k, f ℓ i) = ∑ ℓ : Fin k, ∑ i : Fin k, f i ℓ := by
        rw [Finset.sum_comm]
      have h3 : (∑ ℓ : Fin k, ∑ i : Fin k, (f ℓ i + f i ℓ)) =
          ∑ ℓ : Fin k, ∑ i ∈ Finset.univ.erase ℓ,
            starU a ℓ * starU a i * (-starZ H a i ℓ - starZ H a ℓ i) :=
        Finset.sum_congr rfl fun ℓ _ => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ)]
          simp only [f, ↓reduceIte, add_zero, zero_add]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ ℓ := Finset.ne_of_mem_erase hi
          rw [if_neg hne, if_neg hne.symm]; ring
      have hadd : (∑ ℓ : Fin k, ∑ i : Fin k, f ℓ i) + (∑ ℓ : Fin k, ∑ i : Fin k, f i ℓ) =
          ∑ ℓ : Fin k, ∑ i : Fin k, (f ℓ i + f i ℓ) := by
        simp_rw [Finset.sum_add_distrib]
      linarith
    have hL : (∑ ℓ : Fin k, starU a ℓ * (-(∑ i ∈ Finset.univ.erase ℓ, starU a i * starZ H a i ℓ) +
        ∑ i ∈ Finset.univ.erase ℓ,
          starU a i * (starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) + starE H a i ℓ / 2))) =
        (∑ ℓ : Fin k, ∑ i ∈ Finset.univ.erase ℓ, starU a ℓ * starU a i * (-starZ H a i ℓ)) +
        ∑ ℓ : Fin k, ∑ i ∈ Finset.univ.erase ℓ,
          starU a ℓ * starU a i * (starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) + starE H a i ℓ / 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [mul_add]
      congr 1
      · rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    rw [hL, hsym_sum] at hmul_sum
    exact hmul_sum
  have hΔ_nn : 0 ≤ H.scale - starDk a := by
    have h1 : 0 ≤ ∑ ℓ : Fin k, ∑ i ∈ Finset.univ.erase ℓ,
        starU a ℓ * starU a i * (-starZ H a i ℓ - starZ H a ℓ i) :=
      Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun i hi =>
        mul_nonneg (mul_nonneg (le_of_lt (hu_pos ℓ)) (le_of_lt (hu_pos i)))
          (by linarith [hz_sum_le i ℓ (Finset.ne_of_mem_erase hi)])
    have h2 : 0 ≤ ∑ ℓ : Fin k, ∑ i ∈ Finset.univ.erase ℓ,
        starU a ℓ * starU a i * (starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) + starE H a i ℓ / 2) :=
      Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun i hi =>
        mul_nonneg (mul_nonneg (le_of_lt (hu_pos ℓ)) (le_of_lt (hu_pos i)))
          (add_nonneg (div_nonneg (sq_nonneg _) (by linarith [hd_pos i ℓ (Finset.ne_of_mem_erase hi)]))
            (by linarith [hE_nn i ℓ (Finset.ne_of_mem_erase hi)]))
    linarith
  exact ⟨hE_nn, hr_bounds, hz_sum_le, heuler, hsum_master, hΔ_nn⟩

/-! ### 4.4: Part (1) — `$k$-star` bound over EVERY field `K` and `k = 4` corollaries -/

private lemma kstar_scale_lower_all_fields {K : Type} [Field K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (a : Fin k → ℝ)
    (ha : ∀ i : Fin k, 0 < a i)
    (hdist : ∀ i j : Fin k, i ≠ j → Price.dist (some H) i j = a i + a j)
    (hu : ∀ i : Fin k, 0 < 1 - ((k : ℝ) - 2) * (∑ j : Fin k, (a j)⁻¹)⁻¹ / a i) :
    (∑ i : Fin k, a i) - ((k : ℝ) - 2) ^ 2 * (∑ i : Fin k, (a i)⁻¹)⁻¹ ≤ H.scale := by
  have : Infinite (RatFunc K) := ratFunc_infinite K
  obtain ⟨P_L, hsc_L, hdist_L, _⟩ := price_extend_ratFunc (some H)
  cases P_L with
  | none =>
    have h0 : (0 : ℝ) = H.scale := hsc_L
    linarith [H.scale_pos]
  | some H_L =>
    have hsc_eq : H_L.scale = H.scale := hsc_L
    have hdist' : ∀ i j : Fin k, i ≠ j → Price.dist (some H_L) i j = a i + a j := fun i j hij =>
      (hdist_L i j).trans (hdist i j hij)
    have hΔ : 0 ≤ H_L.scale - starDk a := (kstar_master_bounds hk H_L a ha hdist' hu).2.2.2.2.2
    dsimp only [starDk, starHk] at hΔ
    linarith

private lemma kstar_4_11bb {K : Type} [Field K] (H : ScalePrice K 4 (by omega)) (b : ℝ)
    (hb : 0 < b)
    (hdist : ∀ i j : Fin 4, i ≠ j → Price.dist (some H) i j = (![1, 1, b, b] : Fin 4 → ℝ) i + (![1, 1, b, b] : Fin 4 → ℝ) j) :
    2 + 2 * b ^ 2 / (1 + b) ≤ H.scale := by
  let a : Fin 4 → ℝ := ![1, 1, b, b]
  have ha : ∀ i : Fin 4, 0 < a i := fun i => by fin_cases i <;> simp [a, hb]
  have hsum_a : (∑ i : Fin 4, a i) = 2 + 2 * b := by
    rw [Fin.sum_univ_four]; simp [a]; ring
  have hsum_inv : (∑ i : Fin 4, (a i)⁻¹) = 2 * (1 + b) / b := by
    rw [Fin.sum_univ_four]; simp [a]; field_simp [ne_of_gt hb]; ring
  have hH4 : (∑ i : Fin 4, (a i)⁻¹)⁻¹ = b / (2 * (1 + b)) := by
    rw [hsum_inv]; field_simp [ne_of_gt hb, ne_of_gt (by linarith : 0 < 1 + b)]
  have hu : ∀ i : Fin 4, 0 < 1 - ((4 : ℝ) - 2) * (∑ j : Fin 4, (a j)⁻¹)⁻¹ / a i := by
    intro i; rw [hH4]
    fin_cases i <;> simp [a]
    · have : 1 - (4 - 2) * (b / (2 * (1 + b))) = 1 / (1 + b) := by
        field_simp [ne_of_gt (by linarith : 0 < 1 + b)]; ring
      linarith [show (0 : ℝ) < 1 / (1 + b) by positivity]
    · have : 1 - (4 - 2) * (b / (2 * (1 + b))) = 1 / (1 + b) := by
        field_simp [ne_of_gt (by linarith : 0 < 1 + b)]; ring
      linarith [show (0 : ℝ) < 1 / (1 + b) by positivity]
    · have : 1 - (4 - 2) * (b / (2 * (1 + b))) / b = b / (1 + b) := by
        field_simp [ne_of_gt hb, ne_of_gt (by linarith : 0 < 1 + b)]; ring
      linarith [show (0 : ℝ) < b / (1 + b) by positivity]
    · have : 1 - (4 - 2) * (b / (2 * (1 + b))) / b = b / (1 + b) := by
        field_simp [ne_of_gt hb, ne_of_gt (by linarith : 0 < 1 + b)]; ring
      linarith [show (0 : ℝ) < b / (1 + b) by positivity]
  have hlow := kstar_scale_lower_all_fields (by omega : 2 < 4) H a ha hdist hu
  have hD4 : (∑ i : Fin 4, a i) - (((4 : ℕ) : ℝ) - 2) ^ 2 * (∑ i : Fin 4, (a i)⁻¹)⁻¹ =
      2 + 2 * b ^ 2 / (1 + b) := by
    rw [hsum_a, hH4]; push_cast
    field_simp [ne_of_gt (by linarith : 0 < 1 + b)]; ring
  linarith

/-! ### 4.5: Near-contact rigidity (2e) with uniform constant `K_rig η = 74 / η ^ 4` -/

private lemma kstar_rigidity_pair_bounds {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (a : Fin k → ℝ)
    (ha : ∀ i : Fin k, 0 < a i)
    (hdist : ∀ i j : Fin k, i ≠ j → Price.dist (some H) i j = a i + a j)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hu_eta : ∀ i : Fin k, η ≤ starU a i) :
    (∀ i ℓ : Fin k, i ≠ ℓ → starE H a i ℓ ≤ 4 * ((H.scale - starDk a) / η ^ 2)) ∧
    (∀ i ℓ : Fin k, i ≠ ℓ → -(starZ H a i ℓ + starZ H a ℓ i) ≤ 2 * ((H.scale - starDk a) / η ^ 2)) ∧
    (∀ i ℓ : Fin k, i ≠ ℓ →
      0 ≤ starZ H a i ℓ - Price.dist (some H) i ℓ * Real.log (1 + starR H a i ℓ) ∧
      starZ H a i ℓ - Price.dist (some H) i ℓ * Real.log (1 + starR H a i ℓ) ≤
        4 * ((H.scale - starDk a) / η ^ 3)) ∧
    (∀ i ℓ : Fin k, i ≠ ℓ →
      |polyProf H ℓ (starU a) - polyProf H i (starU a) - 2 * starZ H a i ℓ| ≤
        18 * ((H.scale - starDk a) / η ^ 3)) := by
  have hu_pos : ∀ i : Fin k, 0 < starU a i := fun i => lt_of_lt_of_le hη0 (hu_eta i)
  have hd_pos : ∀ i j : Fin k, i ≠ j → 0 < Price.dist (some H) i j := fun i j hij => by
    rw [hdist i j hij]; exact add_pos (ha i) (ha j)
  obtain ⟨hE_nn, hr_bds, hz_sum, _, hsum_master, hΔ_nn⟩ :=
    kstar_master_bounds hk H a ha hdist hu_pos
  set Δ : ℝ := H.scale - starDk a
  have hη2_pos : 0 < η ^ 2 := by positivity
  have hη3_pos : 0 < η ^ 3 := by positivity
  have hinv23 : 1 / η ^ 2 ≤ 1 / η ^ 3 := by
    rw [div_le_div_iff₀ hη2_pos hη3_pos]
    have : η ^ 3 = η * η ^ 2 := by ring
    nlinarith
  have hterm_nn1 : ∀ ℓ : Fin k, ∀ i ∈ Finset.univ.erase ℓ,
      0 ≤ starU a ℓ * starU a i * (-starZ H a i ℓ - starZ H a ℓ i) := fun ℓ i hi =>
    mul_nonneg (mul_nonneg (le_of_lt (hu_pos ℓ)) (le_of_lt (hu_pos i)))
      (by linarith [hz_sum i ℓ (Finset.ne_of_mem_erase hi)])
  have hterm_nn2 : ∀ ℓ : Fin k, ∀ i ∈ Finset.univ.erase ℓ,
      0 ≤ starU a ℓ * starU a i * (starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) + starE H a i ℓ / 2) := fun ℓ i hi =>
    mul_nonneg (mul_nonneg (le_of_lt (hu_pos ℓ)) (le_of_lt (hu_pos i)))
      (add_nonneg (div_nonneg (sq_nonneg _) (by linarith [hd_pos i ℓ (Finset.ne_of_mem_erase hi)]))
        (by linarith [hE_nn i ℓ (Finset.ne_of_mem_erase hi)]))
  have hsum1_nn : 0 ≤ ∑ ℓ : Fin k, ∑ i ∈ Finset.univ.erase ℓ,
      starU a ℓ * starU a i * (-starZ H a i ℓ - starZ H a ℓ i) :=
    Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun i hi => hterm_nn1 ℓ i hi
  have hsum2_nn : 0 ≤ ∑ ℓ : Fin k, ∑ i ∈ Finset.univ.erase ℓ,
      starU a ℓ * starU a i * (starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) + starE H a i ℓ / 2) :=
    Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun i hi => hterm_nn2 ℓ i hi
  have hpair_single2 : ∀ i ℓ : Fin k, i ≠ ℓ →
      starU a ℓ * starU a i * (starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) + starE H a i ℓ / 2) ≤ 2 * Δ := by
    intro i ℓ hiℓ
    have h1 : starU a ℓ * starU a i * (starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) + starE H a i ℓ / 2) ≤
        ∑ j ∈ Finset.univ.erase ℓ,
          starU a ℓ * starU a j * (starZ H a j ℓ ^ 2 / (2 * Price.dist (some H) j ℓ) + starE H a j ℓ / 2) :=
      Finset.single_le_sum
        (f := fun j => starU a ℓ * starU a j * (starZ H a j ℓ ^ 2 / (2 * Price.dist (some H) j ℓ) + starE H a j ℓ / 2))
        (fun j hj => hterm_nn2 ℓ j hj) (Finset.mem_erase.mpr ⟨hiℓ, Finset.mem_univ i⟩)
    have h2 : (∑ j ∈ Finset.univ.erase ℓ,
          starU a ℓ * starU a j * (starZ H a j ℓ ^ 2 / (2 * Price.dist (some H) j ℓ) + starE H a j ℓ / 2)) ≤
        ∑ ℓ' : Fin k, ∑ j ∈ Finset.univ.erase ℓ',
          starU a ℓ' * starU a j * (starZ H a j ℓ' ^ 2 / (2 * Price.dist (some H) j ℓ') + starE H a j ℓ' / 2) :=
      Finset.single_le_sum
        (f := fun ℓ' => ∑ j ∈ Finset.univ.erase ℓ',
          starU a ℓ' * starU a j * (starZ H a j ℓ' ^ 2 / (2 * Price.dist (some H) j ℓ') + starE H a j ℓ' / 2))
        (fun ℓ' _ => Finset.sum_nonneg fun j hj => hterm_nn2 ℓ' j hj) (Finset.mem_univ ℓ)
    linarith
  have hpair_single1 : ∀ i ℓ : Fin k, i ≠ ℓ →
      starU a ℓ * starU a i * (-starZ H a i ℓ - starZ H a ℓ i) ≤ 2 * Δ := by
    intro i ℓ hiℓ
    have hrow_ℓ : starU a ℓ * starU a i * (-starZ H a i ℓ - starZ H a ℓ i) ≤
        ∑ j ∈ Finset.univ.erase ℓ, starU a ℓ * starU a j * (-starZ H a j ℓ - starZ H a ℓ j) :=
      Finset.single_le_sum (f := fun j => starU a ℓ * starU a j * (-starZ H a j ℓ - starZ H a ℓ j))
        (fun j hj => hterm_nn1 ℓ j hj) (Finset.mem_erase.mpr ⟨hiℓ, Finset.mem_univ i⟩)
    have hrow_i : starU a i * starU a ℓ * (-starZ H a ℓ i - starZ H a i ℓ) ≤
        ∑ j ∈ Finset.univ.erase i, starU a i * starU a j * (-starZ H a j i - starZ H a i j) :=
      Finset.single_le_sum (f := fun j => starU a i * starU a j * (-starZ H a j i - starZ H a i j))
        (fun j hj => hterm_nn1 i j hj) (Finset.mem_erase.mpr ⟨hiℓ.symm, Finset.mem_univ ℓ⟩)
    have htwo : (∑ j ∈ Finset.univ.erase ℓ, starU a ℓ * starU a j * (-starZ H a j ℓ - starZ H a ℓ j)) +
        (∑ j ∈ Finset.univ.erase i, starU a i * starU a j * (-starZ H a j i - starZ H a i j)) ≤
        ∑ ℓ' : Fin k, ∑ j ∈ Finset.univ.erase ℓ', starU a ℓ' * starU a j * (-starZ H a j ℓ' - starZ H a ℓ' j) := by
      have hsub : ({ℓ, i} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun ℓ' => ∑ j ∈ Finset.univ.erase ℓ', starU a ℓ' * starU a j * (-starZ H a j ℓ' - starZ H a ℓ' j))
        (fun ℓ' _ _ => Finset.sum_nonneg fun j hj => hterm_nn1 ℓ' j hj)
      rw [Finset.sum_pair hiℓ.symm] at hle
      exact hle
    have heq_pair : starU a i * starU a ℓ * (-starZ H a ℓ i - starZ H a i ℓ) =
        starU a ℓ * starU a i * (-starZ H a i ℓ - starZ H a ℓ i) := by ring
    linarith
  have hE_le : ∀ i ℓ : Fin k, i ≠ ℓ → starE H a i ℓ ≤ 4 * (Δ / η ^ 2) := by
    intro i ℓ hiℓ
    have h1 := hpair_single2 i ℓ hiℓ
    have hq_nn : 0 ≤ starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) :=
      div_nonneg (sq_nonneg _) (by linarith [hd_pos i ℓ hiℓ])
    have huu : η ^ 2 ≤ starU a ℓ * starU a i := by nlinarith [hu_eta ℓ, hu_eta i]
    have h2 : η ^ 2 * (starE H a i ℓ / 2) ≤ 2 * Δ := by nlinarith [hE_nn i ℓ hiℓ]
    rw [show 4 * (Δ / η ^ 2) = 4 * Δ / η ^ 2 by ring, le_div_iff₀ hη2_pos]; linarith
  have hdr2_le : ∀ i ℓ : Fin k, i ≠ ℓ → Price.dist (some H) i ℓ * starR H a i ℓ ^ 2 ≤ 4 * (Δ / η ^ 2) := by
    intro i ℓ hiℓ
    have h1 := hpair_single2 i ℓ hiℓ
    have huu : η ^ 2 ≤ starU a ℓ * starU a i := by nlinarith [hu_eta ℓ, hu_eta i]
    have hq_eq : starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) =
        Price.dist (some H) i ℓ * starR H a i ℓ ^ 2 / 2 := by
      dsimp only [starR]; field_simp [ne_of_gt (hd_pos i ℓ hiℓ)]
    rw [hq_eq] at h1
    have h2 : η ^ 2 * (Price.dist (some H) i ℓ * starR H a i ℓ ^ 2 / 2) ≤ 2 * Δ := by
      have : 0 ≤ Price.dist (some H) i ℓ * starR H a i ℓ ^ 2 / 2 := by
        have := hd_pos i ℓ hiℓ; positivity
      nlinarith [hE_nn i ℓ hiℓ]
    rw [show 4 * (Δ / η ^ 2) = 4 * Δ / η ^ 2 by ring, le_div_iff₀ hη2_pos]; linarith
  have hzsum_bound : ∀ i ℓ : Fin k, i ≠ ℓ → -(starZ H a i ℓ + starZ H a ℓ i) ≤ 2 * (Δ / η ^ 2) := by
    intro i ℓ hiℓ
    have h1 := hpair_single1 i ℓ hiℓ
    have huu : η ^ 2 ≤ starU a ℓ * starU a i := by nlinarith [hu_eta ℓ, hu_eta i]
    have h2 : η ^ 2 * (-(starZ H a i ℓ + starZ H a ℓ i)) ≤ 2 * Δ := by
      nlinarith [hz_sum i ℓ hiℓ]
    rw [show 2 * (Δ / η ^ 2) = 2 * Δ / η ^ 2 by ring, le_div_iff₀ hη2_pos]; linarith
  have hlog_err : ∀ i ℓ : Fin k, i ≠ ℓ →
      0 ≤ starZ H a i ℓ - Price.dist (some H) i ℓ * Real.log (1 + starR H a i ℓ) ∧
      starZ H a i ℓ - Price.dist (some H) i ℓ * Real.log (1 + starR H a i ℓ) ≤ 4 * (Δ / η ^ 3) := by
    intro i ℓ hiℓ
    have hd := hd_pos i ℓ hiℓ
    have h1r : η ≤ 1 + starR H a i ℓ := le_trans (hu_eta i) (hr_bds i ℓ hiℓ).1
    obtain ⟨hlo, hhi⟩ := sub_log_one_add_bounds hη0 h1r
    have hmul_lo := mul_le_mul_of_nonneg_left hlo (le_of_lt hd)
    have hmul_hi := mul_le_mul_of_nonneg_left hhi (le_of_lt hd)
    have hL : Price.dist (some H) i ℓ * (starR H a i ℓ - Real.log (1 + starR H a i ℓ)) =
        starZ H a i ℓ - Price.dist (some H) i ℓ * Real.log (1 + starR H a i ℓ) := by
      dsimp only [starR]; field_simp [ne_of_gt hd]
    have hR : Price.dist (some H) i ℓ * (starR H a i ℓ ^ 2 / η) ≤ 4 * (Δ / η ^ 3) := by
      have h1 := div_le_div_of_nonneg_right (hdr2_le i ℓ hiℓ) (le_of_lt hη0)
      have heq1 : Price.dist (some H) i ℓ * starR H a i ℓ ^ 2 / η =
          Price.dist (some H) i ℓ * (starR H a i ℓ ^ 2 / η) := by ring
      have heq2 : 4 * (Δ / η ^ 2) / η = 4 * (Δ / η ^ 3) := by field_simp [ne_of_gt hη0]
      linarith
    rw [hL, mul_zero] at hmul_lo
    rw [hL] at hmul_hi
    exact ⟨hmul_lo, hmul_hi.trans hR⟩
  have hP_diff : ∀ i ℓ : Fin k, i ≠ ℓ →
      |polyProf H ℓ (starU a) - polyProf H i (starU a) - 2 * starZ H a i ℓ| ≤ 18 * (Δ / η ^ 3) := by
    intro i ℓ hiℓ
    have hcsym : polyCAsymp H i ℓ (starU a) = polyCAsymp H ℓ i (starU a) :=
      polyCAsymp_symm hk H i ℓ hiℓ (hd_pos i ℓ hiℓ) hu_pos
    have hid : polyProf H ℓ (starU a) - polyProf H i (starU a) - 2 * starZ H a i ℓ =
        -(starZ H a i ℓ - Price.dist (some H) i ℓ * Real.log (1 + starR H a i ℓ)) +
        (starZ H a ℓ i - Price.dist (some H) ℓ i * Real.log (1 + starR H a ℓ i)) -
        (starZ H a i ℓ + starZ H a ℓ i) - starE H a i ℓ + starE H a ℓ i := by
      dsimp only [starE]; rw [hcsym]; ring
    rw [hid]
    obtain ⟨hL1, hU1⟩ := hlog_err i ℓ hiℓ
    obtain ⟨hL2, hU2⟩ := hlog_err ℓ i hiℓ.symm
    have hE1 := hE_nn i ℓ hiℓ
    have hE1u := hE_le i ℓ hiℓ
    have hE2 := hE_nn ℓ i hiℓ.symm
    have hE2u := hE_le ℓ i hiℓ.symm
    have hz1 := hz_sum i ℓ hiℓ
    have hz1u := hzsum_bound i ℓ hiℓ
    have hΔ23 : Δ / η ^ 2 ≤ Δ / η ^ 3 := by
      have := mul_le_mul_of_nonneg_left hinv23 hΔ_nn
      simpa only [mul_one_div] using this
    rw [abs_le]
    constructor <;> linarith
  exact ⟨hE_le, hzsum_bound, hlog_err, hP_diff⟩

private lemma kstar_near_contact_rigidity {K : Type} [Field K] [Infinite K] {k : ℕ} (hk : 2 < k)
    (H : ScalePrice K k (by omega)) (a : Fin k → ℝ)
    (ha : ∀ i : Fin k, 0 < a i)
    (hdist : ∀ i j : Fin k, i ≠ j → Price.dist (some H) i j = a i + a j)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hu_eta : ∀ i : Fin k, η ≤ 1 - ((k : ℝ) - 2) * (∑ j : Fin k, (a j)⁻¹)⁻¹ / a i) :
    let Hk : ℝ := (∑ i : Fin k, (a i)⁻¹)⁻¹
    let DkStar : ℝ := (∑ i : Fin k, a i) - ((k : ℝ) - 2) ^ 2 * Hk
    let u : Fin k → ℝ := fun i => 1 - ((k : ℝ) - 2) * Hk / a i
    ∃ C : ℝ, ∀ i ℓ : Fin k, i ≠ ℓ →
      |polyCAsymp H i ℓ u - C| ≤ (74 / η ^ 4) * (H.scale - DkStar) := by
  intro Hk DkStar u
  have hu_eta' : ∀ i : Fin k, η ≤ starU a i := hu_eta
  have hu_pos : ∀ i : Fin k, 0 < starU a i := fun i => lt_of_lt_of_le hη0 (hu_eta' i)
  have hd_pos : ∀ i j : Fin k, i ≠ j → 0 < Price.dist (some H) i j := fun i j hij => by
    rw [hdist i j hij]; exact add_pos (ha i) (ha j)
  obtain ⟨_, hsum_u, _, _, _⟩ := star_identities hk a ha
  obtain ⟨hE_nn, _, _, heuler, _, hΔ_nn⟩ :=
    kstar_master_bounds hk H a ha hdist hu_pos
  obtain ⟨hE_le, _, hlog_err, hP_diff⟩ :=
    kstar_rigidity_pair_bounds hk H a ha hdist hη0 hη1 hu_eta'
  set Δ : ℝ := H.scale - starDk a
  have hη2_pos : 0 < η ^ 2 := by positivity
  have hη3_pos : 0 < η ^ 3 := by positivity
  have hη4_pos : 0 < η ^ 4 := by positivity
  have hinv23 : 1 / η ^ 2 ≤ 1 / η ^ 3 := by
    rw [div_le_div_iff₀ hη2_pos hη3_pos]
    have : η ^ 3 = η * η ^ 2 := by ring
    nlinarith
  have hinv34 : 1 / η ^ 3 ≤ 1 / η ^ 4 := by
    rw [div_le_div_iff₀ hη3_pos hη4_pos]
    have : η ^ 4 = η * η ^ 3 := by ring
    nlinarith
  have hinv24 : 1 / η ^ 2 ≤ 1 / η ^ 4 := hinv23.trans hinv34
  obtain ⟨ℓ₀, _, hℓ₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k))
    (fun ℓ => polyProf H ℓ (starU a)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hP_gap : ∀ j : Fin k, 0 ≤ polyProf H j (starU a) - polyProf H ℓ₀ (starU a) ∧
      polyProf H j (starU a) - polyProf H ℓ₀ (starU a) ≤ 38 * (Δ / η ^ 4) := by
    intro j
    have hnn : 0 ≤ polyProf H j (starU a) - polyProf H ℓ₀ (starU a) := by
      linarith [hℓ₀_min j (Finset.mem_univ j)]
    refine ⟨hnn, ?_⟩
    by_cases hj : j = ℓ₀
    · subst hj; simp; positivity
    · have heul0 := heuler ℓ₀
      have hq_nn : 0 ≤ ∑ i ∈ Finset.univ.erase ℓ₀,
          starU a i * (starZ H a i ℓ₀ ^ 2 / (2 * Price.dist (some H) i ℓ₀) + starE H a i ℓ₀ / 2) :=
        Finset.sum_nonneg fun i hi =>
          mul_nonneg (le_of_lt (hu_pos i))
            (add_nonneg (div_nonneg (sq_nonneg _) (by linarith [hd_pos i ℓ₀ (Finset.ne_of_mem_erase hi)]))
              (by linarith [hE_nn i ℓ₀ (Finset.ne_of_mem_erase hi)]))
      have hlin0 : -(∑ i ∈ Finset.univ.erase ℓ₀, starU a i * starZ H a i ℓ₀) ≤ Δ := by linarith
      have hlow_sum : ∑ i ∈ Finset.univ.erase ℓ₀,
            starU a i * ((polyProf H i (starU a) - polyProf H ℓ₀ (starU a)) / 2 - 9 * (Δ / η ^ 3)) ≤
          ∑ i ∈ Finset.univ.erase ℓ₀, starU a i * (-starZ H a i ℓ₀) := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (le_of_lt (hu_pos i))
        have hd := (abs_le.mp (hP_diff i ℓ₀ (Finset.ne_of_mem_erase hi))).1
        linarith
      have hneg_eq : ∑ i ∈ Finset.univ.erase ℓ₀, starU a i * (-starZ H a i ℓ₀) =
          -(∑ i ∈ Finset.univ.erase ℓ₀, starU a i * starZ H a i ℓ₀) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hsum_er_le : (∑ i ∈ Finset.univ.erase ℓ₀, starU a i) ≤ 2 := by
        have := Finset.add_sum_erase (Finset.univ : Finset (Fin k)) (starU a) (Finset.mem_univ ℓ₀)
        linarith [hu_pos ℓ₀]
      have hsingle : starU a j * ((polyProf H j (starU a) - polyProf H ℓ₀ (starU a)) / 2) ≤
          ∑ i ∈ Finset.univ.erase ℓ₀, starU a i * ((polyProf H i (starU a) - polyProf H ℓ₀ (starU a)) / 2) :=
        Finset.single_le_sum (f := fun i => starU a i * ((polyProf H i (starU a) - polyProf H ℓ₀ (starU a)) / 2))
          (fun i _ => mul_nonneg (le_of_lt (hu_pos i)) (by linarith [hℓ₀_min i (Finset.mem_univ i)]))
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      have hsplit : (∑ i ∈ Finset.univ.erase ℓ₀,
            starU a i * ((polyProf H i (starU a) - polyProf H ℓ₀ (starU a)) / 2 - 9 * (Δ / η ^ 3))) =
          (∑ i ∈ Finset.univ.erase ℓ₀, starU a i * ((polyProf H i (starU a) - polyProf H ℓ₀ (starU a)) / 2)) -
          (∑ i ∈ Finset.univ.erase ℓ₀, starU a i) * (9 * (Δ / η ^ 3)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have h1 : starU a j * ((polyProf H j (starU a) - polyProf H ℓ₀ (starU a)) / 2) ≤ Δ + 18 * (Δ / η ^ 3) := by
        have h9nn : 0 ≤ 9 * (Δ / η ^ 3) := by positivity
        nlinarith
      have hΔ_le : Δ ≤ Δ / η ^ 3 := by
        have hη3_le1 : η ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hη0) (le_of_lt hη1)
        rw [le_div_iff₀ hη3_pos]; nlinarith
      have h2 : η * ((polyProf H j (starU a) - polyProf H ℓ₀ (starU a)) / 2) ≤ 19 * (Δ / η ^ 3) := by
        nlinarith [hu_eta' j]
      have h2' : η * ((polyProf H j (starU a) - polyProf H ℓ₀ (starU a)) / 2) * η ^ 3 ≤ 19 * Δ := by
        have hm := mul_le_mul_of_nonneg_right h2 (le_of_lt hη3_pos)
        have hr : 19 * (Δ / η ^ 3) * η ^ 3 = 19 * Δ := by field_simp [ne_of_gt hη3_pos]
        linarith
      have h4eq : (polyProf H j (starU a) - polyProf H ℓ₀ (starU a)) * η ^ 4 =
          2 * (η * ((polyProf H j (starU a) - polyProf H ℓ₀ (starU a)) / 2) * η ^ 3) := by ring
      rw [show 38 * (Δ / η ^ 4) = 38 * Δ / η ^ 4 by ring, le_div_iff₀ hη4_pos]
      linarith
  refine ⟨polyProf H ℓ₀ (starU a), fun i ℓ hiℓ => ?_⟩
  change |polyCAsymp H i ℓ (starU a) - polyProf H ℓ₀ (starU a)| ≤ (74 / η ^ 4) * Δ
  have hP_iℓ : |polyProf H ℓ (starU a) - polyProf H i (starU a)| ≤ 38 * (Δ / η ^ 4) := by
    obtain ⟨h1, h2⟩ := hP_gap ℓ
    obtain ⟨h3, h4⟩ := hP_gap i
    rw [abs_le]; constructor <;> linarith
  have hΔ34 : Δ / η ^ 3 ≤ Δ / η ^ 4 := by
    have := mul_le_mul_of_nonneg_left hinv34 hΔ_nn
    simpa only [mul_one_div] using this
  have hΔ24 : Δ / η ^ 2 ≤ Δ / η ^ 4 := by
    have := mul_le_mul_of_nonneg_left hinv24 hΔ_nn
    simpa only [mul_one_div] using this
  have hz_abs : |starZ H a i ℓ| ≤ 28 * (Δ / η ^ 4) := by
    have h1 := abs_le.mp (hP_diff i ℓ hiℓ)
    have h2 := abs_le.mp hP_iℓ
    rw [abs_le]; constructor <;> linarith
  have hcid : polyCAsymp H i ℓ (starU a) - polyProf H ℓ₀ (starU a) =
      (polyProf H ℓ (starU a) - polyProf H ℓ₀ (starU a)) + starE H a i ℓ - starZ H a i ℓ +
        (starZ H a i ℓ - Price.dist (some H) i ℓ * Real.log (1 + starR H a i ℓ)) := by
    dsimp only [starE]; ring
  rw [hcid]
  obtain ⟨hP1, hP2⟩ := hP_gap ℓ
  obtain ⟨hL1, hL2⟩ := hlog_err i ℓ hiℓ
  have hE1 := hE_nn i ℓ hiℓ
  have hE2 := hE_le i ℓ hiℓ
  have hz := abs_le.mp hz_abs
  have hrhs : (74 / η ^ 4) * Δ = 74 * (Δ / η ^ 4) := by ring
  rw [hrhs, abs_le]
  constructor <;> linarith

/-! ### 4.6: Part (3) — Explicit `k = 3`, `(0 ↔ 1)`-symmetric `a = ![1, 1, 1 / R]` bound -/

private lemma kstar_k3_sym_identities {K : Type} [Field K] [Infinite K]
    (H : ScalePrice K 3 (by omega)) (R : ℝ) (hR : (4 : ℝ) ≤ R)
    (hdist : ∀ i j : Fin 3, i ≠ j →
      Price.dist (some H) i j = (![1, 1, 1 / R] : Fin 3 → ℝ) i + (![1, 1, 1 / R] : Fin 3 → ℝ) j)
    (hsym : ∀ X : MME.TensorObj K 3, X.t ≠ 0 →
      Price.eval (some H) (relabelObj K (Equiv.swap (0 : Fin 3) 1) X) = Price.eval (some H) X) :
    let a : Fin 3 → ℝ := ![1, 1, 1 / R]
    starU a 0 = (R + 1) / (R + 2) ∧
    starU a 1 = (R + 1) / (R + 2) ∧
    starU a 2 = 2 / (R + 2) ∧
    starZ H a 1 0 = starZ H a 0 1 ∧
    starZ H a 2 1 = starZ H a 2 0 ∧
    starZ H a 1 2 = starZ H a 0 2 ∧
    starE H a 2 1 = starE H a 2 0 ∧
    starE H a 0 1 = starE H a 1 0 ∧
    polyCAsymp H 1 2 (starU a) = polyCAsymp H 2 0 (starU a) ∧
    polyCAsymp H 0 1 (starU a) = polyCAsymp H 1 0 (starU a) := by
  intro a
  have hR_pos : 0 < R := by linarith
  have ha : ∀ i : Fin 3, 0 < a i := fun i => by fin_cases i <;> simp [a, hR_pos]
  have hd_pos : ∀ i j : Fin 3, i ≠ j → 0 < Price.dist (some H) i j := fun i j hij => by
    rw [hdist i j hij]; exact add_pos (ha i) (ha j)
  have hH3_eq : starHk a = (R + 2)⁻¹ := by
    have hsum : (∑ i : Fin 3, (a i)⁻¹) = R + 2 := by
      rw [Fin.sum_univ_three]; simp [a]; ring
    dsimp only [starHk]; rw [hsum]
  have hu0 : starU a 0 = (R + 1) / (R + 2) := by
    dsimp only [starU]; rw [hH3_eq]; push_cast; simp [a]
    field_simp [ne_of_gt (by linarith : 0 < R + 2)]; ring
  have hu1 : starU a 1 = (R + 1) / (R + 2) := by
    dsimp only [starU]; rw [hH3_eq]; push_cast; simp [a]
    field_simp [ne_of_gt (by linarith : 0 < R + 2)]; ring
  have hu2 : starU a 2 = 2 / (R + 2) := by
    dsimp only [starU]; rw [hH3_eq]; push_cast; simp [a]
    field_simp [ne_of_gt hR_pos, ne_of_gt (by linarith : 0 < R + 2)]; ring
  have hu_pos : ∀ i : Fin 3, 0 < starU a i := fun i => by
    fin_cases i
    · change 0 < starU a 0; rw [hu0]; positivity
    · change 0 < starU a 1; rw [hu1]; positivity
    · change 0 < starU a 2; rw [hu2]; positivity
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  have hσ0 : σ 0 = 1 := Equiv.swap_apply_left 0 1
  have hσ1 : σ 1 = 0 := Equiv.swap_apply_right 0 1
  have hσ2 : σ 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)
  have hσs0 : σ.symm 0 = 1 := by simp [σ]
  have hσs1 : σ.symm 1 = 0 := by simp [σ]
  have hσs2 : σ.symm 2 = 2 := by simpa [σ, Equiv.symm_swap] using hσ2
  have hu_sym : starU a ∘ σ.symm = starU a := by
    funext i; fin_cases i
    · change starU a (σ.symm 0) = starU a 0; rw [hσs0, hu1, hu0]
    · change starU a (σ.symm 1) = starU a 1; rw [hσs1, hu0, hu1]
    · change starU a (σ.symm 2) = starU a 2; rw [hσs2]
  have hβ_sym : ∀ i ℓ : Fin 3, polyBeta H (σ i) (σ ℓ) (starU a) = polyBeta H i ℓ (starU a) := fun i ℓ => by
    have h := polyBeta_relabel_perm (by omega : 2 < 3) H σ hsym i ℓ hu_pos
    rwa [hu_sym] at h
  have hP_sym : ∀ ℓ : Fin 3, polyProf H (σ ℓ) (starU a) = polyProf H ℓ (starU a) := fun ℓ => by
    have h := polyProf_relabel_perm H σ hsym ℓ hu_pos
    rwa [hu_sym] at h
  have hc_sym : ∀ i ℓ : Fin 3, i ≠ ℓ →
      polyCAsymp H (σ i) (σ ℓ) (starU a) = polyCAsymp H i ℓ (starU a) := fun i ℓ hiℓ => by
    have h := polyCAsymp_relabel_perm (by omega : 2 < 3) H σ hsym i ℓ hiℓ (hd_pos i ℓ hiℓ) hu_pos
    rwa [hu_sym] at h
  have hd_20 : Price.dist (some H) 2 0 = 1 / R + 1 := by rw [hdist 2 0 (by decide)]; simp
  have hd_21 : Price.dist (some H) 2 1 = 1 / R + 1 := by rw [hdist 2 1 (by decide)]; simp
  have hd_02 : Price.dist (some H) 0 2 = 1 + 1 / R := by rw [hdist 0 2 (by decide)]; simp
  have hd_12 : Price.dist (some H) 1 2 = 1 + 1 / R := by rw [hdist 1 2 (by decide)]; simp
  have hd_10 : Price.dist (some H) 1 0 = 2 := by rw [hdist 1 0 (by decide)]; simp; norm_num
  have hd_01 : Price.dist (some H) 0 1 = 2 := by rw [hdist 0 1 (by decide)]; simp; norm_num
  have hz_10_01 : starZ H a 1 0 = starZ H a 0 1 := by
    have hβ := hβ_sym 0 1; rw [hσ0, hσ1] at hβ
    dsimp only [starZ]; rw [hd_10, hd_01, hu0, hu1, hβ]; simp [a]
  have hz_21_20 : starZ H a 2 1 = starZ H a 2 0 := by
    have hβ := hβ_sym 2 0; rw [hσ2, hσ0] at hβ
    dsimp only [starZ]; rw [hd_21, hd_20, hu0, hu1, hβ]; simp [a]
  have hz_12_02 : starZ H a 1 2 = starZ H a 0 2 := by
    have hβ := hβ_sym 0 2; rw [hσ0, hσ2] at hβ
    dsimp only [starZ]; rw [hd_12, hd_02, hu0, hu1, hβ]; simp [a]
  have hE_21_20 : starE H a 2 1 = starE H a 2 0 := by
    have hc := hc_sym 2 0 (by decide); rw [hσ2, hσ0] at hc
    have hP := hP_sym 0; rw [hσ0] at hP
    dsimp only [starE, starR]; rw [hc, hP, hd_21, hd_20, hz_21_20]
  have hE_01_10 : starE H a 0 1 = starE H a 1 0 := by
    have hc := hc_sym 1 0 (by decide); rw [hσ1, hσ0] at hc
    have hP := hP_sym 0; rw [hσ0] at hP
    dsimp only [starE, starR]; rw [hc, hP, hd_01, hd_10, hz_10_01]
  have hc_12_20 : polyCAsymp H 1 2 (starU a) = polyCAsymp H 2 0 (starU a) := by
    have h1 := hc_sym 0 2 (by decide); rw [hσ0, hσ2] at h1
    exact h1.trans (polyCAsymp_symm (by omega : 2 < 3) H 0 2 (by decide) (hd_pos 0 2 (by decide)) hu_pos)
  have hc_01_10 : polyCAsymp H 0 1 (starU a) = polyCAsymp H 1 0 (starU a) :=
    polyCAsymp_symm (by omega : 2 < 3) H 0 1 (by decide) (hd_pos 0 1 (by decide)) hu_pos
  exact ⟨hu0, hu1, hu2, hz_10_01, hz_21_20, hz_12_02, hE_21_20, hE_01_10, hc_12_20, hc_01_10⟩

private lemma kstar_k3_term_bounds {K : Type} [Field K] [Infinite K]
    (H : ScalePrice K 3 (by omega)) (R : ℝ) (hR : (4 : ℝ) ≤ R)
    (hdist : ∀ i j : Fin 3, i ≠ j →
      Price.dist (some H) i j = (![1, 1, 1 / R] : Fin 3 → ℝ) i + (![1, 1, 1 / R] : Fin 3 → ℝ) j)
    (hsym : ∀ X : MME.TensorObj K 3, X.t ≠ 0 →
      Price.eval (some H) (relabelObj K (Equiv.swap (0 : Fin 3) 1) X) = Price.eval (some H) X) :
    let a : Fin 3 → ℝ := ![1, 1, 1 / R]
    let Δ : ℝ := H.scale - starDk a
    polyCAsymp H 1 2 (starU a) = polyCAsymp H 2 0 (starU a) ∧
    polyCAsymp H 0 1 (starU a) = polyCAsymp H 1 0 (starU a) ∧
    0 ≤ starE H a 2 0 ∧ starE H a 2 0 ≤ 2 * R * Δ ∧
    0 ≤ starE H a 1 0 ∧ starE H a 1 0 ≤ 4 * Δ ∧
    starZ H a 1 0 ≤ 0 ∧ -starZ H a 1 0 ≤ 2 * Δ ∧
    |starZ H a 2 0| ≤ R * Δ ∧
    0 ≤ Δ := by
  intro a Δ
  have hR_pos : 0 < R := by linarith
  have ha : ∀ i : Fin 3, 0 < a i := fun i => by fin_cases i <;> simp [a, hR_pos]
  have hd_pos : ∀ i j : Fin 3, i ≠ j → 0 < Price.dist (some H) i j := fun i j hij => by
    rw [hdist i j hij]; exact add_pos (ha i) (ha j)
  obtain ⟨hu0, hu1, hu2, hz_10_01, _, hz_12_02, hE_21_20, hE_01_10, hc_12_20, hc_01_10⟩ :=
    kstar_k3_sym_identities H R hR hdist hsym
  have hu_pos : ∀ i : Fin 3, 0 < starU a i := fun i => by
    fin_cases i
    · change 0 < starU a 0; rw [hu0]; positivity
    · change 0 < starU a 1; rw [hu1]; positivity
    · change 0 < starU a 2; rw [hu2]; positivity
  obtain ⟨hE_nn, _, hz_sum, heuler, hsum_master, hΔ_nn⟩ :=
    kstar_master_bounds (by omega : 2 < 3) H a ha hdist hu_pos
  have hu0u2 : 1 / R < starU a 0 * starU a 2 := by
    rw [hu0, hu2]
    have hden : 0 < (R + 2) * (R + 2) := by positivity
    rw [div_mul_div_comm, div_lt_div_iff₀ hR_pos hden]
    nlinarith
  have hu0sq : 1 / 2 < starU a 0 ^ 2 := by
    rw [hu0, div_pow, div_lt_div_iff₀ (by norm_num) (by positivity : 0 < (R + 2) ^ 2)]
    nlinarith
  have h2u0 : 1 < 2 * starU a 0 := by
    rw [hu0, mul_div_assoc', one_lt_div (by linarith : 0 < R + 2)]; linarith
  have hu2_ge : 1 / R ≤ starU a 2 := by
    rw [hu2, div_le_div_iff₀ hR_pos (by linarith : 0 < R + 2)]; linarith
  have hnn1 : ∀ ℓ : Fin 3, ∀ i ∈ Finset.univ.erase ℓ,
      0 ≤ starU a ℓ * starU a i * (-starZ H a i ℓ - starZ H a ℓ i) :=
    fun ℓ i hi => mul_nonneg (mul_nonneg (le_of_lt (hu_pos ℓ)) (le_of_lt (hu_pos i)))
      (by linarith [hz_sum i ℓ (Finset.ne_of_mem_erase hi)])
  have hnn2 : ∀ ℓ : Fin 3, ∀ i ∈ Finset.univ.erase ℓ,
      0 ≤ starU a ℓ * starU a i * (starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) + starE H a i ℓ / 2) :=
    fun ℓ i hi => mul_nonneg (mul_nonneg (le_of_lt (hu_pos ℓ)) (le_of_lt (hu_pos i)))
      (add_nonneg (div_nonneg (sq_nonneg _) (by linarith [hd_pos i ℓ (Finset.ne_of_mem_erase hi)]))
        (by linarith [hE_nn i ℓ (Finset.ne_of_mem_erase hi)]))
  have hsum1_nn : 0 ≤ ∑ ℓ : Fin 3, ∑ i ∈ Finset.univ.erase ℓ,
      starU a ℓ * starU a i * (-starZ H a i ℓ - starZ H a ℓ i) :=
    Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun i hi => hnn1 ℓ i hi
  have hsum2_nn : 0 ≤ ∑ ℓ : Fin 3, ∑ i ∈ Finset.univ.erase ℓ,
      starU a ℓ * starU a i * (starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) + starE H a i ℓ / 2) :=
    Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun i hi => hnn2 ℓ i hi
  have her0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have her1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have her2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  have hE20_le : starE H a 2 0 ≤ 2 * R * Δ := by
    have hsum2_le : ∑ ℓ : Fin 3, ∑ i ∈ Finset.univ.erase ℓ,
        starU a ℓ * starU a i * (starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) + starE H a i ℓ / 2) ≤ 2 * Δ := by
      linarith
    rw [Fin.sum_univ_three, her0, her1, her2, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)] at hsum2_le
    have hq1 : 0 ≤ starZ H a 2 0 ^ 2 / (2 * Price.dist (some H) 2 0) :=
      div_nonneg (sq_nonneg _) (by linarith [hd_pos 2 0 (by decide)])
    have hq2 : 0 ≤ starZ H a 2 1 ^ 2 / (2 * Price.dist (some H) 2 1) :=
      div_nonneg (sq_nonneg _) (by linarith [hd_pos 2 1 (by decide)])
    have hd1 : starU a 0 * starU a 2 * (starE H a 2 0 / 2) ≤
        starU a 0 * starU a 2 * (starZ H a 2 0 ^ 2 / (2 * Price.dist (some H) 2 0) + starE H a 2 0 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (le_of_lt (hu_pos 0)) (le_of_lt (hu_pos 2)))
    have hd2 : starU a 1 * starU a 2 * (starE H a 2 1 / 2) ≤
        starU a 1 * starU a 2 * (starZ H a 2 1 ^ 2 / (2 * Price.dist (some H) 2 1) + starE H a 2 1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (le_of_lt (hu_pos 1)) (le_of_lt (hu_pos 2)))
    have hterm_le : starU a 0 * starU a 2 * (starE H a 2 0 / 2) + starU a 1 * starU a 2 * (starE H a 2 1 / 2) ≤ 2 * Δ := by
      linarith [hnn2 0 1 (by decide), hnn2 1 0 (by decide), hnn2 2 0 (by decide), hnn2 2 1 (by decide)]
    rw [hE_21_20, show starU a 1 = starU a 0 by rw [hu0, hu1]] at hterm_le
    have hprod : starU a 0 * starU a 2 * starE H a 2 0 ≤ 2 * Δ := by
      have : starU a 0 * starU a 2 * starE H a 2 0 =
          starU a 0 * starU a 2 * (starE H a 2 0 / 2) + starU a 0 * starU a 2 * (starE H a 2 0 / 2) := by ring
      linarith
    have h1 : (1 / R) * starE H a 2 0 ≤ 2 * Δ :=
      (mul_le_mul_of_nonneg_right (le_of_lt hu0u2) (hE_nn 2 0 (by decide))).trans hprod
    have h2 : starE H a 2 0 / R ≤ 2 * Δ := by
      have : starE H a 2 0 / R = (1 / R) * starE H a 2 0 := by ring
      linarith
    exact (div_le_iff₀ hR_pos).mp h2 |>.trans (le_of_eq (by ring))
  have hE10_le : starE H a 1 0 ≤ 4 * Δ := by
    have hsum2_le : ∑ ℓ : Fin 3, ∑ i ∈ Finset.univ.erase ℓ,
        starU a ℓ * starU a i * (starZ H a i ℓ ^ 2 / (2 * Price.dist (some H) i ℓ) + starE H a i ℓ / 2) ≤ 2 * Δ := by
      linarith
    rw [Fin.sum_univ_three, her0, her1, her2, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)] at hsum2_le
    have hq1 : 0 ≤ starZ H a 1 0 ^ 2 / (2 * Price.dist (some H) 1 0) :=
      div_nonneg (sq_nonneg _) (by linarith [hd_pos 1 0 (by decide)])
    have hq2 : 0 ≤ starZ H a 0 1 ^ 2 / (2 * Price.dist (some H) 0 1) :=
      div_nonneg (sq_nonneg _) (by linarith [hd_pos 0 1 (by decide)])
    have hd1 : starU a 0 * starU a 1 * (starE H a 1 0 / 2) ≤
        starU a 0 * starU a 1 * (starZ H a 1 0 ^ 2 / (2 * Price.dist (some H) 1 0) + starE H a 1 0 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (le_of_lt (hu_pos 0)) (le_of_lt (hu_pos 1)))
    have hd2 : starU a 1 * starU a 0 * (starE H a 0 1 / 2) ≤
        starU a 1 * starU a 0 * (starZ H a 0 1 ^ 2 / (2 * Price.dist (some H) 0 1) + starE H a 0 1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (le_of_lt (hu_pos 1)) (le_of_lt (hu_pos 0)))
    have hterm_le : starU a 0 * starU a 1 * (starE H a 1 0 / 2) + starU a 1 * starU a 0 * (starE H a 0 1 / 2) ≤ 2 * Δ := by
      linarith [hnn2 0 2 (by decide), hnn2 1 2 (by decide), hnn2 2 0 (by decide), hnn2 2 1 (by decide)]
    rw [hE_01_10, show starU a 1 = starU a 0 by rw [hu0, hu1]] at hterm_le
    have hprod : starU a 0 ^ 2 * starE H a 1 0 ≤ 2 * Δ := by
      have : starU a 0 ^ 2 * starE H a 1 0 =
          starU a 0 * starU a 0 * (starE H a 1 0 / 2) + starU a 0 * starU a 0 * (starE H a 1 0 / 2) := by ring
      linarith
    have h1 : (1 / 2) * starE H a 1 0 ≤ 2 * Δ :=
      (mul_le_mul_of_nonneg_right (le_of_lt hu0sq) (hE_nn 1 0 (by decide))).trans hprod
    linarith
  have hz10_neg : starZ H a 1 0 ≤ 0 := by linarith [hz_sum 1 0 (by decide), hz_10_01]
  have hz10_le : -starZ H a 1 0 ≤ 2 * Δ := by
    have hsum1_le : (1 / 2) * (∑ ℓ : Fin 3, ∑ i ∈ Finset.univ.erase ℓ,
        starU a ℓ * starU a i * (-starZ H a i ℓ - starZ H a ℓ i)) ≤ 2 * Δ := by linarith
    rw [Fin.sum_univ_three, her0, her1, her2, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)] at hsum1_le
    have hterm_le : (1 / 2) * (starU a 0 * starU a 1 * (-starZ H a 1 0 - starZ H a 0 1) +
        starU a 1 * starU a 0 * (-starZ H a 0 1 - starZ H a 1 0)) ≤ 2 * Δ := by
      linarith [hnn1 0 2 (by decide), hnn1 1 2 (by decide), hnn1 2 0 (by decide), hnn1 2 1 (by decide)]
    rw [hz_10_01, show starU a 1 = starU a 0 by rw [hu0, hu1]] at hterm_le
    have hprod : starU a 0 ^ 2 * (-2 * starZ H a 0 1) ≤ 2 * Δ := by
      have : starU a 0 ^ 2 * (-2 * starZ H a 0 1) =
          (1 / 2) * (starU a 0 * starU a 0 * (-starZ H a 0 1 - starZ H a 0 1) +
            starU a 0 * starU a 0 * (-starZ H a 0 1 - starZ H a 0 1)) := by ring
      linarith
    rw [← hz_10_01] at hprod
    have h1 : (1 / 2) * (-2 * starZ H a 1 0) ≤ 2 * Δ :=
      (mul_le_mul_of_nonneg_right (le_of_lt hu0sq) (by linarith [hz10_neg])).trans hprod
    linarith
  have hz02_low : -starZ H a 0 2 ≤ Δ := by
    have he2 := heuler 2
    have hq_nn : 0 ≤ ∑ i ∈ Finset.univ.erase 2,
        starU a i * (starZ H a i 2 ^ 2 / (2 * Price.dist (some H) i 2) + starE H a i 2 / 2) :=
      Finset.sum_nonneg fun i hi =>
        mul_nonneg (le_of_lt (hu_pos i))
          (add_nonneg (div_nonneg (sq_nonneg _) (by linarith [hd_pos i 2 (Finset.ne_of_mem_erase hi)]))
            (by linarith [hE_nn i 2 (Finset.ne_of_mem_erase hi)]))
    have hlin : -(∑ i ∈ Finset.univ.erase 2, starU a i * starZ H a i 2) ≤ Δ := by linarith
    rw [her2, Finset.sum_pair (by decide), hz_12_02, show starU a 1 = starU a 0 by rw [hu0, hu1]] at hlin
    have h1 : (2 * starU a 0) * (-starZ H a 0 2) ≤ Δ := by
      have : (2 * starU a 0) * (-starZ H a 0 2) =
          -(starU a 0 * starZ H a 0 2 + starU a 0 * starZ H a 0 2) := by ring
      linarith
    by_cases hsign : 0 ≤ -starZ H a 0 2
    · have hle : -starZ H a 0 2 ≤ (2 * starU a 0) * (-starZ H a 0 2) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_of_lt h2u0) hsign
      exact hle.trans h1
    · linarith
  have hz20_low : -starZ H a 2 0 ≤ R * Δ := by
    have he0 := heuler 0
    have hq_nn : 0 ≤ ∑ i ∈ Finset.univ.erase 0,
        starU a i * (starZ H a i 0 ^ 2 / (2 * Price.dist (some H) i 0) + starE H a i 0 / 2) :=
      Finset.sum_nonneg fun i hi =>
        mul_nonneg (le_of_lt (hu_pos i))
          (add_nonneg (div_nonneg (sq_nonneg _) (by linarith [hd_pos i 0 (Finset.ne_of_mem_erase hi)]))
            (by linarith [hE_nn i 0 (Finset.ne_of_mem_erase hi)]))
    have hlin : -(∑ i ∈ Finset.univ.erase 0, starU a i * starZ H a i 0) ≤ Δ := by linarith
    rw [her0, Finset.sum_pair (by decide)] at hlin
    have h1 : starU a 2 * (-starZ H a 2 0) ≤ Δ := by
      have hpos1 : 0 ≤ -(starU a 1 * starZ H a 1 0) :=
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hu_pos 1)) hz10_neg)
      have : starU a 2 * (-starZ H a 2 0) = -(starU a 2 * starZ H a 2 0) := by ring
      linarith
    by_cases hsign : 0 ≤ -starZ H a 2 0
    · have h2 : (1 / R) * (-starZ H a 2 0) ≤ Δ :=
        (mul_le_mul_of_nonneg_right hu2_ge hsign).trans h1
      have h3 : (-starZ H a 2 0) / R ≤ Δ := by
        have : (-starZ H a 2 0) / R = (1 / R) * (-starZ H a 2 0) := by ring
        linarith
      exact (div_le_iff₀ hR_pos).mp h3 |>.trans (le_of_eq (by ring))
    · exact le_trans (by linarith) (mul_nonneg (le_of_lt hR_pos) hΔ_nn)
  have hz20_abs : |starZ H a 2 0| ≤ R * Δ := by
    have hhi : starZ H a 2 0 ≤ Δ := by linarith [hz_sum 2 0 (by decide), hz02_low]
    have hΔ_le_RΔ : Δ ≤ R * Δ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ R) hΔ_nn
    rw [abs_le]; constructor <;> linarith
  exact ⟨hc_12_20, hc_01_10, hE_nn 2 0 (by decide), hE20_le, hE_nn 1 0 (by decide), hE10_le,
    hz10_neg, hz10_le, hz20_abs, hΔ_nn⟩

private lemma kstar_explicit_k3_bound {K : Type} [Field K] [Infinite K]
    (H : ScalePrice K 3 (by omega)) (R : ℝ) (hR : (4 : ℝ) ≤ R)
    (hdist : ∀ i j : Fin 3, i ≠ j →
      Price.dist (some H) i j = (![1, 1, 1 / R] : Fin 3 → ℝ) i + (![1, 1, 1 / R] : Fin 3 → ℝ) j)
    (hsym : ∀ X : MME.TensorObj K 3, X.t ≠ 0 →
      Price.eval (some H) (relabelObj K (Equiv.swap (0 : Fin 3) 1) X) = Price.eval (some H) X)
    (hΔ_hi : H.scale - ((∑ i : Fin 3, (![1, 1, 1 / R] : Fin 3 → ℝ) i) - (∑ i : Fin 3, ((![1, 1, 1 / R] : Fin 3 → ℝ) i)⁻¹)⁻¹) ≤ 2 / R ^ 3) :
    let a : Fin 3 → ℝ := ![1, 1, 1 / R]
    let H3 : ℝ := (∑ i : Fin 3, (a i)⁻¹)⁻¹
    let D3Star : ℝ := (∑ i : Fin 3, a i) - H3
    let u : Fin 3 → ℝ := fun i => 1 - H3 / a i
    |polyCAsymp H 1 2 u - polyCAsymp H 0 1 u| ≤ 5 * R * (H.scale - D3Star) := by
  intro a H3 D3Star u
  have hR_pos : 0 < R := by linarith
  have ha : ∀ i : Fin 3, 0 < a i := fun i => by fin_cases i <;> simp [a, hR_pos]
  have hd_pos : ∀ i j : Fin 3, i ≠ j → 0 < Price.dist (some H) i j := fun i j hij => by
    rw [hdist i j hij]; exact add_pos (ha i) (ha j)
  have hD3_eq : D3Star = starDk a := by dsimp only [D3Star, H3, starDk, starHk]; push_cast; ring
  have hu_eq : u = starU a := by funext i; dsimp only [u, H3, starU, starHk]; push_cast; ring
  rw [hu_eq, hD3_eq]
  obtain ⟨hc_12_20, hc_01_10, hE20_nn, hE20_le, hE10_nn, hE10_le, hz10_neg, hz10_le, hz20_abs, hΔ_nn⟩ :=
    kstar_k3_term_bounds H R hR hdist hsym
  set Δ : ℝ := H.scale - starDk a
  have hΔ_le_R : Δ ≤ 2 / R ^ 3 := by
    have : H.scale - D3Star ≤ 2 / R ^ 3 := hΔ_hi
    rwa [hD3_eq] at this
  have hd_20 : Price.dist (some H) 2 0 = 1 / R + 1 := by rw [hdist 2 0 (by decide)]; simp
  have hd_10 : Price.dist (some H) 1 0 = 2 := by rw [hdist 1 0 (by decide)]; simp; norm_num
  have hr20_half : |starR H a 2 0| ≤ 1 / 2 := by
    dsimp only [starR]; rw [abs_div, abs_of_pos (hd_pos 2 0 (by decide)), hd_20]
    have hden_ge1 : (1 : ℝ) ≤ 1 / R + 1 := by linarith [show (0 : ℝ) < 1 / R by positivity]
    calc |starZ H a 2 0| / (1 / R + 1)
        ≤ |starZ H a 2 0| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden_ge1
      _ = |starZ H a 2 0| := div_one _
      _ ≤ R * Δ := hz20_abs
      _ ≤ R * (2 / R ^ 3) := mul_le_mul_of_nonneg_left hΔ_le_R (le_of_lt hR_pos)
      _ = 2 / R ^ 2 := by field_simp [ne_of_gt hR_pos]
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hr10_half : |starR H a 1 0| ≤ 1 / 2 := by
    dsimp only [starR]; rw [abs_div, abs_of_pos (hd_pos 1 0 (by decide)), hd_10]
    have hz10_abs : |starZ H a 1 0| ≤ 2 * Δ := by rw [abs_le]; constructor <;> linarith
    calc |starZ H a 1 0| / 2
        ≤ (2 * Δ) / 2 := by linarith
      _ = Δ := by ring
      _ ≤ 2 / R ^ 3 := hΔ_le_R
      _ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hR2 : 16 ≤ R ^ 2 := by nlinarith
        nlinarith [show R ^ 3 = R * R ^ 2 by ring]
  have hlog20 : |Price.dist (some H) 2 0 * Real.log (1 + starR H a 2 0)| ≤ 2 * R * Δ := by
    rw [abs_mul, abs_of_pos (hd_pos 2 0 (by decide))]
    have h1 := mul_le_mul_of_nonneg_left (abs_log_one_add_le_two_mul hr20_half)
      (le_of_lt (hd_pos 2 0 (by decide)))
    have heq : Price.dist (some H) 2 0 * (2 * |starR H a 2 0|) = 2 * |starZ H a 2 0| := by
      dsimp only [starR]; rw [abs_div, abs_of_pos (hd_pos 2 0 (by decide))]
      field_simp [ne_of_gt (hd_pos 2 0 (by decide))]
    linarith [show 2 * (R * Δ) = 2 * R * Δ by ring]
  have hlog10 : |Price.dist (some H) 1 0 * Real.log (1 + starR H a 1 0)| ≤ R * Δ := by
    rw [abs_mul, abs_of_pos (hd_pos 1 0 (by decide))]
    have h1 := mul_le_mul_of_nonneg_left (abs_log_one_add_le_two_mul hr10_half)
      (le_of_lt (hd_pos 1 0 (by decide)))
    have heq : Price.dist (some H) 1 0 * (2 * |starR H a 1 0|) = 2 * |starZ H a 1 0| := by
      dsimp only [starR]; rw [abs_div, abs_of_pos (hd_pos 1 0 (by decide))]
      field_simp [ne_of_gt (hd_pos 1 0 (by decide))]
    have hz10_abs : |starZ H a 1 0| ≤ 2 * Δ := by rw [abs_le]; constructor <;> linarith
    nlinarith
  have hEdiff : |starE H a 2 0 - starE H a 1 0| ≤ 2 * R * Δ := by
    rw [abs_le]; constructor <;> nlinarith
  have hcid : polyCAsymp H 1 2 (starU a) - polyCAsymp H 0 1 (starU a) =
      (starE H a 2 0 - starE H a 1 0) - Price.dist (some H) 2 0 * Real.log (1 + starR H a 2 0) +
        Price.dist (some H) 1 0 * Real.log (1 + starR H a 1 0) := by
    rw [hc_12_20, hc_01_10]; dsimp only [starE]; ring
  rw [hcid]
  have htri := abs_add_le ((starE H a 2 0 - starE H a 1 0) - Price.dist (some H) 2 0 * Real.log (1 + starR H a 2 0))
    (Price.dist (some H) 1 0 * Real.log (1 + starR H a 1 0))
  have htri2 := abs_sub (starE H a 2 0 - starE H a 1 0) (Price.dist (some H) 2 0 * Real.log (1 + starR H a 2 0))
  linarith [show 2 * R * Δ + 2 * R * Δ + R * Δ = 5 * R * Δ by ring]

end SimpleOmega94.KStarUpper

/-! ## Top-level theorem `solution` matching `SimpleOmega94.kstar_upper_and_rigidity` -/

open SimpleOmega94 SimpleOmega94.KStarUpper in
theorem solution :
    -- (0) General-`d` shared-leg sum bound (Lemma 2.1) over any field `K`
    (∀ (K : Type) [Field K] {d : ℕ} (hd : 2 < d) (P : Price K d (by omega))
        (y z : Fin d) (_ : y ≠ z) (_ : 0 < P.dist y z)
        (n : Fin d → ℕ) {m : ℕ} (T : Fin m → PiTensorProduct K (finSpace K n))
        (_ : ∀ b : Fin m, T b ≠ 0)
        (py : Fin m → finSpace K n y →ₗ[K] finSpace K n y)
        (pz : Fin m → finSpace K n z →ₗ[K] finSpace K n z),
      (∀ b b' : Fin m,
        PiTensorProduct.map
          (Function.update (fun s : Fin d => (LinearMap.id : finSpace K n s →ₗ[K] finSpace K n s))
            y (py b')) (T b) = if b' = b then T b else 0) →
      (∀ b b' : Fin m,
        PiTensorProduct.map
          (Function.update (fun s : Fin d => (LinearMap.id : finSpace K n s →ₗ[K] finSpace K n s))
            z (pz b')) (T b) = if b' = b then T b else 0) →
      ∑ b : Fin m, Real.exp (P.eval (mkFinObj K n (T b)) / P.dist y z) ≤
        Real.exp (P.eval (mkFinObj K n (∑ b : Fin m, T b)) / P.dist y z)) ∧
    -- (1) `k`-star scale lower bound (Theorem 2.1 main) over every field `K`
    ((∀ (K : Type) [Field K] {k : ℕ} (hk : 2 < k) (H : ScalePrice K k (by omega))
        (a : Fin k → ℝ),
      (∀ i : Fin k, 0 < a i) →
      (∀ i j : Fin k, i ≠ j → Price.dist (some H) i j = a i + a j) →
      let Hk : ℝ := (∑ i : Fin k, (a i)⁻¹)⁻¹
      let DkStar : ℝ := (∑ i : Fin k, a i) - ((k : ℝ) - 2) ^ 2 * Hk
      let u : Fin k → ℝ := fun i => 1 - ((k : ℝ) - 2) * Hk / a i
      (∀ i : Fin k, 0 < u i) →
      DkStar ≤ H.scale) ∧
     (∀ (K : Type) [Field K] (H : ScalePrice K 4 (by omega)) (b : ℝ),
      0 < b →
      let a : Fin 4 → ℝ := ![1, 1, b, b]
      (∀ i j : Fin 4, i ≠ j → Price.dist (some H) i j = a i + a j) →
      2 + 2 * b ^ 2 / (1 + b) ≤ H.scale) ∧
     (∀ (K : Type) [Field K] (H : ScalePrice K 4 (by omega)),
      (∀ i j : Fin 4, i ≠ j → Price.dist (some H) i j = 2) →
      (3 : ℝ) ≤ H.scale)) ∧
    -- (2) Infinite-field profile, asymptotic `c_{iℓ}`, intercepts `β_{iℓ}`, upper bound `U_{iℓ}`,
    -- concavity, permutation equivariance, and near-contact rigidity (Theorem 2.1(1)–(2))
    (∀ (k : ℕ) (hk : 2 < k),
      ∃ K_rig : ℝ → ℝ, (∀ η : ℝ, 0 < η → η < 1 → 0 < K_rig η) ∧
        ∀ (K : Type) [Field K] [Infinite K]
          (H : ScalePrice K k (by omega)),
          (∀ i j : Fin k, i ≠ j → 0 < Price.dist (some H) i j) →
          ∃ (P_prof : Fin k → (Fin k → ℝ) → ℝ)
            (c_asymp : Fin k → Fin k → (Fin k → ℝ) → ℝ)
            (β : Fin k → Fin k → (Fin k → ℝ) → ℝ),
            -- (2a) Profile `P_prof` limit, site-independence, monotonicity, continuity,
            -- log-homogeneity, finite upper bound, and diagonal upper bound
            (∀ (ℓ : Fin k) (t : Fin k → ℝ), (∀ j, 0 < t j) →
              Tendsto (fun N : ℕ =>
                Price.eval (some H)
                  (polyMulKObj K ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
                H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t))) ∧
            (∀ (ℓ : Fin k) (t t' : Fin k → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
              (∀ j, j ≠ ℓ → t j = t' j) → P_prof ℓ t = P_prof ℓ t') ∧
            (∀ (ℓ : Fin k) (t t' : Fin k → ℝ), (∀ j, 0 < t j) → (∀ j, t j ≤ t' j) →
              P_prof ℓ t ≤ P_prof ℓ t') ∧
            (∀ ℓ : Fin k, ContinuousOn (P_prof ℓ) { t : Fin k → ℝ | ∀ j, 0 < t j }) ∧
            (∀ (ℓ : Fin k) (t : Fin k → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
              P_prof ℓ (fun j => lam * t j) = P_prof ℓ t + H.scale * Real.log lam) ∧
            (∀ (ℓ : Fin k) (L : Fin k → ℕ), (∀ j, 0 < L j) →
              Price.eval (some H) (polyMulKObj K ℓ L) ≤
                P_prof ℓ (fun j => (L j : ℝ))) ∧
            (∀ (ℓ : Fin k) (t : Fin k → ℝ), (∀ j, 0 < t j) →
              P_prof ℓ t ≤ H.scale * Real.log (∑ j ∈ Finset.univ.erase ℓ, t j)) ∧
            -- (2b) Concavity of `s ↦ exp(P_prof ℓ (update t i s) / d(i, ℓ))`
            (∀ (i ℓ : Fin k), i ≠ ℓ → ∀ (t : Fin k → ℝ), (∀ j, 0 < t j) →
              ConcaveOn ℝ (Set.Ioi (0 : ℝ))
                (fun s => Real.exp
                  (P_prof ℓ (Function.update t i s) / Price.dist (some H) i ℓ))) ∧
            -- (2c) Asymptotic `c_asymp i ℓ`, intercepts `β i ℓ`, and upper bound `U_{iℓ}`
            (∀ (i ℓ : Fin k), i ≠ ℓ →
              (∀ (t t' : Fin k → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
                (∀ j, j ≠ i → j ≠ ℓ → t j = t' j) → c_asymp i ℓ t = c_asymp i ℓ t') ∧
              (∀ (t : Fin k → ℝ), (∀ j, 0 < t j) → c_asymp i ℓ t = c_asymp ℓ i t) ∧
              (∀ (t t' : Fin k → ℝ), (∀ j, 0 < t j) → (∀ j, t j ≤ t' j) →
                c_asymp i ℓ t ≤ c_asymp i ℓ t') ∧
              ContinuousOn (c_asymp i ℓ) { t : Fin k → ℝ | ∀ j, 0 < t j } ∧
              (∀ (t : Fin k → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
                c_asymp i ℓ (fun j => lam * t j) =
                  c_asymp i ℓ t +
                    (H.scale - Price.dist (some H) i ℓ) * Real.log lam) ∧
              (∀ (t : Fin k → ℝ), (∀ j, 0 < t j) →
                Tendsto (fun m : ℝ =>
                  P_prof ℓ (Function.update t i m) -
                  Price.dist (some H) i ℓ * Real.log m)
                  atTop (𝓝 (c_asymp i ℓ t))) ∧
              (∀ (t : Fin k → ℝ), (∀ j, 0 < t j) →
                0 ≤ β i ℓ t ∧ β i ℓ t + β ℓ i t ≤ 1 ∧
                P_prof ℓ t ≤ c_asymp i ℓ t +
                  Price.dist (some H) i ℓ *
                    Real.log (t i + β i ℓ t * ∑ j ∈ (Finset.univ.erase i).erase ℓ, t j))) ∧
            -- (2d) Permutation equivariance under price symmetries
            (∀ (σ : Equiv.Perm (Fin k)),
              (∀ X : MME.TensorObj K k, X.t ≠ 0 →
                Price.eval (some H) (relabelObj K σ X) = Price.eval (some H) X) →
              (∀ (ℓ : Fin k) (t : Fin k → ℝ), (∀ j, 0 < t j) →
                P_prof (σ ℓ) (t ∘ σ.symm) = P_prof ℓ t) ∧
              (∀ (i ℓ : Fin k), i ≠ ℓ → ∀ (t : Fin k → ℝ), (∀ j, 0 < t j) →
                c_asymp (σ i) (σ ℓ) (t ∘ σ.symm) = c_asymp i ℓ t)) ∧
            -- (2e) Near-contact rigidity (eq. (eq:near-contact))
            (∀ (a : Fin k → ℝ),
              (∀ i : Fin k, 0 < a i) →
              (∀ i j : Fin k, i ≠ j → Price.dist (some H) i j = a i + a j) →
              let Hk : ℝ := (∑ i : Fin k, (a i)⁻¹)⁻¹
              let DkStar : ℝ := (∑ i : Fin k, a i) - ((k : ℝ) - 2) ^ 2 * Hk
              let u : Fin k → ℝ := fun i => 1 - ((k : ℝ) - 2) * Hk / a i
              ∀ η : ℝ, 0 < η → η < 1 → (∀ i : Fin k, η ≤ u i) →
                ∃ C : ℝ, ∀ i ℓ : Fin k, i ≠ ℓ →
                  |c_asymp i ℓ u - C| ≤ K_rig η * (H.scale - DkStar))) ∧
    -- (3) Explicit `k = 3`, `a = (1, 1, 1/R)` `(0 ↔ 1)`-symmetric bound (Theorem 2.1(2))
    (∀ (K : Type) [Field K] [Infinite K]
      (H : ScalePrice K 3 (by omega)) (R : ℝ),
      (4 : ℝ) ≤ R →
      let a : Fin 3 → ℝ := ![1, 1, 1 / R]
      let H3 : ℝ := (∑ i : Fin 3, (a i)⁻¹)⁻¹
      let D3Star : ℝ := (∑ i : Fin 3, a i) - H3
      let u : Fin 3 → ℝ := fun i => 1 - H3 / a i
      (∀ i j : Fin 3, i ≠ j → Price.dist (some H) i j = a i + a j) →
      (∀ X : MME.TensorObj K 3, X.t ≠ 0 →
        Price.eval (some H) (relabelObj K (Equiv.swap (0 : Fin 3) 1) X) =
          Price.eval (some H) X) →
      H.scale - D3Star ≤ 2 / R ^ 3 →
      ∀ (P_prof : Fin 3 → (Fin 3 → ℝ) → ℝ) (c_asymp : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ),
        (∀ (ℓ : Fin 3) (t : Fin 3 → ℝ), (∀ j, 0 < t j) →
          Tendsto (fun N : ℕ =>
            Price.eval (some H)
              (polyMulKObj K ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
            H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t))) →
        (∀ (i ℓ : Fin 3), i ≠ ℓ → ∀ (t : Fin 3 → ℝ), (∀ j, 0 < t j) →
          Tendsto (fun m : ℝ =>
            P_prof ℓ (Function.update t i m) -
            Price.dist (some H) i ℓ * Real.log m)
            atTop (𝓝 (c_asymp i ℓ t))) →
        |c_asymp 1 2 u - c_asymp 0 1 u| ≤ 5 * R * (H.scale - D3Star)) := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- (0) General-`d` shared-leg sum bound
    intro K _ d hd P y z hyz hdyz n m T hT_ne py pz hpy hpz
    exact shared_leg_fin_all_fields hd P y z hyz hdyz n T hT_ne py pz hpy hpz
  · -- (1a) `k`-star scale lower bound over every field
    intro K _ k hk H a ha hdist Hk DkStar u hu
    exact kstar_scale_lower_all_fields hk H a ha hdist hu
  · -- (1b) `k = 4`, `(1, 1, b, b)` corollary
    intro K _ H b hb a hdist
    exact kstar_4_11bb H b hb hdist
  · -- (1c) `k = 4`, `(1, 1, 1, 1)` corollary
    intro K _ H hdist
    have h1 := kstar_4_11bb H 1 zero_lt_one fun i j hij => by
      rw [hdist i j hij]; fin_cases i <;> fin_cases j <;> norm_num
    norm_num at h1; exact h1
  · -- (2) Infinite-field profiles, `c_asymp`, `β`, concavity, equivariance, and rigidity
    intro k hk
    refine ⟨fun η => 74 / η ^ 4, fun η hη _ => by positivity, ?_⟩
    intro K _ _ H hdist_pos
    refine ⟨polyProf H, polyCAsymp H, polyBeta H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun ℓ t ht => polyProf_tendsto H ℓ ht
    · exact fun ℓ t t' ht ht' heq => polyProf_indep_out H ℓ ht ht' heq
    · exact fun ℓ t t' ht hle => polyProf_mono H ℓ ht hle
    · exact fun ℓ => polyProf_continuousOn H ℓ
    · exact fun ℓ t ht lam hlam => polyProf_hom H ℓ ht hlam
    · exact fun ℓ L hL => polyProf_ge_finite H ℓ L hL
    · exact fun ℓ t ht => polyProf_le_scale_log_sum H ℓ ht
    · exact fun i ℓ hiℓ t ht => polyProf_exp_concaveOn hk H i ℓ hiℓ (hdist_pos i ℓ hiℓ) ht
    · intro i ℓ hiℓ
      have hd := hdist_pos i ℓ hiℓ
      exact ⟨fun t t' ht ht' heq => polyCAsymp_indep hk H i ℓ hiℓ hd ht ht' heq,
        fun t ht => polyCAsymp_symm hk H i ℓ hiℓ hd ht,
        fun t t' ht hle => polyCAsymp_mono hk H i ℓ hiℓ hd ht hle,
        polyCAsymp_continuousOn hk H i ℓ hiℓ hd,
        fun t ht lam hlam => polyCAsymp_hom hk H i ℓ hiℓ hd ht hlam,
        fun t ht => polyCAsymp_tendsto hk H i ℓ hiℓ hd ht,
        fun t ht => polyBeta_bounds_and_upper hk H i ℓ hiℓ hd ht⟩
    · intro σ hσ
      exact ⟨fun ℓ t ht => polyProf_relabel_perm H σ hσ ℓ ht,
        fun i ℓ hiℓ t ht => polyCAsymp_relabel_perm hk H σ hσ i ℓ hiℓ (hdist_pos i ℓ hiℓ) ht⟩
    · intro a ha hdist Hk DkStar u η hη0 hη1 hu_eta
      exact kstar_near_contact_rigidity hk H a ha hdist hη0 hη1 hu_eta
  · -- (3) Explicit `k = 3`, `(0 ↔ 1)`-symmetric `a = (1, 1, 1/R)` bound
    intro K _ _ H R hR a H3 D3Star u hdist hsym hΔ_hi P_prof c_asymp hP_lim hc_lim
    have hR_pos : 0 < R := by linarith
    have ha : ∀ i : Fin 3, 0 < a i := fun i => by fin_cases i <;> simp [a, hR_pos]
    have hd_pos : ∀ i j : Fin 3, i ≠ j → 0 < Price.dist (some H) i j := fun i j hij => by
      rw [hdist i j hij]; exact add_pos (ha i) (ha j)
    have hP_eq : ∀ (ℓ : Fin 3) (t : Fin 3 → ℝ), (∀ j, 0 < t j) → P_prof ℓ t = polyProf H ℓ t :=
      fun ℓ t ht => tendsto_nhds_unique (hP_lim ℓ t ht) (polyProf_tendsto H ℓ ht)
    have hc_eq : ∀ (i ℓ : Fin 3), i ≠ ℓ → ∀ (t : Fin 3 → ℝ), (∀ j, 0 < t j) →
        c_asymp i ℓ t = polyCAsymp H i ℓ t := by
      intro i ℓ hiℓ t ht
      have h1 := hc_lim i ℓ hiℓ t ht
      have h2 := polyCAsymp_tendsto (by omega : 2 < 3) H i ℓ hiℓ (hd_pos i ℓ hiℓ) ht
      have h1' : Tendsto (fun m : ℝ => polyProf H ℓ (Function.update t i m) - Price.dist (some H) i ℓ * Real.log m)
          atTop (𝓝 (c_asymp i ℓ t)) := by
        refine h1.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with m hm
        rw [hP_eq ℓ _ (fun j => by by_cases h : j = i <;> simp [h, hm, ht])]
      exact tendsto_nhds_unique h1' h2
    have hu_pos : ∀ i : Fin 3, 0 < u i := by
      have hH3 : H3 = (R + 2)⁻¹ := by
        have hsum : (∑ i : Fin 3, (a i)⁻¹) = R + 2 := by
          rw [Fin.sum_univ_three]; simp [a]; ring
        dsimp only [H3]; rw [hsum]
      intro i; dsimp only [u]; rw [hH3]
      fin_cases i <;> simp [a]
      · have : 1 - (R + 2)⁻¹ = (R + 1) / (R + 2) := by field_simp [ne_of_gt (by linarith : 0 < R + 2)]; ring
        linarith [show (0 : ℝ) < (R + 1) / (R + 2) by positivity]
      · have : 1 - (R + 2)⁻¹ = (R + 1) / (R + 2) := by field_simp [ne_of_gt (by linarith : 0 < R + 2)]; ring
        linarith [show (0 : ℝ) < (R + 1) / (R + 2) by positivity]
      · have : 1 - (R + 2)⁻¹ * R = 2 / (R + 2) := by field_simp [ne_of_gt (by linarith : 0 < R + 2)]; ring
        linarith [show (0 : ℝ) < 2 / (R + 2) by positivity]
    rw [hc_eq 1 2 (by decide) u hu_pos, hc_eq 0 1 (by decide) u hu_pos]
    exact kstar_explicit_k3_bound H R hR hdist hsym hΔ_hi
