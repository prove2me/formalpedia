-- Prove2me | solution 1 for SimpleOmega94.four_star_diag_concavity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T16:16:52.91061+00:00
-- url     : https://prove2.me/submissions/6583ada8-c161-44ee-abb9-0dcabe130ea7

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Theorems.hex_72.hex_84.Thm_SimpleOmega94_price_basics
import Theorems.hex_b5.hex_01.Thm_SimpleOmega94_kstar_upper_and_rigidity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.ContinuousOn

set_option autoImplicit false

open Filter Topology BigOperators PiTensorProduct TensorProduct
open scoped Classical

noncomputable section

namespace SimpleOmega94.FourStarDiagConcavity

/-! ## Section 0: Accessors for `price_basics`, `coordTensor` / `polyMulKObj` toolkit, and general `polyProfile` -/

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

private lemma pb_eval_sum {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (n : Fin d → ℕ) {m : ℕ} (hm : 0 < m)
    (f : Fin m → PiTensorProduct K (finSpace K n)) (B : ℝ)
    (hsum : (∑ j : Fin m, f j) ≠ 0)
    (hB : ∀ j : Fin m, f j ≠ 0 → P.eval (mkFinObj K n (f j)) ≤ B) :
    P.eval (mkFinObj K n (∑ j : Fin m, f j)) ≤ B + P.scale * Real.log (m : ℝ) :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.2.2.2.2 n hm f B hsum hB

private lemma pb_dist_le_scale {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (i j : Fin d) : P.dist i j ≤ P.scale :=
  (SimpleOmega94.price_basics.2.2.1 K hd P).2.2.2.2.1 i j

private lemma pb_eval_edge {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (i j : Fin d) {q : ℕ} (hq : 0 < q) :
    P.eval (edgeObj K d i j q) = P.dist i j * Real.log (q : ℝ) :=
  (SimpleOmega94.price_basics.2.2.1 K hd P).2.2.2.2.2 i j q hq

private lemma pb_poly_degen {K : Type} [Field K] [Infinite K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → Polynomial K)
    (X : MME.TensorObj K d) (hX : X.t ≠ 0)
    (h0 : (coordTensor K n (fun idx => (c idx).eval 0)).t ≠ 0)
    (hε : ∀ ε : K, ε ≠ 0 →
      MME.TensorObj.Restrict (coordTensor K n (fun idx => (c idx).eval ε)) X) :
    P.eval (coordTensor K n (fun idx => (c idx).eval 0)) ≤ P.eval X :=
  SimpleOmega94.price_basics.2.2.2.2.2.2.1 K hd P n c X hX h0 hε

/-! ### Coordinate tensor helpers -/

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

private lemma mkFinObj_eq_of_t_eq {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    {t₁ t₂ : PiTensorProduct K (finSpace K n)} (h : t₁ = t₂) :
    mkFinObj K n t₁ = mkFinObj K n t₂ := by rw [h]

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
    rw [h1, h2, h3, ← Module.Basis.tensorProduct_apply (b₁ s) (b₂ s) i j]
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
    congr 1; dsimp only [eAll, c₁₂]; congr 1 <;> (congr 1; funext s; simp)
  exact iso_of_linearEquivs (X := MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
    (Y := coordTensor K (fun s => n₁ s * n₂ s) c₁₂) e_lin hfwd

private def finFunEquiv (m r : ℕ) : (Fin r → Fin m) ≃ Fin (m ^ r) :=
  Fintype.equivFinOfCardEq (by simp)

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
          ext i; have hi : i = ⟨0, by simp⟩ := Fin.ext (by change i.1 = 0; have := i.2; simp at this; omega)
          rw [hi] }
    refine iso_of_linearEquivs (X := MME.TensorObj.oneObj)
      (Y := coordTensor K (fun s => n s ^ 0) (fun _ => (1 : K))) e0 ?_
    change PiTensorProduct.map (R := K) (s := fun _ : Fin d => K) (t := finSpace K (fun s => n s ^ 0))
      (fun s => (e0 s).toLinearMap) (tprod K (fun _ : Fin d => (1 : K))) =
      (coordTensor K (fun s => n s ^ 0) (fun _ => (1 : K))).t
    rw [PiTensorProduct.map_tprod]
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod]
    exact Finset.prod_eq_one fun _ _ => rfl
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
            (finProdFinEquiv.symm (idx s)).2 := by simp [eS, snocEquiv]
      rw [h1, Fin.snoc_castSucc]
    · congr 1; funext s
      have h1 : (finFunEquiv (n s) (r + 1)).symm (eS s (idx s)) =
          Fin.snoc ((finFunEquiv (n s) r).symm (finProdFinEquiv.symm (idx s)).1)
            (finProdFinEquiv.symm (idx s)).2 := by simp [eS, snocEquiv]
      rw [h1, Fin.snoc_last]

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
    rw [map_sum, map_sum]; dsimp only [c]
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
  unfold edgeObj; rw [dif_neg hij]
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
  rw [map_sum, map_sum]; dsimp only [c]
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
          apply Fin.ext; change (idx s).1 = 0; have h : (idx s).1 < 1 := by simpa [hs] using (idx s).2
          omega
        rw [h0, Pi.single_eq_same]
    · intro k _ hk
      simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [dif_pos (Or.inl rfl)]
      have hne : idx i ≠ ⟨k.1, by simp⟩ := fun h => hk (Fin.ext (congrArg Fin.val h).symm)
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg heq]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
    by_cases hki : (idx i).1 = k.1
    · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [dif_pos (Or.inr rfl)]
      have hne : idx j ≠ ⟨k.1, by simp⟩ := fun h => heq (hki.trans (congrArg Fin.val h).symm)
      simp [Pi.single_eq_of_ne hne]
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [dif_pos (Or.inl rfl)]
      have hne : idx i ≠ ⟨k.1, by simp⟩ := fun h => hki (congrArg Fin.val h)
      simp [Pi.single_eq_of_ne hne]

private lemma edgeObj_ne_zero {K : Type} [Field K] {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {q : ℕ} (hq : 0 < q) : (edgeObj K d i j q).t ≠ 0 := by
  rw [edgeObj_eq_coordTensor hij q, coordTensor_t_ne_zero_iff]
  exact ⟨fun s => ⟨0, by split_ifs <;> omega⟩, by simp⟩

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
  rw [map_sum, map_sum]; dsimp only [c]
  let deg0 : (j : { j : Fin k // j ≠ out }) → Fin (L j.1) := fun j =>
    ⟨(idx j.1).1, by have h := (idx j.1).2; simp only [if_neg j.2] at h; exact h⟩
  have hsum_deg0 : (∑ j : { j : Fin k // j ≠ out }, (deg0 j).1) =
      ∑ j ∈ Finset.univ.erase out, (idx j).1 :=
    (Finset.sum_subtype (Finset.univ.erase out) (fun j => by simp) (fun j => (idx j).1)).symm
  have hsum_lt : (∑ j : { j : Fin k // j ≠ out }, (deg0 j).1) < dims out := by
    rw [hsum_deg0]; simp only [dims, ↓reduceIte, outDim]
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
      rw [dif_neg (Finset.ne_of_mem_erase hs)]; exact Pi.single_eq_same _ _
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
        simp only [if_neg hj₀]; exact (degs ⟨j₀, hj₀⟩).2⟩ :=
      fun h => hjne (Fin.ext (congrArg Fin.val h).symm)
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
  exact ⟨fun s => ⟨0, by by_cases hs : s = out <;> simp [hs, hout_pos, hL]⟩, by simp⟩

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
    dsimp only [d₁, d₂]; split_ifs with hs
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

private lemma polyMulKObj_congr_iso {K : Type} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (out : Fin k) {L₁ L₂ : Fin k → ℕ}
    (hL₁ : ∀ j : Fin k, j ≠ out → 0 < L₁ j)
    (heq : ∀ j : Fin k, j ≠ out → L₁ j = L₂ j) :
    MME.TensorObj.Isomorphic (polyMulKObj K out L₁) (polyMulKObj K out L₂) :=
  ⟨polyMulKObj_mono hk out hL₁ fun j hj => (heq j hj).le,
   polyMulKObj_mono hk out (fun j hj => by rw [← heq j hj]; exact hL₁ j hj) fun j hj => (heq j hj).ge⟩

/-! ## Section 2: Lemma 4.3 (Diagonal concavity of `c_{01}` and `c_{23}`) -/

private def diagSrcDims (L₁ L₂ L₃ : ℕ) : Fin 4 → ℕ :=
  ![L₁ + L₂ + L₃, L₁, L₂ * 2, L₃ * 2]

private def diagSrcC (K : Type) [Field K] (L₁ L₂ L₃ : ℕ)
    (idx : ∀ s : Fin 4, Fin (diagSrcDims L₁ L₂ L₃ s)) : K :=
  if (idx 0).1 = (idx 1).1 + (finProdFinEquiv.symm (idx 2)).1.1 + (finProdFinEquiv.symm (idx 3)).1.1 ∧
     (finProdFinEquiv.symm (idx 2)).2 = (finProdFinEquiv.symm (idx 3)).2 then 1 else 0

private def diagTgtDims (L₁ L₂ L₃ r : ℕ) : Fin 4 → ℕ :=
  ![L₁ + L₂ + L₃, L₁, (L₂ - r) + (L₂ + r), (L₃ - r) + (L₃ + r)]

private def diagCA (K : Type) [Field K] (L₁ L₂ L₃ r : ℕ)
    (idx : ∀ s : Fin 4, Fin (diagTgtDims L₁ L₂ L₃ r s)) : K :=
  if (idx 2).1 < L₂ - r ∧ L₃ - r ≤ (idx 3).1 then
    if (idx 0).1 = (idx 1).1 + (idx 2).1 + ((idx 3).1 - (L₃ - r)) then 1 else 0
  else 0

private def diagCB (K : Type) [Field K] (L₁ L₂ L₃ r : ℕ)
    (idx : ∀ s : Fin 4, Fin (diagTgtDims L₁ L₂ L₃ r s)) : K :=
  if L₂ - r ≤ (idx 2).1 ∧ (idx 3).1 < L₃ - r then
    if (idx 0).1 = (idx 1).1 + ((idx 2).1 - (L₂ - r)) + (idx 3).1 then 1 else 0
  else 0

private def diagU1 (K : Type) [Field K] (L₂ r : ℕ) (p : ℕ) (d : Fin L₂) (ch : Fin 2) : K :=
  if p < r then (if ch = 1 ∧ d.1 = p then 1 else 0)
  else (if ch = 0 ∧ d.1 = p - r then 1 else 0)

private def diagV1 (K : Type) [Field K] (L₃ r : ℕ) (q : ℕ) (e : Fin L₃) (ch : Fin 2) : K :=
  if q < r then (if ch = 0 ∧ e.1 = q then 1 else 0)
  else (if ch = 1 ∧ e.1 = q - r then -1 else 0)

private def diagDeg1 (K : Type) [Field K] (L₁ L₂ L₃ r : ℕ)
    (idx : ∀ s : Fin 4, Fin (diagTgtDims L₁ L₂ L₃ r s)) : K :=
  if L₂ - r ≤ (idx 2).1 ∧ L₃ - r ≤ (idx 3).1 then
    let p := (idx 2).1 - (L₂ - r)
    let q := (idx 3).1 - (L₃ - r)
    ∑ u : Fin (L₂ * 2), ∑ v : Fin (L₃ * 2),
      (if (idx 0).1 = (idx 1).1 + (finProdFinEquiv.symm u).1.1 + (finProdFinEquiv.symm v).1.1 ∧
          (finProdFinEquiv.symm u).2 = (finProdFinEquiv.symm v).2 then (1 : K) else 0) *
      diagU1 K L₂ r p (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 *
      diagV1 K L₃ r q (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2
  else 0

private def diagCPoly (K : Type) [Field K] (L₁ L₂ L₃ r : ℕ)
    (idx : ∀ s : Fin 4, Fin (diagTgtDims L₁ L₂ L₃ r s)) : Polynomial K :=
  Polynomial.C (diagCA K L₁ L₂ L₃ r idx + diagCB K L₁ L₂ L₃ r idx) +
    Polynomial.C (diagDeg1 K L₁ L₂ L₃ r idx) * Polynomial.X

private lemma diag_concavity_src_iso {K : Type} [Field K] {L₁ L₂ L₃ : ℕ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 0 < L₂) (hL₃ : 0 < L₃) :
    MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (polyMulKObj K 0 ![1, L₁, L₂, L₃]) (edgeObj K 4 2 3 2))
      (coordTensor K (diagSrcDims L₁ L₂ L₃) (diagSrcC K L₁ L₂ L₃)) := by
  have hL_pos : ∀ j : Fin 4, j ≠ 0 → 0 < (![1, L₁, L₂, L₃] : Fin 4 → ℕ) j := fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · exact hL₁
    · exact hL₂
    · exact hL₃
  have hsum_L : ∑ j ∈ Finset.univ.erase (0 : Fin 4), (![1, L₁, L₂, L₃] : Fin 4 → ℕ) j = L₁ + L₂ + L₃ := by
    have : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    rw [this]; simp; omega
  rw [polyMulKObj_eq_coordTensor (by omega) 0 ![1, L₁, L₂, L₃] hL_pos,
    edgeObj_eq_coordTensor (by decide : (2 : Fin 4) ≠ 3) 2]
  refine (coordTensor_kron_iso _ _).trans ?_
  have hd_eq : ∀ s : Fin 4,
      (if s = 0 then ∑ j ∈ Finset.univ.erase (0 : Fin 4), (![1, L₁, L₂, L₃] : Fin 4 → ℕ) j
        else (![1, L₁, L₂, L₃] : Fin 4 → ℕ) s) * (if s = 2 ∨ s = 3 then 2 else 1) = diagSrcDims L₁ L₂ L₃ s := by
    intro s; fin_cases s <;> simp [diagSrcDims, hsum_L]
  refine coordTensor_iso_of_equiv (fun s => finCongr (hd_eq s)) _ _ fun idx => ?_
  have hsum_er : (∑ j ∈ Finset.univ.erase (0 : Fin 4), (finProdFinEquiv.symm (idx j)).1.1) =
      (finProdFinEquiv.symm (idx 1)).1.1 + (finProdFinEquiv.symm (idx 2)).1.1 +
      (finProdFinEquiv.symm (idx 3)).1.1 := by
    rw [Finset.sum_congr (by decide : Finset.univ.erase (0 : Fin 4) = {1, 2, 3}) (fun _ _ => rfl)]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, add_assoc]
  have hmul1 : ∀ (a : ℕ) (x : Fin (a * 1)), (finProdFinEquiv.symm x : Fin a × Fin 1).1.1 = x.1 := by
    intro a x
    have hx : x = finProdFinEquiv (⟨x.1, by have := x.2; omega⟩, ⟨0, Nat.one_pos⟩) := by
      apply Fin.ext; simp [finProdFinEquiv]
    conv_lhs => rw [hx]; rw [Equiv.symm_apply_apply]
  have h0_val : (finProdFinEquiv.symm (idx 0)).1.1 = (finCongr (hd_eq 0) (idx 0)).1 :=
    hmul1 (∑ j ∈ Finset.univ.erase (0 : Fin 4), (![1, L₁, L₂, L₃] : Fin 4 → ℕ) j) (idx 0)
  have h1_val : (finProdFinEquiv.symm (idx 1)).1.1 = (finCongr (hd_eq 1) (idx 1)).1 := hmul1 L₁ (idx 1)
  have h2_fst : (finProdFinEquiv.symm (idx 2)).1.1 = (finProdFinEquiv.symm (finCongr (hd_eq 2) (idx 2))).1.1 := rfl
  have h2_snd : (finProdFinEquiv.symm (idx 2)).2.1 = (finProdFinEquiv.symm (finCongr (hd_eq 2) (idx 2))).2.1 := rfl
  have h3_fst : (finProdFinEquiv.symm (idx 3)).1.1 = (finProdFinEquiv.symm (finCongr (hd_eq 3) (idx 3))).1.1 := rfl
  have h3_snd : (finProdFinEquiv.symm (idx 3)).2.1 = (finProdFinEquiv.symm (finCongr (hd_eq 3) (idx 3))).2.1 := rfl
  dsimp only [diagSrcC]
  rw [hsum_er, h0_val, h1_val, h2_fst, h3_fst, h2_snd, h3_snd]
  by_cases hc1 : (finCongr (hd_eq 0) (idx 0)).1 =
      (finCongr (hd_eq 1) (idx 1)).1 +
      (finProdFinEquiv.symm (finCongr (hd_eq 2) (idx 2))).1.1 +
      (finProdFinEquiv.symm (finCongr (hd_eq 3) (idx 3))).1.1
  · by_cases hc2 : (finProdFinEquiv.symm (finCongr (hd_eq 2) (idx 2))).2 =
        (finProdFinEquiv.symm (finCongr (hd_eq 3) (idx 3))).2
    · rw [if_pos hc1, if_pos (congrArg Fin.val hc2), if_pos ⟨hc1, hc2⟩, mul_one]
    · have hne2 : (finProdFinEquiv.symm (finCongr (hd_eq 2) (idx 2))).2.1 ≠
          (finProdFinEquiv.symm (finCongr (hd_eq 3) (idx 3))).2.1 := fun h => hc2 (Fin.ext h)
      rw [if_pos hc1, if_neg hne2, if_neg (fun h => hc2 h.2), mul_zero]
  · rw [if_neg hc1, zero_mul, if_neg (fun h => hc1 h.1)]

private lemma diag_concavity_degen_restrict {K : Type} [Field K]
    {L₁ L₂ L₃ r : ℕ} (hr₂ : r < L₂) (hr₃ : r < L₃) {ε : K} (hε : ε ≠ 0) :
    MME.TensorObj.Restrict
      (coordTensor K (diagTgtDims L₁ L₂ L₃ r) (fun idx => (diagCPoly K L₁ L₂ L₃ r idx).eval ε))
      (coordTensor K (diagSrcDims L₁ L₂ L₃) (diagSrcC K L₁ L₂ L₃)) := by
  rw [coordTensor_restrict_iff]
  let M2 : Fin (diagTgtDims L₁ L₂ L₃ r 2) → Fin (diagSrcDims L₁ L₂ L₃ 2) → K := fun i' u =>
    let d := (finProdFinEquiv.symm u).1
    let ch := (finProdFinEquiv.symm u).2
    if i'.1 < L₂ - r then
      (if ch = 0 ∧ d.1 = i'.1 then 1 else 0) + (if ch = 1 ∧ d.1 = i'.1 + r then -1 else 0)
    else ε * diagU1 K L₂ r (i'.1 - (L₂ - r)) d ch
  let M3 : Fin (diagTgtDims L₁ L₂ L₃ r 3) → Fin (diagSrcDims L₁ L₂ L₃ 3) → K := fun j' v =>
    let e := (finProdFinEquiv.symm v).1
    let ch := (finProdFinEquiv.symm v).2
    if j'.1 < L₃ - r then
      (if ch = 0 ∧ e.1 = j'.1 + r then 1 else 0) + (if ch = 1 ∧ e.1 = j'.1 then 1 else 0)
    else ε * diagV1 K L₃ r (j'.1 - (L₃ - r)) e ch
  let M : ∀ s : Fin 4, Fin (diagTgtDims L₁ L₂ L₃ r s) → Fin (diagSrcDims L₁ L₂ L₃ s) → K := fun s =>
    match s with
    | ⟨0, _⟩ => fun w' w => if w'.1 = w.1 then ε⁻¹ else 0
    | ⟨1, _⟩ => fun k' k => if k'.1 = k.1 then 1 else 0
    | ⟨2, _⟩ => M2
    | ⟨3, _⟩ => M3
  refine ⟨M, fun idx => ?_⟩
  have hsum_collapse :
      (∑ idx₂ : ∀ s : Fin 4, Fin (diagSrcDims L₁ L₂ L₃ s),
        diagSrcC K L₁ L₂ L₃ idx₂ * ∏ s : Fin 4, M s (idx s) (idx₂ s)) =
      ε⁻¹ * ∑ u : Fin (L₂ * 2), ∑ v : Fin (L₃ * 2),
        (if (idx 0).1 = (idx 1).1 + (finProdFinEquiv.symm u).1.1 + (finProdFinEquiv.symm v).1.1 ∧
            (finProdFinEquiv.symm u).2 = (finProdFinEquiv.symm v).2 then (1 : K) else 0) *
        M2 (idx 2) u * M3 (idx 3) v := by
    let e4 : (Fin (L₁ + L₂ + L₃) × Fin L₁ × Fin (L₂ * 2) × Fin (L₃ * 2)) ≃
        (∀ s : Fin 4, Fin (diagSrcDims L₁ L₂ L₃ s)) :=
      { toFun := fun ⟨w, k, u, v⟩ s => match s with
          | ⟨0, _⟩ => w | ⟨1, _⟩ => k | ⟨2, _⟩ => u | ⟨3, _⟩ => v
        invFun := fun f => (f 0, f 1, f 2, f 3)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun f => by funext s; fin_cases s <;> rfl }
    rw [← Equiv.sum_comp e4]
    simp only [Fintype.sum_prod_type, Fin.prod_univ_four, e4, Equiv.coe_fn_mk, M, diagSrcC]
    rw [Finset.sum_eq_single (⟨(idx 0).1, (idx 0).2⟩ : Fin (L₁ + L₂ + L₃))]
    · rw [Finset.sum_eq_single (⟨(idx 1).1, (idx 1).2⟩ : Fin L₁)]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
        simp only [↓reduceIte, mul_one]; ring
      · intro k _ hk
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        have hne : (idx 1).1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro w _ hw
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      have hne : (idx 0).1 ≠ w.1 := fun h => hw (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_collapse]
  simp only [diagCPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hsplit_uv : ∀ f : Fin L₂ × Fin 2 → Fin L₃ × Fin 2 → K,
      (∑ u : Fin (L₂ * 2), ∑ v : Fin (L₃ * 2), f (finProdFinEquiv.symm u) (finProdFinEquiv.symm v)) =
      ∑ d : Fin L₂, ∑ ch : Fin 2, ∑ e : Fin L₃, ∑ ch' : Fin 2, f (d, ch) (e, ch') := by
    intro f
    rw [Equiv.sum_comp finProdFinEquiv.symm (fun p => ∑ v, f p (finProdFinEquiv.symm v))]
    have hinner : ∀ p : Fin L₂ × Fin 2,
        (∑ v : Fin (L₃ * 2), f p (finProdFinEquiv.symm v)) =
        ∑ e : Fin L₃, ∑ ch' : Fin 2, f p (e, ch') := fun p => by
      rw [Equiv.sum_comp finProdFinEquiv.symm (fun q => f p q), Fintype.sum_prod_type]
    simp_rw [hinner, Fintype.sum_prod_type]
  by_cases h2 : (idx 2).1 < L₂ - r
  · by_cases h3 : (idx 3).1 < L₃ - r
    · -- Block 1: `U₀ × V₀`
      have hA : diagCA K L₁ L₂ L₃ r idx = 0 := by dsimp only [diagCA]; rw [if_neg (by omega)]
      have hB : diagCB K L₁ L₂ L₃ r idx = 0 := by dsimp only [diagCB]; rw [if_neg (by omega)]
      have hD : diagDeg1 K L₁ L₂ L₃ r idx = 0 := by dsimp only [diagDeg1]; rw [if_neg (by omega)]
      rw [hA, hB, hD, add_zero, zero_mul, add_zero]
      symm; refine mul_eq_zero_of_right _ ?_
      have hbody : ∀ u v,
          (if (idx 0).1 = (idx 1).1 + (finProdFinEquiv.symm u).1.1 + (finProdFinEquiv.symm v).1.1 ∧
              (finProdFinEquiv.symm u).2 = (finProdFinEquiv.symm v).2 then (1 : K) else 0) *
            M2 (idx 2) u * M3 (idx 3) v =
          (if (idx 0).1 = (idx 1).1 + (finProdFinEquiv.symm u).1.1 + (finProdFinEquiv.symm v).1.1 ∧
              (finProdFinEquiv.symm u).2 = (finProdFinEquiv.symm v).2 then (1 : K) else 0) *
            ((if (finProdFinEquiv.symm u).2 = 0 ∧ (finProdFinEquiv.symm u).1.1 = (idx 2).1 then 1 else 0) +
              (if (finProdFinEquiv.symm u).2 = 1 ∧ (finProdFinEquiv.symm u).1.1 = (idx 2).1 + r then -1 else 0)) *
            ((if (finProdFinEquiv.symm v).2 = 0 ∧ (finProdFinEquiv.symm v).1.1 = (idx 3).1 + r then 1 else 0) +
              (if (finProdFinEquiv.symm v).2 = 1 ∧ (finProdFinEquiv.symm v).1.1 = (idx 3).1 then 1 else 0)) := by
        intro u v; simp only [M2, M3, if_pos h2, if_pos h3]
      simp_rw [hbody]
      rw [hsplit_uv (fun p q =>
        (if (idx 0).1 = (idx 1).1 + p.1.1 + q.1.1 ∧ p.2 = q.2 then (1 : K) else 0) *
        ((if p.2 = 0 ∧ p.1.1 = (idx 2).1 then 1 else 0) + (if p.2 = 1 ∧ p.1.1 = (idx 2).1 + r then -1 else 0)) *
        ((if q.2 = 0 ∧ q.1.1 = (idx 3).1 + r then 1 else 0) + (if q.2 = 1 ∧ q.1.1 = (idx 3).1 then 1 else 0)))]
      simp_rw [Fin.sum_univ_two]
      simp only [Fin.isValue, zero_ne_one, one_ne_zero, false_and, true_and, and_true, and_false,
        ↓reduceIte, zero_mul, add_zero, zero_add]
      rw [Finset.sum_add_distrib]
      have hs0 : (∑ d : Fin L₂, ∑ e : Fin L₃,
          (if (idx 0).1 = (idx 1).1 + d.1 + e.1 then (1 : K) else 0) *
          (if d.1 = (idx 2).1 then 1 else 0) * (if e.1 = (idx 3).1 + r then 1 else 0)) =
          if (idx 0).1 = (idx 1).1 + (idx 2).1 + ((idx 3).1 + r) then 1 else 0 := by
        rw [Finset.sum_eq_single (⟨(idx 2).1, by omega⟩ : Fin L₂)]
        · rw [Finset.sum_eq_single (⟨(idx 3).1 + r, by omega⟩ : Fin L₃)]
          · simp
          · intro e _ he; have : e.1 ≠ (idx 3).1 + r := fun h => he (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro d _ hd
          refine Finset.sum_eq_zero fun e _ => ?_
          have : d.1 ≠ (idx 2).1 := fun h => hd (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs1 : (∑ d : Fin L₂, ∑ e : Fin L₃,
          (if (idx 0).1 = (idx 1).1 + d.1 + e.1 then (1 : K) else 0) *
          (if d.1 = (idx 2).1 + r then (-1 : K) else 0) * (if e.1 = (idx 3).1 then 1 else 0)) =
          -(if (idx 0).1 = (idx 1).1 + (idx 2).1 + ((idx 3).1 + r) then 1 else 0) := by
        rw [Finset.sum_eq_single (⟨(idx 2).1 + r, by omega⟩ : Fin L₂)]
        · rw [Finset.sum_eq_single (⟨(idx 3).1, by omega⟩ : Fin L₃)]
          · simp only [↓reduceIte, mul_one, mul_neg, neg_inj]; exact if_congr (by omega) rfl rfl
          · intro e _ he; have : e.1 ≠ (idx 3).1 := fun h => he (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro d _ hd
          refine Finset.sum_eq_zero fun e _ => ?_
          have : d.1 ≠ (idx 2).1 + r := fun h => hd (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs0, hs1, add_neg_cancel]
    · -- Block 2: `U₀ × V₁`
      have h3ge : L₃ - r ≤ (idx 3).1 := by omega
      set q := (idx 3).1 - (L₃ - r)
      have hq_lt : q < L₃ + r := by have := (idx 3).2; simp [diagTgtDims] at this; omega
      have hA : diagCA K L₁ L₂ L₃ r idx = if (idx 0).1 = (idx 1).1 + (idx 2).1 + q then 1 else 0 := by
        dsimp only [diagCA]; rw [if_pos ⟨h2, h3ge⟩]
      have hB : diagCB K L₁ L₂ L₃ r idx = 0 := by dsimp only [diagCB]; rw [if_neg (by omega)]
      have hD : diagDeg1 K L₁ L₂ L₃ r idx = 0 := by dsimp only [diagDeg1]; rw [if_neg (by omega)]
      rw [hA, hB, hD, add_zero, zero_mul, add_zero]
      have hbody : ∀ u v,
          (if (idx 0).1 = (idx 1).1 + (finProdFinEquiv.symm u).1.1 + (finProdFinEquiv.symm v).1.1 ∧
              (finProdFinEquiv.symm u).2 = (finProdFinEquiv.symm v).2 then (1 : K) else 0) *
            M2 (idx 2) u * M3 (idx 3) v =
          ε * ((if (idx 0).1 = (idx 1).1 + (finProdFinEquiv.symm u).1.1 + (finProdFinEquiv.symm v).1.1 ∧
              (finProdFinEquiv.symm u).2 = (finProdFinEquiv.symm v).2 then (1 : K) else 0) *
            ((if (finProdFinEquiv.symm u).2 = 0 ∧ (finProdFinEquiv.symm u).1.1 = (idx 2).1 then 1 else 0) +
              (if (finProdFinEquiv.symm u).2 = 1 ∧ (finProdFinEquiv.symm u).1.1 = (idx 2).1 + r then -1 else 0)) *
            diagV1 K L₃ r q (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2) := by
        intro u v; simp only [M2, M3, if_pos h2, if_neg h3, q]; ring
      simp_rw [hbody, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hε, one_mul]
      rw [hsplit_uv (fun p₁ p₂ =>
        (if (idx 0).1 = (idx 1).1 + p₁.1.1 + p₂.1.1 ∧ p₁.2 = p₂.2 then (1 : K) else 0) *
        ((if p₁.2 = 0 ∧ p₁.1.1 = (idx 2).1 then 1 else 0) + (if p₁.2 = 1 ∧ p₁.1.1 = (idx 2).1 + r then -1 else 0)) *
        diagV1 K L₃ r q p₂.1 p₂.2)]
      simp_rw [Fin.sum_univ_two]
      by_cases hqr : q < r
      · simp only [diagV1, if_pos hqr, Fin.isValue, zero_ne_one, one_ne_zero, false_and, true_and,
          and_true, and_false, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
        symm
        rw [Finset.sum_eq_single (⟨(idx 2).1, by omega⟩ : Fin L₂)]
        · rw [Finset.sum_eq_single (⟨q, by omega⟩ : Fin L₃)]
          · simp
          · intro e _ he; have : e.1 ≠ q := fun h => he (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro d _ hd
          refine Finset.sum_eq_zero fun e _ => ?_
          have : d.1 ≠ (idx 2).1 := fun h => hd (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [diagV1, if_neg hqr, Fin.isValue, zero_ne_one, one_ne_zero, false_and, true_and,
          and_true, and_false, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
        symm
        rw [Finset.sum_eq_single (⟨(idx 2).1 + r, by omega⟩ : Fin L₂)]
        · rw [Finset.sum_eq_single (⟨q - r, by omega⟩ : Fin L₃)]
          · simp only [↓reduceIte, mul_neg, mul_one, neg_neg]
            exact if_congr (by omega) rfl rfl
          · intro e _ he; have : e.1 ≠ q - r := fun h => he (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro d _ hd
          refine Finset.sum_eq_zero fun e _ => ?_
          have : d.1 ≠ (idx 2).1 + r := fun h => hd (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases h3 : (idx 3).1 < L₃ - r
    · -- Block 3: `U₁ × V₀`
      have h2ge : L₂ - r ≤ (idx 2).1 := by omega
      set p := (idx 2).1 - (L₂ - r)
      have hp_lt : p < L₂ + r := by have := (idx 2).2; simp [diagTgtDims] at this; omega
      have hA : diagCA K L₁ L₂ L₃ r idx = 0 := by dsimp only [diagCA]; rw [if_neg (by omega)]
      have hB : diagCB K L₁ L₂ L₃ r idx = if (idx 0).1 = (idx 1).1 + p + (idx 3).1 then 1 else 0 := by
        dsimp only [diagCB]; rw [if_pos ⟨h2ge, h3⟩]
      have hD : diagDeg1 K L₁ L₂ L₃ r idx = 0 := by dsimp only [diagDeg1]; rw [if_neg (by omega)]
      rw [hA, hB, hD, zero_add, zero_mul, add_zero]
      have hbody : ∀ u v,
          (if (idx 0).1 = (idx 1).1 + (finProdFinEquiv.symm u).1.1 + (finProdFinEquiv.symm v).1.1 ∧
              (finProdFinEquiv.symm u).2 = (finProdFinEquiv.symm v).2 then (1 : K) else 0) *
            M2 (idx 2) u * M3 (idx 3) v =
          ε * ((if (idx 0).1 = (idx 1).1 + (finProdFinEquiv.symm u).1.1 + (finProdFinEquiv.symm v).1.1 ∧
              (finProdFinEquiv.symm u).2 = (finProdFinEquiv.symm v).2 then (1 : K) else 0) *
            diagU1 K L₂ r p (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 *
            ((if (finProdFinEquiv.symm v).2 = 0 ∧ (finProdFinEquiv.symm v).1.1 = (idx 3).1 + r then 1 else 0) +
              (if (finProdFinEquiv.symm v).2 = 1 ∧ (finProdFinEquiv.symm v).1.1 = (idx 3).1 then 1 else 0))) := by
        intro u v; simp only [M2, M3, if_neg h2, if_pos h3, p]; ring
      simp_rw [hbody, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hε, one_mul]
      rw [hsplit_uv (fun p₁ p₂ =>
        (if (idx 0).1 = (idx 1).1 + p₁.1.1 + p₂.1.1 ∧ p₁.2 = p₂.2 then (1 : K) else 0) *
        diagU1 K L₂ r p p₁.1 p₁.2 *
        ((if p₂.2 = 0 ∧ p₂.1.1 = (idx 3).1 + r then 1 else 0) + (if p₂.2 = 1 ∧ p₂.1.1 = (idx 3).1 then 1 else 0)))]
      simp_rw [Fin.sum_univ_two]
      by_cases hpr : p < r
      · simp only [diagU1, if_pos hpr, Fin.isValue, zero_ne_one, one_ne_zero, false_and, true_and,
          and_true, and_false, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
        symm
        rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin L₂)]
        · rw [Finset.sum_eq_single (⟨(idx 3).1, by omega⟩ : Fin L₃)]
          · simp
          · intro e _ he; have : e.1 ≠ (idx 3).1 := fun h => he (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro d _ hd
          refine Finset.sum_eq_zero fun e _ => ?_
          have : d.1 ≠ p := fun h => hd (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [diagU1, if_neg hpr, Fin.isValue, zero_ne_one, one_ne_zero, false_and, true_and,
          and_true, and_false, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
        symm
        rw [Finset.sum_eq_single (⟨p - r, by omega⟩ : Fin L₂)]
        · rw [Finset.sum_eq_single (⟨(idx 3).1 + r, by omega⟩ : Fin L₃)]
          · simp only [↓reduceIte, mul_one]; exact if_congr (by omega) rfl rfl
          · intro e _ he; have : e.1 ≠ (idx 3).1 + r := fun h => he (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro d _ hd
          refine Finset.sum_eq_zero fun e _ => ?_
          have : d.1 ≠ p - r := fun h => hd (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
    · -- Block 4: `U₁ × V₁`
      have h2ge : L₂ - r ≤ (idx 2).1 := by omega
      have h3ge : L₃ - r ≤ (idx 3).1 := by omega
      have hA : diagCA K L₁ L₂ L₃ r idx = 0 := by dsimp only [diagCA]; rw [if_neg (by omega)]
      have hB : diagCB K L₁ L₂ L₃ r idx = 0 := by dsimp only [diagCB]; rw [if_neg (by omega)]
      rw [hA, hB, add_zero, zero_add]
      dsimp only [diagDeg1]; rw [if_pos ⟨h2ge, h3ge⟩]
      have hbody : ∀ u v,
          (if (idx 0).1 = (idx 1).1 + (finProdFinEquiv.symm u).1.1 + (finProdFinEquiv.symm v).1.1 ∧
              (finProdFinEquiv.symm u).2 = (finProdFinEquiv.symm v).2 then (1 : K) else 0) *
            M2 (idx 2) u * M3 (idx 3) v =
          (ε * ε) * ((if (idx 0).1 = (idx 1).1 + (finProdFinEquiv.symm u).1.1 + (finProdFinEquiv.symm v).1.1 ∧
              (finProdFinEquiv.symm u).2 = (finProdFinEquiv.symm v).2 then (1 : K) else 0) *
            diagU1 K L₂ r ((idx 2).1 - (L₂ - r)) (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 *
            diagV1 K L₃ r ((idx 3).1 - (L₃ - r)) (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2) := by
        intro u v; simp only [M2, M3, if_neg h2, if_neg h3]; ring
      simp_rw [hbody, ← Finset.mul_sum]
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hε, one_mul, mul_comm]

private lemma diag_concavity_restr_AB {K : Type} [Field K]
    {L₁ L₂ L₃ r : ℕ} (hL₁ : 1 ≤ L₁) (hr₂ : r < L₂) (hr₃ : r < L₃) :
    MME.TensorObj.Restrict (polyMulKObj K 0 ![1, L₁, L₂ - r, L₃ + r])
      (coordTensor K (diagTgtDims L₁ L₂ L₃ r) (diagCA K L₁ L₂ L₃ r)) ∧
    MME.TensorObj.Restrict (polyMulKObj K 0 ![1, L₁, L₂ + r, L₃ - r])
      (coordTensor K (diagTgtDims L₁ L₂ L₃ r) (diagCB K L₁ L₂ L₃ r)) := by
  have hLA_pos : ∀ j : Fin 4, j ≠ 0 → 0 < (![1, L₁, L₂ - r, L₃ + r] : Fin 4 → ℕ) j := fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · simp; omega
    · simp; omega
    · simp; omega
  have hLB_pos : ∀ j : Fin 4, j ≠ 0 → 0 < (![1, L₁, L₂ + r, L₃ - r] : Fin 4 → ℕ) j := fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · simp; omega
    · simp; omega
    · simp; omega
  have hsum_LA : ∑ j ∈ Finset.univ.erase (0 : Fin 4), (![1, L₁, L₂ - r, L₃ + r] : Fin 4 → ℕ) j = L₁ + L₂ + L₃ := by
    have : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    rw [this]; simp; omega
  have hsum_LB : ∑ j ∈ Finset.univ.erase (0 : Fin 4), (![1, L₁, L₂ + r, L₃ - r] : Fin 4 → ℕ) j = L₁ + L₂ + L₃ := by
    have : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    rw [this]; simp; omega
  constructor
  · rw [polyMulKObj_eq_coordTensor (by omega) 0 ![1, L₁, L₂ - r, L₃ + r] hLA_pos, coordTensor_restrict_iff]
    let dA : Fin 4 → ℕ := fun s => if s = 0 then ∑ j ∈ Finset.univ.erase (0 : Fin 4), (![1, L₁, L₂ - r, L₃ + r] : Fin 4 → ℕ) j else (![1, L₁, L₂ - r, L₃ + r] : Fin 4 → ℕ) s
    let MA : ∀ s : Fin 4, Fin (dA s) → Fin (diagTgtDims L₁ L₂ L₃ r s) → K := fun s => match s with
      | ⟨0, _⟩ => fun i j => if i.1 = j.1 then 1 else 0
      | ⟨1, _⟩ => fun i j => if i.1 = j.1 then 1 else 0
      | ⟨2, _⟩ => fun i j => if i.1 = j.1 then 1 else 0
      | ⟨3, _⟩ => fun i j => if i.1 + (L₃ - r) = j.1 then 1 else 0
    refine ⟨MA, fun idx₁ => ?_⟩
    let idx₂₀ : ∀ s : Fin 4, Fin (diagTgtDims L₁ L₂ L₃ r s) := fun s => match s with
      | ⟨0, _⟩ => ⟨(idx₁ 0).1, by have := (idx₁ 0).2; simp [hsum_LA] at this; simp [diagTgtDims]; exact this⟩
      | ⟨1, _⟩ => ⟨(idx₁ 1).1, by have := (idx₁ 1).2; simpa [diagTgtDims] using this⟩
      | ⟨2, _⟩ => ⟨(idx₁ 2).1, by have := (idx₁ 2).2; simp at this; simp [diagTgtDims]; omega⟩
      | ⟨3, _⟩ => ⟨(idx₁ 3).1 + (L₃ - r), by have := (idx₁ 3).2; simp at this; simp [diagTgtDims]; omega⟩
    rw [Finset.sum_eq_single idx₂₀]
    · have hprod1 : (∏ s : Fin 4, MA s (idx₁ s) (idx₂₀ s)) = 1 := by
        rw [Fin.prod_univ_four]; simp [MA, idx₂₀]
      rw [hprod1, mul_one]
      have h2lt : (idx₂₀ 2).1 < L₂ - r := by have := (idx₁ 2).2; simpa [idx₂₀] using this
      have h3ge : L₃ - r ≤ (idx₂₀ 3).1 := by simp [idx₂₀]
      have hsum_er : (∑ j ∈ Finset.univ.erase (0 : Fin 4), (idx₁ j).1) = (idx₁ 1).1 + (idx₁ 2).1 + (idx₁ 3).1 := by
        rw [Finset.sum_congr (by decide : Finset.univ.erase (0 : Fin 4) = {1, 2, 3}) (fun _ _ => rfl)]
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true, add_assoc]
      dsimp only [diagCA]; simp only [h2lt, h3ge, and_self, ↓reduceIte]; rw [hsum_er]
      exact if_congr (by simp [idx₂₀]) rfl rfl
    · intro idx₂ _ hne
      have hex : ∃ s : Fin 4, idx₂ s ≠ idx₂₀ s := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨s₀, hs₀⟩ := hex
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s₀) ?_)
      fin_cases s₀ <;> (have : (idx₂ _).1 ≠ (idx₂₀ _).1 := fun h => hs₀ (Fin.ext h); simp [MA, idx₂₀] at this ⊢; omega)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [polyMulKObj_eq_coordTensor (by omega) 0 ![1, L₁, L₂ + r, L₃ - r] hLB_pos, coordTensor_restrict_iff]
    let dB : Fin 4 → ℕ := fun s => if s = 0 then ∑ j ∈ Finset.univ.erase (0 : Fin 4), (![1, L₁, L₂ + r, L₃ - r] : Fin 4 → ℕ) j else (![1, L₁, L₂ + r, L₃ - r] : Fin 4 → ℕ) s
    let MB : ∀ s : Fin 4, Fin (dB s) → Fin (diagTgtDims L₁ L₂ L₃ r s) → K := fun s => match s with
      | ⟨0, _⟩ => fun i j => if i.1 = j.1 then 1 else 0
      | ⟨1, _⟩ => fun i j => if i.1 = j.1 then 1 else 0
      | ⟨2, _⟩ => fun i j => if i.1 + (L₂ - r) = j.1 then 1 else 0
      | ⟨3, _⟩ => fun i j => if i.1 = j.1 then 1 else 0
    refine ⟨MB, fun idx₁ => ?_⟩
    let idx₂₀ : ∀ s : Fin 4, Fin (diagTgtDims L₁ L₂ L₃ r s) := fun s => match s with
      | ⟨0, _⟩ => ⟨(idx₁ 0).1, by have := (idx₁ 0).2; simp [hsum_LB] at this; simp [diagTgtDims]; exact this⟩
      | ⟨1, _⟩ => ⟨(idx₁ 1).1, by have := (idx₁ 1).2; simpa [diagTgtDims] using this⟩
      | ⟨2, _⟩ => ⟨(idx₁ 2).1 + (L₂ - r), by have := (idx₁ 2).2; simp at this; simp [diagTgtDims]; omega⟩
      | ⟨3, _⟩ => ⟨(idx₁ 3).1, by have := (idx₁ 3).2; simp at this; simp [diagTgtDims]; omega⟩
    rw [Finset.sum_eq_single idx₂₀]
    · have hprod1 : (∏ s : Fin 4, MB s (idx₁ s) (idx₂₀ s)) = 1 := by
        rw [Fin.prod_univ_four]; simp [MB, idx₂₀]
      rw [hprod1, mul_one]
      have h2ge : L₂ - r ≤ (idx₂₀ 2).1 := by simp [idx₂₀]
      have h3lt : (idx₂₀ 3).1 < L₃ - r := by have := (idx₁ 3).2; simpa [idx₂₀] using this
      have hsum_er : (∑ j ∈ Finset.univ.erase (0 : Fin 4), (idx₁ j).1) = (idx₁ 1).1 + (idx₁ 2).1 + (idx₁ 3).1 := by
        rw [Finset.sum_congr (by decide : Finset.univ.erase (0 : Fin 4) = {1, 2, 3}) (fun _ _ => rfl)]
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true, add_assoc]
      dsimp only [diagCB]; simp only [h2ge, h3lt, and_self, ↓reduceIte]; rw [hsum_er]
      exact if_congr (by simp [idx₂₀]) rfl rfl
    · intro idx₂ _ hne
      have hex : ∃ s : Fin 4, idx₂ s ≠ idx₂₀ s := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨s₀, hs₀⟩ := hex
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s₀) ?_)
      fin_cases s₀ <;> (have : (idx₂ _).1 ≠ (idx₂₀ _).1 := fun h => hs₀ (Fin.ext h); simp [MB, idx₂₀] at this ⊢; omega)
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma diag_concavity_shared_leg {K : Type} [Field K]
    (H : ScalePrice K 4 (by omega)) (hd23 : 0 < Price.dist (some H) 2 3)
    {L₁ L₂ L₃ r : ℕ} (hL₁ : 1 ≤ L₁) (hr₂ : r < L₂) (hr₃ : r < L₃) :
    Real.exp (Price.eval (some H) (coordTensor K (diagTgtDims L₁ L₂ L₃ r) (diagCA K L₁ L₂ L₃ r)) / Price.dist (some H) 2 3) +
    Real.exp (Price.eval (some H) (coordTensor K (diagTgtDims L₁ L₂ L₃ r) (diagCB K L₁ L₂ L₃ r)) / Price.dist (some H) 2 3) ≤
      Real.exp (Price.eval (some H) (coordTensor K (diagTgtDims L₁ L₂ L₃ r)
        (fun idx => (diagCPoly K L₁ L₂ L₃ r idx).eval 0)) / Price.dist (some H) 2 3) := by
  let dims_tgt := diagTgtDims L₁ L₂ L₃ r
  let TA : PiTensorProduct K (finSpace K dims_tgt) := (coordTensor K dims_tgt (diagCA K L₁ L₂ L₃ r)).t
  let TB : PiTensorProduct K (finSpace K dims_tgt) := (coordTensor K dims_tgt (diagCB K L₁ L₂ L₃ r)).t
  have hTA_ne : TA ≠ 0 := by
    change (coordTensor K dims_tgt (diagCA K L₁ L₂ L₃ r)).t ≠ 0
    rw [coordTensor_t_ne_zero_iff]
    let idx0 : ∀ s : Fin 4, Fin (dims_tgt s) := fun s => match s with
      | ⟨0, _⟩ => ⟨0, by simp [dims_tgt, diagTgtDims]; omega⟩
      | ⟨1, _⟩ => ⟨0, by simp [dims_tgt, diagTgtDims]; omega⟩
      | ⟨2, _⟩ => ⟨0, by simp [dims_tgt, diagTgtDims]; omega⟩
      | ⟨3, _⟩ => ⟨L₃ - r, by simp [dims_tgt, diagTgtDims]; omega⟩
    refine ⟨idx0, ?_⟩
    dsimp only [diagCA, idx0]
    rw [if_pos ⟨by omega, le_refl _⟩, if_pos (by omega)]
    exact one_ne_zero
  have hTB_ne : TB ≠ 0 := by
    change (coordTensor K dims_tgt (diagCB K L₁ L₂ L₃ r)).t ≠ 0
    rw [coordTensor_t_ne_zero_iff]
    let idx0 : ∀ s : Fin 4, Fin (dims_tgt s) := fun s => match s with
      | ⟨0, _⟩ => ⟨0, by simp [dims_tgt, diagTgtDims]; omega⟩
      | ⟨1, _⟩ => ⟨0, by simp [dims_tgt, diagTgtDims]; omega⟩
      | ⟨2, _⟩ => ⟨L₂ - r, by simp [dims_tgt, diagTgtDims]; omega⟩
      | ⟨3, _⟩ => ⟨0, by simp [dims_tgt, diagTgtDims]; omega⟩
    refine ⟨idx0, ?_⟩
    dsimp only [diagCB, idx0]
    rw [if_pos ⟨le_refl _, by omega⟩, if_pos (by omega)]
    exact one_ne_zero
  let py : Fin 2 → finSpace K dims_tgt 2 →ₗ[K] finSpace K dims_tgt 2 := fun b =>
    { toFun := fun v i => if (b = 0 ∧ i.1 < L₂ - r) ∨ (b = 1 ∧ L₂ - r ≤ i.1) then v i else 0
      map_add' := fun u v => by ext i; dsimp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun a v => by ext i; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  let pz : Fin 2 → finSpace K dims_tgt 3 →ₗ[K] finSpace K dims_tgt 3 := fun b =>
    { toFun := fun v j => if (b = 0 ∧ L₃ - r ≤ j.1) ∨ (b = 1 ∧ j.1 < L₃ - r) then v j else 0
      map_add' := fun u v => by ext j; dsimp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun a v => by ext j; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hcoord_proj : ∀ (s_t : Fin 4) (p : finSpace K dims_tgt s_t →ₗ[K] finSpace K dims_tgt s_t)
      (P : Fin (dims_tgt s_t) → Prop) [DecidablePred P]
      (_hp : ∀ v i, p v i = if P i then v i else 0)
      (c : (∀ s : Fin 4, Fin (dims_tgt s)) → K) (idx : ∀ s : Fin 4, Fin (dims_tgt s)),
      (constantBaseRingEquiv (Fin 4) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
          (PiTensorProduct.map
            (Function.update (fun s : Fin 4 => (LinearMap.id : finSpace K dims_tgt s →ₗ[K] finSpace K dims_tgt s)) s_t p)
            (coordTensor K dims_tgt c).t)) =
      if P (idx s_t) then c idx else 0 := by
    intro s_t p P _ hp c idx
    let fm := Function.update (fun s : Fin 4 => (LinearMap.id : finSpace K dims_tgt s →ₗ[K] finSpace K dims_tgt s)) s_t p
    change (constantBaseRingEquiv (Fin 4) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
      (PiTensorProduct.map fm (∑ j, c j • tprod K (s := finSpace K dims_tgt) (fun s => Pi.single (j s) (1 : K))))) = _
    rw [map_sum, map_sum, map_sum, Finset.sum_eq_single idx]
    · simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
        LinearMap.proj_apply, smul_eq_mul]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s_t)]
      have hrest : (∏ s ∈ Finset.univ.erase s_t, fm s (Pi.single (idx s) (1 : K)) (idx s)) = 1 :=
        Finset.prod_eq_one fun s hs => by dsimp only [fm]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]; simp
      rw [hrest, mul_one]; dsimp only [fm]; rw [Function.update_self, hp, Pi.single_eq_same]
      split_ifs <;> simp
    · intro j _ hji
      simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
        LinearMap.proj_apply, smul_eq_mul]
      have hex : ∃ s : Fin 4, j s ≠ idx s := by
        by_contra hall; push Not at hall; exact hji (funext hall)
      obtain ⟨s₀, hs₀⟩ := hex
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s₀) ?_)
      dsimp only [fm]
      by_cases hst : s₀ = s_t
      · subst hst; rw [Function.update_self, hp]; simp [Pi.single_eq_of_ne (Ne.symm hs₀)]
      · rw [Function.update_of_ne hst]; simp [Pi.single_eq_of_ne (Ne.symm hs₀)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpy : ∀ b b' : Fin 2,
      PiTensorProduct.map
        (Function.update (fun s : Fin 4 => (LinearMap.id : finSpace K dims_tgt s →ₗ[K] finSpace K dims_tgt s))
          2 (py b')) (![TA, TB] b) = if b' = b then ![TA, TB] b else 0 := by
    intro b b'; apply coordTensor_ext_t; intro idx
    fin_cases b <;> fin_cases b' <;> dsimp only
    · rw [Fin.zero_eta, Matrix.cons_val_zero, if_pos rfl,
        hcoord_proj 2 (py 0) (fun i => (0 : Fin 2) = 0 ∧ i.1 < L₂ - r ∨ (0 : Fin 2) = 1 ∧ L₂ - r ≤ i.1)
          (fun _ _ => rfl) (diagCA K L₁ L₂ L₃ r) idx, tprod_basis_coord]
      dsimp only [diagCA]
      by_cases h2 : (idx 2).1 < L₂ - r
      · simp only [h2, true_and, true_or, ↓reduceIte]
      · simp only [h2, false_and, ↓reduceIte, ite_self]
    · rw [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, if_neg (by decide), map_zero, map_zero,
        hcoord_proj 2 (py 1) (fun i => (1 : Fin 2) = 0 ∧ i.1 < L₂ - r ∨ (1 : Fin 2) = 1 ∧ L₂ - r ≤ i.1)
          (fun _ _ => rfl) (diagCA K L₁ L₂ L₃ r) idx]
      dsimp only [diagCA]
      by_cases h2 : (idx 2).1 < L₂ - r
      · have hnot : ¬ L₂ - r ≤ (idx 2).1 := by omega
        simp only [hnot, and_false, Fin.reduceEq, false_and, or_self, ↓reduceIte]
      · simp only [h2, false_and, ↓reduceIte, ite_self]
    · rw [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, if_neg (by decide), map_zero, map_zero,
        hcoord_proj 2 (py 0) (fun i => (0 : Fin 2) = 0 ∧ i.1 < L₂ - r ∨ (0 : Fin 2) = 1 ∧ L₂ - r ≤ i.1)
          (fun _ _ => rfl) (diagCB K L₁ L₂ L₃ r) idx]
      dsimp only [diagCB]
      by_cases h2 : (idx 2).1 < L₂ - r
      · have hnot : ¬ L₂ - r ≤ (idx 2).1 := by omega
        simp only [hnot, false_and, ↓reduceIte, ite_self]
      · simp only [h2, and_false, Fin.reduceEq, false_and, or_self, ↓reduceIte]
    · rw [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, if_pos rfl,
        hcoord_proj 2 (py 1) (fun i => (1 : Fin 2) = 0 ∧ i.1 < L₂ - r ∨ (1 : Fin 2) = 1 ∧ L₂ - r ≤ i.1)
          (fun _ _ => rfl) (diagCB K L₁ L₂ L₃ r) idx, tprod_basis_coord]
      dsimp only [diagCB]
      by_cases h2 : L₂ - r ≤ (idx 2).1
      · simp only [h2, true_and, or_true, ↓reduceIte]
      · simp only [h2, false_and, Fin.reduceEq, and_false, or_self, ↓reduceIte]
  have hpz : ∀ b b' : Fin 2,
      PiTensorProduct.map
        (Function.update (fun s : Fin 4 => (LinearMap.id : finSpace K dims_tgt s →ₗ[K] finSpace K dims_tgt s))
          3 (pz b')) (![TA, TB] b) = if b' = b then ![TA, TB] b else 0 := by
    intro b b'; apply coordTensor_ext_t; intro idx
    fin_cases b <;> fin_cases b' <;> dsimp only
    · rw [Fin.zero_eta, Matrix.cons_val_zero, if_pos rfl,
        hcoord_proj 3 (pz 0) (fun j => (0 : Fin 2) = 0 ∧ L₃ - r ≤ j.1 ∨ (0 : Fin 2) = 1 ∧ j.1 < L₃ - r)
          (fun _ _ => rfl) (diagCA K L₁ L₂ L₃ r) idx, tprod_basis_coord]
      dsimp only [diagCA]
      by_cases h3 : L₃ - r ≤ (idx 3).1
      · simp only [h3, true_and, true_or, ↓reduceIte]
      · simp only [h3, and_false, Fin.reduceEq, false_and, or_self, ↓reduceIte]
    · rw [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, if_neg (by decide), map_zero, map_zero,
        hcoord_proj 3 (pz 1) (fun j => (1 : Fin 2) = 0 ∧ L₃ - r ≤ j.1 ∨ (1 : Fin 2) = 1 ∧ j.1 < L₃ - r)
          (fun _ _ => rfl) (diagCA K L₁ L₂ L₃ r) idx]
      dsimp only [diagCA]
      by_cases h3 : L₃ - r ≤ (idx 3).1
      · have hnot : ¬ (idx 3).1 < L₃ - r := by omega
        simp only [hnot, and_false, Fin.reduceEq, false_and, or_self, ↓reduceIte]
      · simp only [h3, and_false, ↓reduceIte, ite_self]
    · rw [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, if_neg (by decide), map_zero, map_zero,
        hcoord_proj 3 (pz 0) (fun j => (0 : Fin 2) = 0 ∧ L₃ - r ≤ j.1 ∨ (0 : Fin 2) = 1 ∧ j.1 < L₃ - r)
          (fun _ _ => rfl) (diagCB K L₁ L₂ L₃ r) idx]
      dsimp only [diagCB]
      by_cases h3 : L₃ - r ≤ (idx 3).1
      · have hnot : ¬ (idx 3).1 < L₃ - r := by omega
        simp only [hnot, and_false, ↓reduceIte, ite_self]
      · simp only [h3, and_false, Fin.reduceEq, false_and, or_self, ↓reduceIte]
    · rw [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, if_pos rfl,
        hcoord_proj 3 (pz 1) (fun j => (1 : Fin 2) = 0 ∧ L₃ - r ≤ j.1 ∨ (1 : Fin 2) = 1 ∧ j.1 < L₃ - r)
          (fun _ _ => rfl) (diagCB K L₁ L₂ L₃ r) idx, tprod_basis_coord]
      dsimp only [diagCB]
      by_cases h3 : (idx 3).1 < L₃ - r
      · simp only [h3, true_and, or_true, ↓reduceIte]
      · simp only [h3, and_false, Fin.reduceEq, false_and, or_self, ↓reduceIte]
  have hshared := SimpleOmega94.kstar_upper_and_rigidity.1 K (by omega : 2 < 4) (some H) 2 3 (by decide)
    hd23 dims_tgt ![TA, TB] (fun b => by fin_cases b; exact hTA_ne; exact hTB_ne) py pz hpy hpz
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hshared
  have hsum_t : TA + TB = (coordTensor K dims_tgt (fun idx => (diagCPoly K L₁ L₂ L₃ r idx).eval 0)).t := by
    apply coordTensor_ext_t; intro idx
    rw [map_add, map_add]
    change (constantBaseRingEquiv (Fin 4) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (coordTensor K dims_tgt (diagCA K L₁ L₂ L₃ r)).t) +
      (constantBaseRingEquiv (Fin 4) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (coordTensor K dims_tgt (diagCB K L₁ L₂ L₃ r)).t) = _
    rw [tprod_basis_coord, tprod_basis_coord, tprod_basis_coord]
    simp [diagCPoly]
  have hsum_obj : mkFinObj K dims_tgt (TA + TB) =
      coordTensor K dims_tgt (fun idx => (diagCPoly K L₁ L₂ L₃ r idx).eval 0) :=
    mkFinObj_eq_of_t_eq hsum_t
  have h0_eq : (![TA, TB] : Fin 2 → PiTensorProduct K (finSpace K dims_tgt)) 0 = TA := rfl
  have h1_eq : (![TA, TB] : Fin 2 → PiTensorProduct K (finSpace K dims_tgt)) 1 = TB := rfl
  rw [h0_eq, h1_eq, hsum_obj] at hshared
  exact hshared

private lemma diag_concavity_finite {K : Type} [Field K] [Infinite K]
    (H : ScalePrice K 4 (by omega)) (hd23 : 0 < Price.dist (some H) 2 3)
    {L₁ L₂ L₃ r : ℕ} (hL₁ : 1 ≤ L₁) (_hr : 1 ≤ r) (hr₂ : r < L₂) (hr₃ : r < L₃) :
    Real.exp (Price.eval (some H) (polyMulKObj K 0 ![1, L₁, L₂ - r, L₃ + r]) / Price.dist (some H) 2 3) +
    Real.exp (Price.eval (some H) (polyMulKObj K 0 ![1, L₁, L₂ + r, L₃ - r]) / Price.dist (some H) 2 3) ≤
      2 * Real.exp (Price.eval (some H) (polyMulKObj K 0 ![1, L₁, L₂, L₃]) / Price.dist (some H) 2 3) := by
  have hL₂ : 0 < L₂ := by omega
  have hL₃ : 0 < L₃ := by omega
  have hL_pos : ∀ j : Fin 4, j ≠ 0 → 0 < (![1, L₁, L₂, L₃] : Fin 4 → ℕ) j := fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · exact hL₁
    · exact hL₂
    · exact hL₃
  let T_src := MME.TensorObj.kron (polyMulKObj K 0 ![1, L₁, L₂, L₃]) (edgeObj K 4 2 3 2)
  have hT_src_iso := diag_concavity_src_iso (K := K) hL₁ hL₂ hL₃
  have hT_src_ne : T_src.t ≠ 0 := by
    intro h0; obtain ⟨f, hf⟩ := hT_src_iso.2
    have hc_ne : (coordTensor K (diagSrcDims L₁ L₂ L₃) (diagSrcC K L₁ L₂ L₃)).t ≠ 0 := by
      rw [coordTensor_t_ne_zero_iff]
      let idx0 : ∀ s : Fin 4, Fin (diagSrcDims L₁ L₂ L₃ s) := fun s => match s with
        | ⟨0, _⟩ => ⟨0, by simp [diagSrcDims]; omega⟩
        | ⟨1, _⟩ => ⟨0, by simp [diagSrcDims]; omega⟩
        | ⟨2, _⟩ => ⟨0, Nat.mul_pos hL₂ (by omega : 0 < 2)⟩
        | ⟨3, _⟩ => ⟨0, Nat.mul_pos hL₃ (by omega : 0 < 2)⟩
      refine ⟨idx0, ?_⟩
      have h0p : ∀ (a : ℕ) (ha : 0 < a),
          (finProdFinEquiv.symm (⟨0, Nat.mul_pos ha (by omega : 0 < 2)⟩ : Fin (a * 2))).1.1 = 0 ∧
          (finProdFinEquiv.symm (⟨0, Nat.mul_pos ha (by omega : 0 < 2)⟩ : Fin (a * 2))).2 = 0 := by
        intro a ha
        have h : finProdFinEquiv (⟨0, ha⟩, (0 : Fin 2)) = (⟨0, Nat.mul_pos ha (by omega : 0 < 2)⟩ : Fin (a * 2)) := by
          apply Fin.ext; simp [finProdFinEquiv]
        rw [← h, Equiv.symm_apply_apply]; exact ⟨rfl, rfl⟩
      have h20 := h0p L₂ hL₂
      have h30 := h0p L₃ hL₃
      change (if 0 = 0 + (finProdFinEquiv.symm (⟨0, Nat.mul_pos hL₂ (by omega : 0 < 2)⟩ : Fin (L₂ * 2))).1.1 +
          (finProdFinEquiv.symm (⟨0, Nat.mul_pos hL₃ (by omega : 0 < 2)⟩ : Fin (L₃ * 2))).1.1 ∧
          (finProdFinEquiv.symm (⟨0, Nat.mul_pos hL₂ (by omega : 0 < 2)⟩ : Fin (L₂ * 2))).2 =
          (finProdFinEquiv.symm (⟨0, Nat.mul_pos hL₃ (by omega : 0 < 2)⟩ : Fin (L₃ * 2))).2 then (1 : K) else 0) ≠ 0
      rw [h20.1, h30.1, h20.2, h30.2]; simp
    rw [h0, map_zero] at hf; exact hc_ne hf.symm
  have hc0_ne : (coordTensor K (diagTgtDims L₁ L₂ L₃ r)
      (fun idx => (diagCPoly K L₁ L₂ L₃ r idx).eval 0)).t ≠ 0 := by
    rw [coordTensor_t_ne_zero_iff]
    let idx0 : ∀ s : Fin 4, Fin (diagTgtDims L₁ L₂ L₃ r s) := fun s => match s with
      | ⟨0, _⟩ => ⟨0, by simp [diagTgtDims]; omega⟩
      | ⟨1, _⟩ => ⟨0, by simp [diagTgtDims]; omega⟩
      | ⟨2, _⟩ => ⟨0, by simp [diagTgtDims]; omega⟩
      | ⟨3, _⟩ => ⟨L₃ - r, by simp [diagTgtDims]; omega⟩
    refine ⟨idx0, ?_⟩
    simp only [diagCPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero, add_zero, diagCA, diagCB, idx0]
    rw [if_pos ⟨by omega, le_refl _⟩, if_pos (by omega), if_neg (by omega), add_zero]
    exact one_ne_zero
  have hdegen : ∀ ε : K, ε ≠ 0 →
      MME.TensorObj.Restrict
        (coordTensor K (diagTgtDims L₁ L₂ L₃ r) (fun idx => (diagCPoly K L₁ L₂ L₃ r idx).eval ε)) T_src :=
    fun ε hε => MME.TensorObj.Restrict.trans (diag_concavity_degen_restrict hr₂ hr₃ hε) hT_src_iso.2
  have hdeg_le := pb_poly_degen (some H) (diagTgtDims L₁ L₂ L₃ r) (diagCPoly K L₁ L₂ L₃ r)
    T_src hT_src_ne hc0_ne hdegen
  have hshared := diag_concavity_shared_leg H hd23 hL₁ hr₂ hr₃
  obtain ⟨hrestrA, hrestrB⟩ := diag_concavity_restr_AB (K := K) hL₁ hr₂ hr₃
  have hA_le := pb_eval_mono (some H) hrestrA
    (polyMulKObj_ne_zero (by omega) 0 _ fun j hj => by fin_cases j <;> simp at hj ⊢ <;> omega)
  have hB_le := pb_eval_mono (some H) hrestrB
    (polyMulKObj_ne_zero (by omega) 0 _ fun j hj => by fin_cases j <;> simp at hj ⊢ <;> omega)
  have hT_eval : Price.eval (some H) T_src =
      Price.eval (some H) (polyMulKObj K 0 ![1, L₁, L₂, L₃]) + Price.dist (some H) 2 3 * Real.log 2 := by
    dsimp only [T_src]
    rw [pb_eval_kron (some H) (polyMulKObj_ne_zero (by omega) 0 _ hL_pos)
      (edgeObj_ne_zero (by decide) (by omega)), pb_eval_edge (some H) 2 3 (by omega)]
    simp only [Nat.cast_ofNat]
  have hRHS_eq : Real.exp (Price.eval (some H) T_src / Price.dist (some H) 2 3) =
      2 * Real.exp (Price.eval (some H) (polyMulKObj K 0 ![1, L₁, L₂, L₃]) / Price.dist (some H) 2 3) := by
    rw [hT_eval, add_div, mul_div_cancel_left₀ _ hd23.ne', Real.exp_add, Real.exp_log (by norm_num), mul_comm]
  have h1 : Real.exp (Price.eval (some H) (polyMulKObj K 0 ![1, L₁, L₂ - r, L₃ + r]) / Price.dist (some H) 2 3) ≤
      Real.exp (Price.eval (some H) (coordTensor K (diagTgtDims L₁ L₂ L₃ r) (diagCA K L₁ L₂ L₃ r)) / Price.dist (some H) 2 3) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hA_le hd23.le)
  have h2 : Real.exp (Price.eval (some H) (polyMulKObj K 0 ![1, L₁, L₂ + r, L₃ - r]) / Price.dist (some H) 2 3) ≤
      Real.exp (Price.eval (some H) (coordTensor K (diagTgtDims L₁ L₂ L₃ r) (diagCB K L₁ L₂ L₃ r)) / Price.dist (some H) 2 3) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hB_le hd23.le)
  have h3 : Real.exp (Price.eval (some H) (coordTensor K (diagTgtDims L₁ L₂ L₃ r)
        (fun idx => (diagCPoly K L₁ L₂ L₃ r idx).eval 0)) / Price.dist (some H) 2 3) ≤
      Real.exp (Price.eval (some H) T_src / Price.dist (some H) 2 3) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hdeg_le hd23.le)
  linarith

private lemma diag_concavity_c01_max {K : Type} [Field K] [Infinite K]
    (H : ScalePrice K 4 (by omega))
    (_hd01 : 0 < Price.dist (some H) 0 1) (hd23 : 0 < Price.dist (some H) 2 3)
    (P_prof : Fin 4 → (Fin 4 → ℝ) → ℝ) (c_asymp : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hPlim : ∀ (ℓ : Fin 4) (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun N : ℕ =>
        Price.eval (some H) (polyMulKObj K ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
        H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t)))
    (hPcont : ContinuousOn (P_prof 0) { t : Fin 4 → ℝ | ∀ j, 0 < t j })
    (hclim : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun m : ℝ => P_prof 0 (Function.update t 1 m) - Price.dist (some H) 0 1 * Real.log m)
        atTop (𝓝 (c_asymp 0 1 t)))
    (hsym23 : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      c_asymp 0 1 (t ∘ (Equiv.swap (2 : Fin 4) 3)) = c_asymp 0 1 t)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    c_asymp 0 1 ![1, 1, q, 1 - q] ≤ c_asymp 0 1 ![1, 1, 1 / 2, 1 / 2] := by
  by_cases hq_half : q = 1 / 2
  · subst hq_half; norm_num
  -- Set `s = |q - 1/2| ∈ (0, 1/2)` so `{1/2 - s, 1/2 + s} = {q, 1 - q}`
  let s : ℝ := |q - 1 / 2|
  have hs0 : 0 < s := abs_pos.mpr (sub_ne_zero.mpr hq_half)
  have hs1 : s < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  -- Step 1: For any `m > 0` and any `δ ∈ (0, min s (1/2 - s))`, send `N → ∞` in `diag_concavity_finite`
  have hP_mid : ∀ m : ℝ, 0 < m →
      Real.exp (P_prof 0 ![1, m, 1 / 2 - s, 1 / 2 + s] / Price.dist (some H) 2 3) +
      Real.exp (P_prof 0 ![1, m, 1 / 2 + s, 1 / 2 - s] / Price.dist (some H) 2 3) ≤
        2 * Real.exp (P_prof 0 ![1, m, 1 / 2, 1 / 2] / Price.dist (some H) 2 3) := by
    intro m hm
    -- First prove with `δ > 0` shrinkage on the LHS, then send `δ ↓ 0` by `hPcont`
    have hP_delta : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 - s →
        Real.exp (P_prof 0 ![1, m, 1 / 2 - s - δ, 1 / 2 + s - δ] / Price.dist (some H) 2 3) +
        Real.exp (P_prof 0 ![1, m, 1 / 2 + s - δ, 1 / 2 - s - δ] / Price.dist (some H) 2 3) ≤
          2 * Real.exp (P_prof 0 ![1, m, 1 / 2, 1 / 2] / Price.dist (some H) 2 3) := by
      intro δ hδ hδ_lt
      let fA (N : ℕ) := Price.eval (some H) (polyMulKObj K 0 (fun j => max 1 ⌊(N : ℝ) * (![1, m, 1 / 2 - s - δ, 1 / 2 + s - δ] : Fin 4 → ℝ) j⌋₊)) - H.scale * Real.log (N : ℝ)
      let fB (N : ℕ) := Price.eval (some H) (polyMulKObj K 0 (fun j => max 1 ⌊(N : ℝ) * (![1, m, 1 / 2 + s - δ, 1 / 2 - s - δ] : Fin 4 → ℝ) j⌋₊)) - H.scale * Real.log (N : ℝ)
      let fC (N : ℕ) := Price.eval (some H) (polyMulKObj K 0 (fun j => max 1 ⌊(N : ℝ) * (![1, m, 1 / 2, 1 / 2] : Fin 4 → ℝ) j⌋₊)) - H.scale * Real.log (N : ℝ)
      have hlimA : Tendsto (fun N => Real.exp (fA N / Price.dist (some H) 2 3)) atTop
          (𝓝 (Real.exp (P_prof 0 ![1, m, 1 / 2 - s - δ, 1 / 2 + s - δ] / Price.dist (some H) 2 3))) :=
        Real.continuous_exp.continuousAt.tendsto.comp
          ((hPlim 0 _ (fun j => by fin_cases j <;> simp <;> linarith)).div_const _)
      have hlimB : Tendsto (fun N => Real.exp (fB N / Price.dist (some H) 2 3)) atTop
          (𝓝 (Real.exp (P_prof 0 ![1, m, 1 / 2 + s - δ, 1 / 2 - s - δ] / Price.dist (some H) 2 3))) :=
        Real.continuous_exp.continuousAt.tendsto.comp
          ((hPlim 0 _ (fun j => by fin_cases j <;> simp <;> linarith)).div_const _)
      have hlimC : Tendsto (fun N => 2 * Real.exp (fC N / Price.dist (some H) 2 3)) atTop
          (𝓝 (2 * Real.exp (P_prof 0 ![1, m, 1 / 2, 1 / 2] / Price.dist (some H) 2 3))) :=
        (Real.continuous_exp.continuousAt.tendsto.comp
          ((hPlim 0 _ (fun j => by fin_cases j <;> simp; exact hm)).div_const _)).const_mul 2
      refine le_of_tendsto_of_tendsto (hlimA.add hlimB) hlimC ?_
      -- Pick `N` large enough so all floors are `≥ 1` and `L₂ - r ≥ ⌊N(1/2 - s - δ)⌋₊`, etc.
      let N₀ : ℕ := max (⌈2 / δ⌉₊ + 2) (max (⌈1 / s⌉₊ + 2) (⌈1 / m⌉₊ + 2))
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hN_r : (0 : ℝ) < (N : ℝ) := by
        have : 1 ≤ N := by omega
        exact_mod_cast this
      have hNδ : 2 ≤ (N : ℝ) * δ := by
        have h1 : ⌈2 / δ⌉₊ ≤ N := by omega
        have h2 : 2 / δ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
        exact (div_le_iff₀ hδ).mp h2
      have hNs : 1 ≤ (N : ℝ) * s := by
        have h1 : ⌈1 / s⌉₊ ≤ N := by omega
        have h2 : 1 / s ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
        exact (div_le_iff₀ hs0).mp h2
      have hNm : 1 ≤ (N : ℝ) * m := by
        have h1 : ⌈1 / m⌉₊ ≤ N := by omega
        have h2 : 1 / m ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
        exact (div_le_iff₀ hm).mp h2
      let L₁ : ℕ := max 1 ⌊(N : ℝ) * m⌋₊
      let L₂ : ℕ := max 1 ⌊(N : ℝ) * (1 / 2)⌋₊
      let r : ℕ := ⌊(N : ℝ) * s⌋₊
      have hL₁_pos : 1 ≤ L₁ := le_max_left _ _
      have hr_pos : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.floor_pos.mpr hNs))
      have hL₂_eq : L₂ = ⌊(N : ℝ) * (1 / 2)⌋₊ := max_eq_right (Nat.one_le_iff_ne_zero.mpr
        (ne_of_gt (Nat.floor_pos.mpr (by nlinarith))))
      have hr_lt_L₂ : r < L₂ := by
        rw [hL₂_eq]
        have h1 : (r : ℝ) ≤ (N : ℝ) * s := Nat.floor_le (by positivity)
        have h2 : (N : ℝ) * (1 / 2) - 1 < (⌊(N : ℝ) * (1 / 2)⌋₊ : ℝ) := by
          linarith [Nat.lt_floor_add_one ((N : ℝ) * (1 / 2))]
        have h3 : (N : ℝ) * s + 1 < (N : ℝ) * (1 / 2) - 1 := by nlinarith
        exact_mod_cast (by linarith : (r : ℝ) < (⌊(N : ℝ) * (1 / 2)⌋₊ : ℝ))
      have hfin := diag_concavity_finite H hd23 hL₁_pos hr_pos hr_lt_L₂ hr_lt_L₂
      -- Monotonicity: `max 1 ⌊N (1/2 - s - δ)⌋₊ ≤ L₂ - r` and `max 1 ⌊N (1/2 + s - δ)⌋₊ ≤ L₂ + r`
      have hle_sub : max 1 ⌊(N : ℝ) * (1 / 2 - s - δ)⌋₊ ≤ L₂ - r := by
        refine max_le (by omega) ?_
        have h2 : (N : ℝ) * (1 / 2 - s - δ) ≤ ((L₂ - r : ℕ) : ℝ) := by
          rw [Nat.cast_sub hr_lt_L₂.le, hL₂_eq]
          have ha := Nat.lt_floor_add_one ((N : ℝ) * (1 / 2))
          have hb := Nat.floor_le (mul_nonneg hN_r.le hs0.le)
          nlinarith
        exact Nat.floor_le_of_le h2
      have hle_add : max 1 ⌊(N : ℝ) * (1 / 2 + s - δ)⌋₊ ≤ L₂ + r := by
        refine max_le (by omega) ?_
        have h2 : (N : ℝ) * (1 / 2 + s - δ) ≤ ((L₂ + r : ℕ) : ℝ) := by
          rw [Nat.cast_add, hL₂_eq]
          have ha := Nat.lt_floor_add_one ((N : ℝ) * (1 / 2))
          have hb := Nat.lt_floor_add_one ((N : ℝ) * s)
          nlinarith
        exact Nat.floor_le_of_le h2
      have hA_mono : Price.eval (some H) (polyMulKObj K 0 (fun j => max 1 ⌊(N : ℝ) * (![1, m, 1 / 2 - s - δ, 1 / 2 + s - δ] : Fin 4 → ℝ) j⌋₊)) ≤
          Price.eval (some H) (polyMulKObj K 0 ![1, L₁, L₂ - r, L₂ + r]) :=
        pb_eval_mono (some H) (polyMulKObj_mono (by omega) 0 (fun _ _ => by omega) fun j hj => by
          fin_cases j
          · exact absurd rfl hj
          · exact le_refl L₁
          · simpa using hle_sub
          · simpa using hle_add) (polyMulKObj_ne_zero (by omega) 0 _ fun _ _ => by omega)
      have hB_mono : Price.eval (some H) (polyMulKObj K 0 (fun j => max 1 ⌊(N : ℝ) * (![1, m, 1 / 2 + s - δ, 1 / 2 - s - δ] : Fin 4 → ℝ) j⌋₊)) ≤
          Price.eval (some H) (polyMulKObj K 0 ![1, L₁, L₂ + r, L₂ - r]) :=
        pb_eval_mono (some H) (polyMulKObj_mono (by omega) 0 (fun _ _ => by omega) fun j hj => by
          fin_cases j
          · exact absurd rfl hj
          · exact le_refl L₁
          · simpa using hle_add
          · simpa using hle_sub) (polyMulKObj_ne_zero (by omega) 0 _ fun _ _ => by omega)
      have hC_eq : Price.eval (some H) (polyMulKObj K 0 (fun j => max 1 ⌊(N : ℝ) * (![1, m, 1 / 2, 1 / 2] : Fin 4 → ℝ) j⌋₊)) =
          Price.eval (some H) (polyMulKObj K 0 ![1, L₁, L₂, L₂]) :=
        pb_eval_iso (some H) (polyMulKObj_congr_iso (by omega) 0 (fun _ _ => by omega) fun j hj => by
          fin_cases j
          · exact absurd rfl hj
          · rfl
          · rfl
          · rfl) (polyMulKObj_ne_zero (by omega) 0 _ fun _ _ => by omega)
          (polyMulKObj_ne_zero (by omega) 0 _ fun j hj => by fin_cases j <;> simp [L₁, L₂] at hj ⊢)
      -- Divide `hfin` by `exp (H.scale * log N / d(2,3))`
      let scaleFac := Real.exp (-(H.scale * Real.log (N : ℝ) / Price.dist (some H) 2 3))
      have hsf_pos : 0 < scaleFac := Real.exp_pos _
      have hfin' := mul_le_mul_of_nonneg_left hfin hsf_pos.le
      have hcomb : ∀ x : ℝ, scaleFac * Real.exp (x / Price.dist (some H) 2 3) =
          Real.exp ((x - H.scale * Real.log (N : ℝ)) / Price.dist (some H) 2 3) := fun x => by
        dsimp only [scaleFac]; rw [← Real.exp_add]; congr 1; ring
      rw [mul_add, ← mul_assoc, mul_comm scaleFac 2, mul_assoc, hcomb, hcomb, hcomb] at hfin'
      have h1 : Real.exp (fA N / Price.dist (some H) 2 3) ≤
          Real.exp ((Price.eval (some H) (polyMulKObj K 0 ![1, L₁, L₂ - r, L₂ + r]) - H.scale * Real.log (N : ℝ)) / Price.dist (some H) 2 3) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by dsimp only [fA]; linarith) hd23.le)
      have h2 : Real.exp (fB N / Price.dist (some H) 2 3) ≤
          Real.exp ((Price.eval (some H) (polyMulKObj K 0 ![1, L₁, L₂ + r, L₂ - r]) - H.scale * Real.log (N : ℝ)) / Price.dist (some H) 2 3) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by dsimp only [fB]; linarith) hd23.le)
      have h3 : fC N = Price.eval (some H) (polyMulKObj K 0 ![1, L₁, L₂, L₂]) - H.scale * Real.log (N : ℝ) := by
        dsimp only [fC]; rw [hC_eq]
      rw [h3]; linarith
    -- Send `δ ↓ 0` along `δ_n = (1/2 - s) / (n + 2)` using `hPcont`
    let δseq (n : ℕ) : ℝ := (1 / 2 - s) / ((n : ℝ) + 2)
    have hδ_tend : Tendsto δseq atTop (𝓝 0) := by
      exact (tendsto_const_nhds (x := 1 / 2 - s)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    have hvec_tend : ∀ (a b : ℝ),
        Tendsto (fun n : ℕ => (![1, m, a - δseq n, b - δseq n] : Fin 4 → ℝ)) atTop (𝓝 ![1, m, a, b]) := by
      intro a b
      rw [tendsto_pi_nhds]; intro j
      fin_cases j
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · simpa using tendsto_const_nhds.sub hδ_tend
      · simpa using tendsto_const_nhds.sub hδ_tend
    have hmem_dom : ∀ (a b : ℝ), 0 < a → 0 < b →
        ∀ n : ℕ, δseq n < min a b → (![1, m, a - δseq n, b - δseq n] : Fin 4 → ℝ) ∈ { t : Fin 4 → ℝ | ∀ j, 0 < t j } := by
      intro a b ha hb n hlt j
      fin_cases j <;> simp <;> linarith [lt_min_iff.mp hlt]
    have hlim1 : Tendsto (fun n => Real.exp (P_prof 0 ![1, m, 1 / 2 - s - δseq n, 1 / 2 + s - δseq n] / Price.dist (some H) 2 3))
        atTop (𝓝 (Real.exp (P_prof 0 ![1, m, 1 / 2 - s, 1 / 2 + s] / Price.dist (some H) 2 3))) := by
      have h1 : Tendsto (fun n => P_prof 0 ![1, m, 1 / 2 - s - δseq n, 1 / 2 + s - δseq n]) atTop
          (𝓝 (P_prof 0 ![1, m, 1 / 2 - s, 1 / 2 + s])) := by
        refine (hPcont _ (fun j => by fin_cases j <;> simp <;> linarith)).tendsto.comp ?_
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hvec_tend _ _) ?_
        filter_upwards with n
        have hδ_lt1 : δseq n < 1 / 2 - s :=
          div_lt_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < (n : ℝ) + 2)
        exact hmem_dom (1 / 2 - s) (1 / 2 + s) (by linarith) (by linarith) n
          (lt_min hδ_lt1 (lt_of_lt_of_le hδ_lt1 (by linarith)))
      exact Real.continuous_exp.continuousAt.tendsto.comp (h1.div_const _)
    have hlim2 : Tendsto (fun n => Real.exp (P_prof 0 ![1, m, 1 / 2 + s - δseq n, 1 / 2 - s - δseq n] / Price.dist (some H) 2 3))
        atTop (𝓝 (Real.exp (P_prof 0 ![1, m, 1 / 2 + s, 1 / 2 - s] / Price.dist (some H) 2 3))) := by
      have h1 : Tendsto (fun n => P_prof 0 ![1, m, 1 / 2 + s - δseq n, 1 / 2 - s - δseq n]) atTop
          (𝓝 (P_prof 0 ![1, m, 1 / 2 + s, 1 / 2 - s])) := by
        refine (hPcont _ (fun j => by fin_cases j <;> simp <;> linarith)).tendsto.comp ?_
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hvec_tend _ _) ?_
        filter_upwards with n
        have hδ_lt1 : δseq n < 1 / 2 - s :=
          div_lt_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < (n : ℝ) + 2)
        exact hmem_dom (1 / 2 + s) (1 / 2 - s) (by linarith) (by linarith) n
          (lt_min (lt_of_lt_of_le hδ_lt1 (by linarith)) hδ_lt1)
      exact Real.continuous_exp.continuousAt.tendsto.comp (h1.div_const _)
    refine le_of_tendsto (hlim1.add hlim2) ?_
    filter_upwards with n
    exact hP_delta (δseq n) (div_pos (by linarith) (by positivity))
      (div_lt_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < (n : ℝ) + 2))
  -- Step 2: Divide `hP_mid` by `exp (d(0, 1) * log m / d(2, 3))` and send `m → ∞`
  have hc_mid :
      Real.exp (c_asymp 0 1 ![1, 1, 1 / 2 - s, 1 / 2 + s] / Price.dist (some H) 2 3) +
      Real.exp (c_asymp 0 1 ![1, 1, 1 / 2 + s, 1 / 2 - s] / Price.dist (some H) 2 3) ≤
        2 * Real.exp (c_asymp 0 1 ![1, 1, 1 / 2, 1 / 2] / Price.dist (some H) 2 3) := by
    have hupd : ∀ (a b m : ℝ), Function.update (![1, 1, a, b] : Fin 4 → ℝ) 1 m = ![1, m, a, b] := by
      intro a b m; funext j; fin_cases j <;> simp
    have hlimA := Real.continuous_exp.continuousAt.tendsto.comp
      ((hclim ![1, 1, 1 / 2 - s, 1 / 2 + s] (fun j => by fin_cases j <;> simp <;> linarith)).div_const (Price.dist (some H) 2 3))
    have hlimB := Real.continuous_exp.continuousAt.tendsto.comp
      ((hclim ![1, 1, 1 / 2 + s, 1 / 2 - s] (fun j => by fin_cases j <;> simp <;> linarith)).div_const (Price.dist (some H) 2 3))
    have hlimC := (Real.continuous_exp.continuousAt.tendsto.comp
      ((hclim ![1, 1, 1 / 2, 1 / 2] (fun j => by fin_cases j <;> norm_num)).div_const (Price.dist (some H) 2 3))).const_mul 2
    refine le_of_tendsto_of_tendsto (hlimA.add hlimB) hlimC ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    have hpm := hP_mid m hm
    let fac := Real.exp (-(Price.dist (some H) 0 1 * Real.log m / Price.dist (some H) 2 3))
    have hpm' := mul_le_mul_of_nonneg_left hpm
      (Real.exp_pos (-(Price.dist (some H) 0 1 * Real.log m / Price.dist (some H) 2 3))).le
    have hcomb : ∀ x : ℝ, fac * Real.exp (x / Price.dist (some H) 2 3) =
        Real.exp ((x - Price.dist (some H) 0 1 * Real.log m) / Price.dist (some H) 2 3) := fun x => by
      dsimp only [fac]; rw [← Real.exp_add]; congr 1; ring
    rw [mul_add, ← mul_assoc, mul_comm fac 2, mul_assoc, hcomb, hcomb, hcomb] at hpm'
    simpa only [Function.comp_apply, hupd] using hpm'
  -- Step 3: Use `(2 ↔ 3)` symmetry to conclude `c_asymp 0 1 ![1, 1, q, 1 - q] ≤ c_asymp 0 1 ![1, 1, 1/2, 1/2]`
  have hsym_eq : c_asymp 0 1 ![1, 1, 1 / 2 + s, 1 / 2 - s] = c_asymp 0 1 ![1, 1, 1 / 2 - s, 1 / 2 + s] := by
    have h := hsym23 ![1, 1, 1 / 2 - s, 1 / 2 + s] (fun j => by fin_cases j <;> simp <;> linarith)
    have hcomp : (![1, 1, 1 / 2 - s, 1 / 2 + s] : Fin 4 → ℝ) ∘ (Equiv.swap (2 : Fin 4) 3) =
        ![1, 1, 1 / 2 + s, 1 / 2 - s] := by
      funext j; fin_cases j <;> simp [Equiv.swap_apply_def]
    rwa [hcomp] at h
  rw [hsym_eq] at hc_mid
  have hexp_le : Real.exp (c_asymp 0 1 ![1, 1, 1 / 2 - s, 1 / 2 + s] / Price.dist (some H) 2 3) ≤
      Real.exp (c_asymp 0 1 ![1, 1, 1 / 2, 1 / 2] / Price.dist (some H) 2 3) := by linarith
  have hc_le : c_asymp 0 1 ![1, 1, 1 / 2 - s, 1 / 2 + s] ≤ c_asymp 0 1 ![1, 1, 1 / 2, 1 / 2] :=
    le_of_mul_le_mul_right (by simpa [div_eq_mul_inv] using Real.exp_le_exp.mp hexp_le) (inv_pos.mpr hd23)
  rcases lt_or_gt_of_ne hq_half with hlt | hgt
  · have hs_eq : s = 1 / 2 - q := by dsimp only [s]; rw [abs_of_neg (by linarith)]; ring
    have hv : (![1, 1, 1 / 2 - s, 1 / 2 + s] : Fin 4 → ℝ) = ![1, 1, q, 1 - q] := by
      funext j; fin_cases j <;> simp [hs_eq]; ring
    rwa [hv] at hc_le
  · have hs_eq : s = q - 1 / 2 := by dsimp only [s]; rw [abs_of_pos (by linarith)]
    have hv : (![1, 1, 1 / 2 + s, 1 / 2 - s] : Fin 4 → ℝ) = ![1, 1, q, 1 - q] := by
      funext j; fin_cases j <;> simp [hs_eq]; ring
    rw [← hv, hsym_eq]; exact hc_le

private lemma log_linear_max {B c t : ℝ} (hB : 0 < B) (hc : 0 < c) (ht : 0 < t) :
    B * Real.log t - c * t ≤ B * Real.log (B / c) - B := by
  have h1 : Real.log (t / (B / c)) ≤ t / (B / c) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ht (div_pos hB hc))
  have h2 : Real.log (t / (B / c)) = Real.log t - Real.log (B / c) :=
    Real.log_div ht.ne' (div_pos hB hc).ne'
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hB.le
  have h4 : B * (t / (B / c) - 1) = c * t - B := by field_simp [hB.ne', hc.ne']
  linarith

private lemma lemma_4_3_c01_sup {K : Type} [Field K] [Infinite K]
    (H : ScalePrice K 4 (by omega)) {b : ℝ} (hb : 0 < b)
    (hdist : ∀ i j : Fin 4, i ≠ j → Price.dist (some H) i j = (![1, 1, b, b] : Fin 4 → ℝ) i + (![1, 1, b, b] : Fin 4 → ℝ) j)
    (P_prof : Fin 4 → (Fin 4 → ℝ) → ℝ) (c_asymp : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hPlim : ∀ (ℓ : Fin 4) (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun N : ℕ =>
        Price.eval (some H) (polyMulKObj K ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
        H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t)))
    (hPcont : ContinuousOn (P_prof 0) { t : Fin 4 → ℝ | ∀ j, 0 < t j })
    (hc_indep : ∀ (t t' : Fin 4 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
      (∀ j, j ≠ 0 → j ≠ 1 → t j = t' j) → c_asymp 0 1 t = c_asymp 0 1 t')
    (hc_scale : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
      c_asymp 0 1 (fun j => lam * t j) = c_asymp 0 1 t + (H.scale - Price.dist (some H) 0 1) * Real.log lam)
    (hclim : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun m : ℝ => P_prof 0 (Function.update t 1 m) - Price.dist (some H) 0 1 * Real.log m)
        atTop (𝓝 (c_asymp 0 1 t)))
    (hsym23 : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      c_asymp 0 1 (t ∘ (Equiv.swap (2 : Fin 4) 3)) = c_asymp 0 1 t) :
    let b₂₃ : ℝ := 2 * b ^ 2 / (1 + b)
    let Δ₄ : ℝ := H.scale - (2 + b₂₃)
    let B₂₃ : ℝ := H.scale - 2
    let u : Fin 4 → ℝ := ![1 / (1 + b), 1 / (1 + b), b / (1 + b), b / (1 + b)]
    (∀ t₂ t₃ : ℝ, 0 < t₂ → 0 < t₃ →
      c_asymp 0 1 ![1, 1, t₂, t₃] - b * (t₂ + t₃) ≤
        c_asymp 0 1 u + B₂₃ * Real.log (1 + Δ₄ / b₂₃) - B₂₃) ∧
    (0 < B₂₃ / (2 * b) ∧
      c_asymp 0 1 ![1, 1, B₂₃ / (2 * b), B₂₃ / (2 * b)] - b * (B₂₃ / (2 * b) + B₂₃ / (2 * b)) =
        c_asymp 0 1 u + B₂₃ * Real.log (1 + Δ₄ / b₂₃) - B₂₃) := by
  intro b₂₃ Δ₄ B₂₃ u
  have hd01 : Price.dist (some H) 0 1 = 2 := by
    have := hdist 0 1 (by decide); simp at this; linarith
  have hd23 : Price.dist (some H) 2 3 = 2 * b := by
    have := hdist 2 3 (by decide); simp at this; linarith
  have hb₂₃_pos : 0 < b₂₃ := by positivity
  have hΔ₄_nn : 0 ≤ Δ₄ := by
    have hlow := SimpleOmega94.kstar_upper_and_rigidity.2.1.2.1 K H b hb hdist
    dsimp only [Δ₄, b₂₃]; linarith
  have hB₂₃_eq : B₂₃ = b₂₃ + Δ₄ := by dsimp only [B₂₃, Δ₄]; ring
  have hB₂₃_pos : 0 < B₂₃ := by linarith
  have hu_pos : ∀ j : Fin 4, 0 < u j := fun j => by
    fin_cases j <;> simp [u] <;> positivity
  have hc_u_half : c_asymp 0 1 u = c_asymp 0 1 ![1, 1, 1 / 2, 1 / 2] + B₂₃ * Real.log (2 * b / (1 + b)) := by
    have hlam : 0 < 2 * b / (1 + b) := by positivity
    have h1 := hc_scale ![1, 1, 1 / 2, 1 / 2] (fun j => by fin_cases j <;> norm_num) (2 * b / (1 + b)) hlam
    have h2 : c_asymp 0 1 (fun j => (2 * b / (1 + b)) * (![1, 1, 1 / 2, 1 / 2] : Fin 4 → ℝ) j) = c_asymp 0 1 u := by
      refine hc_indep _ u (fun j => by fin_cases j <;> simp <;> try positivity) hu_pos fun j h0 h1' => ?_
      fin_cases j
      · exact absurd rfl h0
      · exact absurd rfl h1'
      · simp [u]; ring
      · simp [u]; ring
    rw [h2, hd01] at h1; exact h1
  have hlog_ratio : Real.log (B₂₃ / b) - Real.log (2 * b / (1 + b)) = Real.log (1 + Δ₄ / b₂₃) := by
    have h1 : (B₂₃ / b) / (2 * b / (1 + b)) = 1 + Δ₄ / b₂₃ := by
      rw [hB₂₃_eq]; dsimp only [b₂₃]; field_simp [hb.ne', (show (1 : ℝ) + b ≠ 0 by linarith)]
    rw [← Real.log_div (div_pos hB₂₃_pos hb).ne' (ne_of_gt (by positivity : (0 : ℝ) < 2 * b / (1 + b))), h1]
  constructor
  · intro t₂ t₃ ht₂ ht₃
    let S : ℝ := t₂ + t₃
    have hS : 0 < S := by linarith
    have hq0 : 0 < t₂ / S := div_pos ht₂ hS
    have hq1 : t₂ / S < 1 := (div_lt_one hS).mpr (by linarith)
    have h1mq : 1 - t₂ / S = t₃ / S := by dsimp only [S]; field_simp [hS.ne']; ring
    have hscale : c_asymp 0 1 ![1, 1, t₂, t₃] = c_asymp 0 1 ![1, 1, t₂ / S, 1 - t₂ / S] + B₂₃ * Real.log S := by
      have h1 := hc_scale ![1, 1, t₂ / S, 1 - t₂ / S] (fun j => by fin_cases j <;> simp <;> linarith) S hS
      have h2 : c_asymp 0 1 (fun j => S * (![1, 1, t₂ / S, 1 - t₂ / S] : Fin 4 → ℝ) j) = c_asymp 0 1 ![1, 1, t₂, t₃] := by
        refine hc_indep _ _ (fun j => by fin_cases j <;> simp <;> nlinarith)
          (fun j => by fin_cases j <;> simp <;> linarith) fun j h0 h1' => ?_
        fin_cases j
        · exact absurd rfl h0
        · exact absurd rfl h1'
        · simp [mul_div_cancel₀ _ hS.ne']
        · simp [h1mq, mul_div_cancel₀ _ hS.ne']
      rw [h2, hd01] at h1; exact h1
    have hmax := diag_concavity_c01_max H (by linarith) (by linarith) P_prof c_asymp hPlim hPcont hclim hsym23 hq0 hq1
    have hopt := log_linear_max hB₂₃_pos hb hS
    rw [hscale, hc_u_half, ← hlog_ratio]
    linarith
  · refine ⟨by positivity, ?_⟩
    have hS : 0 < B₂₃ / b := div_pos hB₂₃_pos hb
    have h1 := hc_scale ![1, 1, 1 / 2, 1 / 2] (fun j => by fin_cases j <;> norm_num) (B₂₃ / b) hS
    have h2 : c_asymp 0 1 (fun j => (B₂₃ / b) * (![1, 1, 1 / 2, 1 / 2] : Fin 4 → ℝ) j) =
        c_asymp 0 1 ![1, 1, B₂₃ / (2 * b), B₂₃ / (2 * b)] := by
      refine hc_indep _ _ (fun j => by fin_cases j <;> simp <;> positivity)
        (fun j => by fin_cases j <;> simp <;> positivity) fun j h0 h1' => ?_
      fin_cases j
      · exact absurd rfl h0
      · exact absurd rfl h1'
      · simp; ring
      · simp; ring
    rw [h2, hd01] at h1
    rw [h1, hc_u_half, ← hlog_ratio]
    have hlin : b * (B₂₃ / (2 * b) + B₂₃ / (2 * b)) = B₂₃ := by field_simp [hb.ne']; ring
    rw [hlin]; ring

end SimpleOmega94.FourStarDiagConcavity

theorem solution
    (K : Type) [Field K] [Infinite K]
    (H : SimpleOmega94.ScalePrice K 4 (by omega)) (b : ℝ) (hb : 0 < b)
    (hdist : ∀ i j : Fin 4, i ≠ j →
      SimpleOmega94.Price.dist (some H) i j =
        (![1, 1, b, b] : Fin 4 → ℝ) i + (![1, 1, b, b] : Fin 4 → ℝ) j)
    (P_prof : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (c_asymp : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hPlim : ∀ (ℓ : Fin 4) (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun N : ℕ =>
        SimpleOmega94.Price.eval (some H) (SimpleOmega94.polyMulKObj K ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
        H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t)))
    (hPcont : ContinuousOn (P_prof 0) { t : Fin 4 → ℝ | ∀ j, 0 < t j })
    (hc_indep : ∀ (t t' : Fin 4 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
      (∀ j, j ≠ 0 → j ≠ 1 → t j = t' j) → c_asymp 0 1 t = c_asymp 0 1 t')
    (hc_scale : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
      c_asymp 0 1 (fun j => lam * t j) =
        c_asymp 0 1 t + (H.scale - SimpleOmega94.Price.dist (some H) 0 1) * Real.log lam)
    (hclim : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun m : ℝ => P_prof 0 (Function.update t 1 m) - SimpleOmega94.Price.dist (some H) 0 1 * Real.log m)
        atTop (𝓝 (c_asymp 0 1 t)))
    (hsym23 : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      c_asymp 0 1 (t ∘ (Equiv.swap (2 : Fin 4) 3)) = c_asymp 0 1 t) :
    let b₂₃ : ℝ := 2 * b ^ 2 / (1 + b)
    let Δ₄ : ℝ := H.scale - (2 + b₂₃)
    let B₂₃ : ℝ := H.scale - 2
    let u : Fin 4 → ℝ := ![1 / (1 + b), 1 / (1 + b), b / (1 + b), b / (1 + b)]
    (∀ t₂ t₃ : ℝ, 0 < t₂ → 0 < t₃ →
      c_asymp 0 1 ![1, 1, t₂, t₃] - b * (t₂ + t₃) ≤
        c_asymp 0 1 u + B₂₃ * Real.log (1 + Δ₄ / b₂₃) - B₂₃) ∧
    (0 < B₂₃ / (2 * b) ∧
      c_asymp 0 1 ![1, 1, B₂₃ / (2 * b), B₂₃ / (2 * b)] - b * (B₂₃ / (2 * b) + B₂₃ / (2 * b)) =
        c_asymp 0 1 u + B₂₃ * Real.log (1 + Δ₄ / b₂₃) - B₂₃) :=
  SimpleOmega94.FourStarDiagConcavity.lemma_4_3_c01_sup H hb hdist P_prof c_asymp
    hPlim hPcont hc_indep hc_scale hclim hsym23
