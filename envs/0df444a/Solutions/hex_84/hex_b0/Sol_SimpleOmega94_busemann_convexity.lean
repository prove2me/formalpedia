-- Prove2me | solution 1 for SimpleOmega94.busemann_convexity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T13:04:06.843304+00:00
-- url     : https://prove2.me/submissions/993d1e23-c0ab-4b33-9270-de9f782fcfbf

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Theorems.hex_72.hex_84.Thm_SimpleOmega94_price_basics
import Theorems.hex_03.hex_d2.Thm_SimpleOmega94_price_extension_amalgamation
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

open PiTensorProduct TensorProduct BigOperators Filter Topology
open scoped Classical

namespace SimpleOmega94.BusemannConvexity

/-! ## Section 1: Price basics shortcuts, `coordTensor`, `relabelObj`, and leg transport -/

private lemma price_scale_nonneg {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd) :
    0 ≤ P.scale :=
  (SimpleOmega94.price_basics.1 K hd P).1

private lemma price_eval_nonneg {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X : MME.TensorObj K d} (hX : X.t ≠ 0) : 0 ≤ P.eval X :=
  (SimpleOmega94.price_basics.1 K hd P).2.1 X hX

private lemma price_eval_mono {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X Y : MME.TensorObj K d} (h : MME.TensorObj.Restrict X Y) (hX : X.t ≠ 0) :
    P.eval X ≤ P.eval Y :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.1 X Y h hX

private lemma price_eval_kron {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X Y : MME.TensorObj K d} (hX : X.t ≠ 0) (hY : Y.t ≠ 0) :
    P.eval (MME.TensorObj.kron X Y) = P.eval X + P.eval Y :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.2.1 X Y hX hY

private lemma price_eval_kronPow {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X : MME.TensorObj K d} (n : ℕ) (hX : X.t ≠ 0) :
    P.eval (kronPow X n) = (n : ℝ) * P.eval X :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.2.2.1 X n hX

private lemma price_eval_diagObj {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {q : ℕ} (hq : 0 < q) :
    P.eval (MME.TensorObj.diagObj K d q) = P.scale * Real.log (q : ℝ) :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.2.2.2.1 q hq

private lemma price_sum_bound {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (n : Fin d → ℕ) {m : ℕ} (hm : 0 < m)
    (f : Fin m → PiTensorProduct K (finSpace K n)) (B : ℝ)
    (hsum : (∑ j : Fin m, f j) ≠ 0)
    (hB : ∀ j : Fin m, f j ≠ 0 → P.eval (mkFinObj K n (f j)) ≤ B) :
    P.eval (mkFinObj K n (∑ j : Fin m, f j)) ≤ B + P.scale * Real.log (m : ℝ) :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.2.2.2.2 n hm f B hsum hB

private lemma price_dist_self {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (i : Fin d) : P.dist i i = 0 :=
  (SimpleOmega94.price_basics.2.2.1 K hd P).1 i

private lemma price_dist_nonneg {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (i j : Fin d) : 0 ≤ P.dist i j :=
  (SimpleOmega94.price_basics.2.2.1 K hd P).2.1 i j

private lemma price_dist_symm {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (i j : Fin d) : P.dist i j = P.dist j i :=
  (SimpleOmega94.price_basics.2.2.1 K hd P).2.2.1 i j

private lemma price_dist_tri {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (i j k : Fin d) : P.dist i k ≤ P.dist i j + P.dist j k :=
  (SimpleOmega94.price_basics.2.2.1 K hd P).2.2.2.1 i j k

private lemma price_eval_edgeObj {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (i j : Fin d) {q : ℕ} (hq : 0 < q) :
    P.eval (edgeObj K d i j q) = P.dist i j * Real.log (q : ℝ) :=
  (SimpleOmega94.price_basics.2.2.1 K hd P).2.2.2.2.2 i j q hq

private lemma price_eval_oneObj {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd) :
    P.eval MME.TensorObj.oneObj = 0 := by
  have h := price_eval_edgeObj P ⟨0, by omega⟩ ⟨0, by omega⟩ (q := 1) (by omega)
  have hdef : edgeObj K d ⟨0, by omega⟩ ⟨0, by omega⟩ 1 = MME.TensorObj.oneObj := by
    unfold edgeObj; rw [dif_pos rfl]
  rw [hdef, Nat.cast_one, Real.log_one, mul_zero] at h
  exact h

private lemma t_ne_zero_of_restrict {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K d} (h : MME.TensorObj.Restrict X Y) (hX : X.t ≠ 0) : Y.t ≠ 0 := by
  intro hY
  obtain ⟨f, hf⟩ := h
  rw [hY, map_zero] at hf
  exact hX hf.symm

private lemma t_ne_zero_of_iso {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K d} (h : MME.TensorObj.Isomorphic X Y) : X.t ≠ 0 ↔ Y.t ≠ 0 :=
  ⟨t_ne_zero_of_restrict h.1, t_ne_zero_of_restrict h.2⟩

private lemma price_eval_congr_iso {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) {X Y : MME.TensorObj K d}
    (h : MME.TensorObj.Isomorphic X Y) (hX : X.t ≠ 0) : P.eval X = P.eval Y := by
  have hY : Y.t ≠ 0 := (t_ne_zero_of_iso h).mp hX
  exact le_antisymm (price_eval_mono P h.1 hX) (price_eval_mono P h.2 hY)

private lemma kron_restrict_compat {K : Type} [Field K] {d : ℕ}
    {X X' Y Y' : MME.TensorObj K d}
    (hX : MME.TensorObj.Restrict X X') (hY : MME.TensorObj.Restrict Y Y') :
    MME.TensorObj.Restrict (MME.TensorObj.kron X Y) (MME.TensorObj.kron X' Y') := by
  have h1 : MME.TensorQ.toQ (MME.TensorObj.kron X Y) =
      MME.TensorQ.toQ X * MME.TensorQ.toQ Y := (MME.TensorQ.toQ_mul X Y).symm
  have h2 : MME.TensorQ.toQ (MME.TensorObj.kron X' Y') =
      MME.TensorQ.toQ X' * MME.TensorQ.toQ Y' := (MME.TensorQ.toQ_mul X' Y').symm
  obtain ⟨f, hf⟩ := hX
  obtain ⟨g, hg⟩ := hY
  refine ⟨fun i => TensorProduct.map (f i) (g i), ?_⟩
  show PiTensorProduct.map (fun i => TensorProduct.map (f i) (g i))
      (MME.interchange X'.t Y'.t) = MME.interchange X.t Y.t
  rw [← hf, ← hg]
  have hcomp : ∀ (a : PiTensorProduct K X'.V) (b : PiTensorProduct K Y'.V),
      PiTensorProduct.map (fun i => TensorProduct.map (f i) (g i)) (MME.interchange a b) =
        MME.interchange (PiTensorProduct.map f a) (PiTensorProduct.map g b) := by
    intro a b
    induction a using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, map_smul, LinearMap.smul_apply]
      congr 1
      induction b using PiTensorProduct.induction_on with
      | smul_tprod c' w =>
        rw [map_smul, map_smul, map_smul, map_smul]
        congr 1
        simp only [MME.interchange, PiTensorProduct.lift.tprod, MME.interchangeOuter,
          MultilinearMap.coe_mk, MME.interchangeInner, PiTensorProduct.map_tprod,
          TensorProduct.map_tmul]
      | add b₁ b₂ ih1 ih2 =>
        rw [map_add, map_add, map_add, map_add, ih1, ih2]
    | add a₁ a₂ ih1 ih2 =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply, ih1, ih2]
  exact hcomp X'.t Y'.t

private lemma kron_iso_compat {K : Type} [Field K] {d : ℕ}
    {X X' Y Y' : MME.TensorObj K d}
    (hX : MME.TensorObj.Isomorphic X X') (hY : MME.TensorObj.Isomorphic Y Y') :
    MME.TensorObj.Isomorphic (MME.TensorObj.kron X Y) (MME.TensorObj.kron X' Y') :=
  ⟨kron_restrict_compat hX.1 hY.1, kron_restrict_compat hX.2 hY.2⟩

private lemma kronPow_iso_compat {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K d} (h : MME.TensorObj.Isomorphic X Y) (n : ℕ) :
    MME.TensorObj.Isomorphic (kronPow X n) (kronPow Y n) := by
  induction n with
  | zero => exact MME.TensorObj.Isomorphic.refl _
  | succ n ih => exact kron_iso_compat ih h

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
      simp [b, B, Pi.basisFun_repr]
    have := LinearMap.congr_fun key t
    simpa [Module.Basis.coord_apply] using this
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

private noncomputable def coordVec {K : Type} [Field K] {d : ℕ} (n : Fin d → ℕ)
    (c : (∀ s : Fin d, Fin (n s)) → K) : PiTensorProduct K (finSpace K n) :=
  ∑ idx : ∀ s : Fin d, Fin (n s),
    c idx • PiTensorProduct.tprod K (s := finSpace K n) (fun s => Pi.single (idx s) (1 : K))

private lemma coordTensor_eq_mkFinObj {K : Type} [Field K] {d : ℕ} (n : Fin d → ℕ)
    (c : (∀ s : Fin d, Fin (n s)) → K) :
    coordTensor K n c = mkFinObj K n (coordVec n c) := rfl

private lemma coordVec_add {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (c₁ c₂ : (∀ s : Fin d, Fin (n s)) → K) :
    coordVec n (fun idx => c₁ idx + c₂ idx) = coordVec n c₁ + coordVec n c₂ := by
  simp only [coordVec, add_smul, Finset.sum_add_distrib]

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

private lemma exists_iso_coordTensor {K : Type} [Field K] {d : ℕ} (X : MME.TensorObj K d) :
    ∃ (c : (∀ s : Fin d, Fin (Module.finrank K (X.V s))) → K),
      MME.TensorObj.Isomorphic X (coordTensor K (fun s => Module.finrank K (X.V s)) c) := by
  let _ := X.acg; let _ := X.mod; let _ := X.fin
  let n : Fin d → ℕ := fun s => Module.finrank K (X.V s)
  let b : ∀ s : Fin d, Module.Basis (Fin (n s)) K (X.V s) := fun s => Module.finBasis K (X.V s)
  let e : ∀ s : Fin d, X.V s ≃ₗ[K] finSpace K n s := fun s => (b s).equivFun
  let t' : PiTensorProduct K (finSpace K n) := PiTensorProduct.map (fun s => (e s).toLinearMap) X.t
  let c : (∀ s : Fin d, Fin (n s)) → K := fun idx =>
    (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t')
  have ht' : t' = (coordTensor K n c).t := coordTensor_eq_t t'
  refine ⟨c, ⟨fun s => (e s).symm.toLinearMap, ?_⟩, ⟨fun s => (e s).toLinearMap, ht'⟩⟩
  show PiTensorProduct.map (fun s => (e s).symm.toLinearMap) (coordTensor K n c).t = X.t
  rw [← ht']
  dsimp only [t']
  rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hid : (fun s => (e s).symm.toLinearMap ∘ₗ (e s).toLinearMap) =
      (fun s => (LinearMap.id : X.V s →ₗ[K] X.V s)) := by
    funext s; ext v; simp
  rw [hid, PiTensorProduct.map_id]; rfl

private lemma coordTensor_reindex_iso {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ : Fin d → ℕ} (σ : ∀ s : Fin d, Fin (n₁ s) ≃ Fin (n₂ s))
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K)
    (hc : ∀ idx, c₁ idx = c₂ (fun s => σ s (idx s))) :
    MME.TensorObj.Isomorphic (coordTensor K n₁ c₁) (coordTensor K n₂ c₂) := by
  constructor
  · rw [coordTensor_restrict_iff]
    refine ⟨fun s i j => if σ s i = j then 1 else 0, fun idx₁ => ?_⟩
    rw [Finset.sum_eq_single (fun s => σ s (idx₁ s))]
    · simp [hc]
    · intro idx₂ _ hne
      have hex : ∃ s, σ s (idx₁ s) ≠ idx₂ s := by
        by_contra hall; push Not at hall; exact hne (funext fun s => (hall s).symm)
      obtain ⟨s₀, hs₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [coordTensor_restrict_iff]
    refine ⟨fun s j i => if (σ s).symm j = i then 1 else 0, fun idx₂ => ?_⟩
    rw [Finset.sum_eq_single (fun s => (σ s).symm (idx₂ s))]
    · simp [hc]
    · intro idx₁ _ hne
      have hex : ∃ s, (σ s).symm (idx₂ s) ≠ idx₁ s := by
        by_contra hall; push Not at hall; exact hne (funext fun s => (hall s).symm)
      obtain ⟨s₀, hs₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma oneObj_eq_coordTensor_iso (K : Type) [Field K] (d : ℕ) :
    MME.TensorObj.Isomorphic (MME.TensorObj.oneObj : MME.TensorObj K d)
      (coordTensor K (fun _ => 1) (fun _ => 1)) := by
  let fwd : ∀ s : Fin d, (coordTensor K (fun _ : Fin d => 1) (fun _ => 1)).V s →ₗ[K]
      (MME.TensorObj.oneObj : MME.TensorObj K d).V s := fun _ => LinearMap.proj 0
  let bwd : ∀ s : Fin d, (MME.TensorObj.oneObj : MME.TensorObj K d).V s →ₗ[K]
      (coordTensor K (fun _ : Fin d => 1) (fun _ => 1)).V s := fun _ =>
    { toFun := fun a _ => a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsum : ((coordTensor K (fun _ : Fin d => 1) (fun _ => 1)).t :
        PiTensorProduct K (finSpace K (fun _ : Fin d => 1))) =
      PiTensorProduct.tprod K (s := finSpace K (fun _ : Fin d => 1))
        (fun _ => Pi.single (0 : Fin 1) (1 : K)) := by
    change ∑ idx : ∀ _ : Fin d, Fin 1, (1 : K) • PiTensorProduct.tprod K _ = _
    rw [Finset.sum_eq_single (fun _ => (0 : Fin 1))]
    · simp
    · intro idx _ hne; exact absurd (funext fun s => Subsingleton.elim (idx s) 0) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · refine ⟨fwd, ?_⟩
    change PiTensorProduct.map fwd ((coordTensor K (fun _ : Fin d => 1) (fun _ => 1)).t :
        PiTensorProduct K (finSpace K (fun _ : Fin d => 1))) = _
    rw [hsum]
    erw [PiTensorProduct.map_tprod]
    rfl
  · refine ⟨bwd, ?_⟩
    change PiTensorProduct.map bwd (PiTensorProduct.tprod K fun _ : Fin d => (1 : K)) =
      ((coordTensor K (fun _ : Fin d => 1) (fun _ => 1)).t :
        PiTensorProduct K (finSpace K (fun _ : Fin d => 1)))
    rw [hsum]
    erw [PiTensorProduct.map_tprod]
    congr 1; funext s
    change (fun _ : Fin 1 => (1 : K)) = Pi.single (0 : Fin 1) (1 : K)
    ext i; fin_cases i; simp

private lemma oneObj_t_ne_zero (K : Type) [Field K] (d : ℕ) :
    (MME.TensorObj.oneObj : MME.TensorObj K d).t ≠ 0 := by
  rw [t_ne_zero_of_iso (oneObj_eq_coordTensor_iso K d), coordTensor_t_ne_zero_iff]
  exact ⟨fun _ => 0, one_ne_zero⟩

private lemma edgeObj_eq_coordTensor_iso {K : Type} [Field K] {d : ℕ} {i j : Fin d}
    (hij : i ≠ j) (q : ℕ) :
    MME.TensorObj.Isomorphic (edgeObj K d i j q)
      (coordTensor K (fun s => if s = i ∨ s = j then q else 1) fun idx =>
        if (idx i).1 = (idx j).1 then 1 else 0) := by
  let dims : Fin d → ℕ := fun s => if s = i ∨ s = j then q else 1
  let tEdge : PiTensorProduct K (finSpace K dims) :=
    ∑ k : Fin q, PiTensorProduct.tprod K (s := finSpace K dims) fun s =>
      if hs : s = i ∨ s = j then
        Pi.single (⟨k.1, by simp only [dims, if_pos hs]; exact k.2⟩ : Fin (dims s)) (1 : K)
      else
        Pi.single (⟨0, by simp only [dims, if_neg hs]; omega⟩ : Fin (dims s)) (1 : K)
  have hdef : edgeObj K d i j q = mkFinObj K dims tEdge := by
    unfold edgeObj; rw [dif_neg hij]
  have ht_eq : tEdge =
      (coordTensor K dims fun idx => if (idx i).1 = (idx j).1 then (1 : K) else 0).t := by
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord]
    dsimp only [tEdge]
    rw [map_sum, map_sum]
    have hi_dim : dims i = q := by simp [dims]
    let k₀ : Fin q := ⟨(idx i).1, hi_dim ▸ (idx i).2⟩
    by_cases heq : (idx i).1 = (idx j).1
    · rw [if_pos heq, Finset.sum_eq_single k₀]
      · rw [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod]
        refine Finset.prod_eq_one fun s _ => ?_
        simp only [LinearMap.proj_apply]
        by_cases hs : s = i ∨ s = j
        · rw [dif_pos hs]
          rcases hs with rfl | rfl
          · have hfin : (⟨k₀.1, by simp only [dims, if_pos (Or.inl rfl)]; exact k₀.2⟩ : Fin (dims s)) = idx s :=
              Fin.ext rfl
            rw [hfin, Pi.single_eq_same]
          · have hfin : (⟨k₀.1, by simp only [dims, if_pos (Or.inr rfl)]; exact k₀.2⟩ : Fin (dims s)) = idx s :=
              Fin.ext heq
            rw [hfin, Pi.single_eq_same]
        · rw [dif_neg hs]
          have hdim1 : dims s = 1 := by simp [dims, hs]
          have hfin : (⟨0, by simp only [dims, if_neg hs]; omega⟩ : Fin (dims s)) = idx s := by
            apply Fin.ext; have := (idx s).2; omega
          rw [hfin, Pi.single_eq_same]
      · intro k _ hk
        rw [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have hne : (idx i) ≠ ⟨k.1, by simp only [dims, if_pos (Or.inl rfl)]; exact k.2⟩ := by
          intro h; apply hk; exact Fin.ext (congrArg Fin.val h).symm
        simp only [LinearMap.proj_apply, true_or, ↓reduceDIte]
        exact Pi.single_eq_of_ne (M := fun _ => K) hne (1 : K)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg heq]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod]
      by_cases hki : (idx i).1 = k.1
      · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        have hne : idx j ≠ ⟨k.1, by simp only [dims, if_pos (Or.inr rfl)]; exact k.2⟩ := by
          intro h; exact heq (hki.trans (congrArg Fin.val h).symm)
        simp only [LinearMap.proj_apply, or_true, ↓reduceDIte]
        exact Pi.single_eq_of_ne (M := fun _ => K) hne (1 : K)
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have hne : idx i ≠ ⟨k.1, by simp only [dims, if_pos (Or.inl rfl)]; exact k.2⟩ := by
          intro h; exact hki (congrArg Fin.val h)
        simp only [LinearMap.proj_apply, true_or, ↓reduceDIte]
        exact Pi.single_eq_of_ne (M := fun _ => K) hne (1 : K)
  have hmk : mkFinObj K dims tEdge =
      coordTensor K dims (fun idx => if (idx i).1 = (idx j).1 then 1 else 0) := by
    rw [coordTensor_eq_mkFinObj]
    exact congrArg (mkFinObj K dims) ht_eq
  rw [hdef, hmk]
  exact MME.TensorObj.Isomorphic.refl _

private lemma edgeObj_t_ne_zero {K : Type} [Field K] {d : ℕ} (i j : Fin d) {q : ℕ} (hq : 0 < q) :
    (edgeObj K d i j q).t ≠ 0 := by
  by_cases hij : i = j
  · have hdef : edgeObj K d i j q = MME.TensorObj.oneObj := by unfold edgeObj; rw [dif_pos hij]
    rw [hdef]; exact oneObj_t_ne_zero K d
  · rw [t_ne_zero_of_iso (edgeObj_eq_coordTensor_iso hij q), coordTensor_t_ne_zero_iff]
    refine ⟨fun s => ⟨0, by by_cases hs : s = i ∨ s = j <;> simp [hs, hq]⟩, ?_⟩
    simp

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
    change PiTensorProduct.map bwd
      (MME.interchange (∑ i₁, c₁ i₁ • PiTensorProduct.tprod K _) (∑ i₂, c₂ i₂ • PiTensorProduct.tprod K _)) =
      ∑ idx : ∀ s, Fin (n₁ s * n₂ s), _ • PiTensorProduct.tprod K _
    rw [map_sum]
    simp only [LinearMap.sum_apply, map_sum, map_smul, LinearMap.smul_apply,
      hinter, PiTensorProduct.map_tprod, hbwd_single, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (f := fun i₂ i₁ => _), ← Fintype.sum_prod_type',
      ← Equiv.sum_comp (eSplit.trans eIdx)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [eSplit, eIdx, Equiv.arrowProdEquivProdArrow, mul_comm]

private lemma coordTensor_kronPow_iso {K : Type} [Field K] {d : ℕ}
    {n : Fin d → ℕ} (c : (∀ s : Fin d, Fin (n s)) → K) (k : ℕ) :
    ∃ c' : (∀ s : Fin d, Fin (n s ^ k)) → K,
      MME.TensorObj.Isomorphic (kronPow (coordTensor K n c) k)
        (coordTensor K (fun s => n s ^ k) c') := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, ?_⟩
    exact (oneObj_eq_coordTensor_iso K d).trans
      (coordTensor_reindex_iso (fun s => finCongr (pow_zero (n s)).symm) _ _ fun _ => rfl)
  | succ k ih =>
    obtain ⟨ck, hck⟩ := ih
    refine ⟨fun idx =>
      ck (fun s => (finProdFinEquiv.symm (idx s)).1) *
      c (fun s => (finProdFinEquiv.symm (idx s)).2), ?_⟩
    have hstep := kron_iso_compat hck (MME.TensorObj.Isomorphic.refl (coordTensor K n c))
    have hmul := coordTensor_kron_iso ck c
    have hpow : (fun s : Fin d => n s ^ k * n s) = (fun s => n s ^ (k + 1)) := by
      funext s; rw [pow_succ]
    refine hstep.trans (hmul.trans ?_)
    exact coordTensor_reindex_iso (fun s => finCongr (pow_succ (n s) k).symm) _ _ (fun idx => by rfl)

private lemma relabel_restrict {K : Type} [Field K] {d d' : ℕ} (f : Fin d → Fin d')
    {X Y : MME.TensorObj K d} (h : MME.TensorObj.Restrict X Y) :
    MME.TensorObj.Restrict (relabelObj K f X) (relabelObj K f Y) := by
  let _ := X.acg; let _ := X.mod; let _ := Y.acg; let _ := Y.mod
  obtain ⟨g, hg⟩ := h
  refine ⟨fun j => PiTensorProduct.map (fun i : { i : Fin d // f i = j } => g i.1), ?_⟩
  show PiTensorProduct.map (fun j => PiTensorProduct.map (fun i : { i : Fin d // f i = j } => g i.1))
    (PiTensorProduct.lift (relabelMultilinear K f Y) Y.t) =
    PiTensorProduct.lift (relabelMultilinear K f X) X.t
  rw [← hg]
  have hcomp : PiTensorProduct.map (fun j => PiTensorProduct.map (fun i : { i : Fin d // f i = j } => g i.1)) ∘ₗ
      PiTensorProduct.lift (relabelMultilinear K f Y) =
      PiTensorProduct.lift (relabelMultilinear K f X) ∘ₗ PiTensorProduct.map g := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext; intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
      PiTensorProduct.lift.tprod, PiTensorProduct.map_tprod, relabelMultilinear,
      MultilinearMap.coe_mk]
  exact LinearMap.congr_fun hcomp Y.t

private lemma relabel_iso_compat {K : Type} [Field K] {d d' : ℕ} (f : Fin d → Fin d')
    {X Y : MME.TensorObj K d} (h : MME.TensorObj.Isomorphic X Y) :
    MME.TensorObj.Isomorphic (relabelObj K f X) (relabelObj K f Y) :=
  ⟨relabel_restrict f h.1, relabel_restrict f h.2⟩

/-- Coordinate description of `relabelObj K f (coordTensor K n c)`. -/
private lemma relabelObj_coordTensor_iso {K : Type} [Field K] {d d' : ℕ}
    (f : Fin d → Fin d') {n : Fin d → ℕ} (c : (∀ s : Fin d, Fin (n s)) → K) :
    let n' : Fin d' → ℕ := fun j => Fintype.card (∀ i : { i : Fin d // f i = j }, Fin (n i.1))
    let e : ∀ j : Fin d', (∀ i : { i : Fin d // f i = j }, Fin (n i.1)) ≃ Fin (n' j) :=
      fun _ => Fintype.equivFin _
    MME.TensorObj.Isomorphic (relabelObj K f (coordTensor K n c))
      (coordTensor K n' fun idx' => c (fun s => (e (f s)).symm (idx' (f s)) ⟨s, rfl⟩)) := by
  intro n' e
  rw [coordTensor_eq_mkFinObj]
  let bFib : ∀ j : Fin d',
      Module.Basis (∀ i : { i : Fin d // f i = j }, Fin (n i.1)) K
        (PiTensorProduct K fun i : { i : Fin d // f i = j } => finSpace K n i.1) :=
    fun j => Basis.piTensorProduct (fun i => Pi.basisFun K (Fin (n i.1)))
  let b' : ∀ j : Fin d',
      Module.Basis (Fin (n' j)) K
        (PiTensorProduct K fun i : { i : Fin d // f i = j } => finSpace K n i.1) :=
    fun j => (bFib j).reindex (e j)
  let equivJ : ∀ j : Fin d',
      (PiTensorProduct K fun i : { i : Fin d // f i = j } => finSpace K n i.1) ≃ₗ[K]
        finSpace K n' j :=
    fun j => (b' j).equivFun
  let foldIdx : (∀ s : Fin d, Fin (n s)) → (∀ j : Fin d', Fin (n' j)) :=
    fun idx j => e j (fun i => idx i.1)
  let unfoldIdx : (∀ j : Fin d', Fin (n' j)) → (∀ s : Fin d, Fin (n s)) :=
    fun idx' s => (e (f s)).symm (idx' (f s)) ⟨s, rfl⟩
  have huf : ∀ idx, unfoldIdx (foldIdx idx) = idx := by
    intro idx; funext s
    simp [unfoldIdx, foldIdx]
  have hfu : ∀ idx', foldIdx (unfoldIdx idx') = idx' := by
    intro idx'; funext j
    have hfun : (fun i : { i : Fin d // f i = j } => unfoldIdx idx' i.1) = (e j).symm (idx' j) := by
      funext ⟨i, hi⟩
      dsimp only [unfoldIdx]
      subst hi
      rfl
    simp [foldIdx, hfun]
  let idxEquiv : (∀ s : Fin d, Fin (n s)) ≃ (∀ j : Fin d', Fin (n' j)) :=
    { toFun := foldIdx, invFun := unfoldIdx, left_inv := huf, right_inv := hfu }
  have hmap_single : ∀ idx : ∀ s : Fin d, Fin (n s),
      PiTensorProduct.map (fun j => (equivJ j).toLinearMap)
        (PiTensorProduct.lift (relabelMultilinear K f (mkFinObj K n (coordVec n c)))
          (PiTensorProduct.tprod K (s := finSpace K n) (fun s => Pi.single (idx s) (1 : K)))) =
        PiTensorProduct.tprod K (s := finSpace K n') (fun j => Pi.single (foldIdx idx j) (1 : K)) := by
    intro idx
    rw [PiTensorProduct.lift.tprod]
    simp only [relabelMultilinear, MultilinearMap.coe_mk]
    rw [PiTensorProduct.map_tprod]
    congr 1; funext j
    have hbasis : PiTensorProduct.tprod K
        (s := fun i : { i : Fin d // f i = j } => finSpace K n i.1)
        (fun i => Pi.single (idx i.1) (1 : K)) = b' j (foldIdx idx j) := by
      simp only [b', bFib, foldIdx, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
        Basis.piTensorProduct_apply, Pi.basisFun_apply]
    change (b' j).equivFun
      (PiTensorProduct.tprod K (s := fun i : { i : Fin d // f i = j } => finSpace K n i.1)
        (fun i => Pi.single (idx i.1) (1 : K))) = _
    rw [hbasis]
    ext r
    simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  have hfwd_t : PiTensorProduct.map (fun j => (equivJ j).toLinearMap)
      (relabelObj K f (mkFinObj K n (coordVec n c))).t =
      (coordTensor K n' fun idx' => c (unfoldIdx idx')).t := by
    change PiTensorProduct.map (fun j => (equivJ j).toLinearMap)
      (PiTensorProduct.lift (relabelMultilinear K f (mkFinObj K n (coordVec n c)))
        (∑ idx, c idx • PiTensorProduct.tprod K (s := finSpace K n)
          (fun s => Pi.single (idx s) (1 : K)))) = _
    rw [map_sum, map_sum]
    simp only [map_smul, hmap_single]
    rw [← Equiv.sum_comp idxEquiv.symm]
    refine Finset.sum_congr rfl fun idx' _ => ?_
    change c (unfoldIdx idx') •
      PiTensorProduct.tprod K (s := finSpace K n')
        (fun j => Pi.single (foldIdx (unfoldIdx idx') j) (1 : K)) = _
    rw [hfu idx']
  refine ⟨⟨fun j => (equivJ j).symm.toLinearMap, ?_⟩, ⟨fun j => (equivJ j).toLinearMap, hfwd_t⟩⟩
  have hinv : ∀ t : PiTensorProduct K
      (fun j : Fin d' => PiTensorProduct K fun i : { i : Fin d // f i = j } => finSpace K n i.1),
      PiTensorProduct.map (fun j => (equivJ j).symm.toLinearMap)
        (PiTensorProduct.map (fun j => (equivJ j).toLinearMap) t) = t := by
    intro t
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    have hid : (fun j => (equivJ j).symm.toLinearMap ∘ₗ (equivJ j).toLinearMap) =
        fun _ => LinearMap.id := by funext j; ext x; simp
    rw [hid, PiTensorProduct.map_id]; rfl
  change PiTensorProduct.map (fun j => (equivJ j).symm.toLinearMap)
    (coordTensor K n' fun idx' => c (unfoldIdx idx')).t = _
  rw [← hfwd_t]
  exact hinv _

private lemma relabelObj_t_ne_zero_iff {K : Type} [Field K] {d d' : ℕ}
    (f : Fin d → Fin d') (X : MME.TensorObj K d) :
    (relabelObj K f X).t ≠ 0 ↔ X.t ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_iso_coordTensor X
  rw [t_ne_zero_of_iso hc, t_ne_zero_of_iso (relabel_iso_compat f hc),
    t_ne_zero_of_iso (relabelObj_coordTensor_iso f c),
    coordTensor_t_ne_zero_iff, coordTensor_t_ne_zero_iff]
  constructor
  · rintro ⟨idx', h⟩; exact ⟨_, h⟩
  · rintro ⟨idx, h⟩
    refine ⟨fun j => Fintype.equivFin _ (fun i => idx i.1), ?_⟩
    convert h using 1
    congr 1; funext s; simp

private lemma relabelObj_id_iso {K : Type} [Field K] {d : ℕ} (X : MME.TensorObj K d) :
    MME.TensorObj.Isomorphic (relabelObj K id X) X := by
  obtain ⟨c, hc⟩ := exists_iso_coordTensor X
  refine (relabel_iso_compat id hc).trans ((relabelObj_coordTensor_iso id c).trans ?_)
  refine (coordTensor_reindex_iso ?_ _ c ?_).trans hc.symm
  · intro s
    let e := Fintype.equivFin (∀ i : { i : Fin d // id i = s }, Fin (Module.finrank K (X.V i.1)))
    exact e.symm.trans
      { toFun := fun g => g ⟨s, rfl⟩
        invFun := fun v ⟨i, hi⟩ =>
          finCongr (congrArg (fun x => Module.finrank K (X.V x)) hi.symm) v
        left_inv := fun g => by
          funext ⟨i, hi⟩; dsimp only [id] at hi; subst hi; rfl
        right_inv := fun v => rfl }
  · intro idx; rfl

private lemma relabelObj_comp_iso {K : Type} [Field K] {d₁ d₂ d₃ : ℕ}
    (f : Fin d₁ → Fin d₂) (g : Fin d₂ → Fin d₃) (X : MME.TensorObj K d₁) :
    MME.TensorObj.Isomorphic (relabelObj K g (relabelObj K f X)) (relabelObj K (g ∘ f) X) := by
  let _ := X.acg; let _ := X.mod; let _ := X.fin
  let bX := fun i : Fin d₁ => Module.Free.chooseBasis K (X.V i)
  let I := fun i : Fin d₁ => Module.Free.ChooseBasisIndex K (X.V i)
  let bInner : ∀ j : Fin d₂,
      Module.Basis (∀ i : { i : Fin d₁ // f i = j }, I i.1) K
        (PiTensorProduct K fun i : { i : Fin d₁ // f i = j } => X.V i.1) :=
    fun j => Basis.piTensorProduct (fun i => bX i.1)
  let bLHS : ∀ k : Fin d₃,
      Module.Basis (∀ j : { j : Fin d₂ // g j = k }, ∀ i : { i : Fin d₁ // f i = j.1 }, I i.1) K
        (PiTensorProduct K fun j : { j : Fin d₂ // g j = k } =>
          PiTensorProduct K fun i : { i : Fin d₁ // f i = j.1 } => X.V i.1) :=
    fun k => Basis.piTensorProduct (fun j => bInner j.1)
  let bRHS : ∀ k : Fin d₃,
      Module.Basis (∀ i : { i : Fin d₁ // (g ∘ f) i = k }, I i.1) K
        (PiTensorProduct K fun i : { i : Fin d₁ // (g ∘ f) i = k } => X.V i.1) :=
    fun k => Basis.piTensorProduct (fun i => bX i.1)
  let eIdx : ∀ k : Fin d₃,
      (∀ j : { j : Fin d₂ // g j = k }, ∀ i : { i : Fin d₁ // f i = j.1 }, I i.1) ≃
      (∀ i : { i : Fin d₁ // (g ∘ f) i = k }, I i.1) := fun k =>
    { toFun := fun h i => h ⟨f i.1, i.2⟩ ⟨i.1, rfl⟩
      invFun := fun h j i => h ⟨i.1, by simp [Function.comp, i.2, j.2]⟩
      left_inv := fun h => by
        funext ⟨j, hj⟩ ⟨i, hi⟩
        cases hi; rfl
      right_inv := fun h => by funext ⟨i, hi⟩; rfl }
  let eqv : ∀ k : Fin d₃,
      (PiTensorProduct K fun j : { j : Fin d₂ // g j = k } =>
        PiTensorProduct K fun i : { i : Fin d₁ // f i = j.1 } => X.V i.1) ≃ₗ[K]
      (PiTensorProduct K fun i : { i : Fin d₁ // (g ∘ f) i = k } => X.V i.1) :=
    fun k => (bLHS k).equiv (bRHS k) (eIdx k)
  have heqv_tprod : ∀ (k : Fin d₃) (v : ∀ i : Fin d₁, X.V i),
      eqv k (PiTensorProduct.tprod K (fun j : { j : Fin d₂ // g j = k } =>
        PiTensorProduct.tprod K (fun i : { i : Fin d₁ // f i = j.1 } => v i.1))) =
      PiTensorProduct.tprod K (fun i : { i : Fin d₁ // (g ∘ f) i = k } => v i.1) := by
    intro k v
    have hcomp : ∀ (u : ∀ j : { j : Fin d₂ // g j = k }, ∀ i : { i : Fin d₁ // f i = j.1 }, I i.1),
        eqv k (bLHS k u) = bRHS k (eIdx k u) := fun u => by
      simp only [eqv, Module.Basis.equiv_apply]
    have hexp_inner : ∀ (j : { j : Fin d₂ // g j = k }),
        PiTensorProduct.tprod K (fun i : { i : Fin d₁ // f i = j.1 } => v i.1) =
          ∑ u : ∀ i : { i : Fin d₁ // f i = j.1 }, I i.1,
            (∏ i : { i : Fin d₁ // f i = j.1 }, (bX i.1).repr (v i.1) (u i)) • bInner j.1 u := by
      intro j
      conv_lhs =>
        arg 2; ext i; rw [← (bX i.1).sum_repr (v i.1)]
      rw [MultilinearMap.map_sum_finset]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [MultilinearMap.map_smul_univ]
      simp only [bInner, Basis.piTensorProduct_apply]
    have hexp_lhs :
        PiTensorProduct.tprod K (fun j : { j : Fin d₂ // g j = k } =>
          PiTensorProduct.tprod K (fun i : { i : Fin d₁ // f i = j.1 } => v i.1)) =
        ∑ U : ∀ j : { j : Fin d₂ // g j = k }, ∀ i : { i : Fin d₁ // f i = j.1 }, I i.1,
          (∏ j : { j : Fin d₂ // g j = k }, ∏ i : { i : Fin d₁ // f i = j.1 },
            (bX i.1).repr (v i.1) (U j i)) • bLHS k U := by
      conv_lhs => arg 2; ext j; rw [hexp_inner j]
      rw [MultilinearMap.map_sum_finset]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [MultilinearMap.map_smul_univ]
      simp only [bLHS, Basis.piTensorProduct_apply]
    have hexp_rhs :
        PiTensorProduct.tprod K (fun i : { i : Fin d₁ // (g ∘ f) i = k } => v i.1) =
        ∑ W : ∀ i : { i : Fin d₁ // (g ∘ f) i = k }, I i.1,
          (∏ i : { i : Fin d₁ // (g ∘ f) i = k }, (bX i.1).repr (v i.1) (W i)) • bRHS k W := by
      conv_lhs => arg 2; ext i; rw [← (bX i.1).sum_repr (v i.1)]
      rw [MultilinearMap.map_sum_finset]
      refine Finset.sum_congr rfl fun W _ => ?_
      rw [MultilinearMap.map_smul_univ]
      simp only [bRHS, Basis.piTensorProduct_apply]
    rw [hexp_lhs, map_sum, hexp_rhs, ← Equiv.sum_comp (eIdx k)]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [map_smul, hcomp U]
    congr 1
    let σ : (Σ j : { j : Fin d₂ // g j = k }, { i : Fin d₁ // f i = j.1 }) ≃
        { i : Fin d₁ // (g ∘ f) i = k } :=
      { toFun := fun p => ⟨p.2.1, by simp [Function.comp, p.2.2, p.1.2]⟩
        invFun := fun i => ⟨⟨f i.1, i.2⟩, ⟨i.1, rfl⟩⟩
        left_inv := fun ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ => by cases hi; rfl
        right_inv := fun ⟨i, hi⟩ => rfl }
    rw [← Fintype.prod_sigma', ← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ _ => ?_
    cases hi; rfl
  let L1 : PiTensorProduct K X.V →ₗ[K] PiTensorProduct K (relabelObj K f X).V :=
    PiTensorProduct.lift (relabelMultilinear K f X)
  let L2 : PiTensorProduct K (relabelObj K f X).V →ₗ[K]
      PiTensorProduct K (fun k : Fin d₃ =>
        PiTensorProduct K fun j : { j : Fin d₂ // g j = k } =>
          PiTensorProduct K fun i : { i : Fin d₁ // f i = j.1 } => X.V i.1) :=
    PiTensorProduct.lift (relabelMultilinear K g (relabelObj K f X))
  have hmap_comp : (PiTensorProduct.map (fun k => (eqv k).toLinearMap)).comp (L2.comp L1) =
      PiTensorProduct.lift (relabelMultilinear K (g ∘ f) X) := by
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply]
    have h1 : L1 (PiTensorProduct.tprod K v) =
        PiTensorProduct.tprod K (s := (relabelObj K f X).V)
          (fun j => PiTensorProduct.tprod K (fun i : { i : Fin d₁ // f i = j } => v i.1)) :=
      PiTensorProduct.lift.tprod v
    have h2 : L2 (PiTensorProduct.tprod K (s := (relabelObj K f X).V)
          (fun j => PiTensorProduct.tprod K (fun i : { i : Fin d₁ // f i = j } => v i.1))) =
        PiTensorProduct.tprod K (fun k : Fin d₃ =>
          PiTensorProduct.tprod K (fun j : { j : Fin d₂ // g j = k } =>
            PiTensorProduct.tprod K (fun i : { i : Fin d₁ // f i = j.1 } => v i.1))) :=
      PiTensorProduct.lift.tprod _
    have h3 : PiTensorProduct.lift (relabelMultilinear K (g ∘ f) X) (PiTensorProduct.tprod K v) =
        PiTensorProduct.tprod K (fun k : Fin d₃ =>
          PiTensorProduct.tprod K (fun i : { i : Fin d₁ // (g ∘ f) i = k } => v i.1)) :=
      PiTensorProduct.lift.tprod v
    rw [h1, h2, h3, PiTensorProduct.map_tprod]
    congr 1; funext k
    exact heqv_tprod k v
  have hmap_t : PiTensorProduct.map (fun k => (eqv k).toLinearMap) (L2 (L1 X.t)) =
      PiTensorProduct.lift (relabelMultilinear K (g ∘ f) X) X.t :=
    LinearMap.congr_fun hmap_comp X.t
  have hinv : ∀ t : PiTensorProduct K (fun k : Fin d₃ =>
      PiTensorProduct K fun j : { j : Fin d₂ // g j = k } =>
        PiTensorProduct K fun i : { i : Fin d₁ // f i = j.1 } => X.V i.1),
      PiTensorProduct.map (fun k => (eqv k).symm.toLinearMap)
        (PiTensorProduct.map (fun k => (eqv k).toLinearMap) t) = t := by
    intro t
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    have hid : (fun k => (eqv k).symm.toLinearMap ∘ₗ (eqv k).toLinearMap) =
        fun _ => LinearMap.id := by funext k; ext x; simp
    rw [hid, PiTensorProduct.map_id]; rfl
  refine ⟨⟨fun k => (eqv k).symm.toLinearMap, ?_⟩, ⟨fun k => (eqv k).toLinearMap, hmap_t⟩⟩
  change PiTensorProduct.map (fun k => (eqv k).symm.toLinearMap)
    (PiTensorProduct.lift (relabelMultilinear K (g ∘ f) X) X.t) = _
  rw [← hmap_t]
  exact hinv _

private lemma relabelObj_edgeObj_iso_ne {K : Type} [Field K] {d d' : ℕ}
    (f : Fin d → Fin d') {i j : Fin d} (hfij : f i ≠ f j) (q : ℕ) :
    MME.TensorObj.Isomorphic (relabelObj K f (edgeObj K d i j q))
      (edgeObj K d' (f i) (f j) q) := by
  have hij : i ≠ j := fun h => hfij (congrArg f h)
  refine (relabel_iso_compat f (edgeObj_eq_coordTensor_iso hij q)).trans
    ((relabelObj_coordTensor_iso f _).trans
      (MME.TensorObj.Isomorphic.trans ?_ (edgeObj_eq_coordTensor_iso hfij q).symm))
  let n : Fin d → ℕ := fun s => if s = i ∨ s = j then q else 1
  let e : ∀ k : Fin d', (∀ s : { s : Fin d // f s = k }, Fin (n s.1)) ≃ Fin _ :=
    fun k => Fintype.equivFin _
  let σ : ∀ k : Fin d', Fin _ ≃ Fin (if k = f i ∨ k = f j then q else 1) := fun k =>
    (e k).symm.trans
      (if hk : k = f i ∨ k = f j then
        if hki : k = f i then
          { toFun := fun g =>
              ⟨(g ⟨i, hki.symm⟩).1, by
                have hlt := (g ⟨i, hki.symm⟩).2
                simp only [n, if_pos (Or.inl rfl)] at hlt
                simpa only [if_pos hk] using hlt⟩
            invFun := fun v ⟨s, hs⟩ =>
              if hsi : s = i then
                ⟨v.1, by subst hsi; simp only [n, if_pos (Or.inl rfl)]; simpa only [if_pos hk] using v.2⟩
              else
                ⟨0, by
                  have hsj : s ≠ j := fun h => hfij (hki.symm.trans (hs.symm.trans (congrArg f h)))
                  simp [n, hsi, hsj]⟩
            left_inv := fun g => by
              funext ⟨s, hs⟩
              by_cases hsi : s = i
              · subst hsi; apply Fin.ext; simp
              · have hsj : s ≠ j := fun h => hfij (hki.symm.trans (hs.symm.trans (congrArg f h)))
                apply Fin.ext; simp only [dif_neg hsi]
                have hlt := (g ⟨s, hs⟩).2; simp [n, hsi, hsj] at hlt; omega
            right_inv := fun v => Fin.ext (by simp) }
        else
          have hkj : k = f j := hk.resolve_left hki
          { toFun := fun g =>
              ⟨(g ⟨j, hkj.symm⟩).1, by
                have hlt := (g ⟨j, hkj.symm⟩).2
                simp only [n, if_pos (Or.inr rfl)] at hlt
                simpa only [if_pos hk] using hlt⟩
            invFun := fun v ⟨s, hs⟩ =>
              if hsj : s = j then
                ⟨v.1, by subst hsj; simp only [n, if_pos (Or.inr rfl)]; simpa only [if_pos hk] using v.2⟩
              else
                ⟨0, by
                  have hsi : s ≠ i := fun h => hki (hs.symm.trans (congrArg f h))
                  simp [n, hsi, hsj]⟩
            left_inv := fun g => by
              funext ⟨s, hs⟩
              by_cases hsj : s = j
              · subst hsj; apply Fin.ext; simp
              · have hsi : s ≠ i := fun h => hki (hs.symm.trans (congrArg f h))
                apply Fin.ext; simp only [dif_neg hsj]
                have hlt := (g ⟨s, hs⟩).2; simp [n, hsi, hsj] at hlt; omega
            right_inv := fun v => Fin.ext (by simp) }
      else
        { toFun := fun _ => ⟨0, by simp [hk]⟩
          invFun := fun _ ⟨s, hs⟩ =>
            ⟨0, by
              have hsi : s ≠ i := fun h => hk (Or.inl (hs.symm.trans (congrArg f h)))
              have hsj : s ≠ j := fun h => hk (Or.inr (hs.symm.trans (congrArg f h)))
              simp [n, hsi, hsj]⟩
          left_inv := fun g => by
            funext ⟨s, hs⟩
            have hsi : s ≠ i := fun h => hk (Or.inl (hs.symm.trans (congrArg f h)))
            have hsj : s ≠ j := fun h => hk (Or.inr (hs.symm.trans (congrArg f h)))
            apply Fin.ext
            have hlt : (g ⟨s, hs⟩).1 < 1 :=
              Nat.lt_of_lt_of_eq (g ⟨s, hs⟩).2 (by simp [n, hsi, hsj])
            dsimp only; omega
          right_inv := fun v => by
            apply Fin.ext
            have hlt : v.1 < 1 := Nat.lt_of_lt_of_eq v.2 (if_neg hk)
            dsimp only; omega })
  refine coordTensor_reindex_iso σ _ _ fun idx => ?_
  have h1 : (σ (f i) (idx (f i))).1 = ((e (f i)).symm (idx (f i)) ⟨i, rfl⟩).1 := by
    simp [σ]
  have h2 : (σ (f j) (idx (f j))).1 = ((e (f j)).symm (idx (f j)) ⟨j, rfl⟩).1 := by
    simp [σ, hfij.symm]
  dsimp only [e, n] at h1 h2
  rw [h1, h2]

private lemma relabelObj_edgeObj_iso_eq {K : Type} [Field K] {d d' : ℕ}
    (f : Fin d → Fin d') {i j : Fin d} (hfij : f i = f j) {q : ℕ} (hq : 0 < q) :
    MME.TensorObj.Isomorphic (relabelObj K f (edgeObj K d i j q))
      (MME.TensorObj.oneObj : MME.TensorObj K d') := by
  by_cases hij : i = j
  · have hdef : edgeObj K d i j q = MME.TensorObj.oneObj := by unfold edgeObj; rw [dif_pos hij]
    rw [hdef]
    refine (relabel_iso_compat f (oneObj_eq_coordTensor_iso K d)).trans
      ((relabelObj_coordTensor_iso f _).trans
        (MME.TensorObj.Isomorphic.trans ?_ (oneObj_eq_coordTensor_iso K d').symm))
    let eqv : ∀ k : Fin d',
        Fin (Fintype.card (∀ s : { s : Fin d // f s = k }, Fin 1)) ≃ Fin 1 := fun k =>
      (Fintype.equivFin _).symm.trans
        { toFun := fun _ => (0 : Fin 1)
          invFun := fun _ _ => (0 : Fin 1)
          left_inv := fun g => funext fun _ => Subsingleton.elim _ _
          right_inv := fun v => Subsingleton.elim _ _ }
    exact coordTensor_reindex_iso eqv _ _ (fun _ => rfl)
  · refine (relabel_iso_compat f (edgeObj_eq_coordTensor_iso hij q)).trans
      ((relabelObj_coordTensor_iso f _).trans
        (MME.TensorObj.Isomorphic.trans ?_ (oneObj_eq_coordTensor_iso K d').symm))
    let n : Fin d → ℕ := fun s => if s = i ∨ s = j then q else 1
    let n' : Fin d' → ℕ := fun k => Fintype.card (∀ s : { s : Fin d // f s = k }, Fin (n s.1))
    let e : ∀ k : Fin d', (∀ s : { s : Fin d // f s = k }, Fin (n s.1)) ≃ Fin (n' k) :=
      fun k => Fintype.equivFin _
    let idx0 : ∀ k : Fin d', Fin (n' k) := fun k =>
      e k (fun s => ⟨0, by by_cases h : s.1 = i ∨ s.1 = j <;> simp [n, h, hq]⟩)
    let c' : (∀ k : Fin d', Fin (n' k)) → K := fun idx' =>
      if ((e (f i)).symm (idx' (f i)) ⟨i, rfl⟩).1 = ((e (f j)).symm (idx' (f j)) ⟨j, rfl⟩).1
      then 1 else 0
    have hc'_idx0 : c' idx0 = 1 := by simp [c', idx0]
    constructor
    · rw [coordTensor_restrict_iff]
      refine ⟨fun k a _ => if hk : k = f i then
          if ((e k).symm a ⟨i, hk.symm⟩).1 = ((e k).symm a ⟨j, hfij.symm.trans hk.symm⟩).1
          then 1 else 0
        else 1, fun idx' => ?_⟩
      rw [Finset.sum_eq_single (fun _ => (0 : Fin 1))]
      · rw [one_mul, Finset.prod_eq_single (f i)]
        · dsimp only
          rw [dif_pos rfl]
          change c' idx' = _
          simp only [c']
          have heq : ∀ (t : Fin d') (h : f j = t),
              ((e t).symm (idx' t) ⟨j, h⟩).1 = ((e (f j)).symm (idx' (f j)) ⟨j, rfl⟩).1 := by
            intro t h; cases h; rfl
          rw [heq (f i) hfij.symm]
        · intro k _ hk; dsimp only; rw [dif_neg hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro idx2 _ hne; exact absurd (funext fun s => Subsingleton.elim (idx2 s) 0) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [coordTensor_restrict_iff]
      refine ⟨fun k _ a => if a = idx0 k then 1 else 0, fun _ => ?_⟩
      rw [Finset.sum_eq_single idx0]
      · simp only [↓reduceIte, Finset.prod_const_one, mul_one]
        exact hc'_idx0.symm
      · intro idx' _ hne
        have hex : ∃ k, idx' k ≠ idx0 k := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨k₀, hk₀⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (if_neg hk₀), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h

private lemma price_pullback_dist {K : Type} [Field K] {d d' : ℕ} {hd : 1 < d} {hd' : 1 < d'}
    (f : Fin d' → Fin d) (P : Price K d hd) (P' : Price K d' hd')
    (hP' : ∀ X : MME.TensorObj K d', X.t ≠ 0 → P'.eval X = P.eval (relabelObj K f X))
    (i j : Fin d') : P'.dist i j = P.dist (f i) (f j) := by
  show P'.eval (edgeObj K d' i j 2) / Real.log 2 = P.dist (f i) (f j)
  rw [hP' (edgeObj K d' i j 2) (edgeObj_t_ne_zero i j (by omega))]
  by_cases hfij : f i = f j
  · rw [price_eval_congr_iso P (relabelObj_edgeObj_iso_eq f hfij (by omega))
      ((relabelObj_t_ne_zero_iff f _).mpr (edgeObj_t_ne_zero i j (by omega))),
      price_eval_oneObj, zero_div, hfij, price_dist_self]
  · rw [price_eval_congr_iso P (relabelObj_edgeObj_iso_ne f hfij 2)
      ((relabelObj_t_ne_zero_iff f _).mpr (edgeObj_t_ne_zero i j (by omega)))]
    rfl

private lemma price_eval_relabel_id {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) (X : MME.TensorObj K d) (hX : X.t ≠ 0) :
    P.eval (relabelObj K id X) = P.eval X :=
  price_eval_congr_iso P (relabelObj_id_iso X) ((relabelObj_t_ne_zero_iff id X).mpr hX)

private lemma price_eval_relabel_comp {K : Type} [Field K] {d₁ d₂ d₃ : ℕ} {hd₃ : 1 < d₃}
    (P : Price K d₃ hd₃) (f : Fin d₁ → Fin d₂) (g : Fin d₂ → Fin d₃)
    (X : MME.TensorObj K d₁) (hX : X.t ≠ 0) :
    P.eval (relabelObj K g (relabelObj K f X)) = P.eval (relabelObj K (g ∘ f) X) :=
  price_eval_congr_iso P (relabelObj_comp_iso f g X)
    ((relabelObj_t_ne_zero_iff g _).mpr ((relabelObj_t_ne_zero_iff f X).mpr hX))

private lemma relabelObj_kron_iso {K : Type} [Field K] {d d' : ℕ} (f : Fin d → Fin d')
    (X Y : MME.TensorObj K d) :
    MME.TensorObj.Isomorphic (relabelObj K f (MME.TensorObj.kron X Y))
      (MME.TensorObj.kron (relabelObj K f X) (relabelObj K f Y)) := by
  obtain ⟨cX, hX⟩ := exists_iso_coordTensor X
  obtain ⟨cY, hY⟩ := exists_iso_coordTensor Y
  let n₁ : Fin d → ℕ := fun s => Module.finrank K (X.V s)
  let n₂ : Fin d → ℕ := fun s => Module.finrank K (Y.V s)
  have hL := (relabel_iso_compat f (kron_iso_compat hX hY)).trans
    ((relabel_iso_compat f (coordTensor_kron_iso cX cY)).trans (relabelObj_coordTensor_iso f _))
  have hR := (kron_iso_compat (relabel_iso_compat f hX) (relabel_iso_compat f hY)).trans
    ((kron_iso_compat (relabelObj_coordTensor_iso f cX) (relabelObj_coordTensor_iso f cY)).trans
      (coordTensor_kron_iso _ _))
  refine hL.trans (MME.TensorObj.Isomorphic.trans ?_ hR.symm)
  let e12 : ∀ j : Fin d', (∀ i : { i : Fin d // f i = j }, Fin (n₁ i.1 * n₂ i.1)) ≃ Fin _ :=
    fun _ => Fintype.equivFin _
  let e1 : ∀ j : Fin d', (∀ i : { i : Fin d // f i = j }, Fin (n₁ i.1)) ≃ Fin _ :=
    fun _ => Fintype.equivFin _
  let e2 : ∀ j : Fin d', (∀ i : { i : Fin d // f i = j }, Fin (n₂ i.1)) ≃ Fin _ :=
    fun _ => Fintype.equivFin _
  let σ : ∀ j : Fin d', Fin _ ≃ Fin _ := fun j =>
    (e12 j).symm.trans
      (({ toFun := fun g =>
            (e1 j (fun i => (finProdFinEquiv.symm (g i)).1),
             e2 j (fun i => (finProdFinEquiv.symm (g i)).2))
          invFun := fun p i => finProdFinEquiv ((e1 j).symm p.1 i, (e2 j).symm p.2 i)
          left_inv := fun g => by
            funext i
            simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
          right_inv := fun p => by
            apply Prod.ext
            · simp only [Equiv.symm_apply_apply]; exact (e1 j).apply_symm_apply p.1
            · simp only [Equiv.symm_apply_apply]; exact (e2 j).apply_symm_apply p.2 } : _ ≃ _).trans finProdFinEquiv)
  refine coordTensor_reindex_iso σ _ _ fun idx => ?_
  dsimp only [σ, Equiv.trans_apply, Equiv.coe_fn_mk]
  congr 1
  · congr 1; funext s
    rw [Equiv.symm_apply_apply]
    dsimp only [e1, e12, n₁, n₂]
    rw [Equiv.symm_apply_apply]
  · congr 1; funext s
    rw [Equiv.symm_apply_apply]
    dsimp only [e2, e12, n₁, n₂]
    rw [Equiv.symm_apply_apply]

/-! ### Leg-transport lemma and Lipschitz bound -/

/-- Moving one leg `z` to `w` (or back) costs at most `⊗ E_{zw}(n z)`. -/
private lemma coordTensor_leg_transport_from {K : Type} [Field K] {d : ℕ}
    {n : Fin d → ℕ} (c : (∀ s : Fin d, Fin (n s)) → K) (z w : Fin d) (hzw : z ≠ w) :
    MME.TensorObj.Restrict (coordTensor K n c)
      (MME.TensorObj.kron
        (relabelObj K (Function.update id z w) (coordTensor K n c))
        (edgeObj K d z w (n z))) := by
  let f : Fin d → Fin d := Function.update id z w
  have hR := (kron_iso_compat (relabelObj_coordTensor_iso f c)
    (edgeObj_eq_coordTensor_iso hzw (n z))).trans (coordTensor_kron_iso _ _)
  refine MME.TensorObj.Restrict.trans ?_ hR.2
  rw [coordTensor_restrict_iff]
  let n' : Fin d → ℕ := fun j => Fintype.card (∀ i : { i : Fin d // f i = j }, Fin (n i.1))
  let e : ∀ j : Fin d, (∀ i : { i : Fin d // f i = j }, Fin (n i.1)) ≃ Fin (n' j) :=
    fun _ => Fintype.equivFin _
  let nE : Fin d → ℕ := fun s => if s = z ∨ s = w then n z else 1
  have hfz : f z = w := Function.update_self z w id
  have hfw : f w = w := Function.update_of_ne hzw.symm w id
  have hf_ne : ∀ s, s ≠ z → f s = s := fun s hs => Function.update_of_ne hs w id
  let M : ∀ s : Fin d, Fin (n s) → Fin (n' s * nE s) → K := fun s a p =>
    let p1 := (finProdFinEquiv.symm p).1
    let p2 := (finProdFinEquiv.symm p).2
    if hs : s = z then
      if a.1 = p2.1 then 1 else 0
    else if hsw : s = w then
      let g := (e w).symm (hsw ▸ p1)
      if (g ⟨w, hfw⟩).1 = a.1 ∧ (g ⟨z, hfz⟩).1 = p2.1 then 1 else 0
    else
      let g := (e s).symm p1
      if (g ⟨s, hf_ne s hs⟩).1 = a.1 then 1 else 0
  refine ⟨M, fun idx₁ => ?_⟩
  -- For a fixed `idx₁`, the unique nonzero term in the sum is determined by `(idx₁, idx₁ z)`.
  let g_of (s : Fin d) : ∀ i : { i : Fin d // f i = s }, Fin (n i.1) := fun i => idx₁ i.1
  let p2_of (s : Fin d) : Fin (nE s) :=
    if hs : s = z ∨ s = w then ⟨(idx₁ z).1, by simp only [nE, if_pos hs]; exact (idx₁ z).2⟩
    else ⟨0, by simp [nE, hs]⟩
  let idx₂₀ : ∀ s : Fin d, Fin (n' s * nE s) := fun s => finProdFinEquiv (e s (g_of s), p2_of s)
  rw [Finset.sum_eq_single idx₂₀]
  · have h_edge : ((finProdFinEquiv.symm (idx₂₀ z)).2).1 = ((finProdFinEquiv.symm (idx₂₀ w)).2).1 := by
      simp only [idx₂₀, Equiv.symm_apply_apply, p2_of, true_or, or_true, ↓reduceDIte]
    have h_c : c (fun s => (e (f s)).symm ((finProdFinEquiv.symm (idx₂₀ (f s))).1) ⟨s, rfl⟩) = c idx₁ := by
      congr 1; funext s
      simp only [idx₂₀, Equiv.symm_apply_apply, g_of]
    have h_prod : (∏ s : Fin d, M s (idx₁ s) (idx₂₀ s)) = 1 := by
      refine Finset.prod_eq_one fun s _ => ?_
      by_cases hsz : s = z
      · subst s
        simp only [M, dif_pos rfl, idx₂₀, Equiv.symm_apply_apply, p2_of, true_or, ↓reduceDIte, ↓reduceIte]
      · by_cases hsw : s = w
        · subst s
          simp only [M, dif_neg hzw.symm, idx₂₀, Equiv.symm_apply_apply, g_of, p2_of,
            or_true, ↓reduceDIte, and_self, ↓reduceIte]
        · simp only [M, dif_neg hsz, dif_neg hsw, idx₂₀, Equiv.symm_apply_apply, g_of, ↓reduceIte]
    change c idx₁ =
      (c (fun s => (e (f s)).symm ((finProdFinEquiv.symm (idx₂₀ (f s))).1) ⟨s, rfl⟩) *
        if ((finProdFinEquiv.symm (idx₂₀ z)).2).1 = ((finProdFinEquiv.symm (idx₂₀ w)).2).1 then 1 else 0) *
      ∏ s : Fin d, M s (idx₁ s) (idx₂₀ s)
    rw [h_edge, if_pos rfl, h_c, h_prod, mul_one, mul_one]
  · intro idx₂ _ hne
    by_cases h_edge : ((finProdFinEquiv.symm (idx₂ z)).2).1 = ((finProdFinEquiv.symm (idx₂ w)).2).1
    · by_cases hprod0 : ∃ s : Fin d, M s (idx₁ s) (idx₂ s) = 0
      · obtain ⟨s₀, hs₀⟩ := hprod0
        rw [Finset.prod_eq_zero (Finset.mem_univ s₀) hs₀, mul_zero]
      · push Not at hprod0
        exfalso; apply hne; funext s
        apply finProdFinEquiv.symm.injective
        simp only [idx₂₀, Equiv.symm_apply_apply]
        ext : 1
        · apply (e s).symm.injective; simp only [Equiv.symm_apply_apply]
          by_cases hsz : s = z
          · subst s
            funext ⟨i, hi⟩
            exfalso
            by_cases hiz : i = z
            · rw [hiz] at hi; exact hzw (hi.symm.trans hfz)
            · exact hiz (hi.symm.trans (hf_ne i hiz)).symm
          · by_cases hsw : s = w
            · subst s
              funext ⟨i, hi⟩
              have hM := hprod0 w
              simp only [M, dif_neg hzw.symm] at hM
              have hcond : ((e w).symm (finProdFinEquiv.symm (idx₂ w)).1 ⟨w, hfw⟩).1 = (idx₁ w).1 ∧
                  ((e w).symm (finProdFinEquiv.symm (idx₂ w)).1 ⟨z, hfz⟩).1 =
                    ((finProdFinEquiv.symm (idx₂ w)).2).1 := by
                by_contra hc; exact hM (by simp only [dif_pos True.intro, if_neg hc])
              have hMz := hprod0 z
              simp only [M, dif_pos rfl] at hMz
              have hcz : (idx₁ z).1 = ((finProdFinEquiv.symm (idx₂ z)).2).1 := by
                by_contra hc; exact hMz (if_neg hc)
              by_cases hiz : i = z
              · have hi' : (⟨i, hi⟩ : { i : Fin d // f i = w }) = ⟨z, hfz⟩ := Subtype.ext hiz
                rw [hi']; apply Fin.ext
                exact hcond.2.trans (h_edge.symm.trans hcz.symm)
              · have hiw : i = w := (hf_ne i hiz).symm.trans hi
                have hi' : (⟨i, hi⟩ : { i : Fin d // f i = w }) = ⟨w, hfw⟩ := Subtype.ext hiw
                rw [hi']; apply Fin.ext; exact hcond.1
            · funext ⟨i, hi⟩
              have his : i = s := by
                by_cases hiz : i = z
                · rw [hiz] at hi; exact absurd (hi.symm.trans hfz) hsw
                · exact (hf_ne i hiz).symm.trans hi
              have hi' : (⟨i, hi⟩ : { i : Fin d // f i = s }) = ⟨s, hf_ne s hsz⟩ := Subtype.ext his
              rw [hi']
              have hM := hprod0 s
              simp only [M, dif_neg hsz, dif_neg hsw] at hM
              have hcond : ((e s).symm (finProdFinEquiv.symm (idx₂ s)).1 ⟨s, hf_ne s hsz⟩).1 = (idx₁ s).1 := by
                by_contra hc; exact hM (if_neg hc)
              apply Fin.ext; exact hcond
        · by_cases hsz : s = z
          · subst s
            have hMz := hprod0 z
            simp only [M, dif_pos rfl] at hMz
            have hcz : (idx₁ z).1 = ((finProdFinEquiv.symm (idx₂ z)).2).1 := by
              by_contra hc; exact hMz (if_neg hc)
            apply Fin.ext; simp only [p2_of, true_or, ↓reduceDIte]; exact hcz.symm
          · by_cases hsw : s = w
            · subst s
              have hMz := hprod0 z
              simp only [M, dif_pos rfl] at hMz
              have hcz : (idx₁ z).1 = ((finProdFinEquiv.symm (idx₂ z)).2).1 := by
                by_contra hc; exact hMz (if_neg hc)
              apply Fin.ext; simp only [p2_of, or_true, ↓reduceDIte]; exact h_edge.symm.trans hcz.symm
            · apply Fin.ext
              have hlt : ((finProdFinEquiv.symm (idx₂ s)).2).1 < 1 :=
                Nat.lt_of_lt_of_eq ((finProdFinEquiv.symm (idx₂ s)).2).2 (by simp [nE, hsz, hsw])
              simp only [p2_of, dif_neg (not_or.mpr ⟨hsz, hsw⟩)]
              omega
    · simp only [if_neg h_edge, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma coordTensor_leg_transport_to {K : Type} [Field K] {d : ℕ}
    {n : Fin d → ℕ} (c : (∀ s : Fin d, Fin (n s)) → K) (z w : Fin d) (hzw : z ≠ w) :
    MME.TensorObj.Restrict
      (relabelObj K (Function.update id z w) (coordTensor K n c))
      (MME.TensorObj.kron (coordTensor K n c) (edgeObj K d z w (n z))) := by
  let f : Fin d → Fin d := Function.update id z w
  have hL := relabelObj_coordTensor_iso f c
  have hR := (kron_iso_compat (MME.TensorObj.Isomorphic.refl (coordTensor K n c))
    (edgeObj_eq_coordTensor_iso hzw (n z))).trans (coordTensor_kron_iso _ _)
  refine MME.TensorObj.Restrict.trans hL.1 (MME.TensorObj.Restrict.trans ?_ hR.2)
  rw [coordTensor_restrict_iff]
  let n' : Fin d → ℕ := fun j => Fintype.card (∀ i : { i : Fin d // f i = j }, Fin (n i.1))
  let e : ∀ j : Fin d, (∀ i : { i : Fin d // f i = j }, Fin (n i.1)) ≃ Fin (n' j) :=
    fun _ => Fintype.equivFin _
  let nE : Fin d → ℕ := fun s => if s = z ∨ s = w then n z else 1
  have hfz : f z = w := Function.update_self z w id
  have hfw : f w = w := Function.update_of_ne hzw.symm w id
  have hf_ne : ∀ s, s ≠ z → f s = s := fun s hs => Function.update_of_ne hs w id
  let M : ∀ s : Fin d, Fin (n' s) → Fin (n s * nE s) → K := fun s a p =>
    let p1 := (finProdFinEquiv.symm p).1
    let p2 := (finProdFinEquiv.symm p).2
    if hs : s = z then
      if p1.1 = p2.1 then 1 else 0
    else if hsw : s = w then
      let g := (e w).symm (hsw ▸ a)
      if (g ⟨w, hfw⟩).1 = p1.1 ∧ (g ⟨z, hfz⟩).1 = p2.1 then 1 else 0
    else
      let g := (e s).symm a
      if (g ⟨s, hf_ne s hs⟩).1 = p1.1 then 1 else 0
  refine ⟨M, fun idx' => ?_⟩
  let unfoldIdx : ∀ s : Fin d, Fin (n s) := fun s => (e (f s)).symm (idx' (f s)) ⟨s, rfl⟩
  have hunf_eq : ∀ (s t : Fin d) (hs : f s = t),
      ((e t).symm (idx' t) ⟨s, hs⟩).1 = (unfoldIdx s).1 := by
    intro s t hs; subst hs; rfl
  let p2_of (s : Fin d) : Fin (nE s) :=
    if hs : s = z ∨ s = w then ⟨(unfoldIdx z).1, by simp only [nE, if_pos hs]; exact (unfoldIdx z).2⟩
    else ⟨0, by simp [nE, hs]⟩
  let idx₂₀ : ∀ s : Fin d, Fin (n s * nE s) := fun s => finProdFinEquiv (unfoldIdx s, p2_of s)
  rw [Finset.sum_eq_single idx₂₀]
  · have h_edge : ((finProdFinEquiv.symm (idx₂₀ z)).2).1 = ((finProdFinEquiv.symm (idx₂₀ w)).2).1 := by
      simp only [idx₂₀, Equiv.symm_apply_apply, p2_of, true_or, or_true, ↓reduceDIte]
    have h_c : c (fun s => (finProdFinEquiv.symm (idx₂₀ s)).1) = c unfoldIdx := by
      congr 1; funext s; simp only [idx₂₀, Equiv.symm_apply_apply]
    have h_prod : (∏ s : Fin d, M s (idx' s) (idx₂₀ s)) = 1 := by
      refine Finset.prod_eq_one fun s _ => ?_
      by_cases hsz : s = z
      · subst s
        simp only [M, dif_pos rfl, idx₂₀, Equiv.symm_apply_apply, p2_of, true_or, ↓reduceDIte, ↓reduceIte]
      · by_cases hsw : s = w
        · subst s
          simp only [M, dif_neg hzw.symm, idx₂₀, Equiv.symm_apply_apply, p2_of,
            or_true, ↓reduceDIte, hunf_eq w w hfw, hunf_eq z w hfz, and_self, ↓reduceIte]
        · simp only [M, dif_neg hsz, dif_neg hsw, idx₂₀, Equiv.symm_apply_apply,
            hunf_eq s s (hf_ne s hsz), ↓reduceIte]
    change c unfoldIdx =
      (c (fun s => (finProdFinEquiv.symm (idx₂₀ s)).1) *
        if ((finProdFinEquiv.symm (idx₂₀ z)).2).1 = ((finProdFinEquiv.symm (idx₂₀ w)).2).1 then 1 else 0) *
      ∏ s : Fin d, M s (idx' s) (idx₂₀ s)
    rw [h_edge, if_pos rfl, h_c, h_prod, mul_one, mul_one]
  · intro idx₂ _ hne
    by_cases h_edge : ((finProdFinEquiv.symm (idx₂ z)).2).1 = ((finProdFinEquiv.symm (idx₂ w)).2).1
    · by_cases hprod0 : ∃ s : Fin d, M s (idx' s) (idx₂ s) = 0
      · obtain ⟨s₀, hs₀⟩ := hprod0
        rw [Finset.prod_eq_zero (Finset.mem_univ s₀) hs₀, mul_zero]
      · push Not at hprod0
        exfalso; apply hne; funext s
        apply finProdFinEquiv.symm.injective
        simp only [idx₂₀, Equiv.symm_apply_apply]
        have hMw := hprod0 w
        simp only [M, dif_neg hzw.symm] at hMw
        have hcw : ((e w).symm (idx' w) ⟨w, hfw⟩).1 = ((finProdFinEquiv.symm (idx₂ w)).1).1 ∧
            ((e w).symm (idx' w) ⟨z, hfz⟩).1 = ((finProdFinEquiv.symm (idx₂ w)).2).1 := by
          by_contra hc; exact hMw (by simp only [dif_pos True.intro, if_neg hc])
        have hMz := hprod0 z
        simp only [M, dif_pos rfl] at hMz
        have hcz : ((finProdFinEquiv.symm (idx₂ z)).1).1 = ((finProdFinEquiv.symm (idx₂ z)).2).1 := by
          by_contra hc; exact hMz (if_neg hc)
        have hunfz := hunf_eq z w hfz
        have hunfw := hunf_eq w w hfw
        ext : 1
        · by_cases hsz : s = z
          · subst s; apply Fin.ext; exact hcz.trans (h_edge.trans (hcw.2.symm.trans hunfz))
          · by_cases hsw : s = w
            · subst s; apply Fin.ext; exact hcw.1.symm.trans hunfw
            · have hMs := hprod0 s
              simp only [M, dif_neg hsz, dif_neg hsw] at hMs
              have hcs : ((e s).symm (idx' s) ⟨s, hf_ne s hsz⟩).1 = ((finProdFinEquiv.symm (idx₂ s)).1).1 := by
                by_contra hc; exact hMs (if_neg hc)
              apply Fin.ext; exact hcs.symm.trans (hunf_eq s s (hf_ne s hsz))
        · by_cases hsz : s = z
          · subst s; apply Fin.ext; simp only [p2_of, true_or, ↓reduceDIte]
            exact h_edge.trans (hcw.2.symm.trans hunfz)
          · by_cases hsw : s = w
            · subst s; apply Fin.ext; simp only [p2_of, or_true, ↓reduceDIte]
              exact hcw.2.symm.trans hunfz
            · apply Fin.ext
              have hlt : ((finProdFinEquiv.symm (idx₂ s)).2).1 < 1 :=
                Nat.lt_of_lt_of_eq ((finProdFinEquiv.symm (idx₂ s)).2).2 (by simp [nE, hsz, hsw])
              simp only [p2_of, dif_neg (not_or.mpr ⟨hsz, hsw⟩)]
              omega
    · simp only [if_neg h_edge, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Leg-transport Lipschitz bound for moving a single site `z` to `w`. -/
private lemma price_leg_transport_abs {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) (X : MME.TensorObj K d) (hX : X.t ≠ 0) (z w : Fin d) :
    |P.eval X - P.eval (relabelObj K (Function.update id z w) X)| ≤
      P.dist z w * Real.log (Module.finrank K (X.V z) : ℝ) := by
  by_cases hzw : z = w
  · subst hzw
    have hupd : Function.update (id : Fin d → Fin d) z z = id := by ext s; by_cases h : s = z <;> simp [h]
    rw [hupd, price_eval_relabel_id P X hX, sub_self, abs_zero, price_dist_self, zero_mul]
  · obtain ⟨c, hc⟩ := exists_iso_coordTensor X
    let n : Fin d → ℕ := fun s => Module.finrank K (X.V s)
    have hnz : 0 < n z := by
      have hcne : (coordTensor K n c).t ≠ 0 := (t_ne_zero_of_iso hc).mp hX
      rw [coordTensor_t_ne_zero_iff] at hcne
      obtain ⟨idx, _⟩ := hcne
      exact Fin.pos (idx z)
    have hX' : (coordTensor K n c).t ≠ 0 := (t_ne_zero_of_iso hc).mp hX
    have hrel_ne : (relabelObj K (Function.update id z w) (coordTensor K n c)).t ≠ 0 :=
      (relabelObj_t_ne_zero_iff _ _).mpr hX'
    have h1 : P.eval (coordTensor K n c) ≤
        P.eval (relabelObj K (Function.update id z w) (coordTensor K n c)) +
          P.dist z w * Real.log (n z : ℝ) := by
      calc P.eval (coordTensor K n c)
          ≤ P.eval (MME.TensorObj.kron
              (relabelObj K (Function.update id z w) (coordTensor K n c))
              (edgeObj K d z w (n z))) :=
            price_eval_mono P (coordTensor_leg_transport_from c z w hzw) hX'
        _ = P.eval (relabelObj K (Function.update id z w) (coordTensor K n c)) +
              P.eval (edgeObj K d z w (n z)) :=
            price_eval_kron P hrel_ne (edgeObj_t_ne_zero z w hnz)
        _ = _ := by rw [price_eval_edgeObj P z w hnz]
    have h2 : P.eval (relabelObj K (Function.update id z w) (coordTensor K n c)) ≤
        P.eval (coordTensor K n c) + P.dist z w * Real.log (n z : ℝ) := by
      calc P.eval (relabelObj K (Function.update id z w) (coordTensor K n c))
          ≤ P.eval (MME.TensorObj.kron (coordTensor K n c) (edgeObj K d z w (n z))) :=
            price_eval_mono P (coordTensor_leg_transport_to c z w hzw) hrel_ne
        _ = P.eval (coordTensor K n c) + P.eval (edgeObj K d z w (n z)) :=
            price_eval_kron P hX' (edgeObj_t_ne_zero z w hnz)
        _ = _ := by rw [price_eval_edgeObj P z w hnz]
    rw [price_eval_congr_iso P hc hX,
      price_eval_congr_iso P (relabel_iso_compat _ hc) ((relabelObj_t_ne_zero_iff _ _).mpr hX)]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma price_leg_transport_zero {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) (X : MME.TensorObj K d) (hX : X.t ≠ 0) {z w : Fin d}
    (hd0 : P.dist z w = 0) :
    P.eval (relabelObj K (Function.update id z w) X) = P.eval X := by
  have h := price_leg_transport_abs P X hX z w
  rw [hd0, zero_mul] at h
  have h0 : P.eval X - P.eval (relabelObj K (Function.update id z w) X) = 0 :=
    abs_nonpos_iff.mp h
  linarith

/-- Multi-leg Lipschitz bound: moving every mode `r` from `f r` to `g r` changes price by at most
`∑ r, P.dist (f r) (g r) * log (finrank (T.V r))`. -/
private lemma price_relabel_lipschitz {K : Type} [Field K] {d m : ℕ} {hd : 1 < d}
    (P : Price K d hd) (f g : Fin m → Fin d) (T : MME.TensorObj K m) (hT : T.t ≠ 0) :
    |P.eval (relabelObj K f T) - P.eval (relabelObj K g T)| ≤
      ∑ r : Fin m, P.dist (f r) (g r) * Real.log (Module.finrank K (T.V r) : ℝ) := by
  -- Embed `T` into `d + m` sites where the last `m` sites are the `m` legs of `T`,
  -- then pull back `P` along maps sending `Fin d` to `id` and `r < k` to `g r`, `r ≥ k` to `f r`.
  let φ : ℕ → Fin (d + m) → Fin d := fun k =>
    Fin.addCases id (fun r : Fin m => if r.1 < k then g r else f r)
  have hstep : ∀ (k : ℕ) (hk : k < m),
      |P.eval (relabelObj K (φ k) (relabelObj K (Fin.natAdd d) T)) -
       P.eval (relabelObj K (φ (k + 1)) (relabelObj K (Fin.natAdd d) T))| ≤
        P.dist (f ⟨k, hk⟩) (g ⟨k, hk⟩) * Real.log (Module.finrank K (T.V ⟨k, hk⟩) : ℝ) := by
    intro k hk
    -- Pull `P` back to `Fin (d + 1)` via `ψ := Fin.snoc id (f ⟨k, hk⟩)` and move `Fin.last d` to `g ⟨k, hk⟩`.
    let ψ : Fin (d + 1) → Fin d := Fin.snoc id (f ⟨k, hk⟩)
    obtain ⟨Q, _, hQ⟩ := SimpleOmega94.price_basics.2.2.2.1 K hd (by omega : 1 < d + 1) ψ P
    let hmap : Fin m → Fin (d + 1) := fun r =>
      if r.1 < k then Fin.castSucc (g r)
      else if r.1 = k then Fin.last d
      else Fin.castSucc (f r)
    let U : MME.TensorObj K (d + 1) := relabelObj K hmap T
    have hU : U.t ≠ 0 := (relabelObj_t_ne_zero_iff hmap T).mpr hT
    have hψ_hmap : ψ ∘ hmap = φ k ∘ Fin.natAdd d := by
      funext r
      simp only [Function.comp_apply, φ, Fin.addCases_right, hmap]
      by_cases h1 : r.1 < k
      · simp [h1, ψ]
      · by_cases h2 : r.1 = k
        · have hr : r = ⟨k, hk⟩ := Fin.ext h2
          simp [hr, ψ]
        · simp [h1, h2, ψ]
    have hupd_hmap : ψ ∘ Function.update id (Fin.last d) (Fin.castSucc (g ⟨k, hk⟩)) ∘ hmap =
        φ (k + 1) ∘ Fin.natAdd d := by
      funext r
      simp only [Function.comp_apply, φ, Fin.addCases_right, hmap]
      by_cases h1 : r.1 < k
      · have hlt : r.1 < k + 1 := by omega
        simp [h1, hlt, Fin.castSucc_ne_last, ψ]
      · by_cases h2 : r.1 = k
        · have hr : r = ⟨k, hk⟩ := Fin.ext h2
          simp [hr, ψ]
        · have hnot : ¬ r.1 < k + 1 := by omega
          simp [h1, h2, hnot, Fin.castSucc_ne_last, ψ]
    have hQ_dist : Q.dist (Fin.last d) (Fin.castSucc (g ⟨k, hk⟩)) = P.dist (f ⟨k, hk⟩) (g ⟨k, hk⟩) := by
      rw [price_pullback_dist ψ P Q hQ]
      simp [ψ]
    have hdim_U : Module.finrank K (U.V (Fin.last d)) = Module.finrank K (T.V ⟨k, hk⟩) := by
      let _ := T.acg; let _ := T.mod; let _ := T.fin
      have huniq : ∀ i : { i : Fin m // hmap i = Fin.last d }, i = ⟨⟨k, hk⟩, by simp [hmap]⟩ := by
        intro ⟨i, hi⟩
        apply Subtype.ext; apply Fin.ext
        by_contra hne
        by_cases hlt : i.1 < k
        · simp only [hmap, if_pos hlt] at hi; exact Fin.castSucc_ne_last _ hi
        · simp only [hmap, if_neg hlt, if_neg hne] at hi; exact Fin.castSucc_ne_last _ hi
      let bT := fun i : { i : Fin m // hmap i = Fin.last d } => Module.finBasis K (T.V i.1)
      let bU := Basis.piTensorProduct bT
      have hcard : Fintype.card (∀ i : { i : Fin m // hmap i = Fin.last d }, Fin (Module.finrank K (T.V i.1))) =
          Module.finrank K (T.V ⟨k, hk⟩) := by
        let eqv : (∀ i : { i : Fin m // hmap i = Fin.last d }, Fin (Module.finrank K (T.V i.1))) ≃
            Fin (Module.finrank K (T.V ⟨k, hk⟩)) :=
          { toFun := fun v => v ⟨⟨k, hk⟩, by simp [hmap]⟩
            invFun := fun v i => (huniq i).symm ▸ v
            left_inv := fun v => by funext i; cases huniq i; rfl
            right_inv := fun v => rfl }
        rw [Fintype.card_congr eqv, Fintype.card_fin]
      change Module.finrank K (PiTensorProduct K fun i : { i : Fin m // hmap i = Fin.last d } => T.V i.1) = _
      rw [Module.finrank_eq_card_basis bU, hcard]
    have htr := price_leg_transport_abs Q U hU (Fin.last d) (Fin.castSucc (g ⟨k, hk⟩))
    rw [hQ_dist, hdim_U] at htr
    have hLHS1 : Q.eval U = P.eval (relabelObj K (φ k) (relabelObj K (Fin.natAdd d) T)) := by
      rw [hQ U hU, price_eval_relabel_comp P hmap ψ T hT, hψ_hmap,
        ← price_eval_relabel_comp P (Fin.natAdd d) (φ k) T hT]
    have hLHS2 : Q.eval (relabelObj K (Function.update id (Fin.last d) (Fin.castSucc (g ⟨k, hk⟩))) U) =
        P.eval (relabelObj K (φ (k + 1)) (relabelObj K (Fin.natAdd d) T)) := by
      rw [hQ _ ((relabelObj_t_ne_zero_iff _ U).mpr hU),
        price_eval_relabel_comp P _ ψ U hU,
        price_eval_relabel_comp P hmap _ T hT,
        show (ψ ∘ Function.update id (Fin.last d) (Fin.castSucc (g ⟨k, hk⟩))) ∘ hmap =
          ψ ∘ Function.update id (Fin.last d) (Fin.castSucc (g ⟨k, hk⟩)) ∘ hmap from rfl,
        hupd_hmap, ← price_eval_relabel_comp P (Fin.natAdd d) (φ (k + 1)) T hT]
    rwa [hLHS1, hLHS2] at htr
  have htele : ∀ k : ℕ, k ≤ m →
      |P.eval (relabelObj K (φ 0) (relabelObj K (Fin.natAdd d) T)) -
       P.eval (relabelObj K (φ k) (relabelObj K (Fin.natAdd d) T))| ≤
        ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.1 < k),
          P.dist (f r) (g r) * Real.log (Module.finrank K (T.V r) : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _; simp
    | succ k ih =>
      intro hkm
      have h1 := ih (by omega)
      have h2 := hstep k (by omega)
      have hfilt : Finset.univ.filter (fun r : Fin m => r.1 < k + 1) =
          insert ⟨k, by omega⟩ (Finset.univ.filter (fun r : Fin m => r.1 < k)) := by
        ext r; simp [Fin.ext_iff]; omega
      have hnotmem : (⟨k, by omega⟩ : Fin m) ∉ Finset.univ.filter (fun r : Fin m => r.1 < k) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem]
      calc |P.eval (relabelObj K (φ 0) (relabelObj K (Fin.natAdd d) T)) -
              P.eval (relabelObj K (φ (k + 1)) (relabelObj K (Fin.natAdd d) T))|
          ≤ |P.eval (relabelObj K (φ 0) (relabelObj K (Fin.natAdd d) T)) -
              P.eval (relabelObj K (φ k) (relabelObj K (Fin.natAdd d) T))| +
            |P.eval (relabelObj K (φ k) (relabelObj K (Fin.natAdd d) T)) -
              P.eval (relabelObj K (φ (k + 1)) (relabelObj K (Fin.natAdd d) T))| :=
            abs_sub_le _ _ _
        _ ≤ _ := by linarith
  have hfin := htele m le_rfl
  have h0 : φ 0 ∘ Fin.natAdd d = f := by funext r; simp [φ]
  have hm : φ m ∘ Fin.natAdd d = g := by funext r; simp [φ]
  have hall : Finset.univ.filter (fun r : Fin m => r.1 < m) = Finset.univ := by
    ext r; simp
  rw [hall, price_eval_relabel_comp P (Fin.natAdd d) (φ 0) T hT, h0,
    price_eval_relabel_comp P (Fin.natAdd d) (φ m) T hT, hm] at hfin
  exact hfin

/-! ## Section 2: Exterior-algebra Clifford splitting and Step 1 (one moving leg) -/

@[simp] private lemma finCongr_comp {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : Fin a) :
    finCongr h2 (finCongr h1 x) = finCongr (h1.trans h2) x := Fin.ext rfl

private def finCastProd {a b c : ℕ} (h : c = a * b) (x : Fin c) : Fin a × Fin b :=
  finProdFinEquiv.symm (finCongr h x)

@[simp] private lemma finCastProd_finCongr {a b c : ℕ} (h1 : a * b = c) (h2 : c = a * b)
    (p : Fin a × Fin b) :
    finCastProd h2 (finCongr h1 (finProdFinEquiv p)) = p := by
  simp [finCastProd]

@[simp] private lemma finCastProd_cast {a b c c' : ℕ} (h1 : c' = c) (h2 : c = a * b) (x : Fin c') :
    finCastProd h2 (finCongr h1 x) = finCastProd (h1.trans h2) x := rfl

@[simp] private lemma finCastProd_finCast {a b c c' : ℕ} (h1 : c' = c) (h2 : c = a * b) (x : Fin c') :
    finCastProd h2 (Fin.cast h1 x) = finCastProd (h1.trans h2) x := rfl

@[simp] private lemma finCastProd_finProdFinEquiv {a b : ℕ} (h : a * b = a * b)
    (p : Fin a × Fin b) :
    finCastProd h (finProdFinEquiv p) = p := by
  simp [finCastProd]

/-- Bilinear-lifted linear map `(K^{n₁} ⊗ K^{n₂}) →ₗ K^{n₃}` from a 3-tensor `M`. -/
private noncomputable def kron2Map {K : Type} [Field K] {n₁ n₂ n₃ : ℕ}
    (M : Fin n₃ → Fin n₁ → Fin n₂ → K) :
    ((Fin n₁ → K) ⊗[K] (Fin n₂ → K)) →ₗ[K] (Fin n₃ → K) :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v k => ∑ i : Fin n₁, ∑ j : Fin n₂, M k i j * u i * v j
          map_add' := fun v₁ v₂ => by
            ext k; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun a v => by
            ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
      map_add' := fun u₁ u₂ => by
        apply LinearMap.ext; intro v; ext k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a u => by
        apply LinearMap.ext; intro v; ext k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }

private lemma kron2Map_single {K : Type} [Field K] {n₁ n₂ n₃ : ℕ}
    (M : Fin n₃ → Fin n₁ → Fin n₂ → K) (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    kron2Map M (Pi.single i (1 : K) ⊗ₜ[K] Pi.single j (1 : K)) k = M k i j := by
  simp only [kron2Map, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ => ?_
    simp [Pi.single_eq_of_ne hi']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Direct restriction into `kron (coordTensor n₁ c₁) (coordTensor n₂ c₂)` without `finProdFinEquiv`. -/
private lemma coordTensor_restrict_kron2 {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ n₃ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K)
    (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K)
    (c₃ : (∀ s : Fin d, Fin (n₃ s)) → K)
    (M : ∀ s : Fin d, Fin (n₃ s) → Fin (n₁ s) → Fin (n₂ s) → K)
    (hM : ∀ idx₃ : ∀ s : Fin d, Fin (n₃ s),
      c₃ idx₃ = ∑ idx₁ : ∀ s : Fin d, Fin (n₁ s), ∑ idx₂ : ∀ s : Fin d, Fin (n₂ s),
        c₁ idx₁ * c₂ idx₂ * ∏ s : Fin d, M s (idx₃ s) (idx₁ s) (idx₂ s)) :
    MME.TensorObj.Restrict (coordTensor K n₃ c₃)
      (MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂)) := by
  have hinter : ∀ (v₁ : ∀ s, finSpace K n₁ s) (v₂ : ∀ s, finSpace K n₂ s),
      MME.interchange (PiTensorProduct.tprod K v₁) (PiTensorProduct.tprod K v₂) =
        PiTensorProduct.tprod K (fun s => v₁ s ⊗ₜ[K] v₂ s) := by
    intro v₁ v₂
    show (MME.interchange (PiTensorProduct.tprod K v₁)) (PiTensorProduct.tprod K v₂) = _
    unfold MME.interchange; rw [PiTensorProduct.lift.tprod]
    show (PiTensorProduct.lift (MME.interchangeInner v₁)) (PiTensorProduct.tprod K v₂) = _
    rw [PiTensorProduct.lift.tprod]; rfl
  refine ⟨fun s => kron2Map (M s), ?_⟩
  apply coordTensor_ext_t; intro idx₃
  rw [tprod_basis_coord, hM idx₃]
  change (constantBaseRingEquiv (Fin d) K)
    (PiTensorProduct.map (fun s => LinearMap.proj (idx₃ s))
      (PiTensorProduct.map (fun s => kron2Map (M s))
        (MME.interchange
          (∑ idx₁, c₁ idx₁ • PiTensorProduct.tprod K (s := finSpace K n₁) (fun s => Pi.single (idx₁ s) 1))
          (∑ idx₂, c₂ idx₂ • PiTensorProduct.tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) 1))))) = _
  rw [map_sum]
  simp only [LinearMap.sum_apply, map_sum, map_smul, LinearMap.smul_apply, hinter,
    PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply,
    kron2Map_single, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => by ring

/-- Trilinear-lifted linear map `((K^{n₁} ⊗ K^{n₂}) ⊗ K^{n₃}) →ₗ K^{n₄}` from a 4-tensor `M`. -/
private noncomputable def kron3Map {K : Type} [Field K] {n₁ n₂ n₃ n₄ : ℕ}
    (M : Fin n₄ → Fin n₁ → Fin n₂ → Fin n₃ → K) :
    (((Fin n₁ → K) ⊗[K] (Fin n₂ → K)) ⊗[K] (Fin n₃ → K)) →ₗ[K] (Fin n₄ → K) :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun w l =>
            ∑ k : Fin n₃, kron2Map (fun l' i j => M l' i j k) u l * w k
          map_add' := fun w₁ w₂ => by
            ext l; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun a w => by
            ext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring }
      map_add' := fun u₁ u₂ => by
        apply LinearMap.ext; intro w; ext l
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a u => by
        apply LinearMap.ext; intro w; ext l
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }

private lemma kron3Map_single {K : Type} [Field K] {n₁ n₂ n₃ n₄ : ℕ}
    (M : Fin n₄ → Fin n₁ → Fin n₂ → Fin n₃ → K)
    (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) (l : Fin n₄) :
    kron3Map M ((Pi.single i (1 : K) ⊗ₜ[K] Pi.single j (1 : K)) ⊗ₜ[K] Pi.single k (1 : K)) l =
      M l i j k := by
  simp only [kron3Map, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single k]
  · simp [kron2Map_single]
  · intro k' _ hk'; simp [Pi.single_eq_of_ne hk']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Direct restriction into `kron (kron c₁ c₂) c₃`. -/
private lemma coordTensor_restrict_kron3 {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ n₃ n₄ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K)
    (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K)
    (c₃ : (∀ s : Fin d, Fin (n₃ s)) → K)
    (c₄ : (∀ s : Fin d, Fin (n₄ s)) → K)
    (M : ∀ s : Fin d, Fin (n₄ s) → Fin (n₁ s) → Fin (n₂ s) → Fin (n₃ s) → K)
    (hM : ∀ idx₄ : ∀ s : Fin d, Fin (n₄ s),
      c₄ idx₄ = ∑ idx₁, ∑ idx₂, ∑ idx₃,
        c₁ idx₁ * c₂ idx₂ * c₃ idx₃ * ∏ s : Fin d, M s (idx₄ s) (idx₁ s) (idx₂ s) (idx₃ s)) :
    MME.TensorObj.Restrict (coordTensor K n₄ c₄)
      (MME.TensorObj.kron
        (MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
        (coordTensor K n₃ c₃)) := by
  have hinter : ∀ {V W : Fin d → Type} [∀ s, AddCommGroup (V s)] [∀ s, Module K (V s)]
      [∀ s, AddCommGroup (W s)] [∀ s, Module K (W s)]
      (v₁ : ∀ s, V s) (v₂ : ∀ s, W s),
      MME.interchange (PiTensorProduct.tprod K v₁) (PiTensorProduct.tprod K v₂) =
        PiTensorProduct.tprod K (fun s => v₁ s ⊗ₜ[K] v₂ s) := by
    intro V W _ _ _ _ v₁ v₂
    show (MME.interchange (PiTensorProduct.tprod K v₁)) (PiTensorProduct.tprod K v₂) = _
    unfold MME.interchange; rw [PiTensorProduct.lift.tprod]
    show (PiTensorProduct.lift (MME.interchangeInner v₁)) (PiTensorProduct.tprod K v₂) = _
    rw [PiTensorProduct.lift.tprod]; rfl
  refine ⟨fun s => kron3Map (M s), ?_⟩
  apply coordTensor_ext_t; intro idx₄
  rw [tprod_basis_coord, hM idx₄]
  change (constantBaseRingEquiv (Fin d) K)
    (PiTensorProduct.map (fun s => LinearMap.proj (idx₄ s))
      (PiTensorProduct.map (fun s => kron3Map (M s))
        (MME.interchange
          (MME.interchange
            (∑ idx₁, c₁ idx₁ • PiTensorProduct.tprod K (s := finSpace K n₁) (fun s => Pi.single (idx₁ s) 1))
            (∑ idx₂, c₂ idx₂ • PiTensorProduct.tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) 1)))
          (∑ idx₃, c₃ idx₃ • PiTensorProduct.tprod K (s := finSpace K n₃) (fun s => Pi.single (idx₃ s) 1))))) = _
  rw [map_sum]
  simp only [LinearMap.sum_apply, map_sum, map_smul, LinearMap.smul_apply, hinter,
    PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply,
    kron3Map_single, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ =>
    Finset.sum_congr rfl fun idx₃ _ => by ring

/-- Clean coordinate form of moving leg `z` to `w` (`z ≠ w`) on `coordTensor K m c`. -/
private def swapLegDim {d : ℕ} (m : Fin d → ℕ) (z w : Fin d) (s : Fin d) : ℕ :=
  if s = w then m w * m z else if s = z then 1 else m s

private def swapLegUnfold {d : ℕ} {m : Fin d → ℕ} {z w : Fin d} (_ : z ≠ w)
    (idx : ∀ s : Fin d, Fin (swapLegDim m z w s)) (s : Fin d) : Fin (m s) :=
  if hsw : s = w then
    hsw ▸ (finCastProd (a := m w) (b := m z) (by simp [swapLegDim]) (idx w)).1
  else if hsz : s = z then
    hsz ▸ (finCastProd (a := m w) (b := m z) (by simp [swapLegDim]) (idx w)).2
  else
    finCongr (by simp [swapLegDim, hsw, hsz]) (idx s)

private lemma swapLeg_coordTensor_iso {K : Type} [Field K] {d : ℕ}
    {m : Fin d → ℕ} (c : (∀ s : Fin d, Fin (m s)) → K) {z w : Fin d} (hzw : z ≠ w) :
    MME.TensorObj.Isomorphic
      (relabelObj K (Function.update id z w) (coordTensor K m c))
      (coordTensor K (swapLegDim m z w) (fun idx => c (swapLegUnfold hzw idx))) := by
  let f : Fin d → Fin d := Function.update id z w
  have hfz : f z = w := Function.update_self z w id
  have hfw : f w = w := Function.update_of_ne hzw.symm w id
  have hf_ne : ∀ s, s ≠ z → f s = s := fun s hs => Function.update_of_ne hs w id
  refine (relabelObj_coordTensor_iso f c).trans ?_
  let e : ∀ j : Fin d, (∀ i : { i : Fin d // f i = j }, Fin (m i.1)) ≃ Fin _ :=
    fun _ => Fintype.equivFin _
  let σ : ∀ j : Fin d, Fin (Fintype.card (∀ i : { i : Fin d // f i = j }, Fin (m i.1))) ≃
      Fin (swapLegDim m z w j) := fun j =>
    (e j).symm.trans
      (if hjw : j = w then
        ({ toFun := fun g =>
             finCongr (show m w * m z = swapLegDim m z w j by unfold swapLegDim; rw [if_pos hjw])
               (finProdFinEquiv (g ⟨w, hjw ▸ hfw⟩, g ⟨z, hjw ▸ hfz⟩))
           invFun := fun v ⟨i, hi⟩ =>
             let p := finCastProd (a := m w) (b := m z)
               (show swapLegDim m z w j = m w * m z by unfold swapLegDim; rw [if_pos hjw]) v
             if hiw : i = w then hiw ▸ p.1
             else if hiz : i = z then hiz ▸ p.2
             else False.elim (by
               have := (hf_ne i hiz).symm.trans hi
               exact hiw (this.trans hjw))
           left_inv := fun g => by
             funext ⟨i, hi⟩
             dsimp only
             rw [finCastProd_finCongr]
             by_cases hiw : i = w
             · subst i; simp only [↓reduceDIte]
             · by_cases hiz : i = z
               · subst i; simp only [dif_neg hzw, ↓reduceDIte]
               · exact False.elim (hiw (((hf_ne i hiz).symm.trans hi).trans hjw))
           right_inv := fun v => by
             dsimp only
             simp only [dif_pos rfl, dif_neg hzw, finCastProd, Prod.mk.eta, Equiv.apply_symm_apply,
               finCongr_comp, finCongr_refl, Equiv.refl_apply] } :
          (∀ i : { i : Fin d // f i = j }, Fin (m i.1)) ≃ Fin (swapLegDim m z w j))
      else if hjz : j = z then
        ({ toFun := fun _ => ⟨0, by unfold swapLegDim; rw [if_neg hjw, if_pos hjz]; omega⟩
           invFun := fun _ ⟨i, hi⟩ => False.elim (by
             by_cases hiz : i = z
             · rw [hiz] at hi; exact hzw (hjz.symm.trans (hi.symm.trans hfz))
             · exact hiz ((hf_ne i hiz).symm.trans (hi.trans hjz)))
           left_inv := fun g => by
             funext ⟨i, hi⟩
             exfalso
             by_cases hiz : i = z
             · rw [hiz] at hi; exact hzw (hjz.symm.trans (hi.symm.trans hfz))
             · exact hiz ((hf_ne i hiz).symm.trans (hi.trans hjz))
           right_inv := fun v => by
             apply Fin.ext
             have hlt : v.1 < 1 :=
               Nat.lt_of_lt_of_eq v.2 (by unfold swapLegDim; rw [if_neg hjw, if_pos hjz])
             dsimp only; omega } :
          (∀ i : { i : Fin d // f i = j }, Fin (m i.1)) ≃ Fin (swapLegDim m z w j))
      else
        ({ toFun := fun g =>
             finCongr (show m j = swapLegDim m z w j by unfold swapLegDim; rw [if_neg hjw, if_neg hjz])
               (g ⟨j, hf_ne j hjz⟩)
           invFun := fun v ⟨i, hi⟩ =>
             have hij : i = j := by
               by_cases hiz : i = z
               · rw [hiz] at hi; exact absurd (hi.symm.trans hfz) hjw
               · exact (hf_ne i hiz).symm.trans hi
             finCongr
               (show swapLegDim m z w j = m i by
                 rw [hij]; unfold swapLegDim; rw [if_neg hjw, if_neg hjz]) v
           left_inv := fun g => by
             funext ⟨i, hi⟩
             have hij : i = j := by
               by_cases hiz : i = z
               · rw [hiz] at hi; exact absurd (hi.symm.trans hfz) hjw
               · exact (hf_ne i hiz).symm.trans hi
             cases hij
             dsimp only
             simp only [finCongr_comp, finCongr_refl, Equiv.refl_apply]
           right_inv := fun v => by
             dsimp only
             simp only [finCongr_comp, finCongr_refl, Equiv.refl_apply] } :
          (∀ i : { i : Fin d // f i = j }, Fin (m i.1)) ≃ Fin (swapLegDim m z w j)))
  refine coordTensor_reindex_iso σ _ _ fun idx => ?_
  congr 1; funext s
  by_cases hsw : s = w
  · subst s
    have h1 : σ w (idx w) =
        finCongr (show m w * m z = swapLegDim m z w w by unfold swapLegDim; rw [if_pos rfl])
          (finProdFinEquiv ((e w).symm (idx w) ⟨w, hfw⟩, (e w).symm (idx w) ⟨z, hfz⟩)) := by
      simp only [σ, Equiv.trans_apply, ↓reduceDIte, Equiv.coe_fn_mk]
    simp only [swapLegUnfold, ↓reduceDIte, h1, finCastProd_finCongr]
    dsimp only [e]
    have htr : ∀ (t : Fin d) (ht : t = w),
        (Fintype.equivFin (∀ i : { i : Fin d // f i = t }, Fin (m i.1))).symm (idx t) ⟨w, hfw.trans ht.symm⟩ =
        (Fintype.equivFin (∀ i : { i : Fin d // f i = w }, Fin (m i.1))).symm (idx w) ⟨w, hfw⟩ := by
      intro t ht; cases ht; rfl
    exact htr (f w) hfw
  · by_cases hsz : s = z
    · subst s
      have h1 : σ w (idx w) =
          finCongr (show m w * m z = swapLegDim m z w w by unfold swapLegDim; rw [if_pos rfl])
            (finProdFinEquiv ((e w).symm (idx w) ⟨w, hfw⟩, (e w).symm (idx w) ⟨z, hfz⟩)) := by
        simp only [σ, Equiv.trans_apply, ↓reduceDIte, Equiv.coe_fn_mk]
      simp only [swapLegUnfold, dif_neg hzw, ↓reduceDIte, h1, finCastProd_finCongr]
      dsimp only [e]
      have htr : ∀ (t : Fin d) (ht : t = w),
          (Fintype.equivFin (∀ i : { i : Fin d // f i = t }, Fin (m i.1))).symm (idx t) ⟨z, hfz.trans ht.symm⟩ =
          (Fintype.equivFin (∀ i : { i : Fin d // f i = w }, Fin (m i.1))).symm (idx w) ⟨z, hfz⟩ := by
        intro t ht; cases ht; rfl
      exact htr (f z) hfz
    · have h1 : σ s (idx s) =
          finCongr (show m s = swapLegDim m z w s by unfold swapLegDim; rw [if_neg hsw, if_neg hsz])
            ((e s).symm (idx s) ⟨s, hf_ne s hsz⟩) := by
        simp only [σ, Equiv.trans_apply, dif_neg hsw, dif_neg hsz, Equiv.coe_fn_mk]
      simp only [swapLegUnfold, dif_neg hsw, dif_neg hsz, h1, finCongr_comp, finCongr_refl,
        Equiv.refl_apply]
      dsimp only [e]
      have hfs : f s = s := hf_ne s hsz
      have htr : ∀ (t : Fin d) (ht : t = s),
          (Fintype.equivFin (∀ i : { i : Fin d // f i = t }, Fin (m i.1))).symm (idx t) ⟨s, hfs.trans ht.symm⟩ =
          (Fintype.equivFin (∀ i : { i : Fin d // f i = s }, Fin (m i.1))).symm (idx s) ⟨s, hfs⟩ := by
        intro t ht; cases ht; rfl
      exact htr (f s) hfs

/-! ### Exterior algebra Clifford relation `D_r L_p + L_p D_r = δ_{pr} Id` -/

private def extSign (K : Type) [Field K] {Q : ℕ} (p : Fin Q) (S : Finset (Fin Q)) : K :=
  (-1 : K) ^ (S.filter (· < p)).card

private def wedgeEntry (K : Type) [Field K] {Q : ℕ} (p : Fin Q) (U V : Finset (Fin Q)) : K :=
  if p ∉ V ∧ U = insert p V then extSign K p V else 0

private def contrEntry (K : Type) [Field K] {Q : ℕ} (r : Fin Q) (W U : Finset (Fin Q)) : K :=
  wedgeEntry K r U W

private abbrev DegSet (Q k : ℕ) := { S : Finset (Fin Q) // S.card = k }
private abbrev DegPred (Q k : ℕ) := { S : Finset (Fin Q) // S.card + 1 = k }

private lemma card_degSet (Q k : ℕ) : Fintype.card (DegSet Q k) = Nat.choose Q k := by
  let e : DegSet Q k ≃ { S // S ∈ (Finset.univ : Finset (Fin Q)).powersetCard k } :=
    { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma card_degPred_pos {Q k : ℕ} (hk : 0 < k) :
    Fintype.card (DegPred Q k) = Nat.choose Q (k - 1) := by
  let e : DegPred Q k ≃ DegSet Q (k - 1) :=
    { toFun := fun S => ⟨S.1, by have := S.2; omega⟩
      invFun := fun S => ⟨S.1, by have := S.2; omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, card_degSet]

private def cliffP1Coeff (K : Type) [Field K] (Q k : ℕ)
    (p r : Fin Q) (β α : DegSet Q k) : K :=
  ∑ γ : DegSet Q (k + 1), contrEntry K r β.1 γ.1 * wedgeEntry K p γ.1 α.1

private def cliffP2Coeff (K : Type) [Field K] (Q k : ℕ)
    (p r : Fin Q) (β α : DegSet Q k) : K :=
  ∑ δ : DegPred Q k, wedgeEntry K p β.1 δ.1 * contrEntry K r δ.1 α.1

private lemma cliffP1Coeff_eq (K : Type) [Field K] (Q k : ℕ)
    (p r : Fin Q) (β α : DegSet Q k) :
    cliffP1Coeff K Q k p r β α =
      if p ∉ α.1 ∧ r ∉ β.1 ∧ insert p α.1 = insert r β.1 then
        extSign K r β.1 * extSign K p α.1
      else 0 := by
  unfold cliffP1Coeff
  by_cases hcond : p ∉ α.1 ∧ r ∉ β.1 ∧ insert p α.1 = insert r β.1
  · rw [if_pos hcond]
    obtain ⟨hp, hr, heq⟩ := hcond
    let γ₀ : DegSet Q (k + 1) := ⟨insert p α.1, by rw [Finset.card_insert_of_notMem hp, α.2]⟩
    rw [Finset.sum_eq_single γ₀]
    · simp only [contrEntry, wedgeEntry, γ₀, hp, hr, heq, not_false_eq_true, and_self, ↓reduceIte]
    · intro γ _ hne
      have hne' : γ.1 ≠ insert p α.1 := fun h => hne (Subtype.ext h)
      simp only [wedgeEntry, hne', and_false, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun γ _ => ?_
    by_cases h1 : p ∉ α.1 ∧ γ.1 = insert p α.1
    · by_cases h2 : r ∉ β.1 ∧ γ.1 = insert r β.1
      · exact absurd ⟨h1.1, h2.1, h1.2.symm.trans h2.2⟩ hcond
      · simp only [contrEntry, wedgeEntry, if_neg h2, zero_mul]
    · simp only [wedgeEntry, if_neg h1, mul_zero]

private lemma cliffP2Coeff_eq (K : Type) [Field K] (Q k : ℕ)
    (p r : Fin Q) (β α : DegSet Q k) :
    cliffP2Coeff K Q k p r β α =
      if r ∈ α.1 ∧ p ∈ β.1 ∧ α.1.erase r = β.1.erase p then
        extSign K p (β.1.erase p) * extSign K r (α.1.erase r)
      else 0 := by
  unfold cliffP2Coeff
  by_cases hcond : r ∈ α.1 ∧ p ∈ β.1 ∧ α.1.erase r = β.1.erase p
  · rw [if_pos hcond]
    obtain ⟨hr, hp, heq⟩ := hcond
    let δ₀ : DegPred Q k := ⟨α.1.erase r, by
      have h1 := Finset.card_erase_add_one hr; omega⟩
    rw [Finset.sum_eq_single δ₀]
    · have h1 : p ∉ δ₀.1 ∧ β.1 = insert p δ₀.1 := by
        refine ⟨?_, ?_⟩
        · dsimp only [δ₀]; rw [heq]; exact Finset.notMem_erase p β.1
        · dsimp only [δ₀]; rw [heq, Finset.insert_erase hp]
      have h2 : r ∉ δ₀.1 ∧ α.1 = insert r δ₀.1 := by
        exact ⟨Finset.notMem_erase r α.1, (Finset.insert_erase hr).symm⟩
      simp only [contrEntry, wedgeEntry]
      rw [if_pos h1, if_pos h2]
      simp only [δ₀, heq]
    · intro δ _ hne
      by_cases h2 : r ∉ δ.1 ∧ α.1 = insert r δ.1
      · exfalso; apply hne; apply Subtype.ext
        dsimp only [δ₀]; rw [h2.2, Finset.erase_insert h2.1]
      · simp only [contrEntry, wedgeEntry, if_neg h2, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun δ _ => ?_
    by_cases h1 : p ∉ δ.1 ∧ β.1 = insert p δ.1
    · by_cases h2 : r ∉ δ.1 ∧ α.1 = insert r δ.1
      · exfalso; apply hcond
        refine ⟨h2.2 ▸ Finset.mem_insert_self r δ.1, h1.2 ▸ Finset.mem_insert_self p δ.1, ?_⟩
        rw [h2.2, h1.2, Finset.erase_insert h2.1, Finset.erase_insert h1.1]
      · simp only [contrEntry, wedgeEntry, if_neg h2, mul_zero]
    · simp only [wedgeEntry, if_neg h1, zero_mul]

private lemma cliffP2Coeff_zero (K : Type) [Field K] (Q : ℕ)
    (p r : Fin Q) (β α : DegSet Q 0) :
    cliffP2Coeff K Q 0 p r β α = 0 := by
  unfold cliffP2Coeff
  refine Finset.sum_eq_zero fun δ _ => False.elim (by have := δ.2; omega)

private lemma clifford_identity (K : Type) [Field K] (Q k : ℕ)
    (p r : Fin Q) (β α : DegSet Q k) :
    cliffP1Coeff K Q k p r β α + cliffP2Coeff K Q k p r β α =
      if p = r ∧ α = β then 1 else 0 := by
  rw [cliffP1Coeff_eq, cliffP2Coeff_eq]
  have hsq : ∀ (x : Fin Q) (S : Finset (Fin Q)), extSign K x S * extSign K x S = 1 := by
    intro x S
    unfold extSign
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  by_cases hpr : p = r
  · subst hpr
    by_cases hab : α = β
    · subst hab
      rw [show (if p = p ∧ α = α then (1 : K) else 0) = 1 from if_pos ⟨rfl, rfl⟩]
      by_cases hp : p ∈ α.1
      · rw [if_neg (fun h => h.1 hp), if_pos ⟨hp, hp, rfl⟩, zero_add, hsq]
      · rw [if_pos ⟨hp, hp, rfl⟩, if_neg (fun h => hp h.1), add_zero, hsq]
    · rw [show (if p = p ∧ α = β then (1 : K) else 0) = 0 from if_neg (fun h => hab h.2)]
      have h1 : ¬ (p ∉ α.1 ∧ p ∉ β.1 ∧ insert p α.1 = insert p β.1) := by
        rintro ⟨hp1, hp2, heq⟩
        apply hab; apply Subtype.ext
        have := congrArg (fun S => S.erase p) heq
        simpa [Finset.erase_insert hp1, Finset.erase_insert hp2] using this
      have h2 : ¬ (p ∈ α.1 ∧ p ∈ β.1 ∧ α.1.erase p = β.1.erase p) := by
        rintro ⟨hp1, hp2, heq⟩
        apply hab; apply Subtype.ext
        have := congrArg (fun S => insert p S) heq
        simpa [Finset.insert_erase hp1, Finset.insert_erase hp2] using this
      rw [if_neg h1, if_neg h2, add_zero]
  · rw [show (if p = r ∧ α = β then (1 : K) else 0) = 0 from if_neg (fun h => hpr h.1)]
    have hequiv : (p ∉ α.1 ∧ r ∉ β.1 ∧ insert p α.1 = insert r β.1) ↔
        (r ∈ α.1 ∧ p ∈ β.1 ∧ α.1.erase r = β.1.erase p) := by
      constructor
      · rintro ⟨hp, hr, heq⟩
        have hrα : r ∈ α.1 := by
          have : r ∈ insert p α.1 := heq ▸ Finset.mem_insert_self r β.1
          exact (Finset.mem_insert.mp this).resolve_left (Ne.symm hpr)
        have hpβ : p ∈ β.1 := by
          have : p ∈ insert r β.1 := heq ▸ Finset.mem_insert_self p α.1
          exact (Finset.mem_insert.mp this).resolve_left hpr
        refine ⟨hrα, hpβ, ?_⟩
        ext x
        simp only [Finset.mem_erase]
        constructor
        · rintro ⟨hxr, hxα⟩
          refine ⟨fun hxp => hp (hxp ▸ hxα), ?_⟩
          have : x ∈ insert r β.1 := heq ▸ Finset.mem_insert_of_mem hxα
          exact (Finset.mem_insert.mp this).resolve_left hxr
        · rintro ⟨hxp, hxβ⟩
          refine ⟨fun hxr => hr (hxr ▸ hxβ), ?_⟩
          have : x ∈ insert p α.1 := heq.symm ▸ Finset.mem_insert_of_mem hxβ
          exact (Finset.mem_insert.mp this).resolve_left hxp
      · rintro ⟨hrα, hpβ, heq⟩
        have hpα : p ∉ α.1 := by
          intro h
          have : p ∈ α.1.erase r := Finset.mem_erase.mpr ⟨hpr, h⟩
          rw [heq] at this
          exact Finset.notMem_erase p β.1 this
        have hrβ : r ∉ β.1 := by
          intro h
          have : r ∈ β.1.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpr, h⟩
          rw [← heq] at this
          exact Finset.notMem_erase r α.1 this
        refine ⟨hpα, hrβ, ?_⟩
        ext x
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hxα)
          · exact Or.inr hpβ
          · by_cases hxr : x = r
            · exact Or.inl hxr
            · have : x ∈ β.1.erase p := heq ▸ Finset.mem_erase.mpr ⟨hxr, hxα⟩
              exact Or.inr (Finset.mem_of_mem_erase this)
        · rintro (rfl | hxβ)
          · exact Or.inr hrα
          · by_cases hxp : x = p
            · exact Or.inl hxp
            · have : x ∈ α.1.erase r := heq.symm ▸ Finset.mem_erase.mpr ⟨hxp, hxβ⟩
              exact Or.inr (Finset.mem_of_mem_erase this)
    by_cases h2 : r ∈ α.1 ∧ p ∈ β.1 ∧ α.1.erase r = β.1.erase p
    · have h1 := hequiv.mpr h2
      rw [if_pos h1, if_pos h2]
      obtain ⟨hrα, hpβ, heq⟩ := h2
      obtain ⟨hpα, hrβ, _⟩ := h1
      set δ := α.1.erase r
      have hα : α.1 = insert r δ := (Finset.insert_erase hrα).symm
      have hβ : β.1 = insert p δ := by rw [heq, Finset.insert_erase hpβ]
      have hpδ : p ∉ δ := fun h => hpα (Finset.mem_of_mem_erase h)
      have hrδ : r ∉ δ := Finset.notMem_erase r α.1
      have hc1 : (β.1.filter (· < r)).card =
          (δ.filter (· < r)).card + if p < r then 1 else 0 := by
        rw [hβ, Finset.filter_insert]
        split_ifs with hlt
        · rw [Finset.card_insert_of_notMem (by simp [hpδ])]
        · omega
      have hc2 : (α.1.filter (· < p)).card =
          (δ.filter (· < p)).card + if r < p then 1 else 0 := by
        rw [hα, Finset.filter_insert]
        split_ifs with hlt
        · rw [Finset.card_insert_of_notMem (by simp [hrδ])]
        · omega
      have htri : (if p < r then 1 else 0) + (if r < p then 1 else 0) = 1 := by
        rcases lt_trichotomy p r with h | h | h
        · rw [if_pos h, if_neg (not_lt.mpr (le_of_lt h))]
        · exact absurd h hpr
        · rw [if_neg (not_lt.mpr (le_of_lt h)), if_pos h]
      have hexp : (β.1.filter (· < r)).card + (α.1.filter (· < p)).card =
          (δ.filter (· < p)).card + (δ.filter (· < r)).card + 1 := by omega
      unfold extSign
      rw [← pow_add, hexp, pow_succ, ← heq, ← pow_add]
      ring
    · rw [if_neg (mt hequiv.mp h2), if_neg h2, add_zero]

/-! ### Clifford tensor split and its universal kernel restrictions -/

private def cliffAmbDim {d : ℕ} (m : Fin d → ℕ) (a b z : Fin d) (k : ℕ) (s : Fin d) : ℕ :=
  if s = a ∨ s = b then m s * Fintype.card (DegSet (m z) k) else m s

private def cliffBaseIdx {d : ℕ} {m : Fin d → ℕ} {a b z : Fin d} {k : ℕ}
    (idx : ∀ s : Fin d, Fin (cliffAmbDim m a b z k s)) (s : Fin d) : Fin (m s) :=
  if hs : s = a ∨ s = b then
    (finCastProd (a := m s) (b := Fintype.card (DegSet (m z) k))
      (by simp [cliffAmbDim, hs]) (idx s)).1
  else
    finCongr (by simp [cliffAmbDim, hs]) (idx s)

private noncomputable def cliffAlpha {d : ℕ} {m : Fin d → ℕ} {a b z : Fin d} {k : ℕ}
    (idx : ∀ s : Fin d, Fin (cliffAmbDim m a b z k s)) : DegSet (m z) k :=
  (Fintype.equivFin _).symm
    (finCastProd (a := m a) (b := Fintype.card (DegSet (m z) k))
      (by simp [cliffAmbDim]) (idx a)).2

private noncomputable def cliffBeta {d : ℕ} {m : Fin d → ℕ} {a b z : Fin d} {k : ℕ}
    (idx : ∀ s : Fin d, Fin (cliffAmbDim m a b z k s)) : DegSet (m z) k :=
  (Fintype.equivFin _).symm
    (finCastProd (a := m b) (b := Fintype.card (DegSet (m z) k))
      (by simp [cliffAmbDim]) (idx b)).2

private noncomputable def cliffLhs {K : Type} [Field K] {d : ℕ}
    {m : Fin d → ℕ} (c : (∀ s : Fin d, Fin (m s)) → K) (a b z : Fin d) (k : ℕ) :
    (∀ s : Fin d, Fin (cliffAmbDim m a b z k s)) → K :=
  fun idx =>
    c (cliffBaseIdx idx) * if cliffAlpha idx = cliffBeta idx then 1 else 0

private noncomputable def cliffKernel {K : Type} [Field K] {d : ℕ}
    {m : Fin d → ℕ} (c : (∀ s : Fin d, Fin (m s)) → K) (a b z : Fin d) (k : ℕ)
    (F : Fin (m z) → Fin (m z) → DegSet (m z) k → DegSet (m z) k → K) :
    (∀ s : Fin d, Fin (cliffAmbDim m a b z k s)) → K :=
  fun idx =>
    ∑ p : Fin (m z),
      c (Function.update (cliffBaseIdx idx) z p) *
        F p (cliffBaseIdx idx z) (cliffBeta idx) (cliffAlpha idx)

private lemma cliffLhs_eq_add {K : Type} [Field K] {d : ℕ}
    {m : Fin d → ℕ} (c : (∀ s : Fin d, Fin (m s)) → K) (a b z : Fin d) (k : ℕ)
    (idx : ∀ s : Fin d, Fin (cliffAmbDim m a b z k s)) :
    cliffLhs c a b z k idx =
      cliffKernel c a b z k (cliffP1Coeff K (m z) k) idx +
      cliffKernel c a b z k (cliffP2Coeff K (m z) k) idx := by
  unfold cliffKernel cliffLhs
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ p : Fin (m z),
      c (Function.update (cliffBaseIdx idx) z p) *
          cliffP1Coeff K (m z) k p (cliffBaseIdx idx z) (cliffBeta idx) (cliffAlpha idx) +
        c (Function.update (cliffBaseIdx idx) z p) *
          cliffP2Coeff K (m z) k p (cliffBaseIdx idx z) (cliffBeta idx) (cliffAlpha idx) =
      c (Function.update (cliffBaseIdx idx) z p) *
        (if p = cliffBaseIdx idx z ∧ cliffAlpha idx = cliffBeta idx then 1 else 0) := by
    intro p; rw [← mul_add, clifford_identity]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (cliffBaseIdx idx z)]
  · simp only [Function.update_eq_self, true_and]
  · intro p _ hp; simp [hp]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma cliffLhs_iso_kron_edge {K : Type} [Field K] {d : ℕ}
    {m : Fin d → ℕ} (c : (∀ s : Fin d, Fin (m s)) → K)
    {a b z : Fin d} (hab : a ≠ b) (k : ℕ) :
    MME.TensorObj.Isomorphic
      (coordTensor K (cliffAmbDim m a b z k) (cliffLhs c a b z k))
      (MME.TensorObj.kron (coordTensor K m c)
        (edgeObj K d a b (Fintype.card (DegSet (m z) k)))) := by
  let R := Fintype.card (DegSet (m z) k)
  have hR := (kron_iso_compat (MME.TensorObj.Isomorphic.refl (coordTensor K m c))
    (edgeObj_eq_coordTensor_iso hab R)).trans (coordTensor_kron_iso _ _)
  refine MME.TensorObj.Isomorphic.trans ?_ hR.symm
  let σ : ∀ s : Fin d, Fin (cliffAmbDim m a b z k s) ≃
      Fin (m s * if s = a ∨ s = b then R else 1) := fun s =>
    if hs : s = a ∨ s = b then
      finCongr (by simp [cliffAmbDim, hs, R])
    else
      finCongr (by simp [cliffAmbDim, hs])
  refine coordTensor_reindex_iso σ _ _ fun idx => ?_
  unfold cliffLhs
  have hbase : (fun s => (finProdFinEquiv.symm (σ s (idx s))).1) = cliffBaseIdx idx := by
    funext s
    apply Fin.ext
    by_cases hs : s = a ∨ s = b
    · simp only [σ, dif_pos hs, cliffBaseIdx, finCastProd, finProdFinEquiv_symm_apply,
        Fin.divNat, finCongr_apply, Fin.val_cast, if_pos hs, R]
    · simp only [σ, dif_neg hs, cliffBaseIdx, finProdFinEquiv_symm_apply,
        Fin.divNat, finCongr_apply, Fin.val_cast, if_neg hs, Nat.div_one]
  have hα : ((finProdFinEquiv.symm (σ a (idx a))).2).1 = ((Fintype.equivFin _) (cliffAlpha idx)).1 := by
    simp only [σ, dif_pos (Or.inl rfl), cliffAlpha, finCastProd, Equiv.apply_symm_apply,
      finProdFinEquiv_symm_apply, Fin.modNat, finCongr_apply, Fin.val_cast, true_or, ↓reduceIte, R]
  have hβ : ((finProdFinEquiv.symm (σ b (idx b))).2).1 = ((Fintype.equivFin _) (cliffBeta idx)).1 := by
    simp only [σ, dif_pos (Or.inr rfl), cliffBeta, finCastProd, Equiv.apply_symm_apply,
      finProdFinEquiv_symm_apply, Fin.modNat, finCongr_apply, Fin.val_cast, or_true, ↓reduceIte, R]
  rw [hbase, hα, hβ]
  congr 1
  by_cases h : cliffAlpha idx = cliffBeta idx
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg]
    intro heq
    exact h ((Fintype.equivFin _).injective (Fin.ext heq))

/-- Helper: building an element of `cliffAmbDim` from `(baseIdx, α, β)`. -/
private noncomputable def mkCliffIdx {d : ℕ} {m : Fin d → ℕ} {a b z : Fin d} {k : ℕ}
    (base : ∀ s : Fin d, Fin (m s)) (α β : DegSet (m z) k) :
    ∀ s : Fin d, Fin (cliffAmbDim m a b z k s) := fun s =>
  if hsa : s = a then
    finCongr (by simp [cliffAmbDim, hsa])
      (finProdFinEquiv (base s, (Fintype.equivFin _) α))
  else if hsb : s = b then
    finCongr (by simp [cliffAmbDim, hsb])
      (finProdFinEquiv (base s, (Fintype.equivFin _) β))
  else
    finCongr (by simp [cliffAmbDim, hsa, hsb]) (base s)

/-- Edge index helper collapsing sums over `edgeObj` coordinates to a single `Fin N` sum. -/
private def edgeIdx {d : ℕ} (u v : Fin d) {N : ℕ} (γ : Fin N) (s : Fin d) :
    Fin (if s = u ∨ s = v then N else 1) :=
  if hs : s = u ∨ s = v then finCongr (by simp [hs]) γ
  else ⟨0, by simp [hs]⟩

private lemma sum_edge_indices {K : Type} [Field K] {d : ℕ} {u v : Fin d} {N : ℕ}
    (g : (∀ s : Fin d, Fin (if s = u ∨ s = v then N else 1)) → K) :
    (∑ idx : ∀ s : Fin d, Fin (if s = u ∨ s = v then N else 1),
      (if (idx u).1 = (idx v).1 then (1 : K) else 0) * g idx) =
    ∑ γ : Fin N, g (edgeIdx u v γ) := by
  have hinj : Function.Injective (edgeIdx u v (N := N)) := by
    intro γ₁ γ₂ h
    have hu := congrFun h u
    apply Fin.ext
    simpa [edgeIdx] using congrArg Fin.val hu
  have himg : (∑ γ : Fin N, g (edgeIdx u v γ)) =
      ∑ idx ∈ Finset.univ.image (edgeIdx u v (N := N)),
        (if (idx u).1 = (idx v).1 then (1 : K) else 0) * g idx := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have heq : (edgeIdx u v γ u).1 = (edgeIdx u v γ v).1 := by simp [edgeIdx]
    rw [if_pos heq, one_mul]
  rw [himg]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot => ?_
  by_cases heq : (idx u).1 = (idx v).1
  · exfalso; apply hnot; rw [Finset.mem_image]
    let γ : Fin N := finCongr (by simp) (idx u)
    refine ⟨γ, Finset.mem_univ _, ?_⟩
    funext s
    by_cases hsu : s = u
    · subst hsu; apply Fin.ext; simp [edgeIdx, γ]
    · by_cases hsv : s = v
      · subst hsv; apply Fin.ext; simp [edgeIdx, γ, heq]
      · apply Fin.ext
        have hlt : (idx s).1 < 1 := Nat.lt_of_lt_of_eq (idx s).2 (by simp [hsu, hsv])
        simp only [edgeIdx, dif_neg (not_or.mpr ⟨hsu, hsv⟩)]
        omega
  · rw [if_neg heq, zero_mul]

/-- Fold a base index `∀ s, Fin (m s)` into `∀ s, Fin (swapLegDim m z w s)`. -/
private def swapLegFold {d : ℕ} {m : Fin d → ℕ} {z w : Fin d}
    (base : ∀ s : Fin d, Fin (m s)) (s : Fin d) : Fin (swapLegDim m z w s) :=
  if hsw : s = w then
    finCongr (show m w * m z = swapLegDim m z w s by unfold swapLegDim; rw [if_pos hsw])
      (finProdFinEquiv (base w, base z))
  else if hsz : s = z then
    ⟨0, by unfold swapLegDim; rw [if_neg hsw, if_pos hsz]; omega⟩
  else
    finCongr (show m s = swapLegDim m z w s by unfold swapLegDim; rw [if_neg hsw, if_neg hsz])
      (base s)

private def swapLegEquiv {d : ℕ} {m : Fin d → ℕ} {z w : Fin d} (hzw : z ≠ w) :
    (∀ s : Fin d, Fin (m s)) ≃ (∀ s : Fin d, Fin (swapLegDim m z w s)) where
  toFun := swapLegFold
  invFun := swapLegUnfold hzw
  left_inv base := by
    funext s
    by_cases hsw : s = w
    · subst s
      simp only [swapLegUnfold, swapLegFold, ↓reduceDIte, finCastProd_finCongr]
    · by_cases hsz : s = z
      · subst s
        simp only [swapLegUnfold, swapLegFold, dif_neg hzw, ↓reduceDIte, finCastProd_finCongr]
      · simp only [swapLegUnfold, swapLegFold, dif_neg hsw, dif_neg hsz, finCongr_comp,
          finCongr_refl, Equiv.refl_apply]
  right_inv idx := by
    funext s
    by_cases hsw : s = w
    · subst s
      simp only [swapLegFold, swapLegUnfold, ↓reduceDIte, dif_neg hzw, finCastProd, Prod.mk.eta,
        Equiv.apply_symm_apply, finCongr_comp, finCongr_refl, Equiv.refl_apply]
    · by_cases hsz : s = z
      · subst s
        apply Fin.ext
        have hlt : (idx z).1 < 1 :=
          Nat.lt_of_lt_of_eq (idx z).2 (by unfold swapLegDim; rw [if_neg hzw, if_pos rfl])
        simp only [swapLegFold, dif_neg hzw, ↓reduceDIte]
        omega
      · simp only [swapLegFold, swapLegUnfold, dif_neg hsw, dif_neg hsz, finCongr_comp,
          finCongr_refl, Equiv.refl_apply]

/-- Collapse a sum over `∀ s, Fin (m s)` to a single-coordinate sum at `z` when all other
coordinates must match `base0`. -/
private lemma sum_eq_update_single {K : Type} [Field K] {d : ℕ} {m : Fin d → ℕ}
    (base0 : ∀ s : Fin d, Fin (m s)) (z : Fin d)
    (F : (∀ s : Fin d, Fin (m s)) → K)
    (hzero : ∀ base : ∀ s : Fin d, Fin (m s), (∃ s : Fin d, s ≠ z ∧ base s ≠ base0 s) → F base = 0) :
    (∑ base : ∀ s : Fin d, Fin (m s), F base) = ∑ p : Fin (m z), F (Function.update base0 z p) := by
  have hinj : Function.Injective (Function.update base0 z) := by
    intro p₁ p₂ h
    have := congrFun h z
    simpa using this
  rw [← Finset.sum_image (f := F) (fun _ _ _ _ h => hinj h)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun base _ hnot => ?_
  apply hzero base
  by_contra hall
  push Not at hall
  apply hnot
  rw [Finset.mem_image]
  refine ⟨base z, Finset.mem_univ _, ?_⟩
  funext s
  by_cases hsz : s = z
  · subst hsz; simp
  · rw [Function.update_of_ne hsz, (hall s hsz).symm]

/-- Collapse a product over `Fin d` where every factor outside `{a, b, z}` is `1`. -/
private lemma prod_three_sites {K : Type} [Field K] {d : ℕ} {a b z : Fin d}
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) (f : Fin d → K)
    (hother : ∀ s : Fin d, s ≠ a → s ≠ b → s ≠ z → f s = 1) :
    (∏ s : Fin d, f s) = f a * f b * f z := by
  have hsub : ({a, b, z} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub fun s _ hs => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    exact hother s hs.1 hs.2.1 hs.2.2]
  rw [Finset.prod_insert (by simp [hab, haz]), Finset.prod_insert (by simp [hbz]),
    Finset.prod_singleton, mul_assoc]

/-- Universal kernel restriction (S1a): `cliffKernel c F ≤ A_a ⊗ E_{az}(N) ⊗ E_{zb}(R)`. -/
private lemma cliffKernel_three_site_restrict_a {K : Type} [Field K] {d : ℕ}
    {m : Fin d → ℕ} (c : (∀ s : Fin d, Fin (m s)) → K)
    {a b z : Fin d} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) (k : ℕ)
    {Γ : Type} [Fintype Γ]
    (Ga : Fin (m z) → DegSet (m z) k → Γ → K)
    (Gz : Fin (m z) → DegSet (m z) k → Γ → K) :
    let F : Fin (m z) → Fin (m z) → DegSet (m z) k → DegSet (m z) k → K :=
      fun p r β α => ∑ γ : Γ, Gz r β γ * Ga p α γ
    MME.TensorObj.Restrict
      (coordTensor K (cliffAmbDim m a b z k) (cliffKernel c a b z k F))
      (MME.TensorObj.kron
        (MME.TensorObj.kron
          (relabelObj K (Function.update id z a) (coordTensor K m c))
          (edgeObj K d a z (Fintype.card Γ)))
        (edgeObj K d z b (Fintype.card (DegSet (m z) k)))) := by
  intro F
  let N := Fintype.card Γ
  let R := Fintype.card (DegSet (m z) k)
  let eΓ : Γ ≃ Fin N := Fintype.equivFin Γ
  let eK : DegSet (m z) k ≃ Fin R := Fintype.equivFin _
  have hRHS := kron_iso_compat
    (kron_iso_compat (swapLeg_coordTensor_iso c haz.symm) (edgeObj_eq_coordTensor_iso haz N))
    (edgeObj_eq_coordTensor_iso hbz.symm R)
  refine MME.TensorObj.Restrict.trans ?_ hRHS.2
  let n1 := swapLegDim m z a
  let n2 : Fin d → ℕ := fun s => if s = a ∨ s = z then N else 1
  let n3 : Fin d → ℕ := fun s => if s = z ∨ s = b then R else 1
  let M : ∀ s : Fin d, Fin (cliffAmbDim m a b z k s) → Fin (n1 s) → Fin (n2 s) → Fin (n3 s) → K :=
    fun s out i1 i2 i3 =>
      if hsa : s = a then
        let outP := finCastProd (a := m a) (b := R) (by simp [cliffAmbDim, hsa, R]) out
        let inP := finCastProd (a := m a) (b := m z) (by simp [n1, swapLegDim, hsa]) i1
        let γ : Γ := eΓ.symm (finCongr (show n2 s = N by simp [n2, hsa]) i2)
        if outP.1.1 = inP.1.1 then Ga inP.2 (eK.symm outP.2) γ else 0
      else if hsb : s = b then
        let outP := finCastProd (a := m b) (b := R) (by simp [cliffAmbDim, hsb, R]) out
        let in1 := finCongr (show n1 s = m b by simp [n1, swapLegDim, hsb, hab.symm, hbz]) i1
        let in3 := finCongr (show n3 s = R by simp [n3, hsb]) i3
        if outP.1.1 = in1.1 ∧ outP.2.1 = in3.1 then 1 else 0
      else if hsz : s = z then
        let r : Fin (m z) := finCongr (show cliffAmbDim m a b z k s = m z by
          simp [cliffAmbDim, hsz, haz.symm, hbz.symm]) out
        let γ : Γ := eΓ.symm (finCongr (show n2 s = N by simp [n2, hsz]) i2)
        let β : DegSet (m z) k := eK.symm (finCongr (show n3 s = R by simp [n3, hsz]) i3)
        Gz r β γ
      else
        let out1 := finCongr (show cliffAmbDim m a b z k s = m s by simp [cliffAmbDim, hsa, hsb]) out
        let in1 := finCongr (show n1 s = m s by simp [n1, swapLegDim, hsa, hsz]) i1
        if out1.1 = in1.1 then 1 else 0
  refine coordTensor_restrict_kron3 _ _ _ _ M fun idxAmb => ?_
  -- Collapse `idx1` via `swapLegEquiv`, `idx2` via `sum_edge_indices`, `idx3` via `sum_edge_indices`!
  rw [← Equiv.sum_comp (swapLegEquiv (m := m) haz.symm)]
  have hinner : ∀ base : ∀ s : Fin d, Fin (m s),
      (∑ idx2 : ∀ s : Fin d, Fin (n2 s), ∑ idx3 : ∀ s : Fin d, Fin (n3 s),
        c (swapLegUnfold haz.symm (swapLegEquiv haz.symm base)) *
          (if (idx2 a).1 = (idx2 z).1 then (1 : K) else 0) *
          (if (idx3 z).1 = (idx3 b).1 then (1 : K) else 0) *
          ∏ s : Fin d, M s (idxAmb s) (swapLegEquiv haz.symm base s) (idx2 s) (idx3 s)) =
      c base * ∑ γ : Fin N, ∑ β' : Fin R,
        ∏ s : Fin d, M s (idxAmb s) (swapLegFold base s) (edgeIdx a z γ s) (edgeIdx z b β' s) := by
    intro base
    have hcu : swapLegUnfold haz.symm (swapLegEquiv haz.symm base) = base :=
      (swapLegEquiv haz.symm).left_inv base
    rw [hcu]
    dsimp only [swapLegEquiv, Equiv.coe_fn_mk]
    have hrearr : ∀ idx2 : ∀ s : Fin d, Fin (n2 s),
        (∑ idx3 : ∀ s : Fin d, Fin (n3 s),
          c base * (if (idx2 a).1 = (idx2 z).1 then (1 : K) else 0) *
            (if (idx3 z).1 = (idx3 b).1 then (1 : K) else 0) *
            ∏ s : Fin d, M s (idxAmb s) (swapLegFold base s) (idx2 s) (idx3 s)) =
        c base * ((if (idx2 a).1 = (idx2 z).1 then (1 : K) else 0) *
          ∑ β' : Fin R, ∏ s : Fin d, M s (idxAmb s) (swapLegFold base s) (idx2 s) (edgeIdx z b β' s)) := by
      intro idx2
      rw [← sum_edge_indices (u := z) (v := b) (N := R)
        (g := fun idx3 => ∏ s : Fin d, M s (idxAmb s) (swapLegFold base s) (idx2 s) (idx3 s))]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx3 _ => by ring
    simp_rw [hrearr, ← Finset.mul_sum]
    congr 1
    exact sum_edge_indices (u := a) (v := z) (N := N)
      (g := fun idx2 => ∑ β' : Fin R, ∏ s : Fin d, M s (idxAmb s) (swapLegFold base s) (idx2 s) (edgeIdx z b β' s))
  refine Eq.trans ?_ (Finset.sum_congr rfl fun base _ => (hinner base).symm)
  -- Collapse `base` sum to `p : Fin (m z)` via `sum_eq_update_single`
  rw [sum_eq_update_single (cliffBaseIdx idxAmb) z]
  · unfold cliffKernel F
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    have hsumΓ :
        (∑ γ : Fin N, ∑ β' : Fin R, ∏ s : Fin d,
          M s (idxAmb s) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) s)
            (edgeIdx a z γ s) (edgeIdx z b β' s)) =
        ∑ γ : Γ, ∑ β' : Fin R, ∏ s : Fin d,
          M s (idxAmb s) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) s)
            (edgeIdx a z (eΓ γ) s) (edgeIdx z b β' s) :=
      (Equiv.sum_comp eΓ (fun γ : Fin N => ∑ β' : Fin R, ∏ s : Fin d,
        M s (idxAmb s) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) s)
          (edgeIdx a z γ s) (edgeIdx z b β' s))).symm
    rw [hsumΓ]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_eq_single (eK (cliffBeta idxAmb))]
    · have hprod := prod_three_sites hab haz hbz
        (fun s => M s (idxAmb s) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) s)
          (edgeIdx a z (eΓ γ) s) (edgeIdx z b (eK (cliffBeta idxAmb)) s)) (by
          intro s hsa hsb hsz
          simp only [M, dif_neg hsa, dif_neg hsb, dif_neg hsz, swapLegFold, finCongr_comp,
            Function.update_of_ne hsz, cliffBaseIdx, dif_neg (not_or.mpr ⟨hsa, hsb⟩), ↓reduceIte])
      rw [hprod]
      have hMa : M a (idxAmb a) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) a)
          (edgeIdx a z (eΓ γ) a) (edgeIdx z b (eK (cliffBeta idxAmb)) a) =
          Ga p (cliffAlpha idxAmb) γ := by
        simp only [M, ↓reduceDIte, swapLegFold, edgeIdx, true_or, finCongr_comp,
          finCongr_refl, finCastProd_finCongr, Equiv.refl_apply, Equiv.symm_apply_apply,
          Function.update_of_ne haz, Function.update_self, cliffBaseIdx, cliffAlpha, eK, ↓reduceIte]
      have hMb : M b (idxAmb b) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) b)
          (edgeIdx a z (eΓ γ) b) (edgeIdx z b (eK (cliffBeta idxAmb)) b) = 1 := by
        simp only [M, dif_neg hab.symm, swapLegFold, dif_neg hbz, edgeIdx, or_true,
          ↓reduceDIte, finCongr_comp, finCongr_refl, Equiv.refl_apply, Function.update_of_ne hbz,
          cliffBaseIdx, cliffBeta, eK, Equiv.apply_symm_apply, and_self, ↓reduceIte]
      have hMz : M z (idxAmb z) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) z)
          (edgeIdx a z (eΓ γ) z) (edgeIdx z b (eK (cliffBeta idxAmb)) z) =
          Gz (cliffBaseIdx idxAmb z) (cliffBeta idxAmb) γ := by
        simp only [M, dif_neg haz.symm, dif_neg hbz.symm, edgeIdx, or_true, true_or,
          ↓reduceDIte, finCongr_comp, finCongr_refl, Equiv.refl_apply, Equiv.symm_apply_apply,
          cliffBaseIdx, dif_neg (not_or.mpr ⟨haz.symm, hbz.symm⟩)]
      rw [hMa, hMb, hMz]; ring
    · intro β' _ hne
      refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
      simp only [M, dif_neg hab.symm, edgeIdx, or_true, ↓reduceDIte, finCongr_comp,
        finCongr_refl, Equiv.refl_apply]
      rw [if_neg]
      rintro ⟨_, h2⟩
      apply hne; apply Fin.ext
      simpa [cliffBeta, eK] using h2.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro base ⟨s₀, hs₀z, hs₀ne⟩
    have h0 : ∀ γ β', (∏ s : Fin d, M s (idxAmb s) (swapLegFold base s) (edgeIdx a z γ s) (edgeIdx z b β' s)) = 0 := by
      intro γ β'
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      by_cases hsa : s₀ = a
      · subst s₀
        simp only [M, ↓reduceDIte, swapLegFold]
        rw [if_neg]; intro heq
        exact hs₀ne (Fin.ext (by simpa [cliffBaseIdx] using heq.symm))
      · by_cases hsb : s₀ = b
        · subst s₀
          simp only [M, dif_neg hab.symm, ↓reduceDIte, swapLegFold, dif_neg hbz, finCongr_comp,
            finCongr_refl, Equiv.refl_apply]
          rw [if_neg]; rintro ⟨heq, _⟩
          exact hs₀ne (Fin.ext (by simpa [cliffBaseIdx] using heq.symm))
        · simp only [M, dif_neg hsa, dif_neg hsb, dif_neg hs₀z, swapLegFold, finCongr_comp,
            finCongr_refl, Equiv.refl_apply]
          rw [if_neg]; intro heq
          exact hs₀ne (Fin.ext (by simpa [cliffBaseIdx, hsa, hsb] using heq.symm))
    simp [h0]

/-- Universal kernel restriction (S1b): `cliffKernel c F ≤ A_b ⊗ E_{az}(R) ⊗ E_{zb}(N)`. -/
private lemma cliffKernel_three_site_restrict_b {K : Type} [Field K] {d : ℕ}
    {m : Fin d → ℕ} (c : (∀ s : Fin d, Fin (m s)) → K)
    {a b z : Fin d} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) (k : ℕ)
    {Γ : Type} [Fintype Γ]
    (Gb : Fin (m z) → DegSet (m z) k → Γ → K)
    (Gz : Fin (m z) → DegSet (m z) k → Γ → K) :
    let F : Fin (m z) → Fin (m z) → DegSet (m z) k → DegSet (m z) k → K :=
      fun p r β α => ∑ δ : Γ, Gb p β δ * Gz r α δ
    MME.TensorObj.Restrict
      (coordTensor K (cliffAmbDim m a b z k) (cliffKernel c a b z k F))
      (MME.TensorObj.kron
        (MME.TensorObj.kron
          (relabelObj K (Function.update id z b) (coordTensor K m c))
          (edgeObj K d a z (Fintype.card (DegSet (m z) k))))
        (edgeObj K d z b (Fintype.card Γ))) := by
  intro F
  let N := Fintype.card Γ
  let R := Fintype.card (DegSet (m z) k)
  let eΓ : Γ ≃ Fin N := Fintype.equivFin Γ
  let eK : DegSet (m z) k ≃ Fin R := Fintype.equivFin _
  have hRHS := kron_iso_compat
    (kron_iso_compat (swapLeg_coordTensor_iso c hbz.symm) (edgeObj_eq_coordTensor_iso haz R))
    (edgeObj_eq_coordTensor_iso hbz.symm N)
  refine MME.TensorObj.Restrict.trans ?_ hRHS.2
  let n1 := swapLegDim m z b
  let n2 : Fin d → ℕ := fun s => if s = a ∨ s = z then R else 1
  let n3 : Fin d → ℕ := fun s => if s = z ∨ s = b then N else 1
  let M : ∀ s : Fin d, Fin (cliffAmbDim m a b z k s) → Fin (n1 s) → Fin (n2 s) → Fin (n3 s) → K :=
    fun s out i1 i2 i3 =>
      if hsa : s = a then
        let outP := finCastProd (a := m a) (b := R) (by simp [cliffAmbDim, hsa, R]) out
        let in1 := finCongr (show n1 s = m a by simp [n1, swapLegDim, hsa, hab, haz]) i1
        let in2 := finCongr (show n2 s = R by simp [n2, hsa]) i2
        if outP.1.1 = in1.1 ∧ outP.2.1 = in2.1 then 1 else 0
      else if hsb : s = b then
        let outP := finCastProd (a := m b) (b := R) (by simp [cliffAmbDim, hsb, R]) out
        let inP := finCastProd (a := m b) (b := m z) (by simp [n1, swapLegDim, hsb]) i1
        let δ : Γ := eΓ.symm (finCongr (show n3 s = N by simp [n3, hsb]) i3)
        if outP.1.1 = inP.1.1 then Gb inP.2 (eK.symm outP.2) δ else 0
      else if hsz : s = z then
        let r : Fin (m z) := finCongr (show cliffAmbDim m a b z k s = m z by
          simp [cliffAmbDim, hsz, haz.symm, hbz.symm]) out
        let α : DegSet (m z) k := eK.symm (finCongr (show n2 s = R by simp [n2, hsz]) i2)
        let δ : Γ := eΓ.symm (finCongr (show n3 s = N by simp [n3, hsz]) i3)
        Gz r α δ
      else
        let out1 := finCongr (show cliffAmbDim m a b z k s = m s by simp [cliffAmbDim, hsa, hsb]) out
        let in1 := finCongr (show n1 s = m s by simp [n1, swapLegDim, hsb, hsz]) i1
        if out1.1 = in1.1 then 1 else 0
  refine coordTensor_restrict_kron3 _ _ _ _ M fun idxAmb => ?_
  rw [← Equiv.sum_comp (swapLegEquiv (m := m) hbz.symm)]
  have hinner : ∀ base : ∀ s : Fin d, Fin (m s),
      (∑ idx2 : ∀ s : Fin d, Fin (n2 s), ∑ idx3 : ∀ s : Fin d, Fin (n3 s),
        c (swapLegUnfold hbz.symm (swapLegEquiv hbz.symm base)) *
          (if (idx2 a).1 = (idx2 z).1 then (1 : K) else 0) *
          (if (idx3 z).1 = (idx3 b).1 then (1 : K) else 0) *
          ∏ s : Fin d, M s (idxAmb s) (swapLegEquiv hbz.symm base s) (idx2 s) (idx3 s)) =
      c base * ∑ α' : Fin R, ∑ δ : Fin N,
        ∏ s : Fin d, M s (idxAmb s) (swapLegFold base s) (edgeIdx a z α' s) (edgeIdx z b δ s) := by
    intro base
    have hcu : swapLegUnfold hbz.symm (swapLegEquiv hbz.symm base) = base :=
      (swapLegEquiv hbz.symm).left_inv base
    rw [hcu]
    dsimp only [swapLegEquiv, Equiv.coe_fn_mk]
    have hrearr : ∀ idx2 : ∀ s : Fin d, Fin (n2 s),
        (∑ idx3 : ∀ s : Fin d, Fin (n3 s),
          c base * (if (idx2 a).1 = (idx2 z).1 then (1 : K) else 0) *
            (if (idx3 z).1 = (idx3 b).1 then (1 : K) else 0) *
            ∏ s : Fin d, M s (idxAmb s) (swapLegFold base s) (idx2 s) (idx3 s)) =
        c base * ((if (idx2 a).1 = (idx2 z).1 then (1 : K) else 0) *
          ∑ δ : Fin N, ∏ s : Fin d, M s (idxAmb s) (swapLegFold base s) (idx2 s) (edgeIdx z b δ s)) := by
      intro idx2
      rw [← sum_edge_indices (u := z) (v := b) (N := N)
        (g := fun idx3 => ∏ s : Fin d, M s (idxAmb s) (swapLegFold base s) (idx2 s) (idx3 s))]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx3 _ => by ring
    simp_rw [hrearr, ← Finset.mul_sum]
    congr 1
    exact sum_edge_indices (u := a) (v := z) (N := R)
      (g := fun idx2 => ∑ δ : Fin N, ∏ s : Fin d, M s (idxAmb s) (swapLegFold base s) (idx2 s) (edgeIdx z b δ s))
  refine Eq.trans ?_ (Finset.sum_congr rfl fun base _ => (hinner base).symm)
  rw [sum_eq_update_single (cliffBaseIdx idxAmb) z]
  · unfold cliffKernel F
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [Finset.sum_eq_single (eK (cliffAlpha idxAmb))]
    · have hsumΓ :
          (∑ δ : Fin N, ∏ s : Fin d,
            M s (idxAmb s) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) s)
              (edgeIdx a z (eK (cliffAlpha idxAmb)) s) (edgeIdx z b δ s)) =
          ∑ δ : Γ, ∏ s : Fin d,
            M s (idxAmb s) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) s)
              (edgeIdx a z (eK (cliffAlpha idxAmb)) s) (edgeIdx z b (eΓ δ) s) :=
        (Equiv.sum_comp eΓ (fun δ : Fin N => ∏ s : Fin d,
          M s (idxAmb s) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) s)
            (edgeIdx a z (eK (cliffAlpha idxAmb)) s) (edgeIdx z b δ s))).symm
      rw [hsumΓ]
      refine Finset.sum_congr rfl fun δ _ => ?_
      have hprod := prod_three_sites hab haz hbz
        (fun s => M s (idxAmb s) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) s)
          (edgeIdx a z (eK (cliffAlpha idxAmb)) s) (edgeIdx z b (eΓ δ) s)) (by
          intro s hsa hsb hsz
          simp only [M, dif_neg hsa, dif_neg hsb, dif_neg hsz, swapLegFold, finCongr_comp,
            Function.update_of_ne hsz, cliffBaseIdx, dif_neg (not_or.mpr ⟨hsa, hsb⟩), ↓reduceIte])
      rw [hprod]
      have hMa : M a (idxAmb a) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) a)
          (edgeIdx a z (eK (cliffAlpha idxAmb)) a) (edgeIdx z b (eΓ δ) a) = 1 := by
        simp only [M, dif_pos rfl, swapLegFold, dif_neg hab, dif_neg haz, edgeIdx, true_or,
          ↓reduceDIte, finCongr_comp, finCongr_refl, Equiv.refl_apply, Function.update_of_ne haz,
          cliffBaseIdx, cliffAlpha, eK, Equiv.apply_symm_apply, and_self, ↓reduceIte]
      have hMb : M b (idxAmb b) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) b)
          (edgeIdx a z (eK (cliffAlpha idxAmb)) b) (edgeIdx z b (eΓ δ) b) =
          Gb p (cliffBeta idxAmb) δ := by
        simp only [M, dif_neg hab.symm, swapLegFold, edgeIdx, or_true, ↓reduceDIte,
          finCongr_comp, finCongr_refl, finCastProd_finCongr, Equiv.refl_apply,
          Equiv.symm_apply_apply, Function.update_of_ne hbz, Function.update_self,
          cliffBaseIdx, cliffBeta, eK, ↓reduceIte]
      have hMz : M z (idxAmb z) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) z)
          (edgeIdx a z (eK (cliffAlpha idxAmb)) z) (edgeIdx z b (eΓ δ) z) =
          Gz (cliffBaseIdx idxAmb z) (cliffAlpha idxAmb) δ := by
        simp only [M, dif_neg haz.symm, dif_neg hbz.symm, edgeIdx, or_true, true_or,
          ↓reduceDIte, finCongr_comp, finCongr_refl, Equiv.refl_apply, Equiv.symm_apply_apply,
          cliffBaseIdx, dif_neg (not_or.mpr ⟨haz.symm, hbz.symm⟩)]
      rw [hMa, hMb, hMz]; ring
    · intro α' _ hne
      refine Finset.sum_eq_zero fun δ _ => ?_
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      simp only [M, dif_pos rfl, edgeIdx, true_or, ↓reduceDIte, finCongr_comp,
        finCongr_refl, Equiv.refl_apply]
      rw [if_neg]
      rintro ⟨_, h2⟩
      apply hne; apply Fin.ext
      simpa [cliffAlpha, eK] using h2.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro base ⟨s₀, hs₀z, hs₀ne⟩
    have h0 : ∀ α' δ, (∏ s : Fin d, M s (idxAmb s) (swapLegFold base s) (edgeIdx a z α' s) (edgeIdx z b δ s)) = 0 := by
      intro α' δ
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      by_cases hsa : s₀ = a
      · subst hsa
        simp only [M, dif_pos rfl, swapLegFold, dif_neg hab, dif_neg haz, finCongr_comp,
          finCongr_refl, Equiv.refl_apply]
        rw [if_neg]; rintro ⟨heq, _⟩
        exact hs₀ne (Fin.ext (by simpa [cliffBaseIdx] using heq.symm))
      · by_cases hsb : s₀ = b
        · subst s₀
          simp only [M, dif_neg hab.symm, ↓reduceDIte, swapLegFold]
          rw [if_neg]; intro heq
          exact hs₀ne (Fin.ext (by simpa [cliffBaseIdx] using heq.symm))
        · simp only [M, dif_neg hsa, dif_neg hsb, dif_neg hs₀z, swapLegFold, finCongr_comp,
            finCongr_refl, Equiv.refl_apply]
          rw [if_neg]; intro heq
          exact hs₀ne (Fin.ext (by simpa [cliffBaseIdx, hsa, hsb] using heq.symm))
    simp [h0]

/-- Universal kernel restriction (S2a / S2e): moving `z → a` on `cliffKernel c F` restricts to
`A_a ⊗ E_{ab}(R)` for ANY kernel `F`. -/
private lemma cliffKernel_same_site_restrict_a {K : Type} [Field K] {d : ℕ}
    {m : Fin d → ℕ} (c : (∀ s : Fin d, Fin (m s)) → K)
    {a b z : Fin d} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) (k : ℕ)
    (F : Fin (m z) → Fin (m z) → DegSet (m z) k → DegSet (m z) k → K) :
    MME.TensorObj.Restrict
      (relabelObj K (Function.update id z a)
        (coordTensor K (cliffAmbDim m a b z k) (cliffKernel c a b z k F)))
      (MME.TensorObj.kron
        (relabelObj K (Function.update id z a) (coordTensor K m c))
        (edgeObj K d a b (Fintype.card (DegSet (m z) k)))) := by
  let R := Fintype.card (DegSet (m z) k)
  let eK : DegSet (m z) k ≃ Fin R := Fintype.equivFin _
  have hLHS := swapLeg_coordTensor_iso (cliffKernel c a b z k F) haz.symm
  have hRHS := kron_iso_compat (swapLeg_coordTensor_iso c haz.symm) (edgeObj_eq_coordTensor_iso hab R)
  refine MME.TensorObj.Restrict.trans hLHS.1 (MME.TensorObj.Restrict.trans ?_ hRHS.2)
  let nOut := swapLegDim (cliffAmbDim m a b z k) z a
  let n1 := swapLegDim m z a
  let n2 : Fin d → ℕ := fun s => if s = a ∨ s = b then R else 1
  let M : ∀ s : Fin d, Fin (nOut s) → Fin (n1 s) → Fin (n2 s) → K := fun s out i1 i2 =>
    if hsa : s = a then
      let outPair := finCastProd (a := cliffAmbDim m a b z k a) (b := cliffAmbDim m a b z k z)
        (by simp [nOut, swapLegDim, hsa]) out
      let outA := finCastProd (a := m a) (b := R) (by simp [cliffAmbDim, R]) outPair.1
      let r : Fin (m z) := finCongr (show cliffAmbDim m a b z k z = m z by
        simp [cliffAmbDim, haz.symm, hbz.symm]) outPair.2
      let inP := finCastProd (a := m a) (b := m z) (by simp [n1, swapLegDim, hsa]) i1
      let β : DegSet (m z) k := eK.symm (finCongr (show n2 s = R by simp [n2, hsa]) i2)
      if outA.1.1 = inP.1.1 then F inP.2 r β (eK.symm outA.2) else 0
    else if hsb : s = b then
      let outB := finCastProd (a := m b) (b := R)
        (by simp [nOut, swapLegDim, cliffAmbDim, hsb, hab.symm, hbz, R]) out
      let in1 := finCongr (show n1 s = m b by simp [n1, swapLegDim, hsb, hab.symm, hbz]) i1
      let in2 := finCongr (show n2 s = R by simp [n2, hsb]) i2
      if outB.1.1 = in1.1 ∧ outB.2.1 = in2.1 then 1 else 0
    else if hsz : s = z then 1
    else
      let out1 := finCongr (show nOut s = m s by simp [nOut, swapLegDim, cliffAmbDim, hsa, hsb, hsz]) out
      let in1 := finCongr (show n1 s = m s by simp [n1, swapLegDim, hsa, hsz]) i1
      if out1.1 = in1.1 then 1 else 0
  refine coordTensor_restrict_kron2 _ _ _ M fun idxOut => ?_
  let idxAmb := swapLegUnfold haz.symm idxOut
  rw [← Equiv.sum_comp (swapLegEquiv (m := m) haz.symm)]
  have hinner : ∀ base : ∀ s : Fin d, Fin (m s),
      (∑ idx2 : ∀ s : Fin d, Fin (n2 s),
        c (swapLegUnfold haz.symm (swapLegEquiv haz.symm base)) *
          (if (idx2 a).1 = (idx2 b).1 then (1 : K) else 0) *
          ∏ s : Fin d, M s (idxOut s) (swapLegEquiv haz.symm base s) (idx2 s)) =
      c base * ∑ β' : Fin R, ∏ s : Fin d, M s (idxOut s) (swapLegFold base s) (edgeIdx a b β' s) := by
    intro base
    have hcu : swapLegUnfold haz.symm (swapLegEquiv haz.symm base) = base :=
      (swapLegEquiv haz.symm).left_inv base
    rw [hcu]
    dsimp only [swapLegEquiv, Equiv.coe_fn_mk]
    rw [← sum_edge_indices (u := a) (v := b) (N := R)
      (g := fun idx2 => ∏ s : Fin d, M s (idxOut s) (swapLegFold base s) (idx2 s)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx2 _ => by ring
  refine Eq.trans ?_ (Finset.sum_congr rfl fun base _ => (hinner base).symm)
  rw [sum_eq_update_single (cliffBaseIdx idxAmb) z]
  · unfold cliffKernel
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [Finset.sum_eq_single (eK (cliffBeta idxAmb))]
    · have hprod := prod_three_sites hab haz hbz
        (fun s => M s (idxOut s) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) s)
          (edgeIdx a b (eK (cliffBeta idxAmb)) s)) (by
          intro s hsa hsb hsz
          simp only [M, dif_neg hsa, dif_neg hsb, dif_neg hsz, swapLegFold, finCongr_comp,
            Function.update_of_ne hsz, cliffBaseIdx,
            dif_neg (not_or.mpr ⟨hsa, hsb⟩), idxAmb, swapLegUnfold, ↓reduceIte])
      rw [hprod]
      have hMa : M a (idxOut a) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) a)
          (edgeIdx a b (eK (cliffBeta idxAmb)) a) =
          F p (cliffBaseIdx idxAmb z) (cliffBeta idxAmb) (cliffAlpha idxAmb) := by
        simp only [M, ↓reduceDIte, swapLegFold, edgeIdx, true_or, finCongr_comp,
          finCongr_refl, finCastProd_finCongr, Equiv.refl_apply, Equiv.symm_apply_apply,
          Function.update_of_ne haz, Function.update_self, cliffBaseIdx, cliffAlpha, idxAmb,
          swapLegUnfold, dif_neg haz.symm, dif_neg (not_or.mpr ⟨haz.symm, hbz.symm⟩), eK,
          ↓reduceIte]
      have hMb : M b (idxOut b) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) b)
          (edgeIdx a b (eK (cliffBeta idxAmb)) b) = 1 := by
        simp only [M, dif_neg hab.symm, ↓reduceDIte, swapLegFold, dif_neg hbz, edgeIdx, or_true,
          finCongr_comp, finCongr_refl, finCastProd_cast, Equiv.refl_apply,
          Function.update_of_ne hbz, cliffBaseIdx, cliffBeta, idxAmb, swapLegUnfold, eK,
          Equiv.apply_symm_apply, and_self, ↓reduceIte]
      have hMz : M z (idxOut z) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) z)
          (edgeIdx a b (eK (cliffBeta idxAmb)) z) = 1 := by
        simp only [M, dif_neg haz.symm, dif_neg hbz.symm, ↓reduceDIte]
      rw [hMa, hMb, hMz, mul_one, mul_one]
    · intro β' _ hne
      refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
      simp only [M, dif_neg hab.symm, ↓reduceDIte, edgeIdx, or_true, finCongr_comp,
        finCongr_refl, Equiv.refl_apply]
      rw [if_neg]; rintro ⟨_, h2⟩
      apply hne; apply Fin.ext
      simpa [cliffBeta, idxAmb, swapLegUnfold, hab.symm, hbz, eK] using h2.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro base ⟨s₀, hs₀z, hs₀ne⟩
    have h0 : ∀ β', (∏ s : Fin d, M s (idxOut s) (swapLegFold base s) (edgeIdx a b β' s)) = 0 := by
      intro β'
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      by_cases hsa : s₀ = a
      · subst s₀
        simp only [M, ↓reduceDIte, swapLegFold, finCastProd_finCongr]
        rw [if_neg]; intro heq
        exact hs₀ne (Fin.ext (by simpa [cliffBaseIdx, idxAmb, swapLegUnfold] using heq.symm))
      · by_cases hsb : s₀ = b
        · subst s₀
          simp only [M, dif_neg hab.symm, ↓reduceDIte, swapLegFold, dif_neg hbz, finCongr_comp,
            finCongr_refl, Equiv.refl_apply]
          rw [if_neg]; rintro ⟨heq, _⟩
          exact hs₀ne (Fin.ext (by simpa [cliffBaseIdx, idxAmb, swapLegUnfold, hab.symm, hbz] using heq.symm))
        · simp only [M, dif_neg hsa, dif_neg hsb, dif_neg hs₀z, swapLegFold, finCongr_comp,
            finCongr_refl, Equiv.refl_apply]
          rw [if_neg]; intro heq
          exact hs₀ne (Fin.ext (by simpa [cliffBaseIdx, idxAmb, swapLegUnfold, hsa, hsb, hs₀z] using heq.symm))
    simp [h0]

/-- Universal kernel restriction (S2b / S2d): moving `z → b` on `cliffKernel c F` restricts to
`A_b ⊗ E_{ab}(R)` for ANY kernel `F`. -/
private lemma cliffKernel_same_site_restrict_b {K : Type} [Field K] {d : ℕ}
    {m : Fin d → ℕ} (c : (∀ s : Fin d, Fin (m s)) → K)
    {a b z : Fin d} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) (k : ℕ)
    (F : Fin (m z) → Fin (m z) → DegSet (m z) k → DegSet (m z) k → K) :
    MME.TensorObj.Restrict
      (relabelObj K (Function.update id z b)
        (coordTensor K (cliffAmbDim m a b z k) (cliffKernel c a b z k F)))
      (MME.TensorObj.kron
        (relabelObj K (Function.update id z b) (coordTensor K m c))
        (edgeObj K d a b (Fintype.card (DegSet (m z) k)))) := by
  let R := Fintype.card (DegSet (m z) k)
  let eK : DegSet (m z) k ≃ Fin R := Fintype.equivFin _
  have hLHS := swapLeg_coordTensor_iso (cliffKernel c a b z k F) hbz.symm
  have hRHS := kron_iso_compat (swapLeg_coordTensor_iso c hbz.symm) (edgeObj_eq_coordTensor_iso hab R)
  refine MME.TensorObj.Restrict.trans hLHS.1 (MME.TensorObj.Restrict.trans ?_ hRHS.2)
  let nOut := swapLegDim (cliffAmbDim m a b z k) z b
  let n1 := swapLegDim m z b
  let n2 : Fin d → ℕ := fun s => if s = a ∨ s = b then R else 1
  let M : ∀ s : Fin d, Fin (nOut s) → Fin (n1 s) → Fin (n2 s) → K := fun s out i1 i2 =>
    if hsa : s = a then
      let outA := finCastProd (a := m a) (b := R)
        (by simp [nOut, swapLegDim, cliffAmbDim, hsa, hab, haz, R]) out
      let in1 := finCongr (show n1 s = m a by simp [n1, swapLegDim, hsa, hab, haz]) i1
      let in2 := finCongr (show n2 s = R by simp [n2, hsa]) i2
      if outA.1.1 = in1.1 ∧ outA.2.1 = in2.1 then 1 else 0
    else if hsb : s = b then
      let outPair := finCastProd (a := cliffAmbDim m a b z k b) (b := cliffAmbDim m a b z k z)
        (by simp [nOut, swapLegDim, hsb]) out
      let outB := finCastProd (a := m b) (b := R) (by simp [cliffAmbDim, R]) outPair.1
      let r : Fin (m z) := finCongr (show cliffAmbDim m a b z k z = m z by
        simp [cliffAmbDim, haz.symm, hbz.symm]) outPair.2
      let inP := finCastProd (a := m b) (b := m z) (by simp [n1, swapLegDim, hsb]) i1
      let α : DegSet (m z) k := eK.symm (finCongr (show n2 s = R by simp [n2, hsb]) i2)
      if outB.1.1 = inP.1.1 then F inP.2 r (eK.symm outB.2) α else 0
    else if hsz : s = z then 1
    else
      let out1 := finCongr (show nOut s = m s by simp [nOut, swapLegDim, cliffAmbDim, hsa, hsb, hsz]) out
      let in1 := finCongr (show n1 s = m s by simp [n1, swapLegDim, hsb, hsz]) i1
      if out1.1 = in1.1 then 1 else 0
  refine coordTensor_restrict_kron2 _ _ _ M fun idxOut => ?_
  let idxAmb := swapLegUnfold hbz.symm idxOut
  rw [← Equiv.sum_comp (swapLegEquiv (m := m) hbz.symm)]
  have hinner : ∀ base : ∀ s : Fin d, Fin (m s),
      (∑ idx2 : ∀ s : Fin d, Fin (n2 s),
        c (swapLegUnfold hbz.symm (swapLegEquiv hbz.symm base)) *
          (if (idx2 a).1 = (idx2 b).1 then (1 : K) else 0) *
          ∏ s : Fin d, M s (idxOut s) (swapLegEquiv hbz.symm base s) (idx2 s)) =
      c base * ∑ α' : Fin R, ∏ s : Fin d, M s (idxOut s) (swapLegFold base s) (edgeIdx a b α' s) := by
    intro base
    have hcu : swapLegUnfold hbz.symm (swapLegEquiv hbz.symm base) = base :=
      (swapLegEquiv hbz.symm).left_inv base
    rw [hcu]
    dsimp only [swapLegEquiv, Equiv.coe_fn_mk]
    rw [← sum_edge_indices (u := a) (v := b) (N := R)
      (g := fun idx2 => ∏ s : Fin d, M s (idxOut s) (swapLegFold base s) (idx2 s)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx2 _ => by ring
  refine Eq.trans ?_ (Finset.sum_congr rfl fun base _ => (hinner base).symm)
  rw [sum_eq_update_single (cliffBaseIdx idxAmb) z]
  · unfold cliffKernel
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [Finset.sum_eq_single (eK (cliffAlpha idxAmb))]
    · have hprod := prod_three_sites hab haz hbz
        (fun s => M s (idxOut s) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) s)
          (edgeIdx a b (eK (cliffAlpha idxAmb)) s)) (by
          intro s hsa hsb hsz
          simp only [M, dif_neg hsa, dif_neg hsb, dif_neg hsz, swapLegFold, finCongr_comp,
            Function.update_of_ne hsz, cliffBaseIdx,
            dif_neg (not_or.mpr ⟨hsa, hsb⟩), idxAmb, swapLegUnfold, ↓reduceIte])
      rw [hprod]
      have hMa : M a (idxOut a) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) a)
          (edgeIdx a b (eK (cliffAlpha idxAmb)) a) = 1 := by
        simp only [M, ↓reduceDIte, swapLegFold, dif_neg hab, dif_neg haz, edgeIdx, true_or,
          finCongr_comp, finCongr_refl, finCastProd_cast, Equiv.refl_apply,
          Function.update_of_ne haz, cliffBaseIdx, cliffAlpha, idxAmb, swapLegUnfold, eK,
          Equiv.apply_symm_apply, and_self, ↓reduceIte]
      have hMb : M b (idxOut b) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) b)
          (edgeIdx a b (eK (cliffAlpha idxAmb)) b) =
          F p (cliffBaseIdx idxAmb z) (cliffBeta idxAmb) (cliffAlpha idxAmb) := by
        simp only [M, dif_neg hab.symm, ↓reduceDIte, swapLegFold, edgeIdx, or_true, finCongr_comp,
          finCongr_refl, finCastProd_finCongr, Equiv.refl_apply, Equiv.symm_apply_apply,
          Function.update_of_ne hbz, Function.update_self, cliffBaseIdx, cliffBeta, idxAmb,
          swapLegUnfold, dif_neg hbz.symm, dif_neg (not_or.mpr ⟨haz.symm, hbz.symm⟩), eK, ↓reduceIte]
      have hMz : M z (idxOut z) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) z)
          (edgeIdx a b (eK (cliffAlpha idxAmb)) z) = 1 := by
        simp only [M, dif_neg haz.symm, dif_neg hbz.symm, ↓reduceDIte]
      rw [hMa, hMb, hMz, one_mul, mul_one]
    · intro α' _ hne
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      simp only [M, ↓reduceDIte, edgeIdx, true_or, finCongr_comp, finCongr_refl, Equiv.refl_apply]
      rw [if_neg]; rintro ⟨_, h2⟩
      apply hne; apply Fin.ext
      simpa [cliffAlpha, idxAmb, swapLegUnfold, hab, haz, eK] using h2.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro base ⟨s₀, hs₀z, hs₀ne⟩
    have h0 : ∀ α', (∏ s : Fin d, M s (idxOut s) (swapLegFold base s) (edgeIdx a b α' s)) = 0 := by
      intro α'
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      by_cases hsa : s₀ = a
      · subst s₀
        simp only [M, ↓reduceDIte, swapLegFold, dif_neg hab, dif_neg haz, finCongr_comp,
          finCongr_refl, Equiv.refl_apply]
        rw [if_neg]; rintro ⟨heq, _⟩
        exact hs₀ne (Fin.ext (by simpa [cliffBaseIdx, idxAmb, swapLegUnfold, hab, haz] using heq.symm))
      · by_cases hsb : s₀ = b
        · subst s₀
          simp only [M, dif_neg hab.symm, ↓reduceDIte, swapLegFold, finCastProd_finCongr]
          rw [if_neg]; intro heq
          exact hs₀ne (Fin.ext (by simpa [cliffBaseIdx, idxAmb, swapLegUnfold] using heq.symm))
        · simp only [M, dif_neg hsa, dif_neg hsb, dif_neg hs₀z, swapLegFold, finCongr_comp,
            finCongr_refl, Equiv.refl_apply]
          rw [if_neg]; intro heq
          exact hs₀ne (Fin.ext (by simpa [cliffBaseIdx, idxAmb, swapLegUnfold, hsa, hsb, hs₀z] using heq.symm))
    simp [h0]

/-- Universal kernel restriction (S2c): `(P_1)_b ≤ A_a ⊗ E_{ab}(N)`. -/
private lemma cliffKernel_factored_ab_restrict_b {K : Type} [Field K] {d : ℕ}
    {m : Fin d → ℕ} (c : (∀ s : Fin d, Fin (m s)) → K)
    {a b z : Fin d} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) (k : ℕ)
    {Γ : Type} [Fintype Γ]
    (Ga : Fin (m z) → DegSet (m z) k → Γ → K)
    (Gb : Fin (m z) → DegSet (m z) k → Γ → K) :
    let F : Fin (m z) → Fin (m z) → DegSet (m z) k → DegSet (m z) k → K :=
      fun p r β α => ∑ γ : Γ, Gb r β γ * Ga p α γ
    MME.TensorObj.Restrict
      (relabelObj K (Function.update id z b)
        (coordTensor K (cliffAmbDim m a b z k) (cliffKernel c a b z k F)))
      (MME.TensorObj.kron
        (relabelObj K (Function.update id z a) (coordTensor K m c))
        (edgeObj K d a b (Fintype.card Γ))) := by
  intro F
  let N := Fintype.card Γ
  let R := Fintype.card (DegSet (m z) k)
  let eΓ : Γ ≃ Fin N := Fintype.equivFin Γ
  let eK : DegSet (m z) k ≃ Fin R := Fintype.equivFin _
  have hLHS := swapLeg_coordTensor_iso (cliffKernel c a b z k F) hbz.symm
  have hRHS := kron_iso_compat (swapLeg_coordTensor_iso c haz.symm) (edgeObj_eq_coordTensor_iso hab N)
  refine MME.TensorObj.Restrict.trans hLHS.1 (MME.TensorObj.Restrict.trans ?_ hRHS.2)
  let nOut := swapLegDim (cliffAmbDim m a b z k) z b
  let n1 := swapLegDim m z a
  let n2 : Fin d → ℕ := fun s => if s = a ∨ s = b then N else 1
  let M : ∀ s : Fin d, Fin (nOut s) → Fin (n1 s) → Fin (n2 s) → K := fun s out i1 i2 =>
    if hsa : s = a then
      let outA := finCastProd (a := m a) (b := R)
        (by simp [nOut, swapLegDim, cliffAmbDim, hsa, hab, haz, R]) out
      let inP := finCastProd (a := m a) (b := m z) (by simp [n1, swapLegDim, hsa]) i1
      let γ : Γ := eΓ.symm (finCongr (show n2 s = N by simp [n2, hsa]) i2)
      if outA.1.1 = inP.1.1 then Ga inP.2 (eK.symm outA.2) γ else 0
    else if hsb : s = b then
      let outPair := finCastProd (a := cliffAmbDim m a b z k b) (b := cliffAmbDim m a b z k z)
        (by simp [nOut, swapLegDim, hsb]) out
      let outB := finCastProd (a := m b) (b := R) (by simp [cliffAmbDim, R]) outPair.1
      let r : Fin (m z) := finCongr (show cliffAmbDim m a b z k z = m z by
        simp [cliffAmbDim, haz.symm, hbz.symm]) outPair.2
      let in1 := finCongr (show n1 s = m b by simp [n1, swapLegDim, hsb, hab.symm, hbz]) i1
      let γ : Γ := eΓ.symm (finCongr (show n2 s = N by simp [n2, hsb]) i2)
      if outB.1.1 = in1.1 then Gb r (eK.symm outB.2) γ else 0
    else if hsz : s = z then 1
    else
      let out1 := finCongr (show nOut s = m s by simp [nOut, swapLegDim, cliffAmbDim, hsa, hsb, hsz]) out
      let in1 := finCongr (show n1 s = m s by simp [n1, swapLegDim, hsa, hsz]) i1
      if out1.1 = in1.1 then 1 else 0
  refine coordTensor_restrict_kron2 _ _ _ M fun idxOut => ?_
  let idxAmb := swapLegUnfold hbz.symm idxOut
  rw [← Equiv.sum_comp (swapLegEquiv (m := m) haz.symm)]
  have hinner : ∀ base : ∀ s : Fin d, Fin (m s),
      (∑ idx2 : ∀ s : Fin d, Fin (n2 s),
        c (swapLegUnfold haz.symm (swapLegEquiv haz.symm base)) *
          (if (idx2 a).1 = (idx2 b).1 then (1 : K) else 0) *
          ∏ s : Fin d, M s (idxOut s) (swapLegEquiv haz.symm base s) (idx2 s)) =
      c base * ∑ γ : Fin N, ∏ s : Fin d, M s (idxOut s) (swapLegFold base s) (edgeIdx a b γ s) := by
    intro base
    have hcu : swapLegUnfold haz.symm (swapLegEquiv haz.symm base) = base :=
      (swapLegEquiv haz.symm).left_inv base
    rw [hcu]
    dsimp only [swapLegEquiv, Equiv.coe_fn_mk]
    rw [← sum_edge_indices (u := a) (v := b) (N := N)
      (g := fun idx2 => ∏ s : Fin d, M s (idxOut s) (swapLegFold base s) (idx2 s)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx2 _ => by ring
  refine Eq.trans ?_ (Finset.sum_congr rfl fun base _ => (hinner base).symm)
  rw [sum_eq_update_single (cliffBaseIdx idxAmb) z]
  · unfold cliffKernel F
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [← Equiv.sum_comp eΓ]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hprod := prod_three_sites hab haz hbz
      (fun s => M s (idxOut s) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) s)
        (edgeIdx a b (eΓ γ) s)) (by
        intro s hsa hsb hsz
        simp only [M, dif_neg hsa, dif_neg hsb, dif_neg hsz, swapLegFold, finCongr_comp,
          Function.update_of_ne hsz, cliffBaseIdx,
          dif_neg (not_or.mpr ⟨hsa, hsb⟩), idxAmb, swapLegUnfold, ↓reduceIte])
    rw [hprod]
    have hMa : M a (idxOut a) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) a)
        (edgeIdx a b (eΓ γ) a) = Ga p (cliffAlpha idxAmb) γ := by
      simp only [M, ↓reduceDIte, swapLegFold, edgeIdx, true_or, finCongr_comp,
        finCongr_refl, finCastProd_cast, finCastProd_finProdFinEquiv, Equiv.refl_apply,
        Equiv.symm_apply_apply, Function.update_of_ne haz, Function.update_self, cliffBaseIdx,
        cliffAlpha, idxAmb, swapLegUnfold, dif_neg hab, dif_neg haz, eK, ↓reduceIte]
    have hMb : M b (idxOut b) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) b)
        (edgeIdx a b (eΓ γ) b) = Gb (cliffBaseIdx idxAmb z) (cliffBeta idxAmb) γ := by
      simp only [M, dif_neg hab.symm, ↓reduceDIte, swapLegFold, dif_neg hbz, edgeIdx, or_true,
        finCongr_comp, finCongr_refl, Equiv.refl_apply, Equiv.symm_apply_apply,
        Function.update_of_ne hbz, cliffBaseIdx, cliffBeta, idxAmb, swapLegUnfold, dif_neg hbz.symm,
        dif_neg (not_or.mpr ⟨haz.symm, hbz.symm⟩), eK, ↓reduceIte]
    have hMz : M z (idxOut z) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) z)
        (edgeIdx a b (eΓ γ) z) = 1 := by
      simp only [M, dif_neg haz.symm, dif_neg hbz.symm, ↓reduceDIte]
    rw [hMa, hMb, hMz]; ring
  · intro base ⟨s₀, hs₀z, hs₀ne⟩
    have h0 : ∀ γ, (∏ s : Fin d, M s (idxOut s) (swapLegFold base s) (edgeIdx a b γ s)) = 0 := by
      intro γ
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      by_cases hsa : s₀ = a
      · subst s₀
        simp only [M, ↓reduceDIte, swapLegFold, finCastProd_finCongr]
        rw [if_neg]; intro heq
        exact hs₀ne (Fin.ext (by simpa [cliffBaseIdx, idxAmb, swapLegUnfold, hab, haz] using heq.symm))
      · by_cases hsb : s₀ = b
        · subst s₀
          simp only [M, dif_neg hab.symm, ↓reduceDIte, swapLegFold, dif_neg hbz, finCongr_comp,
            finCongr_refl, Equiv.refl_apply]
          rw [if_neg]; intro heq
          exact hs₀ne (Fin.ext (by simpa [cliffBaseIdx, idxAmb, swapLegUnfold] using heq.symm))
        · simp only [M, dif_neg hsa, dif_neg hsb, dif_neg hs₀z, swapLegFold, finCongr_comp,
            finCongr_refl, Equiv.refl_apply]
          rw [if_neg]; intro heq
          exact hs₀ne (Fin.ext (by simpa [cliffBaseIdx, idxAmb, swapLegUnfold, hsa, hsb, hs₀z] using heq.symm))
    simp [h0]

/-- Universal kernel restriction (S2f): `(P_2)_a ≤ A_b ⊗ E_{ab}(N)`. -/
private lemma cliffKernel_factored_ab_restrict_a {K : Type} [Field K] {d : ℕ}
    {m : Fin d → ℕ} (c : (∀ s : Fin d, Fin (m s)) → K)
    {a b z : Fin d} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) (k : ℕ)
    {Γ : Type} [Fintype Γ]
    (Ga : Fin (m z) → DegSet (m z) k → Γ → K)
    (Gb : Fin (m z) → DegSet (m z) k → Γ → K) :
    let F : Fin (m z) → Fin (m z) → DegSet (m z) k → DegSet (m z) k → K :=
      fun p r β α => ∑ δ : Γ, Gb p β δ * Ga r α δ
    MME.TensorObj.Restrict
      (relabelObj K (Function.update id z a)
        (coordTensor K (cliffAmbDim m a b z k) (cliffKernel c a b z k F)))
      (MME.TensorObj.kron
        (relabelObj K (Function.update id z b) (coordTensor K m c))
        (edgeObj K d a b (Fintype.card Γ))) := by
  intro F
  let N := Fintype.card Γ
  let R := Fintype.card (DegSet (m z) k)
  let eΓ : Γ ≃ Fin N := Fintype.equivFin Γ
  let eK : DegSet (m z) k ≃ Fin R := Fintype.equivFin _
  have hLHS := swapLeg_coordTensor_iso (cliffKernel c a b z k F) haz.symm
  have hRHS := kron_iso_compat (swapLeg_coordTensor_iso c hbz.symm) (edgeObj_eq_coordTensor_iso hab N)
  refine MME.TensorObj.Restrict.trans hLHS.1 (MME.TensorObj.Restrict.trans ?_ hRHS.2)
  let nOut := swapLegDim (cliffAmbDim m a b z k) z a
  let n1 := swapLegDim m z b
  let n2 : Fin d → ℕ := fun s => if s = a ∨ s = b then N else 1
  let M : ∀ s : Fin d, Fin (nOut s) → Fin (n1 s) → Fin (n2 s) → K := fun s out i1 i2 =>
    if hsa : s = a then
      let outPair := finCastProd (a := cliffAmbDim m a b z k a) (b := cliffAmbDim m a b z k z)
        (by simp [nOut, swapLegDim, hsa]) out
      let outA := finCastProd (a := m a) (b := R) (by simp [cliffAmbDim, R]) outPair.1
      let r : Fin (m z) := finCongr (show cliffAmbDim m a b z k z = m z by
        simp [cliffAmbDim, haz.symm, hbz.symm]) outPair.2
      let in1 := finCongr (show n1 s = m a by simp [n1, swapLegDim, hsa, hab, haz]) i1
      let δ : Γ := eΓ.symm (finCongr (show n2 s = N by simp [n2, hsa]) i2)
      if outA.1.1 = in1.1 then Ga r (eK.symm outA.2) δ else 0
    else if hsb : s = b then
      let outB := finCastProd (a := m b) (b := R)
        (by simp [nOut, swapLegDim, cliffAmbDim, hsb, hab.symm, hbz, R]) out
      let inP := finCastProd (a := m b) (b := m z) (by simp [n1, swapLegDim, hsb]) i1
      let δ : Γ := eΓ.symm (finCongr (show n2 s = N by simp [n2, hsb]) i2)
      if outB.1.1 = inP.1.1 then Gb inP.2 (eK.symm outB.2) δ else 0
    else if hsz : s = z then 1
    else
      let out1 := finCongr (show nOut s = m s by simp [nOut, swapLegDim, cliffAmbDim, hsa, hsb, hsz]) out
      let in1 := finCongr (show n1 s = m s by simp [n1, swapLegDim, hsb, hsz]) i1
      if out1.1 = in1.1 then 1 else 0
  refine coordTensor_restrict_kron2 _ _ _ M fun idxOut => ?_
  let idxAmb := swapLegUnfold haz.symm idxOut
  rw [← Equiv.sum_comp (swapLegEquiv (m := m) hbz.symm)]
  have hinner : ∀ base : ∀ s : Fin d, Fin (m s),
      (∑ idx2 : ∀ s : Fin d, Fin (n2 s),
        c (swapLegUnfold hbz.symm (swapLegEquiv hbz.symm base)) *
          (if (idx2 a).1 = (idx2 b).1 then (1 : K) else 0) *
          ∏ s : Fin d, M s (idxOut s) (swapLegEquiv hbz.symm base s) (idx2 s)) =
      c base * ∑ δ : Fin N, ∏ s : Fin d, M s (idxOut s) (swapLegFold base s) (edgeIdx a b δ s) := by
    intro base
    have hcu : swapLegUnfold hbz.symm (swapLegEquiv hbz.symm base) = base :=
      (swapLegEquiv hbz.symm).left_inv base
    rw [hcu]
    dsimp only [swapLegEquiv, Equiv.coe_fn_mk]
    rw [← sum_edge_indices (u := a) (v := b) (N := N)
      (g := fun idx2 => ∏ s : Fin d, M s (idxOut s) (swapLegFold base s) (idx2 s)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx2 _ => by ring
  refine Eq.trans ?_ (Finset.sum_congr rfl fun base _ => (hinner base).symm)
  rw [sum_eq_update_single (cliffBaseIdx idxAmb) z]
  · unfold cliffKernel F
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [← Equiv.sum_comp eΓ]
    refine Finset.sum_congr rfl fun δ _ => ?_
    have hprod := prod_three_sites hab haz hbz
      (fun s => M s (idxOut s) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) s)
        (edgeIdx a b (eΓ δ) s)) (by
        intro s hsa hsb hsz
        simp only [M, dif_neg hsa, dif_neg hsb, dif_neg hsz, swapLegFold, finCongr_comp,
          Function.update_of_ne hsz, cliffBaseIdx,
          dif_neg (not_or.mpr ⟨hsa, hsb⟩), idxAmb, swapLegUnfold, ↓reduceIte])
    rw [hprod]
    have hMa : M a (idxOut a) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) a)
        (edgeIdx a b (eΓ δ) a) = Ga (cliffBaseIdx idxAmb z) (cliffAlpha idxAmb) δ := by
      simp only [M, ↓reduceDIte, swapLegFold, dif_neg hab, dif_neg haz, edgeIdx, true_or,
        finCongr_comp, finCongr_refl, Equiv.refl_apply, Equiv.symm_apply_apply,
        Function.update_of_ne haz, cliffBaseIdx, cliffAlpha, idxAmb, swapLegUnfold, dif_neg haz.symm,
        dif_neg (not_or.mpr ⟨haz.symm, hbz.symm⟩), eK, ↓reduceIte]
    have hMb : M b (idxOut b) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) b)
        (edgeIdx a b (eΓ δ) b) = Gb p (cliffBeta idxAmb) δ := by
      simp only [M, dif_neg hab.symm, ↓reduceDIte, swapLegFold, edgeIdx, or_true,
        finCongr_comp, finCongr_refl, finCastProd_cast, finCastProd_finProdFinEquiv,
        Equiv.refl_apply, Equiv.symm_apply_apply, Function.update_of_ne hbz, Function.update_self,
        cliffBaseIdx, cliffBeta, idxAmb, swapLegUnfold, dif_neg hbz, eK, ↓reduceIte]
    have hMz : M z (idxOut z) (swapLegFold (Function.update (cliffBaseIdx idxAmb) z p) z)
        (edgeIdx a b (eΓ δ) z) = 1 := by
      simp only [M, dif_neg haz.symm, dif_neg hbz.symm, ↓reduceDIte]
    rw [hMa, hMb, hMz]; ring
  · intro base ⟨s₀, hs₀z, hs₀ne⟩
    have h0 : ∀ δ, (∏ s : Fin d, M s (idxOut s) (swapLegFold base s) (edgeIdx a b δ s)) = 0 := by
      intro δ
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      by_cases hsa : s₀ = a
      · subst s₀
        simp only [M, ↓reduceDIte, swapLegFold, dif_neg hab, dif_neg haz, finCongr_comp,
          finCongr_refl, Equiv.refl_apply]
        rw [if_neg]; intro heq
        exact hs₀ne (Fin.ext (by simpa [cliffBaseIdx, idxAmb, swapLegUnfold] using heq.symm))
      · by_cases hsb : s₀ = b
        · subst s₀
          simp only [M, dif_neg hab.symm, ↓reduceDIte, swapLegFold, finCastProd_finCongr]
          rw [if_neg]; intro heq
          exact hs₀ne (Fin.ext (by simpa [cliffBaseIdx, idxAmb, swapLegUnfold, hab.symm, hbz] using heq.symm))
        · simp only [M, dif_neg hsa, dif_neg hsb, dif_neg hs₀z, swapLegFold, finCongr_comp,
            finCongr_refl, Equiv.refl_apply]
          rw [if_neg]; intro heq
          exact hs₀ne (Fin.ext (by simpa [cliffBaseIdx, idxAmb, swapLegUnfold, hsa, hsb, hs₀z] using heq.symm))
    simp [h0]

/-! ### Binomial log-ratio grid and Step 1 (one moving leg) -/

private lemma binom_ratio_step {Q k : ℕ} (hk : k + 1 < Q) :
    let ρ : ℕ → ℝ := fun j => Real.log (((Q - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))
    0 < ρ k - ρ (k + 1) ∧ ρ k - ρ (k + 1) ≤ 2 * Real.log 2 := by
  intro ρ
  have h1 : (0 : ℝ) < ((Q - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q - k by omega)
  have h2 : (0 : ℝ) < ((Q - (k + 1) : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q - (k + 1) by omega)
  have h3 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h4 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hdiff : ρ k - ρ (k + 1) =
      Real.log ((((Q - k : ℕ) : ℝ) / ((Q - (k + 1) : ℕ) : ℝ)) *
        (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
    dsimp only [ρ]
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp
  rw [hdiff]
  have hr1 : 1 < ((Q - k : ℕ) : ℝ) / ((Q - (k + 1) : ℕ) : ℝ) := by
    rw [one_lt_div h2]; exact_mod_cast (show Q - (k + 1) < Q - k by omega)
  have hr2 : 1 < ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    rw [one_lt_div h3]; exact_mod_cast (show k + 1 < k + 2 by omega)
  have hb1 : ((Q - k : ℕ) : ℝ) / ((Q - (k + 1) : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ h2]; exact_mod_cast (show Q - k ≤ 2 * (Q - (k + 1)) by omega)
  have hb2 : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ h3]; exact_mod_cast (show k + 2 ≤ 2 * (k + 1) by omega)
  constructor
  · exact Real.log_pos (by nlinarith)
  · calc Real.log ((((Q - k : ℕ) : ℝ) / ((Q - (k + 1) : ℕ) : ℝ)) *
            (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)))
        ≤ Real.log (2 * 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log 2 := by rw [Real.log_mul (by norm_num) (by norm_num)]; ring

/-- For `Q ≥ 2` and any `u ∈ [-log Q, log Q]`, there exists `k < Q` whose binomial log-ratio
`ρ = log(C(Q, k+1) / C(Q, k))` lies in `[u, u + 2 log 2] ∩ [-log Q, log Q]` and satisfies
`log(C(Q, k-1) / C(Q, k)) ≤ -ρ` whenever `k ≥ 1`. -/
private lemma exists_binom_ratio {Q : ℕ} (hQ : 2 ≤ Q) {u : ℝ}
    (hlo : -Real.log (Q : ℝ) ≤ u) (hhi : u ≤ Real.log (Q : ℝ)) :
    ∃ k : ℕ, k < Q ∧
      0 < Nat.choose Q k ∧ 0 < Nat.choose Q (k + 1) ∧
      let ρ : ℝ := Real.log ((Nat.choose Q (k + 1) : ℝ) / (Nat.choose Q k : ℝ))
      u ≤ ρ ∧ ρ ≤ u + 2 * Real.log 2 ∧
      -Real.log (Q : ℝ) ≤ ρ ∧ ρ ≤ Real.log (Q : ℝ) ∧
      (0 < k → 0 < Nat.choose Q (k - 1) ∧
        Real.log ((Nat.choose Q (k - 1) : ℝ) / (Nat.choose Q k : ℝ)) ≤ -ρ) := by
  let ρf : ℕ → ℝ := fun j => Real.log (((Q - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))
  have hρ0 : ρf 0 = Real.log (Q : ℝ) := by simp [ρf]
  have hρlast : ρf (Q - 1) = -Real.log (Q : ℝ) := by
    have h1 : Q - (Q - 1) = 1 := by omega
    have h2 : Q - 1 + 1 = Q := by omega
    simp only [ρf, h1, h2, Nat.cast_one, one_div, Real.log_inv]
  -- Pick the largest `k < Q` with `u ≤ ρf k`.
  let S : Finset ℕ := (Finset.range Q).filter (fun j => u ≤ ρf j)
  have h0mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hρ0 ▸ hhi⟩
  have hne : S.Nonempty := ⟨0, h0mem⟩
  let k := S.max' hne
  have hkS : k ∈ S := Finset.max'_mem S hne
  have hk_lt : k < Q := Finset.mem_range.mp (Finset.mem_filter.mp hkS).1
  have hku : u ≤ ρf k := (Finset.mem_filter.mp hkS).2
  have hck : 0 < Nat.choose Q k := Nat.choose_pos (by omega)
  have hck1 : 0 < Nat.choose Q (k + 1) := Nat.choose_pos (by omega)
  have hratio : ((Nat.choose Q (k + 1) : ℝ) / (Nat.choose Q k : ℝ)) =
      ((Q - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    have hmul := Nat.choose_succ_right_eq Q k
    have hmulR : (Nat.choose Q (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (Nat.choose Q k : ℝ) * ((Q - k : ℕ) : ℝ) := by exact_mod_cast hmul
    have hckR : (Nat.choose Q k : ℝ) ≠ 0 := by exact_mod_cast hck.ne'
    have hk1R : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff hckR hk1R]; linarith
  have hρ_eq : Real.log ((Nat.choose Q (k + 1) : ℝ) / (Nat.choose Q k : ℝ)) = ρf k := by
    rw [hratio]
  have hupper : ρf k ≤ u + 2 * Real.log 2 := by
    by_cases hlast : k + 1 < Q
    · have hnot : k + 1 ∉ S := fun h => by
        have hle := Finset.le_max' S (k + 1) h; omega
      have hlt : ρf (k + 1) < u := by
        by_contra hge; push Not at hge
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlast, hge⟩)
      have hstep := (binom_ratio_step hlast).2
      linarith
    · have hkeq : k = Q - 1 := by omega
      rw [hkeq, hρlast]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
  have hbounds : -Real.log (Q : ℝ) ≤ ρf k ∧ ρf k ≤ Real.log (Q : ℝ) := by
    have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
    have hQmk_pos : 1 ≤ Q - k := by omega
    have hQmkR : (0 : ℝ) < ((Q - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q - k by omega)
    have h1 : (1 : ℝ) / (Q : ℝ) ≤ ((Q - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hQpos (by positivity)]
      have hle : 1 * (k + 1) ≤ (Q - k) * Q := Nat.mul_le_mul hQmk_pos (by omega)
      exact_mod_cast hle
    have h2 : ((Q - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hsub : Q - k ≤ Q := Nat.sub_le Q k
      have hle : Q - k ≤ Q * (k + 1) := by nlinarith
      exact_mod_cast hle
    constructor
    · rw [← Real.log_inv, ← one_div]
      exact Real.log_le_log (by positivity) h1
    · exact Real.log_le_log (div_pos hQmkR (by positivity)) h2
  refine ⟨k, hk_lt, hck, hck1, ?_⟩
  dsimp only
  rw [hρ_eq]
  refine ⟨hku, hupper, hbounds.1, hbounds.2, fun hkpos => ?_⟩
  have hckm : 0 < Nat.choose Q (k - 1) := Nat.choose_pos (by omega)
  refine ⟨hckm, ?_⟩
  have hmul := Nat.choose_succ_right_eq Q (k - 1)
  have hkm1 : k - 1 + 1 = k := by omega
  rw [hkm1] at hmul
  have hmulR : (Nat.choose Q k : ℝ) * (k : ℝ) =
      (Nat.choose Q (k - 1) : ℝ) * ((Q - (k - 1) : ℕ) : ℝ) := by exact_mod_cast hmul
  have hratio_m : (Nat.choose Q (k - 1) : ℝ) / (Nat.choose Q k : ℝ) =
      (k : ℝ) / ((Q - (k - 1) : ℕ) : ℝ) := by
    have h1 : (Nat.choose Q k : ℝ) ≠ 0 := by exact_mod_cast hck.ne'
    have h2 : ((Q - (k - 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show Q - (k - 1) ≠ 0 by omega)
    rw [div_eq_div_iff h1 h2]; linarith
  rw [hratio_m, show -ρf k = Real.log (((k + 1 : ℕ) : ℝ) / ((Q - k : ℕ) : ℝ)) by
    dsimp only [ρf]; rw [← Real.log_inv, inv_div]]
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hQkm1R : (0 : ℝ) < ((Q - (k - 1) : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q - (k - 1) by omega)
  refine Real.log_le_log (div_pos hkR hQkm1R) ?_
  rw [div_le_div_iff₀ hQkm1R (by exact_mod_cast (show 0 < Q - k by omega))]
  have : k * (Q - k) ≤ (k + 1) * (Q - (k - 1)) := by
    have h1 : Q - k ≤ Q - (k - 1) := by omega
    nlinarith
  exact_mod_cast this

private lemma kron_t_ne_zero {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K d} (hX : X.t ≠ 0) (hY : Y.t ≠ 0) :
    (MME.TensorObj.kron X Y).t ≠ 0 := by
  obtain ⟨cX, hXiso⟩ := exists_iso_coordTensor X
  obtain ⟨cY, hYiso⟩ := exists_iso_coordTensor Y
  have hX' := (t_ne_zero_of_iso hXiso).mp hX
  have hY' := (t_ne_zero_of_iso hYiso).mp hY
  rw [coordTensor_t_ne_zero_iff] at hX' hY'
  obtain ⟨i1, hi1⟩ := hX'
  obtain ⟨i2, hi2⟩ := hY'
  rw [t_ne_zero_of_iso ((kron_iso_compat hXiso hYiso).trans (coordTensor_kron_iso cX cY)),
    coordTensor_t_ne_zero_iff]
  refine ⟨fun s => finProdFinEquiv (i1 s, i2 s), ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact mul_ne_zero hi1 hi2

private lemma kronPow_t_ne_zero {K : Type} [Field K] {d : ℕ}
    {X : MME.TensorObj K d} (hX : X.t ≠ 0) (N : ℕ) :
    (kronPow X N).t ≠ 0 := by
  induction N with
  | zero => exact oneObj_t_ne_zero K d
  | succ r ih => exact kron_t_ne_zero ih hX

private lemma relabelObj_oneObj_iso {K : Type} [Field K] {d d' : ℕ} (f : Fin d → Fin d')
    (hd : 0 < d) :
    MME.TensorObj.Isomorphic (relabelObj K f MME.TensorObj.oneObj) MME.TensorObj.oneObj := by
  have hdef : edgeObj K d ⟨0, hd⟩ ⟨0, hd⟩ 1 = MME.TensorObj.oneObj := by
    unfold edgeObj; rw [dif_pos rfl]
  rw [← hdef]
  exact relabelObj_edgeObj_iso_eq f rfl (by omega)

private lemma relabelObj_kronPow_iso {K : Type} [Field K] {d d' : ℕ} (hd : 0 < d)
    (f : Fin d → Fin d') (X : MME.TensorObj K d) (N : ℕ) :
    MME.TensorObj.Isomorphic (relabelObj K f (kronPow X N)) (kronPow (relabelObj K f X) N) := by
  induction N with
  | zero => exact relabelObj_oneObj_iso f hd
  | succ r ih =>
    exact (relabelObj_kron_iso f (kronPow X r) X).trans
      (kron_iso_compat ih (MME.TensorObj.Isomorphic.refl _))

/-- **Step 1 (One moving leg):** If `z` lies at fraction `t ∈ [0, 1]` along `[a, b]` in `P`, then
`P.eval T ≤ (1 - t) * P.eval T_a + t * P.eval T_b`. -/
private lemma one_leg_convexity {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) (a b z : Fin d) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (haz : P.dist a z = t * P.dist a b) (hzb : P.dist z b = (1 - t) * P.dist a b)
    (T : MME.TensorObj K d) (hT : T.t ≠ 0) :
    P.eval T ≤
      (1 - t) * P.eval (relabelObj K (Function.update id z a) T) +
      t * P.eval (relabelObj K (Function.update id z b) T) := by
  set dab := P.dist a b with hdab_def
  have hdab_nonneg : 0 ≤ dab := price_dist_nonneg P a b
  -- Degenerate cases: `dab = 0`, `t = 0`, `t = 1`, or `finrank (T.V z) = 1`.
  by_cases hd0 : dab = 0
  · have h1 : P.dist z a = 0 := by rw [price_dist_symm, haz, hd0, mul_zero]
    have h2 : P.dist z b = 0 := by rw [hzb, hd0, mul_zero]
    rw [price_leg_transport_zero P T hT h1, price_leg_transport_zero P T hT h2]; linarith
  have hdpos : 0 < dab := lt_of_le_of_ne hdab_nonneg (Ne.symm hd0)
  by_cases ht0' : t = 0
  · subst ht0'
    have h1 : P.dist z a = 0 := by rw [price_dist_symm, haz, zero_mul]
    rw [price_leg_transport_zero P T hT h1]; linarith
  by_cases ht1' : t = 1
  · subst ht1'
    have h2 : P.dist z b = 0 := by rw [hzb]; ring
    rw [price_leg_transport_zero P T hT h2]; linarith
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
  have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht1'
  have hab : a ≠ b := fun h => hd0 (by rw [hdab_def, h, price_dist_self])
  have haz_ne : a ≠ z := fun h => by
    have : t * dab = 0 := by rw [← haz, h, price_dist_self]
    nlinarith
  have hbz_ne : b ≠ z := fun h => by
    have : (1 - t) * dab = 0 := by rw [← hzb, h, price_dist_self]
    nlinarith
  obtain ⟨c, hc⟩ := exists_iso_coordTensor T
  let n : Fin d → ℕ := fun s => Module.finrank K (T.V s)
  let q := n z
  have hT' : (coordTensor K n c).t ≠ 0 := (t_ne_zero_of_iso hc).mp hT
  have hqpos : 0 < q := by
    rw [coordTensor_t_ne_zero_iff] at hT'; obtain ⟨idx, _⟩ := hT'; exact Fin.pos (idx z)
  by_cases hq1 : q = 1
  · have hlog0 : Real.log (Module.finrank K (T.V z) : ℝ) = 0 := by
      show Real.log (q : ℝ) = 0; rw [hq1, Nat.cast_one, Real.log_one]
    have ha_eq : P.eval (relabelObj K (Function.update id z a) T) = P.eval T := by
      have h := price_leg_transport_abs P T hT z a; rw [hlog0, mul_zero] at h
      linarith [abs_nonpos_iff.mp h]
    have hb_eq : P.eval (relabelObj K (Function.update id z b) T) = P.eval T := by
      have h := price_leg_transport_abs P T hT z b; rw [hlog0, mul_zero] at h
      linarith [abs_nonpos_iff.mp h]
    rw [ha_eq, hb_eq]; linarith
  have hq2 : 2 ≤ q := by omega
  -- Main case: `dab > 0`, `0 < t < 1`, `a, b, z` distinct, `q ≥ 2`.
  let Ta := relabelObj K (Function.update id z a) T
  let Tb := relabelObj K (Function.update id z b) T
  have hTa_ne : Ta.t ≠ 0 := (relabelObj_t_ne_zero_iff _ T).mpr hT
  have hTb_ne : Tb.t ≠ 0 := (relabelObj_t_ne_zero_iff _ T).mpr hT
  have hdiff_bound : |P.eval Tb - P.eval Ta| ≤ dab * Real.log (q : ℝ) := by
    have ha := price_leg_transport_abs P T hT z a
    have hb := price_leg_transport_abs P T hT z b
    rw [price_dist_symm, haz] at ha
    rw [hzb] at hb
    have hqeq : Module.finrank K (T.V z) = q := rfl
    rw [hqeq] at ha hb
    have htri : |P.eval Tb - P.eval Ta| ≤ |P.eval T - P.eval Tb| + |P.eval T - P.eval Ta| := by
      have : P.eval Tb - P.eval Ta = -(P.eval T - P.eval Tb) + (P.eval T - P.eval Ta) := by ring
      rw [this]
      calc |-(P.eval T - P.eval Tb) + (P.eval T - P.eval Ta)|
          ≤ |-(P.eval T - P.eval Tb)| + |P.eval T - P.eval Ta| := abs_add_le _ _
        _ = |P.eval T - P.eval Tb| + |P.eval T - P.eval Ta| := by rw [abs_neg]
    linarith
  -- For every `N ≥ 1`, prove `N * P.eval T ≤ N * ((1 - t) * P.eval Ta + t * P.eval Tb) + C`.
  have hN : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) * P.eval T ≤
        (N : ℝ) * ((1 - t) * P.eval Ta + t * P.eval Tb) + (2 * dab + P.scale) * Real.log 2 := by
    intro N hN1
    obtain ⟨cN, hcN⟩ := coordTensor_kronPow_iso c N
    let mN : Fin d → ℕ := fun s => n s ^ N
    let AN := coordTensor K mN cN
    have hTN_iso : MME.TensorObj.Isomorphic (kronPow T N) AN :=
      (kronPow_iso_compat hc N).trans hcN
    have hAN_ne : AN.t ≠ 0 := (t_ne_zero_of_iso hTN_iso).mp (kronPow_t_ne_zero hT N)
    let Q := mN z
    have hQeq : Q = q ^ N := rfl
    have hQ2 : 2 ≤ Q := by
      calc 2 ≤ q := hq2
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ N := Nat.pow_le_pow_right (by omega) hN1
    have hlogQ : Real.log (Q : ℝ) = (N : ℝ) * Real.log (q : ℝ) := by
      rw [hQeq, Nat.cast_pow, Real.log_pow]
    let u : ℝ := (N : ℝ) * (P.eval Tb - P.eval Ta) / dab
    have hu_bounds : -Real.log (Q : ℝ) ≤ u ∧ u ≤ Real.log (Q : ℝ) := by
      have habs := abs_le.mp hdiff_bound
      rw [hlogQ]
      constructor
      · rw [le_div_iff₀ hdpos]; nlinarith
      · rw [div_le_iff₀ hdpos]; nlinarith
    obtain ⟨k, hk_lt, hck, hck1, hu_le, hρ_le, _, _, hkm_prop⟩ :=
      exists_binom_ratio hQ2 hu_bounds.1 hu_bounds.2
    let R := Fintype.card (DegSet Q k)
    let Rp := Fintype.card (DegSet Q (k + 1))
    let Rm := Fintype.card (DegPred Q k)
    have hR_eq : R = Nat.choose Q k := card_degSet Q k
    have hRp_eq : Rp = Nat.choose Q (k + 1) := card_degSet Q (k + 1)
    have hR_pos : 0 < R := hR_eq ▸ hck
    have hRp_pos : 0 < Rp := hRp_eq ▸ hck1
    set ρ := Real.log ((Nat.choose Q (k + 1) : ℝ) / (Nat.choose Q k : ℝ))
    let cL := cliffLhs cN a b z k
    let c1 := cliffKernel cN a b z k (cliffP1Coeff K Q k)
    let c2 := cliffKernel cN a b z k (cliffP2Coeff K Q k)
    have hL_add : coordVec (cliffAmbDim mN a b z k) cL =
        coordVec (cliffAmbDim mN a b z k) c1 + coordVec (cliffAmbDim mN a b z k) c2 := by
      rw [← coordVec_add]
      congr 1; funext idx; exact cliffLhs_eq_add cN a b z k idx
    have hL_iso : MME.TensorObj.Isomorphic (coordTensor K (cliffAmbDim mN a b z k) cL)
        (MME.TensorObj.kron AN (edgeObj K d a b R)) :=
      cliffLhs_iso_kron_edge cN hab k
    have hL_ne : (coordTensor K (cliffAmbDim mN a b z k) cL).t ≠ 0 := by
      rw [t_ne_zero_of_iso hL_iso]
      have hAN_kr := (kron_iso_compat (MME.TensorObj.Isomorphic.refl AN)
        (edgeObj_eq_coordTensor_iso hab R)).trans (coordTensor_kron_iso _ _)
      rw [t_ne_zero_of_iso hAN_kr, coordTensor_t_ne_zero_iff]
      have h1 := hAN_ne; rw [coordTensor_t_ne_zero_iff] at h1
      obtain ⟨idx1, hidx1⟩ := h1
      refine ⟨fun s => finProdFinEquiv (idx1 s, ⟨0, by by_cases hs : s = a ∨ s = b <;> simp [hs, hR_pos]⟩), ?_⟩
      simp only [Equiv.symm_apply_apply, ↓reduceIte, mul_one]
      exact hidx1
    let B : ℝ := (N : ℝ) * ((1 - t) * P.eval Ta + t * P.eval Tb) +
      dab * Real.log (R : ℝ) + 2 * dab * Real.log 2
    -- Price of `Ta^{\otimes N}` and `Tb^{\otimes N}` via `AN_a` and `AN_b`
    have hAN_a_iso : MME.TensorObj.Isomorphic
        (relabelObj K (Function.update id z a) AN) (kronPow Ta N) :=
      (relabel_iso_compat _ hTN_iso.symm).trans
        (relabelObj_kronPow_iso (by omega) (Function.update id z a) T N)
    have hAN_b_iso : MME.TensorObj.Isomorphic
        (relabelObj K (Function.update id z b) AN) (kronPow Tb N) :=
      (relabel_iso_compat _ hTN_iso.symm).trans
        (relabelObj_kronPow_iso (by omega) (Function.update id z b) T N)
    -- Bound on `P_1`
    have hP1 : (coordTensor K (cliffAmbDim mN a b z k) c1).t ≠ 0 →
        P.eval (coordTensor K (cliffAmbDim mN a b z k) c1) ≤ B := by
      intro h1ne
      have hrest := cliffKernel_three_site_restrict_a cN hab haz_ne hbz_ne k
        (Γ := DegSet Q (k + 1)) (fun p α γ => wedgeEntry K p γ.1 α.1)
        (fun r β γ => contrEntry K r β.1 γ.1)
      have hANa_ne : (relabelObj K (Function.update id z a) AN).t ≠ 0 :=
        (relabelObj_t_ne_zero_iff _ AN).mpr hAN_ne
      have hkr1_ne : (MME.TensorObj.kron (relabelObj K (Function.update id z a) AN)
          (edgeObj K d a z Rp)).t ≠ 0 :=
        kron_t_ne_zero hANa_ne (edgeObj_t_ne_zero a z hRp_pos)
      have hval : P.eval (coordTensor K (cliffAmbDim mN a b z k) c1) ≤
          (N : ℝ) * P.eval Ta + t * dab * Real.log (Rp : ℝ) + (1 - t) * dab * Real.log (R : ℝ) := by
        calc P.eval (coordTensor K (cliffAmbDim mN a b z k) c1)
            ≤ P.eval (MME.TensorObj.kron
                (MME.TensorObj.kron (relabelObj K (Function.update id z a) AN) (edgeObj K d a z Rp))
                (edgeObj K d z b R)) := price_eval_mono P hrest h1ne
          _ = P.eval (MME.TensorObj.kron (relabelObj K (Function.update id z a) AN) (edgeObj K d a z Rp)) +
                P.eval (edgeObj K d z b R) := price_eval_kron P hkr1_ne (edgeObj_t_ne_zero z b hR_pos)
          _ = P.eval (relabelObj K (Function.update id z a) AN) +
                P.eval (edgeObj K d a z Rp) + P.eval (edgeObj K d z b R) := by
              rw [price_eval_kron P hANa_ne (edgeObj_t_ne_zero a z hRp_pos)]
          _ = (N : ℝ) * P.eval Ta + t * dab * Real.log (Rp : ℝ) + (1 - t) * dab * Real.log (R : ℝ) := by
              rw [price_eval_congr_iso P hAN_a_iso hANa_ne, price_eval_kronPow P N hTa_ne,
                price_eval_edgeObj P a z hRp_pos, price_eval_edgeObj P z b hR_pos, haz, hzb]
      have hlogRp : Real.log (Rp : ℝ) = Real.log (R : ℝ) + ρ := by
        rw [hRp_eq, hR_eq]
        have h1 : (Nat.choose Q k : ℝ) ≠ 0 := by exact_mod_cast hck.ne'
        have h2 : (Nat.choose Q (k + 1) : ℝ) ≠ 0 := by exact_mod_cast hck1.ne'
        dsimp only [ρ]
        rw [Real.log_div h2 h1]; ring
      rw [hlogRp] at hval
      have hdρ : dab * ρ ≤ (N : ℝ) * (P.eval Tb - P.eval Ta) + 2 * dab * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left hρ_le hdab_nonneg
        have hu' : dab * u = (N : ℝ) * (P.eval Tb - P.eval Ta) := by
          dsimp only [u]; field_simp [hdpos.ne']
        linarith
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hdab_log : 0 ≤ 2 * dab * Real.log 2 := by positivity
      have hmul_t := mul_le_mul_of_nonneg_left hdρ ht0
      have ht_log : t * (2 * dab * Real.log 2) ≤ 2 * dab * Real.log 2 := by nlinarith
      dsimp only [B]
      linarith
    -- Bound on `P_2`
    have hP2 : (coordTensor K (cliffAmbDim mN a b z k) c2).t ≠ 0 →
        P.eval (coordTensor K (cliffAmbDim mN a b z k) c2) ≤ B := by
      intro h2ne
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        subst hk0'
        rw [coordTensor_t_ne_zero_iff] at h2ne
        obtain ⟨idx, hidx⟩ := h2ne
        apply hidx
        unfold c2 cliffKernel
        refine Finset.sum_eq_zero fun p _ => by rw [cliffP2Coeff_zero, mul_zero]
      obtain ⟨hckm, hlogRm_le⟩ := hkm_prop hk_pos
      have hRm_eq : Rm = Nat.choose Q (k - 1) := card_degPred_pos hk_pos
      have hRm_pos : 0 < Rm := hRm_eq ▸ hckm
      have hrest := cliffKernel_three_site_restrict_b cN hab haz_ne hbz_ne k
        (Γ := DegPred Q k) (fun p β δ => wedgeEntry K p β.1 δ.1)
        (fun r α δ => contrEntry K r δ.1 α.1)
      have hANb_ne : (relabelObj K (Function.update id z b) AN).t ≠ 0 :=
        (relabelObj_t_ne_zero_iff _ AN).mpr hAN_ne
      have hkr2_ne : (MME.TensorObj.kron (relabelObj K (Function.update id z b) AN)
          (edgeObj K d a z R)).t ≠ 0 := by
        have h1 := t_ne_zero_of_restrict hrest h2ne
        intro h0
        apply h1; change MME.interchange _ _ = 0; rw [h0, map_zero, LinearMap.zero_apply]
      have hval : P.eval (coordTensor K (cliffAmbDim mN a b z k) c2) ≤
          (N : ℝ) * P.eval Tb + t * dab * Real.log (R : ℝ) + (1 - t) * dab * Real.log (Rm : ℝ) := by
        calc P.eval (coordTensor K (cliffAmbDim mN a b z k) c2)
            ≤ P.eval (MME.TensorObj.kron
                (MME.TensorObj.kron (relabelObj K (Function.update id z b) AN) (edgeObj K d a z R))
                (edgeObj K d z b Rm)) := price_eval_mono P hrest h2ne
          _ = P.eval (MME.TensorObj.kron (relabelObj K (Function.update id z b) AN) (edgeObj K d a z R)) +
                P.eval (edgeObj K d z b Rm) := price_eval_kron P hkr2_ne (edgeObj_t_ne_zero z b hRm_pos)
          _ = P.eval (relabelObj K (Function.update id z b) AN) +
                P.eval (edgeObj K d a z R) + P.eval (edgeObj K d z b Rm) := by
              rw [price_eval_kron P hANb_ne (edgeObj_t_ne_zero a z hR_pos)]
          _ = (N : ℝ) * P.eval Tb + t * dab * Real.log (R : ℝ) + (1 - t) * dab * Real.log (Rm : ℝ) := by
              rw [price_eval_congr_iso P hAN_b_iso hANb_ne, price_eval_kronPow P N hTb_ne,
                price_eval_edgeObj P a z hR_pos, price_eval_edgeObj P z b hRm_pos, haz, hzb]
      have hlogRm : Real.log (Rm : ℝ) ≤ Real.log (R : ℝ) - ρ := by
        rw [hRm_eq, hR_eq]
        have h1 : (Nat.choose Q k : ℝ) ≠ 0 := by exact_mod_cast hck.ne'
        have h2 : (Nat.choose Q (k - 1) : ℝ) ≠ 0 := by exact_mod_cast hckm.ne'
        rw [Real.log_div h2 h1] at hlogRm_le
        linarith
      have hdρ : (N : ℝ) * (P.eval Tb - P.eval Ta) ≤ dab * ρ := by
        have := mul_le_mul_of_nonneg_left hu_le hdab_nonneg
        have hu' : dab * u = (N : ℝ) * (P.eval Tb - P.eval Ta) := by
          dsimp only [u]; field_simp [hdpos.ne']
        linarith
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hmul_Rm := mul_le_mul_of_nonneg_left hlogRm (mul_nonneg (by linarith : 0 ≤ 1 - t) hdab_nonneg)
      have hmul_1mt := mul_le_mul_of_nonneg_left hdρ (by linarith : 0 ≤ 1 - t)
      have hdab_log : 0 ≤ 2 * dab * Real.log 2 := by positivity
      dsimp only [B]
      linarith
    -- Combine via the sum bound on `cL = c1 + c2`!
    let f2 : Fin 2 → PiTensorProduct K (finSpace K (cliffAmbDim mN a b z k)) :=
      ![coordVec (cliffAmbDim mN a b z k) c1, coordVec (cliffAmbDim mN a b z k) c2]
    have hsum_eq : (∑ j : Fin 2, f2 j) = coordVec (cliffAmbDim mN a b z k) cL := by
      rw [Fin.sum_univ_two]; exact hL_add.symm
    have hsum_ne : (∑ j : Fin 2, f2 j) ≠ 0 := by rw [hsum_eq]; exact hL_ne
    have hsb := price_sum_bound P (cliffAmbDim mN a b z k) (by omega : 0 < 2) f2 B hsum_ne (by
      intro j hj; fin_cases j
      · exact hP1 hj
      · exact hP2 hj)
    have hLHS_eval : P.eval (mkFinObj K (cliffAmbDim mN a b z k) (∑ j : Fin 2, f2 j)) =
        (N : ℝ) * P.eval T + dab * Real.log (R : ℝ) := by
      rw [hsum_eq, ← coordTensor_eq_mkFinObj,
        price_eval_congr_iso P hL_iso hL_ne,
        price_eval_kron P hAN_ne (edgeObj_t_ne_zero a b hR_pos),
        price_eval_congr_iso P hTN_iso.symm hAN_ne,
        price_eval_kronPow P N hT, price_eval_edgeObj P a b hR_pos]
    rw [hLHS_eval, Nat.cast_ofNat] at hsb
    dsimp only [B] at hsb
    linarith
  -- Send `N → ∞`!
  by_contra hlt
  push Not at hlt
  set gap := P.eval T - ((1 - t) * P.eval Ta + t * P.eval Tb)
  have hgap : 0 < gap := by linarith
  set C := (2 * dab + P.scale) * Real.log 2
  obtain ⟨N, hNbig⟩ := exists_nat_gt (max 1 (C / gap))
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hNbig
    exact_mod_cast le_of_lt this
  have hNC : C / gap < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hNbig
  have h1 := hN N hN1
  have h2 : C < (N : ℝ) * gap := (div_lt_iff₀ hgap).mp hNC
  nlinarith

/-! ## Section 3: Step 2 — Binary-tree oscillation halving and segment uniqueness (Part 0) -/

private lemma osc_min_le (u v c : ℝ) :
    |min u c - min v c| ≤ (1 / 2 : ℝ) * |u - v| + |c - (u + v) / 2| := by
  rcases le_total u c with huc | hcu <;> rcases le_total v c with hvc | hcv
  · rw [min_eq_left huc, min_eq_left hvc]
    have h1 : (1 / 2 : ℝ) * |u - v| ≤ c - (u + v) / 2 := by
      rw [mul_comm, ← div_eq_mul_one_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      rcases le_total u v with huv | hvu
      · rw [abs_of_nonpos (sub_nonpos.mpr huv)]; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]; linarith
    have h2 : c - (u + v) / 2 ≤ |c - (u + v) / 2| := le_abs_self _
    linarith
  · rw [min_eq_left huc, min_eq_right hcv, abs_of_nonpos (by linarith)]
    have h1 : c - (u + v) / 2 ≤ |c - (u + v) / 2| := le_abs_self _
    have h2 : (v - u) / 2 ≤ (1 / 2 : ℝ) * |u - v| := by
      have : -(u - v) ≤ |u - v| := neg_le_abs _
      linarith
    linarith
  · rw [min_eq_right hcu, min_eq_left hvc, abs_of_nonneg (by linarith)]
    have h1 : c - (u + v) / 2 ≤ |c - (u + v) / 2| := le_abs_self _
    have h2 : (u - v) / 2 ≤ (1 / 2 : ℝ) * |u - v| := by
      have : u - v ≤ |u - v| := le_abs_self _
      linarith
    linarith
  · rw [min_eq_right hcu, min_eq_right hcv, sub_self, abs_zero]
    positivity

private lemma osc_max_le (u v c : ℝ) :
    |max u c - max v c| ≤ (1 / 2 : ℝ) * |u - v| + |c - (u + v) / 2| := by
  have h := osc_min_le (-u) (-v) (-c)
  have h1 : max u c - max v c = -(min (-u) (-c) - min (-v) (-c)) := by
    have hu : -min (-u) (-c) = max u c := by
      rcases le_total u c with h | h
      · rw [min_eq_right (neg_le_neg h), max_eq_right h, neg_neg]
      · rw [min_eq_left (neg_le_neg h), max_eq_left h, neg_neg]
    have hv : -min (-v) (-c) = max v c := by
      rcases le_total v c with h | h
      · rw [min_eq_right (neg_le_neg h), max_eq_right h, neg_neg]
      · rw [min_eq_left (neg_le_neg h), max_eq_left h, neg_neg]
    linarith
  have h2 : -u - -v = -(u - v) := by ring
  have h3 : -c - (-u + -v) / 2 = -(c - (u + v) / 2) := by ring
  rw [h1, abs_neg]
  rwa [h2, h3, abs_neg, abs_neg] at h

/-- Endpoint placement on `Fin 4` (`0 = a`, `1 = b`, `2 = z`, `3 = z'`):
maps `z ↦ (if x₁ then 1 else 0)` and `z' ↦ (if x₂ then 1 else 0)`, fixing `0, 1`. -/
private def place4 (x₁ x₂ : Bool) : Fin 4 → Fin 4 :=
  Function.update (Function.update id (2 : Fin 4) (if x₁ then 1 else 0))
    (3 : Fin 4) (if x₂ then 1 else 0)

private lemma place4_eq_comp (x₁ x₂ : Bool) :
    place4 x₁ x₂ =
      Function.update id (3 : Fin 4) (if x₂ then 1 else 0) ∘
        Function.update id (2 : Fin 4) (if x₁ then 1 else 0) := by
  funext s
  fin_cases s <;> cases x₁ <;> cases x₂ <;> rfl

/-- Lifts any Clifford restriction on the `z`-leg (site `2` of `Fin 4`) to an endpoint evaluation
bound at `(x₁, x₂)` by moving `z'` (site `3`) to `if x₂ then 1 else 0`. -/
private lemma step2_eval_from_restrict {K : Type} [Field K] (P : Price K 4 (by omega))
    {X A AN : MME.TensorObj K 4} (hA : A.t ≠ 0) (n L : ℕ) (hL : 0 < L)
    (hAN_iso : MME.TensorObj.Isomorphic (kronPow A n) AN)
    (x₁ x₁' x₂ : Bool)
    (hrest : MME.TensorObj.Restrict
      (relabelObj K (Function.update id (2 : Fin 4) (if x₁ then 1 else 0)) X)
      (MME.TensorObj.kron
        (relabelObj K (Function.update id (2 : Fin 4) (if x₁' then 1 else 0)) AN)
        (edgeObj K 4 0 1 L)))
    (hX : X.t ≠ 0) :
    P.eval (relabelObj K (place4 x₁ x₂) X) ≤
      (n : ℝ) * P.eval (relabelObj K (place4 x₁' x₂) A) + P.dist 0 1 * Real.log (L : ℝ) := by
  let g3 : Fin 4 → Fin 4 := Function.update id (3 : Fin 4) (if x₂ then 1 else 0)
  let g2 : Fin 4 → Fin 4 := Function.update id (2 : Fin 4) (if x₁ then 1 else 0)
  let g2' : Fin 4 → Fin 4 := Function.update id (2 : Fin 4) (if x₁' then 1 else 0)
  have hg3_0 : g3 0 = 0 := by cases x₂ <;> rfl
  have hg3_1 : g3 1 = 1 := by cases x₂ <;> rfl
  have hg3_01 : g3 0 ≠ g3 1 := by rw [hg3_0, hg3_1]; decide
  have hrest3 := relabel_restrict g3 hrest
  have hX_ne : (relabelObj K g3 (relabelObj K g2 X)).t ≠ 0 :=
    (relabelObj_t_ne_zero_iff g3 _).mpr ((relabelObj_t_ne_zero_iff g2 X).mpr hX)
  have hAN_ne : AN.t ≠ 0 := (t_ne_zero_of_iso hAN_iso).mp (kronPow_t_ne_zero hA n)
  have hA1_ne : (relabelObj K g3 (relabelObj K g2' AN)).t ≠ 0 :=
    (relabelObj_t_ne_zero_iff g3 _).mpr ((relabelObj_t_ne_zero_iff g2' AN).mpr hAN_ne)
  have hE_iso : MME.TensorObj.Isomorphic (relabelObj K g3 (edgeObj K 4 0 1 L))
      (edgeObj K 4 0 1 L) := by
    have h := relabelObj_edgeObj_iso_ne (K := K) g3 hg3_01 L
    rwa [hg3_0, hg3_1] at h
  have hE_ne : (relabelObj K g3 (edgeObj K 4 0 1 L)).t ≠ 0 :=
    (relabelObj_t_ne_zero_iff g3 _).mpr (edgeObj_t_ne_zero 0 1 hL)
  have hRHS_iso : MME.TensorObj.Isomorphic
      (relabelObj K g3 (MME.TensorObj.kron (relabelObj K g2' AN) (edgeObj K 4 0 1 L)))
      (MME.TensorObj.kron (relabelObj K g3 (relabelObj K g2' AN))
        (relabelObj K g3 (edgeObj K 4 0 1 L))) :=
    relabelObj_kron_iso g3 _ _
  have hRHS_ne : (relabelObj K g3
      (MME.TensorObj.kron (relabelObj K g2' AN) (edgeObj K 4 0 1 L))).t ≠ 0 :=
    t_ne_zero_of_restrict hrest3 hX_ne
  have hPl_A_iso : MME.TensorObj.Isomorphic
      (relabelObj K g3 (relabelObj K g2' AN))
      (kronPow (relabelObj K (place4 x₁' x₂) A) n) := by
    have h1 := relabel_iso_compat g3 (relabel_iso_compat g2' hAN_iso.symm)
    have h2 := relabelObj_comp_iso g2' g3 (kronPow A n)
    have h3 : g3 ∘ g2' = place4 x₁' x₂ := (place4_eq_comp x₁' x₂).symm
    rw [h3] at h2
    exact h1.trans (h2.trans (relabelObj_kronPow_iso (by omega : 0 < 4) (place4 x₁' x₂) A n))
  have hLHS_eq : P.eval (relabelObj K (place4 x₁ x₂) X) =
      P.eval (relabelObj K g3 (relabelObj K g2 X)) := by
    rw [price_eval_relabel_comp P g2 g3 X hX, ← place4_eq_comp]
  rw [hLHS_eq]
  calc P.eval (relabelObj K g3 (relabelObj K g2 X))
      ≤ P.eval (relabelObj K g3
          (MME.TensorObj.kron (relabelObj K g2' AN) (edgeObj K 4 0 1 L))) :=
        price_eval_mono P hrest3 hX_ne
    _ = P.eval (MME.TensorObj.kron (relabelObj K g3 (relabelObj K g2' AN))
          (relabelObj K g3 (edgeObj K 4 0 1 L))) :=
        price_eval_congr_iso P hRHS_iso hRHS_ne
    _ = P.eval (relabelObj K g3 (relabelObj K g2' AN)) +
          P.eval (relabelObj K g3 (edgeObj K 4 0 1 L)) :=
        price_eval_kron P hA1_ne hE_ne
    _ = (n : ℝ) * P.eval (relabelObj K (place4 x₁' x₂) A) +
          P.dist 0 1 * Real.log (L : ℝ) := by
        rw [price_eval_congr_iso P hPl_A_iso hA1_ne,
          price_eval_kronPow P n ((relabelObj_t_ne_zero_iff _ A).mpr hA),
          price_eval_congr_iso P hE_iso hE_ne,
          price_eval_edgeObj P 0 1 hL]

/-- Leaf bound for Step 2: two applications of `one_leg_convexity` (on `z = 2` and `z' = 3`). -/
private lemma step2_leaf_bound {K : Type} [Field K] (P : Price K 4 (by omega))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h02 : P.dist 0 2 = t * P.dist 0 1) (h21 : P.dist 2 1 = (1 - t) * P.dist 0 1)
    (h03 : P.dist 0 3 = t * P.dist 0 1) (h31 : P.dist 3 1 = (1 - t) * P.dist 0 1)
    (A : MME.TensorObj K 4) (hA : A.t ≠ 0) (M : ℕ) (W : ℝ) (N : Bool → Bool → ℝ)
    (hN : ∀ x₁ x₂ : Bool, P.eval (relabelObj K (place4 x₁ x₂) A) ≤ W + (M : ℝ) * N x₁ x₂)
    (hN00 : N false false ≤ 0) (hN11 : N true true ≤ 0) :
    P.eval A ≤ W + (M : ℝ) * ((1 / 4 : ℝ) *
      |(N true false - N false false) - (N true true - N false true)|) := by
  have h1 := one_leg_convexity P 0 1 2 t ht0 ht1 h02 h21 A hA
  have hstep : ∀ x₁ : Bool,
      P.eval (relabelObj K (Function.update id (2 : Fin 4) (if x₁ then 1 else 0)) A) ≤
        (1 - t) * (W + (M : ℝ) * N x₁ false) + t * (W + (M : ℝ) * N x₁ true) := by
    intro x₁
    let Ax := relabelObj K (Function.update id (2 : Fin 4) (if x₁ then 1 else 0)) A
    have hAx : Ax.t ≠ 0 := (relabelObj_t_ne_zero_iff _ A).mpr hA
    have h2 := one_leg_convexity P 0 1 3 t ht0 ht1 h03 h31 Ax hAx
    have hf : P.eval (relabelObj K (Function.update id (3 : Fin 4) 0) Ax) ≤
        W + (M : ℝ) * N x₁ false := by
      have heq := price_eval_relabel_comp P
        (Function.update id (2 : Fin 4) (if x₁ then 1 else 0))
        (Function.update id (3 : Fin 4) 0) A hA
      have hpc : Function.update id (3 : Fin 4) (0 : Fin 4) ∘
          Function.update id (2 : Fin 4) (if x₁ then 1 else 0) = place4 x₁ false :=
        (place4_eq_comp x₁ false).symm
      rw [heq, hpc]; exact hN x₁ false
    have ht' : P.eval (relabelObj K (Function.update id (3 : Fin 4) 1) Ax) ≤
        W + (M : ℝ) * N x₁ true := by
      have heq := price_eval_relabel_comp P
        (Function.update id (2 : Fin 4) (if x₁ then 1 else 0))
        (Function.update id (3 : Fin 4) 1) A hA
      have hpc : Function.update id (3 : Fin 4) (1 : Fin 4) ∘
          Function.update id (2 : Fin 4) (if x₁ then 1 else 0) = place4 x₁ true :=
        (place4_eq_comp x₁ true).symm
      rw [heq, hpc]; exact hN x₁ true
    have h1mt : 0 ≤ 1 - t := by linarith
    nlinarith
  have h1mt : 0 ≤ 1 - t := by linarith
  have hfa := hstep false
  have htr := hstep true
  have hcomb : P.eval A ≤ W + (M : ℝ) * ((1 - t) * N false false + t * N true true +
      t * (1 - t) * ((N true false - N false false) - (N true true - N false true))) := by
    have hA' : P.eval A ≤
        (1 - t) * ((1 - t) * (W + (M : ℝ) * N false false) + t * (W + (M : ℝ) * N false true)) +
        t * ((1 - t) * (W + (M : ℝ) * N true false) + t * (W + (M : ℝ) * N true true)) := by
      simp only [Bool.false_eq_true, ↓reduceIte] at hfa htr
      nlinarith
    linarith [hA']
  have ht14 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have ht0' : 0 ≤ t * (1 - t) := mul_nonneg ht0 h1mt
  set ω := |(N true false - N false false) - (N true true - N false true)|
  have hω0 : 0 ≤ ω := abs_nonneg _
  have hle_ω : (N true false - N false false) - (N true true - N false true) ≤ ω := le_abs_self _
  have hinner : (1 - t) * N false false + t * N true true +
      t * (1 - t) * ((N true false - N false false) - (N true true - N false true)) ≤
      (1 / 4 : ℝ) * ω := by
    have h1' : (1 - t) * N false false ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1mt hN00
    have h2' : t * N true true ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hN11
    have h3' : t * (1 - t) * ((N true false - N false false) - (N true true - N false true)) ≤
        t * (1 - t) * ω := mul_le_mul_of_nonneg_left hle_ω ht0'
    have h4' : t * (1 - t) * ω ≤ (1 / 4 : ℝ) * ω := mul_le_mul_of_nonneg_right ht14 hω0
    linarith
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  nlinarith

/-- Branch 1 (`P_1`) endpoint evaluation bounds in Step 2. -/
private lemma step2_branch1_eval {K : Type} [Field K] (P : Price K 4 (by omega))
    {M n k : ℕ} {m : Fin 4 → ℕ} {c : (∀ s : Fin 4, Fin (m s)) → K}
    {cN : (∀ s : Fin 4, Fin ((m s) ^ n)) → K}
    (hA : (coordTensor K m c).t ≠ 0)
    (hAN_iso : MME.TensorObj.Isomorphic (kronPow (coordTensor K m c) n)
      (coordTensor K (fun s => (m s) ^ n) cN))
    (hmN2 : (m 2) ^ n = 2 ^ (n * M))
    (hck : 0 < Nat.choose (2 ^ (n * M)) k) (hck1 : 0 < Nat.choose (2 ^ (n * M)) (k + 1))
    {W : ℝ} {N : Bool → Bool → ℝ}
    (hN : ∀ x₁ x₂ : Bool,
      P.eval (relabelObj K (place4 x₁ x₂) (coordTensor K m c)) ≤ W + (M : ℝ) * N x₁ x₂)
    (h1ne : (coordTensor K (cliffAmbDim (fun s => (m s) ^ n) 0 1 2 k)
      (cliffKernel cN 0 1 2 k (cliffP1Coeff K ((m 2) ^ n) k))).t ≠ 0)
    (hM'_pos : (0 : ℝ) < ((n * M : ℕ) : ℝ)) :
    let mN : Fin 4 → ℕ := fun s => (m s) ^ n
    let R := Fintype.card (DegSet (mN 2) k)
    let ρ := Real.log ((Nat.choose (2 ^ (n * M)) (k + 1) : ℝ) /
      (Nat.choose (2 ^ (n * M)) k : ℝ))
    let cVal := P.dist 0 1 * ρ / ((n * M : ℕ) : ℝ)
    let W' := (n : ℝ) * W + P.dist 0 1 * Real.log (R : ℝ)
    let N1 : Bool → Bool → ℝ := fun x₁ x₂ =>
      if x₁ then min (N true x₂) (N false x₂ + cVal) else N false x₂
    ∀ x₁ x₂ : Bool,
      P.eval (relabelObj K (place4 x₁ x₂)
        (coordTensor K (cliffAmbDim mN 0 1 2 k) (cliffKernel cN 0 1 2 k (cliffP1Coeff K (mN 2) k)))) ≤
        W' + ((n * M : ℕ) : ℝ) * N1 x₁ x₂ := by
  intro mN R ρ cVal W' N1 x₁ x₂
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02_ne : (0 : Fin 4) ≠ 2 := by decide
  have h12_ne : (1 : Fin 4) ≠ 2 := by decide
  let Rp := Fintype.card (DegSet (mN 2) (k + 1))
  have hR_eq : R = Nat.choose (2 ^ (n * M)) k := by
    rw [← hmN2]; exact card_degSet (mN 2) k
  have hRp_eq : Rp = Nat.choose (2 ^ (n * M)) (k + 1) := by
    rw [← hmN2]; exact card_degSet (mN 2) (k + 1)
  have hR_pos : 0 < R := hR_eq ▸ hck
  have hRp_pos : 0 < Rp := hRp_eq ▸ hck1
  cases x₁
  · have hrest := cliffKernel_same_site_restrict_a cN h01 h02_ne h12_ne k
      (cliffP1Coeff K (mN 2) k)
    have hb := step2_eval_from_restrict P hA n R hR_pos hAN_iso false false x₂ hrest h1ne
    have hA0 := hN false x₂
    simp only [N1, Bool.false_eq_true, ↓reduceIte, W']
    push_cast; nlinarith
  · simp only [N1, ↓reduceIte]
    rw [mul_min_of_nonneg _ _ hM'_pos.le, add_min]
    refine le_min ?_ ?_
    · have hrest := cliffKernel_same_site_restrict_b cN h01 h02_ne h12_ne k
        (cliffP1Coeff K (mN 2) k)
      have hb := step2_eval_from_restrict P hA n R hR_pos hAN_iso true true x₂ hrest h1ne
      have hA1 := hN true x₂
      dsimp only [W']; push_cast; nlinarith
    · have hrest := cliffKernel_factored_ab_restrict_b cN h01 h02_ne h12_ne k
        (Γ := DegSet (mN 2) (k + 1)) (fun p α γ => wedgeEntry K p γ.1 α.1)
        (fun r β γ => contrEntry K r β.1 γ.1)
      have hb := step2_eval_from_restrict P hA n Rp hRp_pos hAN_iso true false x₂ hrest h1ne
      have hA0 := hN false x₂
      have hlogRp : Real.log (Rp : ℝ) = Real.log (R : ℝ) + ρ := by
        rw [hRp_eq, hR_eq]
        have h1 : (Nat.choose (2 ^ (n * M)) k : ℝ) ≠ 0 := by exact_mod_cast hck.ne'
        have h2 : (Nat.choose (2 ^ (n * M)) (k + 1) : ℝ) ≠ 0 := by exact_mod_cast hck1.ne'
        dsimp only [ρ]; rw [Real.log_div h2 h1]; ring
      have hMc : ((n * M : ℕ) : ℝ) * cVal = P.dist 0 1 * ρ := by
        dsimp only [cVal]; field_simp [hM'_pos.ne']
      rw [hlogRp] at hb
      change P.eval (relabelObj K (place4 true x₂)
        (coordTensor K (cliffAmbDim mN 0 1 2 k) (cliffKernel cN 0 1 2 k (cliffP1Coeff K (mN 2) k)))) ≤ _ at hb
      dsimp only [W'] at hb ⊢; push_cast at hMc ⊢; nlinarith

/-- Branch 2 (`P_2`) endpoint evaluation bounds in Step 2 (requires `P_2 ≠ 0`, whence `k > 0`). -/
private lemma step2_branch2_eval {K : Type} [Field K] (P : Price K 4 (by omega))
    {M n k : ℕ} {m : Fin 4 → ℕ} {c : (∀ s : Fin 4, Fin (m s)) → K}
    {cN : (∀ s : Fin 4, Fin ((m s) ^ n)) → K}
    (hA : (coordTensor K m c).t ≠ 0)
    (hAN_iso : MME.TensorObj.Isomorphic (kronPow (coordTensor K m c) n)
      (coordTensor K (fun s => (m s) ^ n) cN))
    (hmN2 : (m 2) ^ n = 2 ^ (n * M))
    (hck : 0 < Nat.choose (2 ^ (n * M)) k)
    (hkm_prop : 0 < k → 0 < Nat.choose (2 ^ (n * M)) (k - 1) ∧
      Real.log ((Nat.choose (2 ^ (n * M)) (k - 1) : ℝ) / (Nat.choose (2 ^ (n * M)) k : ℝ)) ≤
        -Real.log ((Nat.choose (2 ^ (n * M)) (k + 1) : ℝ) / (Nat.choose (2 ^ (n * M)) k : ℝ)))
    {W : ℝ} {N : Bool → Bool → ℝ}
    (hN : ∀ x₁ x₂ : Bool,
      P.eval (relabelObj K (place4 x₁ x₂) (coordTensor K m c)) ≤ W + (M : ℝ) * N x₁ x₂)
    (h2ne : (coordTensor K (cliffAmbDim (fun s => (m s) ^ n) 0 1 2 k)
      (cliffKernel cN 0 1 2 k (cliffP2Coeff K ((m 2) ^ n) k))).t ≠ 0)
    (hM'_pos : (0 : ℝ) < ((n * M : ℕ) : ℝ)) :
    let mN : Fin 4 → ℕ := fun s => (m s) ^ n
    let R := Fintype.card (DegSet (mN 2) k)
    let ρ := Real.log ((Nat.choose (2 ^ (n * M)) (k + 1) : ℝ) /
      (Nat.choose (2 ^ (n * M)) k : ℝ))
    let cVal := P.dist 0 1 * ρ / ((n * M : ℕ) : ℝ)
    let W' := (n : ℝ) * W + P.dist 0 1 * Real.log (R : ℝ)
    let N2 : Bool → Bool → ℝ := fun x₁ x₂ =>
      if x₁ then N true x₂ else min (N false x₂) (N true x₂ - cVal)
    ∀ x₁ x₂ : Bool,
      P.eval (relabelObj K (place4 x₁ x₂)
        (coordTensor K (cliffAmbDim mN 0 1 2 k) (cliffKernel cN 0 1 2 k (cliffP2Coeff K (mN 2) k)))) ≤
        W' + ((n * M : ℕ) : ℝ) * N2 x₁ x₂ := by
  intro mN R ρ cVal W' N2 x₁ x₂
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02_ne : (0 : Fin 4) ≠ 2 := by decide
  have h12_ne : (1 : Fin 4) ≠ 2 := by decide
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    rw [coordTensor_t_ne_zero_iff] at h2ne
    obtain ⟨idx, hidx⟩ := h2ne
    apply hidx
    unfold cliffKernel
    refine Finset.sum_eq_zero fun p _ => by rw [cliffP2Coeff_zero, mul_zero]
  obtain ⟨hckm, hlogRm_le⟩ := hkm_prop hk_pos
  let Rm := Fintype.card (DegPred (mN 2) k)
  have hR_eq : R = Nat.choose (2 ^ (n * M)) k := by
    rw [← hmN2]; exact card_degSet (mN 2) k
  have hRm_eq : Rm = Nat.choose (2 ^ (n * M)) (k - 1) := by
    rw [← hmN2]; exact card_degPred_pos hk_pos
  have hR_pos : 0 < R := hR_eq ▸ hck
  have hRm_pos : 0 < Rm := hRm_eq ▸ hckm
  cases x₁
  · simp only [N2, Bool.false_eq_true, ↓reduceIte]
    rw [mul_min_of_nonneg _ _ hM'_pos.le, add_min]
    refine le_min ?_ ?_
    · have hrest := cliffKernel_same_site_restrict_a cN h01 h02_ne h12_ne k
        (cliffP2Coeff K (mN 2) k)
      have hb := step2_eval_from_restrict P hA n R hR_pos hAN_iso false false x₂ hrest h2ne
      have hA0 := hN false x₂
      dsimp only [W']; push_cast; nlinarith
    · have hrest := cliffKernel_factored_ab_restrict_a cN h01 h02_ne h12_ne k
        (Γ := DegPred (mN 2) k) (fun r α δ => contrEntry K r δ.1 α.1)
        (fun p β δ => wedgeEntry K p β.1 δ.1)
      have hb := step2_eval_from_restrict P hA n Rm hRm_pos hAN_iso false true x₂ hrest h2ne
      have hA1 := hN true x₂
      have hlogRm : Real.log (Rm : ℝ) ≤ Real.log (R : ℝ) - ρ := by
        rw [hRm_eq, hR_eq]
        have h1 : (Nat.choose (2 ^ (n * M)) k : ℝ) ≠ 0 := by exact_mod_cast hck.ne'
        have h2 : (Nat.choose (2 ^ (n * M)) (k - 1) : ℝ) ≠ 0 := by exact_mod_cast hckm.ne'
        rw [Real.log_div h2 h1] at hlogRm_le
        dsimp only [ρ]; linarith
      have hMc : ((n * M : ℕ) : ℝ) * cVal = P.dist 0 1 * ρ := by
        dsimp only [cVal]; field_simp [hM'_pos.ne']
      have hmul_d : P.dist 0 1 * Real.log (Rm : ℝ) ≤ P.dist 0 1 * (Real.log (R : ℝ) - ρ) :=
        mul_le_mul_of_nonneg_left hlogRm (price_dist_nonneg P 0 1)
      change P.eval (relabelObj K (place4 false x₂)
        (coordTensor K (cliffAmbDim mN 0 1 2 k) (cliffKernel cN 0 1 2 k (cliffP2Coeff K (mN 2) k)))) ≤ _ at hb
      dsimp only [W'] at hb ⊢; push_cast at hMc ⊢; nlinarith
  · have hrest := cliffKernel_same_site_restrict_b cN h01 h02_ne h12_ne k
      (cliffP2Coeff K (mN 2) k)
    have hb := step2_eval_from_restrict P hA n R hR_pos hAN_iso true true x₂ hrest h2ne
    have hA1 := hN true x₂
    simp only [N2, ↓reduceIte, W']; push_cast; nlinarith

/-- Chooses degree `k < 2^(n*M)` so `cVal = dab * ρ / (n * M)` stays in `[-dab log 2, dab log 2]`
and approximates `(Δ0 + Δ1) / 2` within `2 dab log 2 / n`. -/
private lemma step2_choose_split {n M : ℕ} (hn : 2 ≤ n) (hM : 1 ≤ M)
    {dab Δ0 Δ1 : ℝ} (hdpos : 0 < dab)
    (hΔ0 : -(dab * Real.log 2) ≤ Δ0 ∧ Δ0 ≤ dab * Real.log 2)
    (hΔ1 : -(dab * Real.log 2) ≤ Δ1 ∧ Δ1 ≤ dab * Real.log 2) :
    let M' := n * M
    let Q := 2 ^ M'
    ∃ k : ℕ, k < Q ∧ 0 < Nat.choose Q k ∧ 0 < Nat.choose Q (k + 1) ∧
      (let ρ := Real.log ((Nat.choose Q (k + 1) : ℝ) / (Nat.choose Q k : ℝ));
       let cVal := dab * ρ / (M' : ℝ);
       -(dab * Real.log 2) ≤ cVal ∧ cVal ≤ dab * Real.log 2 ∧
       |cVal - (Δ0 + Δ1) / 2| ≤ 2 * dab * Real.log 2 / (n : ℝ) ∧
       (0 < k → 0 < Nat.choose Q (k - 1) ∧
         Real.log ((Nat.choose Q (k - 1) : ℝ) / (Nat.choose Q k : ℝ)) ≤ -ρ)) := by
  intro M' Q
  have hM'1 : 1 ≤ M' := Nat.mul_le_mul (show 1 ≤ n by omega) hM
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hQ2 : 2 ≤ Q := by
    have : 2 ^ 1 ≤ 2 ^ M' := Nat.pow_le_pow_right (by omega) hM'1
    simpa [Q] using this
  let u_avg := (Δ0 + Δ1) / 2
  have hu_lo : -(dab * Real.log 2) ≤ u_avg := by dsimp only [u_avg]; linarith
  have hu_hi : u_avg ≤ dab * Real.log 2 := by dsimp only [u_avg]; linarith
  have hlogQ : Real.log (Q : ℝ) = (M' : ℝ) * Real.log 2 := by
    dsimp only [Q]; rw [Nat.cast_pow, Real.log_pow]; norm_num
  let u := (M' : ℝ) / dab * u_avg
  have hu_bounds : -Real.log (Q : ℝ) ≤ u ∧ u ≤ Real.log (Q : ℝ) := by
    rw [hlogQ]
    have h1 := mul_le_mul_of_nonneg_left hu_lo (div_nonneg hM'_pos.le hdpos.le)
    have h2 := mul_le_mul_of_nonneg_left hu_hi (div_nonneg hM'_pos.le hdpos.le)
    have hsimp : (M' : ℝ) / dab * (dab * Real.log 2) = (M' : ℝ) * Real.log 2 := by
      field_simp [hdpos.ne']
    have hsimp' : (M' : ℝ) / dab * -(dab * Real.log 2) = -((M' : ℝ) * Real.log 2) := by
      field_simp [hdpos.ne']
    exact ⟨by linarith, by linarith⟩
  obtain ⟨k, hk_lt, hck, hck1, hu_le, hρ_le, hρ_lo, hρ_hi, hkm_prop⟩ :=
    exists_binom_ratio hQ2 hu_bounds.1 hu_bounds.2
  refine ⟨k, hk_lt, hck, hck1, ?_, ?_, ?_, hkm_prop⟩
  · rw [hlogQ] at hρ_lo
    rw [le_div_iff₀ hM'_pos]
    have := mul_le_mul_of_nonneg_left hρ_lo hdpos.le
    linarith
  · rw [hlogQ] at hρ_hi
    rw [div_le_iff₀ hM'_pos]
    have := mul_le_mul_of_nonneg_left hρ_hi hdpos.le
    linarith
  · set ρ := Real.log ((Nat.choose Q (k + 1) : ℝ) / (Nat.choose Q k : ℝ))
    have hcsub : dab * ρ / (M' : ℝ) - u_avg = dab / (M' : ℝ) * (ρ - u) := by
      dsimp only [u]; field_simp [hdpos.ne', hM'_pos.ne']
    rw [hcsub, abs_mul, abs_of_nonneg (div_nonneg hdpos.le hM'_pos.le),
      abs_of_nonneg (by linarith : 0 ≤ ρ - u)]
    have h1 : dab / (M' : ℝ) * (ρ - u) ≤ dab / (M' : ℝ) * (2 * Real.log 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hdpos.le hM'_pos.le)
    have h2 : (n : ℝ) ≤ (M' : ℝ) := by
      have : n ≤ n * M := Nat.le_mul_of_pos_right n (by omega)
      exact_mod_cast this
    have h3 : dab / (M' : ℝ) ≤ dab / (n : ℝ) :=
      div_le_div_of_nonneg_left hdpos.le hn_pos h2
    have h4 : dab / (M' : ℝ) * (2 * Real.log 2) ≤ dab / (n : ℝ) * (2 * Real.log 2) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    linarith [show dab / (n : ℝ) * (2 * Real.log 2) = 2 * dab * Real.log 2 / (n : ℝ) by ring]

/-- Binary-tree oscillation halving induction for Step 2 (depth `r`, power `n ≥ 2`). -/
private lemma step2_tree_bound {K : Type} [Field K] (P : Price K 4 (by omega))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hdpos : 0 < P.dist 0 1)
    (h02 : P.dist 0 2 = t * P.dist 0 1) (h21 : P.dist 2 1 = (1 - t) * P.dist 0 1)
    (h03 : P.dist 0 3 = t * P.dist 0 1) (h31 : P.dist 3 1 = (1 - t) * P.dist 0 1)
    (n : ℕ) (hn : 2 ≤ n) :
    ∀ r : ℕ,
    ∀ (M : ℕ), 1 ≤ M →
    ∀ (m : Fin 4 → ℕ) (c : (∀ s : Fin 4, Fin (m s)) → K),
      m 2 = 2 ^ M →
      (coordTensor K m c).t ≠ 0 →
    ∀ (W : ℝ) (N : Bool → Bool → ℝ),
      (∀ x₁ x₂ : Bool,
        P.eval (relabelObj K (place4 x₁ x₂) (coordTensor K m c)) ≤ W + (M : ℝ) * N x₁ x₂) →
      (∀ x₂ : Bool,
        -(P.dist 0 1 * Real.log 2) ≤ N true x₂ - N false x₂ ∧
        N true x₂ - N false x₂ ≤ P.dist 0 1 * Real.log 2) →
      N false false ≤ 0 →
      N true true ≤ 0 →
      P.eval (coordTensor K m c) ≤
        W + (M : ℝ) * (
          (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ r *
            |(N true false - N false false) - (N true true - N false true)| +
            (1 - (1 / 2 : ℝ) ^ r) * (4 * P.dist 0 1 * Real.log 2 / (n : ℝ))) +
          (r : ℝ) * (P.scale * Real.log 2 / (n : ℝ))) := by
  set dab := P.dist 0 1 with hdab_def
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_nn : 0 ≤ Real.log 2 := hlog2_pos.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  intro r
  induction r with
  | zero =>
    intro M _ m c _ hA W N hN _ hN00 hN11
    have hleaf := step2_leaf_bound P t ht0 ht1 h02 h21 h03 h31
      (coordTensor K m c) hA M W N hN hN00 hN11
    simpa using hleaf
  | succ r ih =>
    intro M hM m c hm2 hA W N hN hΔ hN00 hN11
    let A := coordTensor K m c
    let M' := n * M
    have hM'1 : 1 ≤ M' := Nat.mul_le_mul (show 1 ≤ n by omega) hM
    have hM'_pos : (0 : ℝ) < (M' : ℝ) := by positivity
    let Q := 2 ^ M'
    obtain ⟨cN, hAN_iso⟩ := coordTensor_kronPow_iso c n
    let mN : Fin 4 → ℕ := fun s => (m s) ^ n
    let AN := coordTensor K mN cN
    have hAN_ne : AN.t ≠ 0 := (t_ne_zero_of_iso hAN_iso).mp (kronPow_t_ne_zero hA n)
    have hmN2 : mN 2 = Q := by
      change (m 2) ^ n = 2 ^ (n * M)
      rw [hm2, ← pow_mul, mul_comm]
    let Δ0 := N true false - N false false
    let Δ1 := N true true - N false true
    obtain ⟨k, _, hck, hck1, hcVal_lo, hcVal_hi, hcVal_approx, hkm_prop⟩ :=
      step2_choose_split hn hM hdpos (hΔ false) (hΔ true)
    set ρ : ℝ := Real.log ((Nat.choose Q (k + 1) : ℝ) / (Nat.choose Q k : ℝ))
    let cVal := dab * ρ / (M' : ℝ)
    have hcVal_bounds : -(dab * Real.log 2) ≤ cVal ∧ cVal ≤ dab * Real.log 2 :=
      ⟨hcVal_lo, hcVal_hi⟩
    let R := Fintype.card (DegSet (mN 2) k)
    have hR_eq : R = Nat.choose Q k := by rw [← hmN2]; exact card_degSet (mN 2) k
    have hR_pos : 0 < R := hR_eq ▸ hck
    have h01 : (0 : Fin 4) ≠ 1 := by decide
    have h02_ne : (0 : Fin 4) ≠ 2 := by decide
    have h12_ne : (1 : Fin 4) ≠ 2 := by decide
    let cL := cliffLhs cN (0 : Fin 4) 1 2 k
    let c1 := cliffKernel cN (0 : Fin 4) 1 2 k (cliffP1Coeff K (mN 2) k)
    let c2 := cliffKernel cN (0 : Fin 4) 1 2 k (cliffP2Coeff K (mN 2) k)
    have hL_add : coordVec (cliffAmbDim mN 0 1 2 k) cL =
        coordVec (cliffAmbDim mN 0 1 2 k) c1 + coordVec (cliffAmbDim mN 0 1 2 k) c2 := by
      rw [← coordVec_add]; congr 1; funext idx; exact cliffLhs_eq_add cN 0 1 2 k idx
    have hL_iso : MME.TensorObj.Isomorphic (coordTensor K (cliffAmbDim mN 0 1 2 k) cL)
        (MME.TensorObj.kron AN (edgeObj K 4 0 1 R)) :=
      cliffLhs_iso_kron_edge cN h01 k
    have hL_ne : (coordTensor K (cliffAmbDim mN 0 1 2 k) cL).t ≠ 0 :=
      (t_ne_zero_of_iso hL_iso).mpr (kron_t_ne_zero hAN_ne (edgeObj_t_ne_zero 0 1 hR_pos))
    have hAmb2 : cliffAmbDim mN 0 1 2 k 2 = 2 ^ M' := by
      simp only [cliffAmbDim, h02_ne.symm, h12_ne.symm, or_self, ↓reduceIte]; exact hmN2
    let W' := (n : ℝ) * W + dab * Real.log (R : ℝ)
    set ω := |Δ0 - Δ1|
    set B := W' + (M' : ℝ) * (
      (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (r + 1) * ω +
        (1 - (1 / 2 : ℝ) ^ (r + 1)) * (4 * dab * Real.log 2 / (n : ℝ))) +
      (r : ℝ) * (P.scale * Real.log 2 / (n : ℝ)))
    have hosc_step : ∀ ω' : ℝ, ω' ≤ (1 / 2 : ℝ) * ω + 2 * dab * Real.log 2 / (n : ℝ) →
        (1 / 2 : ℝ) ^ r * ω' + (1 - (1 / 2 : ℝ) ^ r) * (4 * dab * Real.log 2 / (n : ℝ)) ≤
        (1 / 2 : ℝ) ^ (r + 1) * ω + (1 - (1 / 2 : ℝ) ^ (r + 1)) * (4 * dab * Real.log 2 / (n : ℝ)) := by
      intro ω' hω'
      have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
      have hmul := mul_le_mul_of_nonneg_left hω' hpow
      have halg : (1 / 2 : ℝ) ^ r * ((1 / 2 : ℝ) * ω + 2 * dab * Real.log 2 / (n : ℝ)) +
          (1 - (1 / 2 : ℝ) ^ r) * (4 * dab * Real.log 2 / (n : ℝ)) =
          (1 / 2 : ℝ) ^ (r + 1) * ω +
          (1 - (1 / 2 : ℝ) ^ (r + 1)) * (4 * dab * Real.log 2 / (n : ℝ)) := by
        rw [pow_succ']; ring
      linarith
    have hmin_sub : ∀ a b c : ℝ, min a (b + c) - b = min (a - b) c := fun a b c => by
      rcases le_total a (b + c) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]
      · rw [min_eq_right h, min_eq_right (by linarith)]; ring
    have hsub_min : ∀ a b c : ℝ, a - min b (a - c) = max (a - b) c := fun a b c => by
      rcases le_total b (a - c) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]
      · rw [min_eq_right h, max_eq_right (by linarith)]; ring
    have hP1 : (coordTensor K (cliffAmbDim mN 0 1 2 k) c1).t ≠ 0 →
        P.eval (coordTensor K (cliffAmbDim mN 0 1 2 k) c1) ≤ B := by
      intro h1ne
      let N1 : Bool → Bool → ℝ := fun x₁ x₂ =>
        if x₁ then min (N true x₂) (N false x₂ + cVal) else N false x₂
      have hN1_eval := step2_branch1_eval P hA hAN_iso hmN2 hck hck1 hN h1ne hM'_pos
      have hN1_Δ : ∀ x₂ : Bool,
          -(dab * Real.log 2) ≤ N1 true x₂ - N1 false x₂ ∧
          N1 true x₂ - N1 false x₂ ≤ dab * Real.log 2 := by
        intro x₂
        have heq : N1 true x₂ - N1 false x₂ = min (N true x₂ - N false x₂) cVal := by
          simp only [N1, ↓reduceIte, Bool.false_eq_true]; exact hmin_sub _ _ _
        rw [heq]
        exact ⟨le_min (hΔ x₂).1 hcVal_bounds.1, min_le_of_left_le (hΔ x₂).2⟩
      have hIH1 := ih M' hM'1 (cliffAmbDim mN 0 1 2 k) c1 hAmb2 h1ne W' N1
        hN1_eval hN1_Δ hN00 (min_le_of_left_le hN11)
      have hω1 : |(N1 true false - N1 false false) - (N1 true true - N1 false true)| ≤
          (1 / 2 : ℝ) * ω + 2 * dab * Real.log 2 / (n : ℝ) := by
        have h0 : N1 true false - N1 false false = min Δ0 cVal := by
          simp only [N1, Δ0, ↓reduceIte, Bool.false_eq_true]; exact hmin_sub _ _ _
        have h1 : N1 true true - N1 false true = min Δ1 cVal := by
          simp only [N1, Δ1, ↓reduceIte, Bool.false_eq_true]; exact hmin_sub _ _ _
        rw [h0, h1]
        exact (osc_min_le Δ0 Δ1 cVal).trans (by linarith [hcVal_approx])
      have hst := hosc_step _ hω1
      have h14 := mul_le_mul_of_nonneg_left hst (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hM'mul := mul_le_mul_of_nonneg_left
        (add_le_add_right h14 ((r : ℝ) * (P.scale * Real.log 2 / (n : ℝ)))) hM'_pos.le
      dsimp only [B]; linarith
    have hP2 : (coordTensor K (cliffAmbDim mN 0 1 2 k) c2).t ≠ 0 →
        P.eval (coordTensor K (cliffAmbDim mN 0 1 2 k) c2) ≤ B := by
      intro h2ne
      let N2 : Bool → Bool → ℝ := fun x₁ x₂ =>
        if x₁ then N true x₂ else min (N false x₂) (N true x₂ - cVal)
      have hN2_eval := step2_branch2_eval P hA hAN_iso hmN2 hck hkm_prop hN h2ne hM'_pos
      have hN2_Δ : ∀ x₂ : Bool,
          -(dab * Real.log 2) ≤ N2 true x₂ - N2 false x₂ ∧
          N2 true x₂ - N2 false x₂ ≤ dab * Real.log 2 := by
        intro x₂
        have heq : N2 true x₂ - N2 false x₂ = max (N true x₂ - N false x₂) cVal := by
          simp only [N2, ↓reduceIte, Bool.false_eq_true]; exact hsub_min _ _ _
        rw [heq]
        exact ⟨le_max_of_le_left (hΔ x₂).1, max_le (hΔ x₂).2 hcVal_bounds.2⟩
      have hIH2 := ih M' hM'1 (cliffAmbDim mN 0 1 2 k) c2 hAmb2 h2ne W' N2
        hN2_eval hN2_Δ (min_le_of_left_le hN00) hN11
      have hω2 : |(N2 true false - N2 false false) - (N2 true true - N2 false true)| ≤
          (1 / 2 : ℝ) * ω + 2 * dab * Real.log 2 / (n : ℝ) := by
        have h0 : N2 true false - N2 false false = max Δ0 cVal := by
          simp only [N2, Δ0, ↓reduceIte, Bool.false_eq_true]; exact hsub_min _ _ _
        have h1 : N2 true true - N2 false true = max Δ1 cVal := by
          simp only [N2, Δ1, ↓reduceIte, Bool.false_eq_true]; exact hsub_min _ _ _
        rw [h0, h1]
        exact (osc_max_le Δ0 Δ1 cVal).trans (by linarith [hcVal_approx])
      have hst := hosc_step _ hω2
      have h14 := mul_le_mul_of_nonneg_left hst (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hM'mul := mul_le_mul_of_nonneg_left
        (add_le_add_right h14 ((r : ℝ) * (P.scale * Real.log 2 / (n : ℝ)))) hM'_pos.le
      dsimp only [B]; linarith
    let f2 : Fin 2 → PiTensorProduct K (finSpace K (cliffAmbDim mN 0 1 2 k)) :=
      fun j => if j = 0 then coordVec (cliffAmbDim mN 0 1 2 k) c1
               else coordVec (cliffAmbDim mN 0 1 2 k) c2
    have hf0 : f2 0 = coordVec (cliffAmbDim mN 0 1 2 k) c1 := rfl
    have hf1 : f2 1 = coordVec (cliffAmbDim mN 0 1 2 k) c2 := rfl
    have hsum_eq : (∑ j : Fin 2, f2 j) = coordVec (cliffAmbDim mN 0 1 2 k) cL := by
      rw [Fin.sum_univ_two, hf0, hf1]; exact hL_add.symm
    have hsum_ne : (∑ j : Fin 2, f2 j) ≠ 0 := by rw [hsum_eq]; exact hL_ne
    have hsb := price_sum_bound P (cliffAmbDim mN 0 1 2 k) (by omega : 0 < 2) f2 B hsum_ne (by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        rw [hf0] at hj ⊢
        rw [← coordTensor_eq_mkFinObj]
        exact hP1 (by rw [coordTensor_eq_mkFinObj]; exact hj)
      · have hj1 : j = 1 := by omega
        subst hj1
        rw [hf1] at hj ⊢
        rw [← coordTensor_eq_mkFinObj]
        exact hP2 (by rw [coordTensor_eq_mkFinObj]; exact hj))
    have hLHS_eval : P.eval (mkFinObj K (cliffAmbDim mN 0 1 2 k) (∑ j : Fin 2, f2 j)) =
        (n : ℝ) * P.eval A + dab * Real.log (R : ℝ) := by
      rw [hsum_eq, ← coordTensor_eq_mkFinObj,
        price_eval_congr_iso P hL_iso hL_ne,
        price_eval_kron P hAN_ne (edgeObj_t_ne_zero 0 1 hR_pos),
        price_eval_congr_iso P hAN_iso.symm hAN_ne,
        price_eval_kronPow P n hA, price_eval_edgeObj P 0 1 hR_pos]
    rw [hLHS_eval, Nat.cast_ofNat] at hsb
    have hscale_M : P.scale * Real.log 2 ≤ (M : ℝ) * (P.scale * Real.log 2) := by
      have h1M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hnn : 0 ≤ P.scale * Real.log 2 := mul_nonneg (price_scale_nonneg P) hlog2_nn
      simpa [one_mul] using mul_le_mul_of_nonneg_right h1M hnn
    have hdiv : (n : ℝ) * P.eval A ≤ (n : ℝ) * (W + (M : ℝ) * (
        (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (r + 1) * ω +
          (1 - (1 / 2 : ℝ) ^ (r + 1)) * (4 * dab * Real.log 2 / (n : ℝ))) +
        ((r + 1 : ℕ) : ℝ) * (P.scale * Real.log 2 / (n : ℝ)))) := by
      dsimp only [B, W', M'] at hsb
      have h_rhs : (n : ℝ) * W + (n : ℝ) * (M : ℝ) * (
          (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (r + 1) * ω +
            (1 - (1 / 2 : ℝ) ^ (r + 1)) * (4 * dab * Real.log 2 / (n : ℝ))) +
          (r : ℝ) * (P.scale * Real.log 2 / (n : ℝ))) + (M : ℝ) * (P.scale * Real.log 2) =
        (n : ℝ) * (W + (M : ℝ) * (
          (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (r + 1) * ω +
            (1 - (1 / 2 : ℝ) ^ (r + 1)) * (4 * dab * Real.log 2 / (n : ℝ))) +
          ((r + 1 : ℕ) : ℝ) * (P.scale * Real.log 2 / (n : ℝ)))) := by
        have h1 : P.scale * Real.log 2 = (n : ℝ) * (P.scale * Real.log 2 / (n : ℝ)) :=
          (mul_div_cancel₀ _ hn_pos.ne').symm
        push_cast
        linear_combination (M : ℝ) * h1
      push_cast at hsb
      linarith
    exact le_of_mul_le_mul_left hdiv hn_pos

/-- Segment uniqueness on `Fin 4` when `P.dist 0 1 > 0`. -/
private lemma segment_unique_fin4 {K : Type} [Field K] (P : Price K 4 (by omega))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hdpos : 0 < P.dist 0 1)
    (h02 : P.dist 0 2 = t * P.dist 0 1) (h21 : P.dist 2 1 = (1 - t) * P.dist 0 1)
    (h03 : P.dist 0 3 = t * P.dist 0 1) (h31 : P.dist 3 1 = (1 - t) * P.dist 0 1) :
    P.dist 2 3 = 0 := by
  set dab := P.dist 0 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let m0 : Fin 4 → ℕ := fun s => if s = 2 ∨ s = 3 then 2 else 1
  let c0 : (∀ s : Fin 4, Fin (m0 s)) → K := fun idx => if (idx 2).1 = (idx 3).1 then 1 else 0
  have hE23_iso : MME.TensorObj.Isomorphic (edgeObj K 4 2 3 2) (coordTensor K m0 c0) :=
    edgeObj_eq_coordTensor_iso (by decide : (2 : Fin 4) ≠ 3) 2
  have hA0_ne : (coordTensor K m0 c0).t ≠ 0 :=
    (t_ne_zero_of_iso hE23_iso).mp (edgeObj_t_ne_zero 2 3 (by omega))
  let N0 : Bool → Bool → ℝ := fun x₁ x₂ => if x₁ = x₂ then 0 else dab * Real.log 2
  have hN0_eval : ∀ x₁ x₂ : Bool,
      P.eval (relabelObj K (place4 x₁ x₂) (coordTensor K m0 c0)) ≤ 0 + (1 : ℕ) * N0 x₁ x₂ := by
    intro x₁ x₂
    have hiso1 : MME.TensorObj.Isomorphic
        (relabelObj K (place4 x₁ x₂) (coordTensor K m0 c0))
        (relabelObj K (place4 x₁ x₂) (edgeObj K 4 2 3 2)) :=
      relabel_iso_compat (place4 x₁ x₂) hE23_iso.symm
    have hne1 : (relabelObj K (place4 x₁ x₂) (coordTensor K m0 c0)).t ≠ 0 :=
      (relabelObj_t_ne_zero_iff _ _).mpr hA0_ne
    rw [price_eval_congr_iso P hiso1 hne1]
    have hne2 : (relabelObj K (place4 x₁ x₂) (edgeObj K 4 2 3 2)).t ≠ 0 :=
      (relabelObj_t_ne_zero_iff _ _).mpr (edgeObj_t_ne_zero 2 3 (by omega))
    cases x₁ <;> cases x₂
    · have heq : place4 false false 2 = place4 false false 3 := rfl
      rw [price_eval_congr_iso P (relabelObj_edgeObj_iso_eq _ heq (by omega)) hne2,
        price_eval_oneObj]; simp [N0]
    · have hne : place4 false true 2 ≠ place4 false true 3 := by decide
      rw [price_eval_congr_iso P (relabelObj_edgeObj_iso_ne _ hne 2) hne2,
        price_eval_edgeObj P _ _ (by omega)]
      have h01' : P.dist (place4 false true 2) (place4 false true 3) = dab := rfl
      rw [h01']; simp [N0]
    · have hne : place4 true false 2 ≠ place4 true false 3 := by decide
      rw [price_eval_congr_iso P (relabelObj_edgeObj_iso_ne _ hne 2) hne2,
        price_eval_edgeObj P _ _ (by omega)]
      have h10' : P.dist (place4 true false 2) (place4 true false 3) = dab := price_dist_symm P 1 0
      rw [h10']; simp [N0]
    · have heq : place4 true true 2 = place4 true true 3 := rfl
      rw [price_eval_congr_iso P (relabelObj_edgeObj_iso_eq _ heq (by omega)) hne2,
        price_eval_oneObj]; simp [N0]
  have hN0_Δ : ∀ x₂ : Bool,
      -(dab * Real.log 2) ≤ N0 true x₂ - N0 false x₂ ∧
      N0 true x₂ - N0 false x₂ ≤ dab * Real.log 2 := by
    intro x₂; cases x₂ <;> simp [N0] <;> positivity
  have hEval_eq : P.eval (coordTensor K m0 c0) = P.dist 2 3 * Real.log 2 := by
    rw [price_eval_congr_iso P hE23_iso.symm hA0_ne, price_eval_edgeObj P 2 3 (by omega),
      Nat.cast_ofNat]
  have hω0 : |(N0 true false - N0 false false) - (N0 true true - N0 false true)| =
      2 * (dab * Real.log 2) := by
    have : (N0 true false - N0 false false) - (N0 true true - N0 false true) =
        2 * (dab * Real.log 2) := by simp [N0]; ring
    rw [this, abs_of_nonneg (by positivity)]
  -- For every fixed tree depth `r : ℕ`, let `n → ∞`!
  have hdepth : ∀ r : ℕ, P.dist 2 3 * Real.log 2 ≤ (1 / 2 : ℝ) ^ (r + 1) * (dab * Real.log 2) := by
    intro r
    by_contra hlt
    push Not at hlt
    set gap := P.dist 2 3 * Real.log 2 - (1 / 2 : ℝ) ^ (r + 1) * (dab * Real.log 2)
    have hgap : 0 < gap := by linarith
    set C := dab * Real.log 2 + (r : ℝ) * (P.scale * Real.log 2)
    obtain ⟨n, hnbig⟩ := exists_nat_gt (max 2 (C / gap))
    have hn2 : 2 ≤ n := by
      have : (2 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hnbig
      exact_mod_cast le_of_lt this
    have hnC : C / gap < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hnbig
    have htree := step2_tree_bound P t ht0 ht1 hdpos h02 h21 h03 h31 n hn2 r 1 (le_refl 1)
      m0 c0 rfl hA0_ne 0 N0 hN0_eval hN0_Δ (by simp [N0]) (by simp [N0])
    rw [hEval_eq, hω0] at htree
    have h1m : 1 - (1 / 2 : ℝ) ^ r ≤ 1 := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
      linarith
    have hterm : (1 / 4 : ℝ) * ((1 - (1 / 2 : ℝ) ^ r) * (4 * dab * Real.log 2 / (n : ℝ))) ≤
        dab * Real.log 2 / (n : ℝ) := by
      have hnn : 0 ≤ 4 * dab * Real.log 2 / (n : ℝ) := by positivity
      have hle := mul_le_mul_of_nonneg_right h1m hnn
      have h4 : (1 / 4 : ℝ) * (1 * (4 * dab * Real.log 2 / (n : ℝ))) =
          dab * Real.log 2 / (n : ℝ) := by ring
      linarith
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hbound : P.dist 2 3 * Real.log 2 ≤
        (1 / 2 : ℝ) ^ (r + 1) * (dab * Real.log 2) + C / (n : ℝ) := by
      rw [pow_succ']
      dsimp only [C]
      have h1 : (dab * Real.log 2 + (r : ℝ) * (P.scale * Real.log 2)) / (n : ℝ) =
          dab * Real.log 2 / (n : ℝ) + (r : ℝ) * (P.scale * Real.log 2 / (n : ℝ)) := by ring
      rw [h1]
      norm_num at htree
      linarith
    have hCn : C / (n : ℝ) < gap := (div_lt_iff₀ hnpos).mpr (by
      have := (div_lt_iff₀ hgap).mp hnC; linarith)
    linarith
  -- Send `r → ∞`!
  have hle0 : P.dist 2 3 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (div_pos hpos hdpos) (by norm_num : (1 / 2 : ℝ) < 1)
    have hr1 : (1 / 2 : ℝ) ^ (r + 1) < P.dist 2 3 / dab := by
      calc (1 / 2 : ℝ) ^ (r + 1) ≤ (1 / 2 : ℝ) ^ r := by
            rw [pow_succ']; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r]
        _ < P.dist 2 3 / dab := hr
    have hlt := (lt_div_iff₀ hdpos).mp hr1
    have hmul := mul_lt_mul_of_pos_right hlt hlog2_pos
    linarith [hdepth r]
  exact le_antisymm hle0 (price_dist_nonneg P 2 3)

/-- **Part (0) — Unique segment points:** any two sites `z, z'` at the same fraction `t ∈ [0, 1]`
along `[a, b]` satisfy `P.dist z z' = 0`. -/
private lemma segment_unique {K : Type} [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd)
    (a b z z' : Fin d) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (haz : P.dist a z = t * P.dist a b) (hzb : P.dist z b = (1 - t) * P.dist a b)
    (haz' : P.dist a z' = t * P.dist a b) (hz'b : P.dist z' b = (1 - t) * P.dist a b) :
    P.dist z z' = 0 := by
  by_cases hd0 : P.dist a b = 0
  · have h1 : P.dist z a = 0 := by rw [price_dist_symm, haz, hd0, mul_zero]
    have h2 : P.dist a z' = 0 := by rw [haz', hd0, mul_zero]
    have htri := price_dist_tri P z a z'
    exact le_antisymm (by linarith) (price_dist_nonneg P z z')
  have hdpos : 0 < P.dist a b := lt_of_le_of_ne (price_dist_nonneg P a b) (Ne.symm hd0)
  let f : Fin 4 → Fin d := ![a, b, z, z']
  obtain ⟨P4, _, hP4⟩ := price_basics.2.2.2.1 K hd (by omega : 1 < 4) f P
  have hdist : ∀ i j : Fin 4, P4.dist i j = P.dist (f i) (f j) :=
    fun i j => price_pullback_dist f P P4 hP4 i j
  have h01 : 0 < P4.dist 0 1 := by rw [hdist]; exact hdpos
  have h02 : P4.dist 0 2 = t * P4.dist 0 1 := by simp only [hdist, f]; exact haz
  have h21 : P4.dist 2 1 = (1 - t) * P4.dist 0 1 := by simp only [hdist, f]; exact hzb
  have h03 : P4.dist 0 3 = t * P4.dist 0 1 := by simp only [hdist, f]; exact haz'
  have h31 : P4.dist 3 1 = (1 - t) * P4.dist 0 1 := by simp only [hdist, f]; exact hz'b
  have h23 := segment_unique_fin4 P4 t ht0 ht1 h01 h02 h21 h03 h31
  simpa [hdist, f] using h23

/-! ## Section 4: Step 3 — Persistence (Part 1), coupled convexity (Part 2a), Busemann (Part 2b) -/

private lemma price_extends_dist {K : Type} [Field K] {d m : ℕ} {hd : 1 < d}
    {P : Price K d hd} {Q : Price K (d + m) (by omega)} (hExt : P.Extends Q)
    (i j : Fin d) : Q.dist (Fin.castAdd m i) (Fin.castAdd m j) = P.dist i j :=
  (price_pullback_dist (Fin.castAdd m) Q P (fun X hX => (hExt X hX).symm) i j).symm

/-- **Part (1) — Segment-point persistence.** -/
private lemma segment_persistence {K : Type} [Field K] {d k : ℕ} (hd : 1 < d)
    (w : Fin k → ℝ) (H₀ : Price K (d + 1) (by omega))
    (H_e : Fin k → Price K (d + 1) (by omega))
    (hw : ∀ e : Fin k, 0 ≤ w e)
    (hdom : ∀ X : MME.TensorObj K d, X.t ≠ 0 →
      H₀.eval (relabelObj K (Fin.castAdd 1) X) ≤
        ∑ e : Fin k, w e * (H_e e).eval (relabelObj K (Fin.castAdd 1) X))
    (hseg : ∃ a b : Fin d,
      let a' : Fin (d + 1) := Fin.castAdd 1 a
      let b' : Fin (d + 1) := Fin.castAdd 1 b
      let y : Fin (d + 1) := Fin.last d
      H₀.dist a' y + H₀.dist y b' = H₀.dist a' b' ∧
      (∑ e : Fin k, w e * (H_e e).dist a' y) ≤ H₀.dist a' y ∧
      (∑ e : Fin k, w e * (H_e e).dist y b') ≤ H₀.dist y b') :
    ∀ T : MME.TensorObj K (d + 1), T.t ≠ 0 →
      H₀.eval T ≤ ∑ e : Fin k, w e * (H_e e).eval T := by
  obtain ⟨a, b, hcol, hda, hdb⟩ := hseg
  let a' : Fin (d + 1) := Fin.castAdd 1 a
  let b' : Fin (d + 1) := Fin.castAdd 1 b
  let y : Fin (d + 1) := Fin.last d
  -- Step 1: Restrict `H₀` to the first `d` sites via `price_basics (2)`.
  obtain ⟨P, _, hP_ext⟩ := price_basics.2.2.2.1 K (by omega : 1 < d + 1) hd (Fin.castAdd 1) H₀
  have hP_dom : ∀ X : MME.TensorObj K d, X.t ≠ 0 →
      P.eval X ≤ ∑ e : Fin k, w e * (H_e e).eval (relabelObj K (Fin.castAdd 1) X) :=
    fun X hX => by rw [hP_ext X hX]; exact hdom X hX
  -- Step 2: Obtain dominated extension `H_hat` of `P` via `price_extension_amalgamation (1b)`.
  obtain ⟨H_hat, _, hP_Hhat, hHhat_le⟩ :=
    price_extension_amalgamation.2.2.1 K hd P w H_e hw hP_dom
  -- Step 3: Amalgamate `H₀` and `H_hat` over `P` via `price_extension_amalgamation (2)`.
  let f2 : Fin (d + 1) → Fin (d + 1 + 1) :=
    Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd 1 i)) (fun j => Fin.natAdd (d + 1) j)
  have hP_ext' : P.Extends H₀ := fun X hX => (hP_ext X hX).symm
  obtain ⟨Q, _, hH0_Q, hQ_le⟩ :=
    price_extension_amalgamation.2.2.2 K hd P H₀ H_hat hP_ext' hP_Hhat
  -- Step 4: Compare distances in `Q` at `y0 = castAdd 1 y` and `y' = f2 y`.
  let aQ : Fin (d + 1 + 1) := Fin.castAdd 1 a'
  let bQ : Fin (d + 1 + 1) := Fin.castAdd 1 b'
  let y0 : Fin (d + 1 + 1) := Fin.castAdd 1 y
  let y' : Fin (d + 1 + 1) := Fin.natAdd (d + 1) 0
  have hf2_cast : ∀ i : Fin d, f2 (Fin.castAdd 1 i) = Fin.castAdd 1 (Fin.castAdd 1 i) := by
    intro i; simp [f2]
  have hf2_last : f2 y = y' := by
    have hy : y = Fin.natAdd d 0 := Fin.ext (by simp [y])
    rw [hy]; simp [f2, y']
  have hQ_dist_le : ∀ u v : Fin (d + 1), Q.dist (f2 u) (f2 v) ≤ H_hat.dist u v := by
    intro u v
    by_cases huv : f2 u = f2 v
    · rw [huv, price_dist_self]; exact price_dist_nonneg H_hat u v
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 := hQ_le (edgeObj K (d + 1) u v 2) (edgeObj_t_ne_zero u v (by omega))
    have hne : (relabelObj K f2 (edgeObj K (d + 1) u v 2)).t ≠ 0 :=
      (relabelObj_t_ne_zero_iff f2 _).mpr (edgeObj_t_ne_zero u v (by omega))
    rw [price_eval_congr_iso Q (relabelObj_edgeObj_iso_ne f2 huv 2) hne,
      price_eval_edgeObj Q (f2 u) (f2 v) (by omega),
      price_eval_edgeObj H_hat u v (by omega)] at h1
    exact le_of_mul_le_mul_right h1 hlog2
  have hHhat_dist_le : ∀ u v : Fin (d + 1),
      H_hat.dist u v ≤ ∑ e : Fin k, w e * (H_e e).dist u v := by
    intro u v
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 := hHhat_le (edgeObj K (d + 1) u v 2) (edgeObj_t_ne_zero u v (by omega))
    rw [price_eval_edgeObj H_hat u v (by omega), Nat.cast_ofNat] at h1
    have h2 : (∑ e : Fin k, w e * (H_e e).eval (edgeObj K (d + 1) u v 2)) =
        (∑ e : Fin k, w e * (H_e e).dist u v) * Real.log 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [price_eval_edgeObj (H_e e) u v (by omega), Nat.cast_ofNat]; ring
    rw [h2] at h1
    exact le_of_mul_le_mul_right h1 hlog2
  have hQ_ay0 : Q.dist aQ y0 = H₀.dist a' y := price_extends_dist hH0_Q a' y
  have hQ_y0b : Q.dist y0 bQ = H₀.dist y b' := price_extends_dist hH0_Q y b'
  have hQ_ab : Q.dist aQ bQ = H₀.dist a' b' := price_extends_dist hH0_Q a' b'
  have hQ_ay'_le : Q.dist aQ y' ≤ Q.dist aQ y0 := by
    calc Q.dist aQ y' = Q.dist (f2 a') (f2 y) := by rw [hf2_cast, hf2_last]
      _ ≤ H_hat.dist a' y := hQ_dist_le a' y
      _ ≤ ∑ e : Fin k, w e * (H_e e).dist a' y := hHhat_dist_le a' y
      _ ≤ H₀.dist a' y := hda
      _ = Q.dist aQ y0 := hQ_ay0.symm
  have hQ_y'b_le : Q.dist y' bQ ≤ Q.dist y0 bQ := by
    calc Q.dist y' bQ = Q.dist (f2 y) (f2 b') := by rw [hf2_last, hf2_cast]
      _ ≤ H_hat.dist y b' := hQ_dist_le y b'
      _ ≤ ∑ e : Fin k, w e * (H_e e).dist y b' := hHhat_dist_le y b'
      _ ≤ H₀.dist y b' := hdb
      _ = Q.dist y0 bQ := hQ_y0b.symm
  have htri : Q.dist aQ bQ ≤ Q.dist aQ y' + Q.dist y' bQ := price_dist_tri Q aQ y' bQ
  have hcolQ : Q.dist aQ y0 + Q.dist y0 bQ = Q.dist aQ bQ := by rw [hQ_ay0, hQ_y0b, hQ_ab]; exact hcol
  have hQ_ay' : Q.dist aQ y' = Q.dist aQ y0 := by linarith
  have hQ_y'b : Q.dist y' bQ = Q.dist y0 bQ := by linarith
  -- Deduce `Q.dist y0 y' = 0` from `segment_unique`!
  have hy0y' : Q.dist y0 y' = 0 := by
    by_cases hab0 : Q.dist aQ bQ = 0
    · have h1 : Q.dist aQ y0 = 0 := by
        linarith [price_dist_nonneg Q aQ y0, price_dist_nonneg Q y0 bQ]
      have h2 : Q.dist y0 aQ = 0 := by rw [price_dist_symm, h1]
      have h3 : Q.dist aQ y' = 0 := by rw [hQ_ay', h1]
      exact le_antisymm (by linarith [price_dist_tri Q y0 aQ y']) (price_dist_nonneg Q y0 y')
    have habpos : 0 < Q.dist aQ bQ := lt_of_le_of_ne (price_dist_nonneg Q aQ bQ) (Ne.symm hab0)
    let t := Q.dist aQ y0 / Q.dist aQ bQ
    have ht0 : 0 ≤ t := div_nonneg (price_dist_nonneg Q aQ y0) habpos.le
    have ht1 : t ≤ 1 := (div_le_one habpos).mpr (by linarith [price_dist_nonneg Q y0 bQ])
    have ht_left : Q.dist aQ y0 = t * Q.dist aQ bQ := by dsimp only [t]; field_simp [habpos.ne']
    have ht_right : Q.dist y0 bQ = (1 - t) * Q.dist aQ bQ := by linarith
    exact segment_unique (by omega : 1 < d + 1 + 1) Q aQ bQ y0 y' t ht0 ht1
      ht_left ht_right (hQ_ay'.trans ht_left) (hQ_y'b.trans ht_right)
  -- Step 5: Transport site `y0 ↦ y'` at zero cost!
  have hcomp : Function.update id y0 y' ∘ Fin.castAdd 1 = f2 := by
    funext s
    refine Fin.lastCases ?_ ?_ s
    · change Function.update id y0 y' y0 = f2 y
      rw [Function.update_self, hf2_last]
    · intro i
      have hcast : i.castSucc = Fin.castAdd 1 i := Fin.ext rfl
      have hne : Fin.castAdd 1 (Fin.castAdd 1 i) ≠ y0 := by
        intro h; have hv := congrArg Fin.val h; simp [y0, y] at hv; omega
      simp only [Function.comp_apply, hcast, Function.update_of_ne hne, id_eq]
      exact (hf2_cast i).symm
  intro T hT
  calc H₀.eval T
      = Q.eval (relabelObj K (Fin.castAdd 1) T) := (hH0_Q T hT).symm
    _ = Q.eval (relabelObj K (Function.update id y0 y') (relabelObj K (Fin.castAdd 1) T)) :=
        (price_leg_transport_zero Q (relabelObj K (Fin.castAdd 1) T)
          ((relabelObj_t_ne_zero_iff _ T).mpr hT) hy0y').symm
    _ = Q.eval (relabelObj K f2 T) := by
        rw [price_eval_relabel_comp Q (Fin.castAdd 1) (Function.update id y0 y') T hT, hcomp]
    _ ≤ H_hat.eval T := hQ_le T hT
    _ ≤ ∑ e : Fin k, w e * (H_e e).eval T := hHhat_le T hT

/-- Inductive core for coupled convexity: adjoins the first `j ≤ m` moving legs to `Fin d`. -/
private lemma coupled_convexity_aux {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) (a b z : Fin m → Fin d) (t : Fin m → ℝ)
    (μ : (Fin m → Bool) → ℝ)
    (_ht : ∀ r : Fin m, 0 ≤ t r ∧ t r ≤ 1)
    (hseg : ∀ r : Fin m, P.dist (a r) (z r) = t r * P.dist (a r) (b r) ∧
      P.dist (z r) (b r) = (1 - t r) * P.dist (a r) (b r))
    (hμ0 : ∀ x : Fin m → Bool, 0 ≤ μ x)
    (hμ1 : (∑ x : Fin m → Bool, μ x) = 1)
    (hmarg : ∀ r : Fin m,
      (∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x r = true), μ x) = t r) :
    ∀ j : ℕ, (hj : j ≤ m) →
      let φ₀ : Fin (d + j) → Fin d :=
        Fin.addCases id (fun r : Fin j => z ⟨r.1, by omega⟩)
      let φx : (Fin m → Bool) → Fin (d + j) → Fin d := fun x =>
        Fin.addCases id (fun r : Fin j =>
          if x ⟨r.1, by omega⟩ then b ⟨r.1, by omega⟩ else a ⟨r.1, by omega⟩)
      ∀ X : MME.TensorObj K (d + j), X.t ≠ 0 →
        P.eval (relabelObj K φ₀ X) ≤ ∑ x : Fin m → Bool, μ x * P.eval (relabelObj K (φx x) X) := by
  intro j
  induction j with
  | zero =>
    intro _ φ₀ φx X _
    have hEq : ∀ x : Fin m → Bool, φx x = φ₀ := by
      intro x; funext s
      have hs : s = Fin.castAdd 0 (Fin.cast (add_zero d) s) := Fin.ext rfl
      dsimp only [φx, φ₀]
      rw [hs, Fin.addCases_left, Fin.addCases_left]
    simp_rw [hEq, ← Finset.sum_mul, hμ1, one_mul]
    exact le_refl _
  | succ j ih =>
    intro hj φ₀ φx X hX
    have hj' : j ≤ m := by omega
    let φ₀' : Fin (d + j) → Fin d :=
      Fin.addCases id (fun r : Fin j => z ⟨r.1, by omega⟩)
    let φx' : (Fin m → Bool) → Fin (d + j) → Fin d := fun x =>
      Fin.addCases id (fun r : Fin j =>
        if x ⟨r.1, by omega⟩ then b ⟨r.1, by omega⟩ else a ⟨r.1, by omega⟩)
    -- Cast `d + (j + 1)` to `(d + j) + 1` via `Fin.cast (add_assoc d j 1).symm`
    let ψ₀ : Fin ((d + j) + 1) → Fin d := φ₀ ∘ Fin.cast (add_assoc d j 1)
    let ψx : (Fin m → Bool) → Fin ((d + j) + 1) → Fin d :=
      fun x => φx x ∘ Fin.cast (add_assoc d j 1)
    have hψ₀_cast : ψ₀ ∘ Fin.castAdd 1 = φ₀' := by
      funext s
      refine Fin.addCases (m := d) (n := j) ?_ ?_ s
      · intro i
        have h : Fin.cast (add_assoc d j 1) (Fin.castAdd 1 (Fin.castAdd j i)) =
            Fin.castAdd (j + 1) i := Fin.ext rfl
        simp only [Function.comp_apply, ψ₀, h, φ₀, φ₀', Fin.addCases_left]
      · intro r
        have h : Fin.cast (add_assoc d j 1) (Fin.castAdd 1 (Fin.natAdd d r)) =
            Fin.natAdd d (Fin.castAdd 1 r) := Fin.ext rfl
        simp only [Function.comp_apply, ψ₀, h, φ₀, φ₀', Fin.addCases_right, Fin.val_castAdd]
    have hψx_cast : ∀ x, ψx x ∘ Fin.castAdd 1 = φx' x := by
      intro x; funext s
      refine Fin.addCases (m := d) (n := j) ?_ ?_ s
      · intro i
        have h : Fin.cast (add_assoc d j 1) (Fin.castAdd 1 (Fin.castAdd j i)) =
            Fin.castAdd (j + 1) i := Fin.ext rfl
        simp only [Function.comp_apply, ψx, h, φx, φx', Fin.addCases_left]
      · intro r
        have h : Fin.cast (add_assoc d j 1) (Fin.castAdd 1 (Fin.natAdd d r)) =
            Fin.natAdd d (Fin.castAdd 1 r) := Fin.ext rfl
        simp only [Function.comp_apply, ψx, h, φx, φx', Fin.addCases_right, Fin.val_castAdd]
    let r₀ : Fin m := ⟨j, by omega⟩
    have hψ₀_last : ψ₀ (Fin.last (d + j)) = z r₀ := by
      have h : Fin.cast (add_assoc d j 1) (Fin.last (d + j)) = Fin.natAdd d (Fin.last j) :=
        Fin.ext (by simp)
      simp only [ψ₀, Function.comp_apply, h, φ₀, Fin.addCases_right, Fin.val_last, r₀]
    have hψx_last : ∀ x, ψx x (Fin.last (d + j)) = if x r₀ then b r₀ else a r₀ := by
      intro x
      have h : Fin.cast (add_assoc d j 1) (Fin.last (d + j)) = Fin.natAdd d (Fin.last j) :=
        Fin.ext (by simp)
      simp only [ψx, Function.comp_apply, h, φx, Fin.addCases_right, Fin.val_last, r₀]
    -- Pull back `P` along `ψ₀` and `ψx (eB e)`
    let k := Fintype.card (Fin m → Bool)
    let eB : Fin k ≃ (Fin m → Bool) := (Fintype.equivFin (Fin m → Bool)).symm
    obtain ⟨H₀, _, hH₀⟩ := price_basics.2.2.2.1 K hd (by omega : 1 < (d + j) + 1) ψ₀ P
    have hHe_ex : ∀ e : Fin k, ∃ H : Price K ((d + j) + 1) (by omega),
        ∀ Y : MME.TensorObj K ((d + j) + 1), Y.t ≠ 0 →
          H.eval Y = P.eval (relabelObj K (ψx (eB e)) Y) := fun e => by
      obtain ⟨H, _, hH⟩ := price_basics.2.2.2.1 K hd (by omega : 1 < (d + j) + 1) (ψx (eB e)) P
      exact ⟨H, hH⟩
    choose H_e hH_e using hHe_ex
    let w : Fin k → ℝ := fun e => μ (eB e)
    have hdom : ∀ Y : MME.TensorObj K (d + j), Y.t ≠ 0 →
        H₀.eval (relabelObj K (Fin.castAdd 1) Y) ≤
          ∑ e : Fin k, w e * (H_e e).eval (relabelObj K (Fin.castAdd 1) Y) := by
      intro Y hY
      rw [hH₀ _ ((relabelObj_t_ne_zero_iff _ Y).mpr hY),
        price_eval_relabel_comp P (Fin.castAdd 1) ψ₀ Y hY, hψ₀_cast]
      have hsum : (∑ e : Fin k, w e * (H_e e).eval (relabelObj K (Fin.castAdd 1) Y)) =
          ∑ x : Fin m → Bool, μ x * P.eval (relabelObj K (φx' x) Y) := by
        rw [← Equiv.sum_comp eB (fun x => μ x * P.eval (relabelObj K (φx' x) Y))]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hH_e e _ ((relabelObj_t_ne_zero_iff _ Y).mpr hY),
          price_eval_relabel_comp P (Fin.castAdd 1) (ψx (eB e)) Y hY, hψx_cast]
      rw [hsum]
      exact ih hj' Y hY
    -- Segment witness in `Fin (d + j)`
    let a_s : Fin (d + j) := Fin.castAdd j (a r₀)
    let b_s : Fin (d + j) := Fin.castAdd j (b r₀)
    have hψ₀_a : ψ₀ (Fin.castAdd 1 a_s) = a r₀ := by
      change (ψ₀ ∘ Fin.castAdd 1) a_s = a r₀; rw [hψ₀_cast]; simp [φ₀', a_s]
    have hψ₀_b : ψ₀ (Fin.castAdd 1 b_s) = b r₀ := by
      change (ψ₀ ∘ Fin.castAdd 1) b_s = b r₀; rw [hψ₀_cast]; simp [φ₀', b_s]
    have hψx_a : ∀ x, ψx x (Fin.castAdd 1 a_s) = a r₀ := fun x => by
      change (ψx x ∘ Fin.castAdd 1) a_s = a r₀; rw [hψx_cast]; simp [φx', a_s]
    have hψx_b : ∀ x, ψx x (Fin.castAdd 1 b_s) = b r₀ := fun x => by
      change (ψx x ∘ Fin.castAdd 1) b_s = b r₀; rw [hψx_cast]; simp [φx', b_s]
    have hseg_w :
        H₀.dist (Fin.castAdd 1 a_s) (Fin.last (d + j)) +
          H₀.dist (Fin.last (d + j)) (Fin.castAdd 1 b_s) =
          H₀.dist (Fin.castAdd 1 a_s) (Fin.castAdd 1 b_s) ∧
        (∑ e : Fin k, w e * (H_e e).dist (Fin.castAdd 1 a_s) (Fin.last (d + j))) ≤
          H₀.dist (Fin.castAdd 1 a_s) (Fin.last (d + j)) ∧
        (∑ e : Fin k, w e * (H_e e).dist (Fin.last (d + j)) (Fin.castAdd 1 b_s)) ≤
          H₀.dist (Fin.last (d + j)) (Fin.castAdd 1 b_s) := by
      have h0ay : H₀.dist (Fin.castAdd 1 a_s) (Fin.last (d + j)) = P.dist (a r₀) (z r₀) := by
        rw [price_pullback_dist ψ₀ P H₀ hH₀, hψ₀_a, hψ₀_last]
      have h0yb : H₀.dist (Fin.last (d + j)) (Fin.castAdd 1 b_s) = P.dist (z r₀) (b r₀) := by
        rw [price_pullback_dist ψ₀ P H₀ hH₀, hψ₀_last, hψ₀_b]
      have h0ab : H₀.dist (Fin.castAdd 1 a_s) (Fin.castAdd 1 b_s) = P.dist (a r₀) (b r₀) := by
        rw [price_pullback_dist ψ₀ P H₀ hH₀, hψ₀_a, hψ₀_b]
      refine ⟨?_, ?_, ?_⟩
      · rw [h0ay, h0yb, h0ab, (hseg r₀).1, (hseg r₀).2]; ring
      · rw [h0ay, (hseg r₀).1]
        have hs : (∑ e : Fin k, w e * (H_e e).dist (Fin.castAdd 1 a_s) (Fin.last (d + j))) =
            ∑ x : Fin m → Bool, μ x * (if x r₀ = true then P.dist (a r₀) (b r₀) else 0) := by
          rw [← Equiv.sum_comp eB (fun x => μ x * (if x r₀ = true then P.dist (a r₀) (b r₀) else 0))]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [price_pullback_dist (ψx (eB e)) P (H_e e) (hH_e e), hψx_a, hψx_last]
          cases h : eB e r₀ <;> simp [w, price_dist_self]
        rw [hs]
        have hs2 : (∑ x : Fin m → Bool, μ x * (if x r₀ = true then P.dist (a r₀) (b r₀) else 0)) =
            (∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x r₀ = true), μ x) *
              P.dist (a r₀) (b r₀) := by
          rw [Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        rw [hs2, hmarg r₀]
      · rw [h0yb, (hseg r₀).2]
        have hs : (∑ e : Fin k, w e * (H_e e).dist (Fin.last (d + j)) (Fin.castAdd 1 b_s)) =
            ∑ x : Fin m → Bool, μ x * (if x r₀ = true then 0 else P.dist (a r₀) (b r₀)) := by
          rw [← Equiv.sum_comp eB (fun x => μ x * (if x r₀ = true then 0 else P.dist (a r₀) (b r₀)))]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [price_pullback_dist (ψx (eB e)) P (H_e e) (hH_e e), hψx_last, hψx_b]
          cases h : eB e r₀ <;> simp [w, price_dist_self]
        rw [hs]
        have hs2 : (∑ x : Fin m → Bool, μ x * (if x r₀ = true then 0 else P.dist (a r₀) (b r₀))) =
            ((∑ x : Fin m → Bool, μ x) -
              ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x r₀ = true), μ x) *
              P.dist (a r₀) (b r₀) := by
          rw [sub_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_filter, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        rw [hs2, hμ1, hmarg r₀]
    have hpers := segment_persistence (by omega : 1 < d + j) w H₀ H_e (fun e => hμ0 (eB e))
      hdom ⟨a_s, b_s, hseg_w⟩
    let X' := relabelObj K (Fin.cast (add_assoc d j 1).symm) X
    have hX' : X'.t ≠ 0 := (relabelObj_t_ne_zero_iff _ X).mpr hX
    have hres := hpers X' hX'
    have hcast_id : ∀ f : Fin (d + (j + 1)) → Fin d,
        (f ∘ Fin.cast (add_assoc d j 1)) ∘ Fin.cast (add_assoc d j 1).symm = f :=
      fun f => by funext s; rfl
    rw [hH₀ X' hX', price_eval_relabel_comp P _ ψ₀ X hX, hcast_id φ₀] at hres
    have hRHS : (∑ e : Fin k, w e * (H_e e).eval X') =
        ∑ x : Fin m → Bool, μ x * P.eval (relabelObj K (φx x) X) := by
      rw [← Equiv.sum_comp eB (fun x => μ x * P.eval (relabelObj K (φx x) X))]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hH_e e X' hX', price_eval_relabel_comp P _ (ψx (eB e)) X hX, hcast_id (φx (eB e))]
    rwa [hRHS] at hres

/-- **Part (2a) — Coupled convexity.** -/
private lemma coupled_convexity {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) (a b z : Fin m → Fin d) (t : Fin m → ℝ)
    (μ : (Fin m → Bool) → ℝ)
    (ht : ∀ r : Fin m, 0 ≤ t r ∧ t r ≤ 1)
    (hseg : ∀ r : Fin m, P.dist (a r) (z r) = t r * P.dist (a r) (b r) ∧
      P.dist (z r) (b r) = (1 - t r) * P.dist (a r) (b r))
    (hμ0 : ∀ x : Fin m → Bool, 0 ≤ μ x)
    (hμ1 : (∑ x : Fin m → Bool, μ x) = 1)
    (hmarg : ∀ r : Fin m,
      (∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x r = true), μ x) = t r)
    (T : MME.TensorObj K m) (hT : T.t ≠ 0) :
    P.eval (relabelObj K z T) ≤
      ∑ x : Fin m → Bool,
        μ x * P.eval (relabelObj K (fun r => if x r then b r else a r) T) := by
  have haux := coupled_convexity_aux hd P a b z t μ ht hseg hμ0 hμ1 hmarg m (le_refl m)
    (relabelObj K (Fin.natAdd d) T) ((relabelObj_t_ne_zero_iff _ T).mpr hT)
  have hcomp0 : Fin.addCases id (fun r : Fin m => z r) ∘ Fin.natAdd d = z := by
    funext r; simp
  have hcompx : ∀ x : Fin m → Bool,
      Fin.addCases id (fun r : Fin m => if x r then b r else a r) ∘ Fin.natAdd d =
        fun r => if x r then b r else a r := by
    intro x; funext r; simp
  rw [price_eval_relabel_comp P (Fin.natAdd d) _ T hT, hcomp0] at haux
  refine haux.trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
  rw [price_eval_relabel_comp P (Fin.natAdd d) _ T hT, hcompx x]

/-- **Part (2b) — Busemann convexity in every `SpectralSpace K`.** -/
private lemma busemann_convexity_spectral {K : Type} [Field K] (X : SpectralSpace K)
    (a b a' b' : X.carrier) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b' := by
  let pts : Fin 6 → X.carrier := ![a, b, a', b', X.seg a b t, X.seg a' b' t]
  let P := X.price (by omega : 1 < 6) pts
  have hdist : ∀ i j : Fin 6, P.dist i j = dist (pts i) (pts j) := X.price_edge _ pts
  let aV : Fin 2 → Fin 6 := ![0, 2]
  let bV : Fin 2 → Fin 6 := ![1, 3]
  let zV : Fin 2 → Fin 6 := ![4, 5]
  let tV : Fin 2 → ℝ := ![t, t]
  let μ : (Fin 2 → Bool) → ℝ := fun x =>
    if x 0 = false ∧ x 1 = false then 1 - t
    else if x 0 = true ∧ x 1 = true then t
    else 0
  have hsum4 : ∀ f : (Fin 2 → Bool) → ℝ,
      (∑ x : Fin 2 → Bool, f x) =
        f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
    intro f
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun x => (x 0, x 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun x => by funext i; fin_cases i <;> rfl
        right_inv := fun p => by cases p; rfl }
    rw [← Equiv.sum_comp e.symm f]
    simp [e, Fintype.sum_prod_type]
    ring
  have hμ0 : ∀ x : Fin 2 → Bool, 0 ≤ μ x := by
    intro x; dsimp only [μ]; split_ifs <;> linarith
  have hμ1 : (∑ x : Fin 2 → Bool, μ x) = 1 := by
    rw [hsum4]; simp [μ]
  have hmarg : ∀ r : Fin 2,
      (∑ x ∈ Finset.univ.filter (fun x : Fin 2 → Bool => x r = true), μ x) = tV r := by
    intro r
    rw [Finset.sum_filter, hsum4]
    fin_cases r <;> simp [μ, tV]
  have hseg : ∀ r : Fin 2,
      P.dist (aV r) (zV r) = tV r * P.dist (aV r) (bV r) ∧
      P.dist (zV r) (bV r) = (1 - tV r) * P.dist (aV r) (bV r) := by
    intro r
    fin_cases r
    · exact ⟨by simpa [hdist, pts, aV, bV, zV, tV] using X.seg_dist_left a b t ht0 ht1,
             by simpa [hdist, pts, aV, bV, zV, tV] using X.seg_dist_right a b t ht0 ht1⟩
    · exact ⟨by simpa [hdist, pts, aV, bV, zV, tV] using X.seg_dist_left a' b' t ht0 ht1,
             by simpa [hdist, pts, aV, bV, zV, tV] using X.seg_dist_right a' b' t ht0 ht1⟩
  have hcc := coupled_convexity (by omega : 1 < 6) P aV bV zV tV μ
    (fun r => by fin_cases r <;> exact ⟨ht0, ht1⟩) hseg hμ0 hμ1 hmarg
    (edgeObj K 2 0 1 2) (edgeObj_t_ne_zero 0 1 (by omega))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hEval_edge : ∀ f : Fin 2 → Fin 6,
      P.eval (relabelObj K f (edgeObj K 2 0 1 2)) = P.dist (f 0) (f 1) * Real.log 2 := by
    intro f
    have hne : (relabelObj K f (edgeObj K 2 0 1 2)).t ≠ 0 :=
      (relabelObj_t_ne_zero_iff f _).mpr (edgeObj_t_ne_zero 0 1 (by omega))
    by_cases h01 : f 0 = f 1
    · rw [price_eval_congr_iso P (relabelObj_edgeObj_iso_eq f h01 (by omega)) hne,
        price_eval_oneObj, h01, price_dist_self, zero_mul]
    · rw [price_eval_congr_iso P (relabelObj_edgeObj_iso_ne f h01 2) hne,
        price_eval_edgeObj P (f 0) (f 1) (by omega), Nat.cast_ofNat]
  rw [hEval_edge zV, hsum4] at hcc
  simp only [μ, hEval_edge, Matrix.cons_val_zero, Matrix.cons_val_one,
    Bool.false_eq_true, Bool.true_eq_false, and_self, ↓reduceIte, and_false, false_and,
    zero_mul, add_zero] at hcc
  have hLHS : P.dist (zV 0) (zV 1) = dist (X.seg a b t) (X.seg a' b' t) := by
    simpa [pts, zV] using hdist 4 5
  have hR0 : P.dist (aV 0) (aV 1) = dist a a' := by simpa [pts, aV] using hdist 0 2
  have hR1 : P.dist (bV 0) (bV 1) = dist b b' := by simpa [pts, bV] using hdist 1 3
  rw [hLHS, hR0, hR1] at hcc
  exact le_of_mul_le_mul_right (by linarith :
    dist (X.seg a b t) (X.seg a' b' t) * Real.log 2 ≤
      ((1 - t) * dist a a' + t * dist b b') * Real.log 2) hlog2

/-! ## Section 5: Spectral-space embedding (Parts 2c-i and 2c-ii) -/

/-- Busemann inequality directly on any 6-site price `P` with two segment points. -/
private lemma price_busemann_ineq {K : Type} [Field K] (P : Price K 6 (by omega))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h04 : P.dist 0 4 = t * P.dist 0 1) (h41 : P.dist 4 1 = (1 - t) * P.dist 0 1)
    (h25 : P.dist 2 5 = t * P.dist 2 3) (h53 : P.dist 5 3 = (1 - t) * P.dist 2 3) :
    P.dist 4 5 ≤ (1 - t) * P.dist 0 2 + t * P.dist 1 3 := by
  let aV : Fin 2 → Fin 6 := ![0, 2]
  let bV : Fin 2 → Fin 6 := ![1, 3]
  let zV : Fin 2 → Fin 6 := ![4, 5]
  let tV : Fin 2 → ℝ := ![t, t]
  let μ : (Fin 2 → Bool) → ℝ := fun x =>
    if x 0 = false ∧ x 1 = false then 1 - t
    else if x 0 = true ∧ x 1 = true then t
    else 0
  have hsum4 : ∀ f : (Fin 2 → Bool) → ℝ,
      (∑ x : Fin 2 → Bool, f x) =
        f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
    intro f
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun x => (x 0, x 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun x => by funext i; fin_cases i <;> rfl
        right_inv := fun p => by cases p; rfl }
    rw [← Equiv.sum_comp e.symm f]
    simp [e, Fintype.sum_prod_type]
    ring
  have hcc := coupled_convexity (by omega : 1 < 6) P aV bV zV tV μ
    (fun r => by fin_cases r <;> exact ⟨ht0, ht1⟩)
    (fun r => by fin_cases r <;> [exact ⟨h04, h41⟩; exact ⟨h25, h53⟩])
    (fun x => by dsimp only [μ]; split_ifs <;> linarith)
    (by rw [hsum4]; simp [μ])
    (fun r => by rw [Finset.sum_filter, hsum4]; fin_cases r <;> simp [μ, tV])
    (edgeObj K 2 0 1 2) (edgeObj_t_ne_zero 0 1 (by omega))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hEval_edge : ∀ f : Fin 2 → Fin 6,
      P.eval (relabelObj K f (edgeObj K 2 0 1 2)) = P.dist (f 0) (f 1) * Real.log 2 := by
    intro f
    have hne : (relabelObj K f (edgeObj K 2 0 1 2)).t ≠ 0 :=
      (relabelObj_t_ne_zero_iff f _).mpr (edgeObj_t_ne_zero 0 1 (by omega))
    by_cases h01 : f 0 = f 1
    · rw [price_eval_congr_iso P (relabelObj_edgeObj_iso_eq f h01 (by omega)) hne,
        price_eval_oneObj, h01, price_dist_self, zero_mul]
    · rw [price_eval_congr_iso P (relabelObj_edgeObj_iso_ne f h01 2) hne,
        price_eval_edgeObj P (f 0) (f 1) (by omega), Nat.cast_ofNat]
  rw [hEval_edge zV, hsum4] at hcc
  simp only [μ, hEval_edge, Matrix.cons_val_zero, Matrix.cons_val_one,
    Bool.false_eq_true, Bool.true_eq_false, and_self, ↓reduceIte, and_false, false_and,
    zero_mul, add_zero] at hcc
  dsimp only [aV, bV, zV, Matrix.cons_val_zero, Matrix.cons_val_one] at hcc
  exact le_of_mul_le_mul_right (by linarith :
    P.dist 4 5 * Real.log 2 ≤ ((1 - t) * P.dist 0 2 + t * P.dist 1 3) * Real.log 2) hlog2

/-- A compatible family of prices on an arbitrary carrier type `S`. -/
private structure PriceSystem (K : Type) [Field K] (S : Type) where
  price : ∀ {d : ℕ} (hd : 1 < d), (Fin d → S) → Price K d hd
  relabel : ∀ {d d' : ℕ} (hd : 1 < d) (hd' : 1 < d') (f : Fin d → Fin d')
    (x : Fin d' → S) (T : MME.TensorObj K d),
    T.t ≠ 0 → (price hd (x ∘ f)).eval T = (price hd' x).eval (relabelObj K f T)

private noncomputable def PriceSystem.dist {K : Type} [Field K] {S : Type}
    (PS : PriceSystem K S) (x y : S) : ℝ :=
  (PS.price (by omega : 1 < 2) ![x, y]).dist 0 1

private lemma PriceSystem.price_dist_eq {K : Type} [Field K] {S : Type}
    (PS : PriceSystem K S) {d : ℕ} (hd : 1 < d) (x : Fin d → S) (i j : Fin d) :
    (PS.price hd x).dist i j = PS.dist (x i) (x j) := by
  have hcomp : x ∘ (![i, j] : Fin 2 → Fin d) = ![x i, x j] := by
    funext s; fin_cases s <;> rfl
  have hpb := price_pullback_dist (![i, j] : Fin 2 → Fin d)
    (PS.price hd x) (PS.price (by omega : 1 < 2) ![x i, x j])
    (fun T hT => by rw [← hcomp]; exact PS.relabel (by omega) hd ![i, j] x T hT) 0 1
  exact hpb.symm

private lemma PriceSystem.dist_self {K : Type} [Field K] {S : Type}
    (PS : PriceSystem K S) (x : S) : PS.dist x x = 0 := by
  have h := PS.price_dist_eq (by omega : 1 < 2) ![x, x] 0 0
  rw [price_dist_self] at h
  exact h.symm

private lemma PriceSystem.dist_nonneg {K : Type} [Field K] {S : Type}
    (PS : PriceSystem K S) (x y : S) : 0 ≤ PS.dist x y :=
  price_dist_nonneg (PS.price (by omega : 1 < 2) ![x, y]) 0 1

private lemma PriceSystem.dist_comm {K : Type} [Field K] {S : Type}
    (PS : PriceSystem K S) (x y : S) : PS.dist x y = PS.dist y x := by
  have h1 := PS.price_dist_eq (by omega : 1 < 2) ![x, y] 0 1
  have h2 := PS.price_dist_eq (by omega : 1 < 2) ![x, y] 1 0
  have hs := price_dist_symm (PS.price (by omega : 1 < 2) ![x, y]) 0 1
  simpa using h1.symm.trans (hs.trans h2)

private lemma PriceSystem.dist_tri {K : Type} [Field K] {S : Type}
    (PS : PriceSystem K S) (x y z : S) : PS.dist x z ≤ PS.dist x y + PS.dist y z := by
  have htri := price_dist_tri (PS.price (by omega : 1 < 3) ![x, y, z]) 0 1 2
  rw [PS.price_dist_eq, PS.price_dist_eq, PS.price_dist_eq] at htri
  simpa using htri

@[instance_reducible]
private noncomputable def PriceSystem.pseudoMetric {K : Type} [Field K] {S : Type}
    (PS : PriceSystem K S) : PseudoMetricSpace S :=
  { dist := PS.dist
    dist_self := PS.dist_self
    dist_comm := PS.dist_comm
    dist_triangle := PS.dist_tri }

private lemma diagObj_t_ne_zero {K : Type} [Field K] {d : ℕ} (hd : 0 < d) {q : ℕ} (hq : 0 < q) :
    (MME.TensorObj.diagObj K d q).t ≠ 0 := by
  refine t_ne_zero_of_restrict (X := MME.TensorObj.oneObj) ?_ (oneObj_t_ne_zero K d)
  let proj0 : (Fin q → K) →ₗ[K] K := LinearMap.proj (⟨0, hq⟩ : Fin q)
  refine ⟨fun _ => proj0, ?_⟩
  show PiTensorProduct.map (fun _ => proj0)
      (∑ j : Fin q, PiTensorProduct.tprod K (fun _ : Fin d => (Pi.single j 1 : Fin q → K))) =
    PiTensorProduct.tprod K (fun _ : Fin d => (1 : K))
  rw [map_sum, Finset.sum_eq_single (⟨0, hq⟩ : Fin q)]
  · rw [PiTensorProduct.map_tprod]
    exact congrArg (PiTensorProduct.tprod K) (funext fun _ => by simp [proj0])
  · intro j _ hj
    rw [PiTensorProduct.map_tprod]
    have h0 : proj0 (Pi.single j (1 : K)) = 0 := by
      simp [proj0, Pi.single_eq_of_ne (Ne.symm hj)]
    exact MultilinearMap.map_coord_zero _ (⟨0, hd⟩ : Fin d) h0
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma PriceSystem.eval_lipschitz {K : Type} [Field K] {S : Type}
    (PS : PriceSystem K S) {d : ℕ} (hd : 1 < d) (x y : Fin d → S)
    (T : MME.TensorObj K d) (hT : T.t ≠ 0) :
    |(PS.price hd x).eval T - (PS.price hd y).eval T| ≤
      ∑ s : Fin d, PS.dist (x s) (y s) * Real.log (Module.finrank K (T.V s) : ℝ) := by
  let z : Fin (d + d) → S := Fin.addCases x y
  have hd2 : 1 < d + d := by omega
  have hzx : z ∘ Fin.castAdd d = x := by
    funext s; simp only [Function.comp_apply, z]; exact Fin.addCases_left s
  have hzy : z ∘ Fin.natAdd d = y := by
    funext s; simp only [Function.comp_apply, z]; exact Fin.addCases_right s
  have hx : (PS.price hd x).eval T = (PS.price hd2 z).eval (relabelObj K (Fin.castAdd d) T) := by
    rw [← hzx]; exact PS.relabel hd hd2 (Fin.castAdd d) z T hT
  have hy : (PS.price hd y).eval T = (PS.price hd2 z).eval (relabelObj K (Fin.natAdd d) T) := by
    rw [← hzy]; exact PS.relabel hd hd2 (Fin.natAdd d) z T hT
  rw [hx, hy]
  have hlip := price_relabel_lipschitz (PS.price hd2 z) (Fin.castAdd d) (Fin.natAdd d) T hT
  refine hlip.trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [PS.price_dist_eq]
  have h1 : z (Fin.castAdd d s) = x s := Fin.addCases_left s
  have h2 : z (Fin.natAdd d s) = y s := Fin.addCases_right s
  rw [h1, h2]

private lemma PriceSystem.scale_lipschitz {K : Type} [Field K] {S : Type}
    (PS : PriceSystem K S) {d : ℕ} (hd : 1 < d) (x y : Fin d → S) :
    |(PS.price hd x).scale - (PS.price hd y).scale| ≤ ∑ s : Fin d, PS.dist (x s) (y s) := by
  have hT : (MME.TensorObj.diagObj K d 2).t ≠ 0 := diagObj_t_ne_zero (by omega) (by omega)
  have hlip := PS.eval_lipschitz hd x y (MME.TensorObj.diagObj K d 2) hT
  rw [price_eval_diagObj _ (by omega), price_eval_diagObj _ (by omega), Nat.cast_ofNat] at hlip
  have hdim : ∀ s : Fin d, Module.finrank K ((MME.TensorObj.diagObj K d 2).V s) = 2 :=
    fun _ => Module.finrank_fin_fun K
  simp_rw [hdim, Nat.cast_ofNat, ← Finset.sum_mul] at hlip
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← sub_mul, abs_mul, abs_of_pos hlog2] at hlip
  exact le_of_mul_le_mul_right hlip hlog2

/-! ### One-step midpoint adjunction `S ↦ S ⊕ (S × S)` -/

/-- Adjoins one exact midpoint of `(a, b)` at site `Fin.last d` via `price_extension_amalgamation (1b)`. -/
private lemma adjoinOneMidpoint {K : Type} [Field K] {d : ℕ} (hd : 1 < d)
    (P : Price K d hd) (a b : Fin d) :
    ∃ P' : Price K (d + 1) (by omega),
      P.Extends P' ∧
      P'.dist (Fin.castAdd 1 a) (Fin.last d) =
        (1 / 2 : ℝ) * P'.dist (Fin.castAdd 1 a) (Fin.castAdd 1 b) ∧
      P'.dist (Fin.last d) (Fin.castAdd 1 b) =
        (1 / 2 : ℝ) * P'.dist (Fin.castAdd 1 a) (Fin.castAdd 1 b) := by
  let φa : Fin (d + 1) → Fin d := Fin.lastCases a id
  let φb : Fin (d + 1) → Fin d := Fin.lastCases b id
  have hφa_cast : φa ∘ Fin.castAdd 1 = id := by
    funext i; change Fin.lastCases a id i.castSucc = i; simp
  have hφb_cast : φb ∘ Fin.castAdd 1 = id := by
    funext i; change Fin.lastCases b id i.castSucc = i; simp
  obtain ⟨Pa, _, hPa⟩ := price_basics.2.2.2.1 K hd (by omega : 1 < d + 1) φa P
  obtain ⟨Pb, _, hPb⟩ := price_basics.2.2.2.1 K hd (by omega : 1 < d + 1) φb P
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let Pe : Fin 2 → Price K (d + 1) (by omega) := ![Pa, Pb]
  have hw : ∀ e : Fin 2, 0 ≤ w e := fun e => by fin_cases e <;> norm_num [w]
  have hdom : ∀ X : MME.TensorObj K d, X.t ≠ 0 →
      P.eval X ≤ ∑ e : Fin 2, w e * (Pe e).eval (relabelObj K (Fin.castAdd 1) X) := by
    intro X hX
    rw [Fin.sum_univ_two]
    dsimp only [w, Pe, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hPa _ ((relabelObj_t_ne_zero_iff _ X).mpr hX),
      hPb _ ((relabelObj_t_ne_zero_iff _ X).mpr hX),
      price_eval_relabel_comp P (Fin.castAdd 1) φa X hX, hφa_cast,
      price_eval_relabel_comp P (Fin.castAdd 1) φb X hX, hφb_cast,
      price_eval_relabel_id P X hX]
    linarith
  obtain ⟨P', _, hExt, hle⟩ := price_extension_amalgamation.2.2.1 K hd P w Pe hw hdom
  have hdist_le : ∀ u v : Fin (d + 1), P'.dist u v ≤ (1 / 2 : ℝ) * Pa.dist u v + (1 / 2 : ℝ) * Pb.dist u v := by
    intro u v
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h := hle (edgeObj K (d + 1) u v 2) (edgeObj_t_ne_zero u v (by omega))
    rw [Fin.sum_univ_two] at h
    dsimp only [w, Pe, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [price_eval_edgeObj P' u v (by omega), price_eval_edgeObj Pa u v (by omega),
      price_eval_edgeObj Pb u v (by omega), Nat.cast_ofNat] at h
    exact le_of_mul_le_mul_right (by linarith) hlog2
  have hPa_ay : Pa.dist (Fin.castAdd 1 a) (Fin.last d) = 0 := by
    rw [price_pullback_dist φa P Pa hPa]
    have h1 : φa (Fin.castAdd 1 a) = a := congrFun hφa_cast a
    have h2 : φa (Fin.last d) = a := Fin.lastCases_last
    rw [h1, h2, price_dist_self]
  have hPb_ay : Pb.dist (Fin.castAdd 1 a) (Fin.last d) = P.dist a b := by
    rw [price_pullback_dist φb P Pb hPb]
    have h1 : φb (Fin.castAdd 1 a) = a := congrFun hφb_cast a
    have h2 : φb (Fin.last d) = b := Fin.lastCases_last
    rw [h1, h2]
  have hPa_yb : Pa.dist (Fin.last d) (Fin.castAdd 1 b) = P.dist a b := by
    rw [price_pullback_dist φa P Pa hPa]
    have h1 : φa (Fin.last d) = a := Fin.lastCases_last
    have h2 : φa (Fin.castAdd 1 b) = b := congrFun hφa_cast b
    rw [h1, h2]
  have hPb_yb : Pb.dist (Fin.last d) (Fin.castAdd 1 b) = 0 := by
    rw [price_pullback_dist φb P Pb hPb]
    have h1 : φb (Fin.last d) = b := Fin.lastCases_last
    have h2 : φb (Fin.castAdd 1 b) = b := congrFun hφb_cast b
    rw [h1, h2, price_dist_self]
  have h1 := hdist_le (Fin.castAdd 1 a) (Fin.last d)
  have h2 := hdist_le (Fin.last d) (Fin.castAdd 1 b)
  rw [hPa_ay, hPb_ay] at h1
  rw [hPa_yb, hPb_yb] at h2
  have hab : P'.dist (Fin.castAdd 1 a) (Fin.castAdd 1 b) = P.dist a b := price_extends_dist hExt a b
  have htri := price_dist_tri P' (Fin.castAdd 1 a) (Fin.last d) (Fin.castAdd 1 b)
  exact ⟨P', hExt, by linarith, by linarith⟩

/-- Adjoins `m` exact midpoints for `pairs : Fin m → Fin k × Fin k` onto a price `P` on `Fin k`. -/
private lemma adjoinMidpointsTuple {K : Type} [Field K] {k : ℕ} (hk : 1 < k)
    (P : Price K k hk) :
    ∀ (m : ℕ) (pairs : Fin m → Fin k × Fin k),
    ∃ P' : Price K (k + m) (by omega),
      P.Extends P' ∧
      ∀ r : Fin m,
        let a := Fin.castAdd m (pairs r).1
        let b := Fin.castAdd m (pairs r).2
        let z := Fin.natAdd k r
        P'.dist a z = (1 / 2 : ℝ) * P'.dist a b ∧ P'.dist z b = (1 / 2 : ℝ) * P'.dist a b := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨P, fun X hX => ?_, fun r => Fin.elim0 r⟩
    have hcast : Fin.castAdd 0 = (id : Fin k → Fin k) := by funext i; exact Fin.ext rfl
    rw [hcast]; exact price_eval_relabel_id P X hX
  | succ m ih =>
    intro pairs
    let pairs' : Fin m → Fin k × Fin k := fun r => pairs (Fin.castAdd 1 r)
    obtain ⟨Pm, hExtm, hmidm⟩ := ih pairs'
    let aL := Fin.castAdd m (pairs (Fin.last m)).1
    let bL := Fin.castAdd m (pairs (Fin.last m)).2
    obtain ⟨P', hExt', haL, hbL⟩ := adjoinOneMidpoint (by omega : 1 < k + m) Pm aL bL
    refine ⟨P', ?_, ?_⟩
    · intro X hX
      have hcomp : Fin.castAdd 1 ∘ Fin.castAdd m = (Fin.castAdd (m + 1) : Fin k → Fin (k + (m + 1))) := by
        funext i; exact Fin.ext rfl
      rw [← hcomp, ← price_eval_relabel_comp P' (Fin.castAdd m) (Fin.castAdd 1) X hX,
        hExt' _ ((relabelObj_t_ne_zero_iff _ X).mpr hX), hExtm X hX]
    · intro r
      refine Fin.lastCases ?_ ?_ r
      · have hca : Fin.castAdd (m + 1) (pairs (Fin.last m)).1 = Fin.castAdd 1 aL := Fin.ext rfl
        have hcb : Fin.castAdd (m + 1) (pairs (Fin.last m)).2 = Fin.castAdd 1 bL := Fin.ext rfl
        have hcz : Fin.natAdd k (Fin.last m) = Fin.last (k + m) := Fin.ext (by simp)
        dsimp only; rw [hca, hcb, hcz]; exact ⟨haL, hbL⟩
      · intro r'
        have hr' : r'.castSucc = Fin.castAdd 1 r' := Fin.ext rfl
        have hca : Fin.castAdd (m + 1) (pairs r'.castSucc).1 =
            Fin.castAdd 1 (Fin.castAdd m (pairs' r').1) := Fin.ext (by simp [pairs', hr'])
        have hcb : Fin.castAdd (m + 1) (pairs r'.castSucc).2 =
            Fin.castAdd 1 (Fin.castAdd m (pairs' r').2) := Fin.ext (by simp [pairs', hr'])
        have hcz : Fin.natAdd k r'.castSucc = Fin.castAdd 1 (Fin.natAdd k r') := Fin.ext (by simp)
        dsimp only; rw [hca, hcb, hcz,
          price_extends_dist hExt', price_extends_dist hExt', price_extends_dist hExt']
        exact hmidm r'

/-- Uniqueness and relabeling invariance of iterated midpoint extensions via `segment_persistence`. -/
private lemma midpoints_compare {K : Type} [Field K] {S : Type} (PS : PriceSystem K S)
    {k₁ k₂ m₁ m₂ : ℕ} (hk₁ : 1 < k₁) (hk₂ : 1 < k₂)
    (base₁ : Fin k₁ → S) (base₂ : Fin k₂ → S)
    (pairs₁ : Fin m₁ → Fin k₁ × Fin k₁) (pairs₂ : Fin m₂ → Fin k₂ × Fin k₂)
    (P₁ : Price K (k₁ + m₁) (by omega)) (P₂ : Price K (k₂ + m₂) (by omega))
    (hExt₁ : (PS.price hk₁ base₁).Extends P₁)
    (hExt₂ : (PS.price hk₂ base₂).Extends P₂)
    (hmid₁ : ∀ r : Fin m₁,
      let a := Fin.castAdd m₁ (pairs₁ r).1
      let b := Fin.castAdd m₁ (pairs₁ r).2
      let z := Fin.natAdd k₁ r
      P₁.dist a z = (1 / 2 : ℝ) * P₁.dist a b ∧ P₁.dist z b = (1 / 2 : ℝ) * P₁.dist a b)
    (hmid₂ : ∀ r : Fin m₂,
      let a := Fin.castAdd m₂ (pairs₂ r).1
      let b := Fin.castAdd m₂ (pairs₂ r).2
      let z := Fin.natAdd k₂ r
      P₂.dist a z = (1 / 2 : ℝ) * P₂.dist a b ∧ P₂.dist z b = (1 / 2 : ℝ) * P₂.dist a b)
    (g₀ : Fin k₁ → Fin k₂) (g₁ : Fin m₁ → Fin m₂)
    (hg_base : base₂ ∘ g₀ = base₁)
    (hg_pairs : ∀ r : Fin m₁, pairs₂ (g₁ r) = (g₀ (pairs₁ r).1, g₀ (pairs₁ r).2)) :
    let g : Fin (k₁ + m₁) → Fin (k₂ + m₂) :=
      Fin.addCases (fun i => Fin.castAdd m₂ (g₀ i)) (fun r => Fin.natAdd k₂ (g₁ r))
    ∀ T : MME.TensorObj K (k₁ + m₁), T.t ≠ 0 → P₁.eval T = P₂.eval (relabelObj K g T) := by
  intro g
  have haux : ∀ j : ℕ, (hj : j ≤ m₁) →
      let inc : Fin (k₁ + j) → Fin (k₁ + m₁) := Fin.castLE (by omega)
      ∀ X : MME.TensorObj K (k₁ + j), X.t ≠ 0 →
        P₁.eval (relabelObj K inc X) = P₂.eval (relabelObj K (g ∘ inc) X) := by
    intro j
    induction j with
    | zero =>
      intro _ inc X hX
      have hinc : inc = Fin.castAdd m₁ := by funext i; exact Fin.ext rfl
      have hg0 : g ∘ inc = Fin.castAdd m₂ ∘ g₀ := by
        funext i
        have hi : inc i = Fin.castAdd m₁ i := Fin.ext rfl
        simp only [Function.comp_apply, hi, g, Fin.addCases_left]
      rw [hg0, hinc, hExt₁ X hX, ← price_eval_relabel_comp P₂ g₀ (Fin.castAdd m₂) X hX,
        hExt₂ _ ((relabelObj_t_ne_zero_iff g₀ X).mpr hX),
        ← PS.relabel hk₁ hk₂ g₀ base₂ X hX, hg_base]
    | succ j ih =>
      intro hj inc X hX
      have hj' : j ≤ m₁ := by omega
      let inc' : Fin (k₁ + j) → Fin (k₁ + m₁) := Fin.castLE (by omega)
      obtain ⟨H₁, _, hH₁⟩ := price_basics.2.2.2.1 K (by omega : 1 < k₁ + m₁)
        (by omega : 1 < (k₁ + j) + 1) inc P₁
      obtain ⟨H₂, _, hH₂⟩ := price_basics.2.2.2.1 K (by omega : 1 < k₂ + m₂)
        (by omega : 1 < (k₁ + j) + 1) (g ∘ inc) P₂
      have hinc_comp : inc ∘ Fin.castAdd 1 = inc' := by funext s; exact Fin.ext rfl
      have hEq_prev : ∀ Y : MME.TensorObj K (k₁ + j), Y.t ≠ 0 →
          H₁.eval (relabelObj K (Fin.castAdd 1) Y) = H₂.eval (relabelObj K (Fin.castAdd 1) Y) := by
        intro Y hY
        rw [hH₁ _ ((relabelObj_t_ne_zero_iff _ Y).mpr hY),
          hH₂ _ ((relabelObj_t_ne_zero_iff _ Y).mpr hY),
          price_eval_relabel_comp P₁ (Fin.castAdd 1) inc Y hY,
          price_eval_relabel_comp P₂ (Fin.castAdd 1) (g ∘ inc) Y hY,
          hinc_comp]
        exact ih hj' Y hY
      let r : Fin m₁ := ⟨j, hj⟩
      let a : Fin (k₁ + j) := Fin.castAdd j (pairs₁ r).1
      let b : Fin (k₁ + j) := Fin.castAdd j (pairs₁ r).2
      let a' : Fin ((k₁ + j) + 1) := Fin.castAdd 1 a
      let b' : Fin ((k₁ + j) + 1) := Fin.castAdd 1 b
      let y : Fin ((k₁ + j) + 1) := Fin.last (k₁ + j)
      have hinc_a : inc a' = Fin.castAdd m₁ (pairs₁ r).1 := Fin.ext rfl
      have hinc_b : inc b' = Fin.castAdd m₁ (pairs₁ r).2 := Fin.ext rfl
      have hinc_y : inc y = Fin.natAdd k₁ r := Fin.ext (by simp [inc, y, r])
      have hg_a : (g ∘ inc) a' = Fin.castAdd m₂ (pairs₂ (g₁ r)).1 := by
        simp only [Function.comp_apply, hinc_a, g, Fin.addCases_left, hg_pairs r]
      have hg_b : (g ∘ inc) b' = Fin.castAdd m₂ (pairs₂ (g₁ r)).2 := by
        simp only [Function.comp_apply, hinc_b, g, Fin.addCases_left, hg_pairs r]
      have hg_y : (g ∘ inc) y = Fin.natAdd k₂ (g₁ r) := by
        simp only [Function.comp_apply, hinc_y, g, Fin.addCases_right]
      have h1_ab : H₁.dist a' b' = PS.dist (base₁ (pairs₁ r).1) (base₁ (pairs₁ r).2) := by
        rw [price_pullback_dist inc P₁ H₁ hH₁, hinc_a, hinc_b, price_extends_dist hExt₁,
          PS.price_dist_eq]
      have h2_ab : H₂.dist a' b' = PS.dist (base₁ (pairs₁ r).1) (base₁ (pairs₁ r).2) := by
        rw [price_pullback_dist (g ∘ inc) P₂ H₂ hH₂, hg_a, hg_b, price_extends_dist hExt₂,
          PS.price_dist_eq, hg_pairs r]
        change PS.dist ((base₂ ∘ g₀) (pairs₁ r).1) ((base₂ ∘ g₀) (pairs₁ r).2) = _
        rw [hg_base]
      have h1_ay : H₁.dist a' y = (1 / 2 : ℝ) * H₁.dist a' b' := by
        rw [price_pullback_dist inc P₁ H₁ hH₁, price_pullback_dist inc P₁ H₁ hH₁,
          hinc_a, hinc_b, hinc_y]
        exact (hmid₁ r).1
      have h1_yb : H₁.dist y b' = (1 / 2 : ℝ) * H₁.dist a' b' := by
        rw [price_pullback_dist inc P₁ H₁ hH₁, price_pullback_dist inc P₁ H₁ hH₁,
          hinc_a, hinc_b, hinc_y]
        exact (hmid₁ r).2
      have h2_ay : H₂.dist a' y = (1 / 2 : ℝ) * H₂.dist a' b' := by
        rw [price_pullback_dist (g ∘ inc) P₂ H₂ hH₂, price_pullback_dist (g ∘ inc) P₂ H₂ hH₂,
          hg_a, hg_b, hg_y]
        exact (hmid₂ (g₁ r)).1
      have h2_yb : H₂.dist y b' = (1 / 2 : ℝ) * H₂.dist a' b' := by
        rw [price_pullback_dist (g ∘ inc) P₂ H₂ hH₂, price_pullback_dist (g ∘ inc) P₂ H₂ hH₂,
          hg_a, hg_b, hg_y]
        exact (hmid₂ (g₁ r)).2
      have hle12 := segment_persistence (by omega : 1 < k₁ + j) (fun _ : Fin 1 => (1 : ℝ))
        H₁ (fun _ : Fin 1 => H₂) (fun _ => by norm_num)
        (fun Y hY => by simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]; exact (hEq_prev Y hY).le)
        ⟨a, b, by linarith, by simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]; linarith,
               by simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]; linarith⟩
        X hX
      have hle21 := segment_persistence (by omega : 1 < k₁ + j) (fun _ : Fin 1 => (1 : ℝ))
        H₂ (fun _ : Fin 1 => H₁) (fun _ => by norm_num)
        (fun Y hY => by simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]; exact (hEq_prev Y hY).ge)
        ⟨a, b, by linarith, by simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]; linarith,
               by simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]; linarith⟩
        X hX
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at hle12 hle21
      rw [← hH₁ X hX, ← hH₂ X hX]
      exact le_antisymm hle12 hle21
  intro T hT
  have h := haux m₁ (le_refl m₁) T hT
  have hcast_id : (Fin.castLE (le_refl (k₁ + m₁)) : Fin (k₁ + m₁) → Fin (k₁ + m₁)) = id := by
    funext s; exact Fin.ext rfl
  rw [hcast_id, price_eval_relabel_id P₁ T hT] at h
  exact h

private def adjoinBaseOf {S : Type} {d : ℕ} (y : Fin d → S ⊕ (S × S)) : Fin (2 * d) → S :=
  Fin.addCases (fun i => match y i with | Sum.inl s => s | Sum.inr p => p.1)
    (fun i => match y i with | Sum.inl s => s | Sum.inr p => p.2) ∘ Fin.cast (two_mul d)

private def adjoinPairsOf (d : ℕ) : Fin d → Fin (2 * d) × Fin (2 * d) := fun i =>
  (Fin.cast (two_mul d).symm (Fin.castAdd d i), Fin.cast (two_mul d).symm (Fin.natAdd d i))

private def adjoinPickOf {S : Type} {d : ℕ} (y : Fin d → S ⊕ (S × S)) : Fin d → Fin (2 * d + d) :=
  fun i => match y i with
    | Sum.inl _ => Fin.castAdd d (Fin.cast (two_mul d).symm (Fin.castAdd d i))
    | Sum.inr _ => Fin.natAdd (2 * d) i

private noncomputable def adjoinPbig {K : Type} [Field K] {S : Type}
    (PS : PriceSystem K S) {d : ℕ} (hd : 1 < d) (y : Fin d → S ⊕ (S × S)) :
    Price K (2 * d + d) (by omega) :=
  Classical.choose (adjoinMidpointsTuple (by omega : 1 < 2 * d)
    (PS.price (by omega : 1 < 2 * d) (adjoinBaseOf y)) d (adjoinPairsOf d))

private lemma adjoinPbig_spec {K : Type} [Field K] {S : Type}
    (PS : PriceSystem K S) {d : ℕ} (hd : 1 < d) (y : Fin d → S ⊕ (S × S)) :
    (PS.price (by omega : 1 < 2 * d) (adjoinBaseOf y)).Extends (adjoinPbig PS hd y) ∧
    ∀ r : Fin d,
      let a := Fin.castAdd d (adjoinPairsOf d r).1
      let b := Fin.castAdd d (adjoinPairsOf d r).2
      let z := Fin.natAdd (2 * d) r
      (adjoinPbig PS hd y).dist a z = (1 / 2 : ℝ) * (adjoinPbig PS hd y).dist a b ∧
      (adjoinPbig PS hd y).dist z b = (1 / 2 : ℝ) * (adjoinPbig PS hd y).dist a b :=
  Classical.choose_spec (adjoinMidpointsTuple (by omega : 1 < 2 * d)
    (PS.price (by omega : 1 < 2 * d) (adjoinBaseOf y)) d (adjoinPairsOf d))

/-- One-step midpoint adjunction `S ↦ S ⊕ (S × S)` on a compatible price system. -/
private noncomputable def adjoinMidpoints {K : Type} [Field K] {S : Type}
    (PS : PriceSystem K S) : PriceSystem K (S ⊕ (S × S)) where
  price {d} hd y :=
    Classical.choose (price_basics.2.2.2.1 K (by omega : 1 < 2 * d + d) hd (adjoinPickOf y)
      (adjoinPbig PS hd y))
  relabel {d d'} hd hd' f x T hT := by
    have hsp1 := (Classical.choose_spec
      (price_basics.2.2.2.1 K (by omega : 1 < 2 * d + d) hd (adjoinPickOf (x ∘ f))
        (adjoinPbig PS hd (x ∘ f)))).2
    have hsp2 := (Classical.choose_spec
      (price_basics.2.2.2.1 K (by omega : 1 < 2 * d' + d') hd' (adjoinPickOf x)
        (adjoinPbig PS hd' x))).2
    rw [hsp1 T hT, hsp2 (relabelObj K f T) ((relabelObj_t_ne_zero_iff f T).mpr hT),
      price_eval_relabel_comp (adjoinPbig PS hd' x) f (adjoinPickOf x) T hT]
    let g₀ : Fin (2 * d) → Fin (2 * d') := fun j =>
      Fin.cast (two_mul d').symm
        (Fin.addCases (fun i => Fin.castAdd d' (f i)) (fun i => Fin.natAdd d' (f i))
          (Fin.cast (two_mul d) j))
    have hg₀_left : ∀ i : Fin d,
        g₀ (Fin.cast (two_mul d).symm (Fin.castAdd d i)) =
          Fin.cast (two_mul d').symm (Fin.castAdd d' (f i)) := by
      intro i
      dsimp only [g₀]
      have h1 : Fin.cast (two_mul d) (Fin.cast (two_mul d).symm (Fin.castAdd d i)) =
          Fin.castAdd d i := Fin.ext rfl
      rw [h1, Fin.addCases_left]
    have hg₀_right : ∀ i : Fin d,
        g₀ (Fin.cast (two_mul d).symm (Fin.natAdd d i)) =
          Fin.cast (two_mul d').symm (Fin.natAdd d' (f i)) := by
      intro i
      dsimp only [g₀]
      have h1 : Fin.cast (two_mul d) (Fin.cast (two_mul d).symm (Fin.natAdd d i)) =
          Fin.natAdd d i := Fin.ext rfl
      rw [h1, Fin.addCases_right]
    have hg_base : adjoinBaseOf x ∘ g₀ = adjoinBaseOf (x ∘ f) := by
      funext j
      have hj : j = Fin.cast (two_mul d).symm (Fin.cast (two_mul d) j) := Fin.ext rfl
      rw [hj]
      refine Fin.addCases (m := d) (n := d) ?_ ?_ (Fin.cast (two_mul d) j)
      · intro i
        simp only [Function.comp_apply, hg₀_left i, adjoinBaseOf]
        have h1 : Fin.cast (two_mul d') (Fin.cast (two_mul d').symm (Fin.castAdd d' (f i))) =
            Fin.castAdd d' (f i) := Fin.ext rfl
        have h2 : Fin.cast (two_mul d) (Fin.cast (two_mul d).symm (Fin.castAdd d i)) =
            Fin.castAdd d i := Fin.ext rfl
        rw [h1, h2, Fin.addCases_left, Fin.addCases_left]
      · intro i
        simp only [Function.comp_apply, hg₀_right i, adjoinBaseOf]
        have h1 : Fin.cast (two_mul d') (Fin.cast (two_mul d').symm (Fin.natAdd d' (f i))) =
            Fin.natAdd d' (f i) := Fin.ext rfl
        have h2 : Fin.cast (two_mul d) (Fin.cast (two_mul d).symm (Fin.natAdd d i)) =
            Fin.natAdd d i := Fin.ext rfl
        rw [h1, h2, Fin.addCases_right, Fin.addCases_right]
    have hg_pairs : ∀ r : Fin d,
        adjoinPairsOf d' (f r) = (g₀ (adjoinPairsOf d r).1, g₀ (adjoinPairsOf d r).2) := by
      intro r
      exact Prod.ext (hg₀_left r).symm (hg₀_right r).symm
    have hcmp := midpoints_compare PS (by omega : 1 < 2 * d) (by omega : 1 < 2 * d')
      (adjoinBaseOf (x ∘ f)) (adjoinBaseOf x) (adjoinPairsOf d) (adjoinPairsOf d')
      (adjoinPbig PS hd (x ∘ f)) (adjoinPbig PS hd' x)
      (adjoinPbig_spec PS hd (x ∘ f)).1 (adjoinPbig_spec PS hd' x).1
      (adjoinPbig_spec PS hd (x ∘ f)).2 (adjoinPbig_spec PS hd' x).2 g₀ f hg_base hg_pairs
      (relabelObj K (adjoinPickOf (x ∘ f)) T) ((relabelObj_t_ne_zero_iff _ T).mpr hT)
    rw [hcmp, price_eval_relabel_comp (adjoinPbig PS hd' x) (adjoinPickOf (x ∘ f)) _ T hT]
    have hcomp :
        Fin.addCases (fun i => Fin.castAdd d' (g₀ i)) (fun r => Fin.natAdd (2 * d') (f r)) ∘
          adjoinPickOf (x ∘ f) = adjoinPickOf x ∘ f := by
      funext i
      simp only [Function.comp_apply, adjoinPickOf]
      cases hxi : x (f i)
      · rw [Fin.addCases_left, hg₀_left i]
      · rw [Fin.addCases_right]
    rw [hcomp]

/-- `adjoinMidpoints PS` preserves all finite-tuple prices on `Sum.inl`. -/
private lemma adjoinMidpoints_inl {K : Type} [Field K] {S : Type}
    (PS : PriceSystem K S) {d : ℕ} (hd : 1 < d) (x : Fin d → S)
    (T : MME.TensorObj K d) (hT : T.t ≠ 0) :
    ((adjoinMidpoints PS).price hd (Sum.inl ∘ x)).eval T = (PS.price hd x).eval T := by
  have hspec := (Classical.choose_spec
    (price_basics.2.2.2.1 K (by omega : 1 < 2 * d + d) hd (adjoinPickOf (Sum.inl ∘ x))
      (adjoinPbig PS hd (Sum.inl ∘ x)))).2
  change (Classical.choose (price_basics.2.2.2.1 K (by omega : 1 < 2 * d + d) hd
    (adjoinPickOf (Sum.inl ∘ x)) (adjoinPbig PS hd (Sum.inl ∘ x)))).eval T = _
  rw [hspec T hT]
  let inc0 : Fin d → Fin (2 * d) := fun i => Fin.cast (two_mul d).symm (Fin.castAdd d i)
  have hpick : adjoinPickOf (Sum.inl ∘ x) = Fin.castAdd d ∘ inc0 := by funext i; rfl
  have hbase : adjoinBaseOf (Sum.inl ∘ x) ∘ inc0 = x := by
    funext i
    simp only [Function.comp_apply, adjoinBaseOf, inc0]
    have h1 : Fin.cast (two_mul d) (Fin.cast (two_mul d).symm (Fin.castAdd d i)) =
        Fin.castAdd d i := Fin.ext rfl
    rw [h1, Fin.addCases_left]
  rw [hpick, ← price_eval_relabel_comp _ inc0 (Fin.castAdd d) T hT,
    (adjoinPbig_spec PS hd (Sum.inl ∘ x)).1 _ ((relabelObj_t_ne_zero_iff inc0 T).mpr hT),
    ← PS.relabel hd (by omega : 1 < 2 * d) inc0 (adjoinBaseOf (Sum.inl ∘ x)) T hT, hbase]

/-- In `adjoinMidpoints PS`, `Sum.inr (a, b)` is an exact midpoint of `Sum.inl a` and `Sum.inl b`. -/
private lemma adjoinMidpoints_mid_dist {K : Type} [Field K] {S : Type}
    (PS : PriceSystem K S) (a b : S) :
    (adjoinMidpoints PS).dist (Sum.inl a) (Sum.inr (a, b)) = (1 / 2 : ℝ) * PS.dist a b ∧
    (adjoinMidpoints PS).dist (Sum.inr (a, b)) (Sum.inl b) = (1 / 2 : ℝ) * PS.dist a b := by
  let y : Fin 3 → S ⊕ (S × S) := ![Sum.inl a, Sum.inl b, Sum.inr (a, b)]
  have hd02 : ((adjoinMidpoints PS).price (by omega : 1 < 3) y).dist 0 2 =
      (adjoinMidpoints PS).dist (Sum.inl a) (Sum.inr (a, b)) :=
    (adjoinMidpoints PS).price_dist_eq (by omega) y 0 2
  have hd21 : ((adjoinMidpoints PS).price (by omega : 1 < 3) y).dist 2 1 =
      (adjoinMidpoints PS).dist (Sum.inr (a, b)) (Sum.inl b) :=
    (adjoinMidpoints PS).price_dist_eq (by omega) y 2 1
  rw [← hd02, ← hd21]
  have hQspec := (Classical.choose_spec
    (price_basics.2.2.2.1 K (by omega : 1 < 2 * 3 + 3) (by omega : 1 < 3)
      (adjoinPickOf y) (adjoinPbig PS (by omega) y))).2
  have hQdist : ∀ i j : Fin 3,
      ((adjoinMidpoints PS).price (by omega : 1 < 3) y).dist i j =
        (adjoinPbig PS (by omega) y).dist (adjoinPickOf y i) (adjoinPickOf y j) :=
    fun i j => price_pullback_dist (adjoinPickOf y) (adjoinPbig PS (by omega) y)
      ((adjoinMidpoints PS).price (by omega) y) hQspec i j
  rw [hQdist 0 2, hQdist 2 1]
  set Pbig := adjoinPbig PS (by omega : 1 < 3) y
  have hPspec := adjoinPbig_spec PS (by omega : 1 < 3) y
  have hmid2 := hPspec.2 2
  have hp0 : adjoinPickOf y 0 = Fin.castAdd 3 (adjoinPairsOf 3 0).1 := rfl
  have hp1 : adjoinPickOf y 1 = Fin.castAdd 3 (adjoinPairsOf 3 1).1 := rfl
  have hp2 : adjoinPickOf y 2 = Fin.natAdd (2 * 3) 2 := rfl
  have h0a : Pbig.dist (Fin.castAdd 3 (adjoinPairsOf 3 0).1) (Fin.castAdd 3 (adjoinPairsOf 3 2).1) = 0 := by
    rw [price_extends_dist hPspec.1, PS.price_dist_eq]
    change PS.dist a a = 0; exact PS.dist_self a
  have h1b : Pbig.dist (Fin.castAdd 3 (adjoinPairsOf 3 1).1) (Fin.castAdd 3 (adjoinPairsOf 3 2).2) = 0 := by
    rw [price_extends_dist hPspec.1, PS.price_dist_eq]
    change PS.dist b b = 0; exact PS.dist_self b
  have hab : Pbig.dist (Fin.castAdd 3 (adjoinPairsOf 3 2).1) (Fin.castAdd 3 (adjoinPairsOf 3 2).2) = PS.dist a b := by
    rw [price_extends_dist hPspec.1, PS.price_dist_eq]; rfl
  rw [hp0, hp1, hp2]
  have htri0a := price_dist_tri Pbig (Fin.castAdd 3 (adjoinPairsOf 3 0).1)
    (Fin.castAdd 3 (adjoinPairsOf 3 2).1) (Fin.natAdd (2 * 3) 2)
  have htri0b := price_dist_tri Pbig (Fin.castAdd 3 (adjoinPairsOf 3 2).1)
    (Fin.castAdd 3 (adjoinPairsOf 3 0).1) (Fin.natAdd (2 * 3) 2)
  have htri1a := price_dist_tri Pbig (Fin.natAdd (2 * 3) 2)
    (Fin.castAdd 3 (adjoinPairsOf 3 2).2) (Fin.castAdd 3 (adjoinPairsOf 3 1).1)
  have htri1b := price_dist_tri Pbig (Fin.natAdd (2 * 3) 2)
    (Fin.castAdd 3 (adjoinPairsOf 3 1).1) (Fin.castAdd 3 (adjoinPairsOf 3 2).2)
  have hsym0 := price_dist_symm Pbig (Fin.castAdd 3 (adjoinPairsOf 3 0).1)
    (Fin.castAdd 3 (adjoinPairsOf 3 2).1)
  have hsym1 := price_dist_symm Pbig (Fin.castAdd 3 (adjoinPairsOf 3 1).1)
    (Fin.castAdd 3 (adjoinPairsOf 3 2).2)
  dsimp only at hmid2
  exact ⟨by linarith, by linarith⟩

/-! ### Countable midpoint closure `Σ n, IterType S₀ n` -/

private def IterType (S₀ : Type) : ℕ → Type
  | 0 => S₀
  | n + 1 => IterType S₀ n ⊕ (IterType S₀ n × IterType S₀ n)

private noncomputable def iterPS {K : Type} [Field K] {S₀ : Type}
    (PS₀ : PriceSystem K S₀) : ∀ n : ℕ, PriceSystem K (IterType S₀ n)
  | 0 => PS₀
  | n + 1 => adjoinMidpoints (iterPS PS₀ n)

private def iterLift {S₀ : Type} : ∀ {m n : ℕ}, m ≤ n → IterType S₀ m → IterType S₀ n
  | m, n, h, x =>
    if hmn : m = n then hmn ▸ x
    else
      match n, h, hmn with
      | n' + 1, h, _ => Sum.inl (iterLift (by omega : m ≤ n') x)
      | 0, h, hmn => absurd (Nat.eq_zero_of_le_zero h) hmn

private lemma iterLift_refl {S₀ : Type} (n : ℕ) (x : IterType S₀ n) :
    iterLift (le_refl n) x = x := by
  unfold iterLift; simp

private lemma iterLift_succ {S₀ : Type} {m n : ℕ} (h : m ≤ n) (x : IterType S₀ m) :
    iterLift (h.trans (Nat.le_succ n)) x = Sum.inl (iterLift h x) := by
  conv_lhs => unfold iterLift
  rw [dif_neg (by omega : m ≠ n + 1)]

private lemma iterLift_comp {S₀ : Type} {m n p : ℕ} (h1 : m ≤ n) (h2 : n ≤ p)
    (x : IterType S₀ m) :
    iterLift h2 (iterLift h1 x) = iterLift (h1.trans h2) x := by
  induction p with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero (h1.trans h2)
    have hn : n = 0 := Nat.eq_zero_of_le_zero h2
    subst hm hn
    simp [iterLift_refl]
  | succ p ih =>
    by_cases hnp : n = p + 1
    · subst hnp; exact iterLift_refl _ _
    · have h2' : n ≤ p := by omega
      rw [iterLift_succ h2', iterLift_succ (h1.trans h2'), ih h2']

private lemma iterPS_lift {K : Type} [Field K] {S₀ : Type}
    (PS₀ : PriceSystem K S₀) {m n : ℕ} (h : m ≤ n) {d : ℕ} (hd : 1 < d)
    (x : Fin d → IterType S₀ m) (T : MME.TensorObj K d) (hT : T.t ≠ 0) :
    ((iterPS PS₀ n).price hd (iterLift h ∘ x)).eval T = ((iterPS PS₀ m).price hd x).eval T := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm
    have hfun : iterLift h ∘ x = x := funext fun i => iterLift_refl 0 (x i)
    rw [hfun]
  | succ n ih =>
    by_cases hmn : m = n + 1
    · subst hmn
      have hfun : iterLift h ∘ x = x := funext fun i => iterLift_refl _ (x i)
      rw [hfun]
    · have h' : m ≤ n := by omega
      have hfun : iterLift h ∘ x = Sum.inl ∘ (iterLift h' ∘ x) :=
        funext fun i => iterLift_succ h' (x i)
      rw [hfun]
      change ((adjoinMidpoints (iterPS PS₀ n)).price hd (Sum.inl ∘ (iterLift h' ∘ x))).eval T = _
      rw [adjoinMidpoints_inl (iterPS PS₀ n) hd (iterLift h' ∘ x) T hT, ih h']

/-- Compatible price system on the disjoint union `Σ n : ℕ, IterType S₀ n`. -/
private noncomputable def rawPS {K : Type} [Field K] {S₀ : Type}
    (PS₀ : PriceSystem K S₀) : PriceSystem K (Σ n : ℕ, IterType S₀ n) where
  price {d} hd x :=
    let N := Finset.univ.sup (fun i : Fin d => (x i).1)
    (iterPS PS₀ N).price hd (fun i => iterLift (Finset.le_sup (f := fun j => (x j).1) (Finset.mem_univ i)) (x i).2)
  relabel {d d'} hd hd' f x T hT := by
    let N₁ := Finset.univ.sup (fun i : Fin d => ((x ∘ f) i).1)
    let N₂ := Finset.univ.sup (fun j : Fin d' => (x j).1)
    have hN : N₁ ≤ N₂ := Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun j : Fin d' => (x j).1) (Finset.mem_univ (f i))
    let y₁ : Fin d → IterType S₀ N₁ := fun i =>
      iterLift (Finset.le_sup (f := fun k => ((x ∘ f) k).1) (Finset.mem_univ i)) (x (f i)).2
    let y₂ : Fin d' → IterType S₀ N₂ := fun j =>
      iterLift (Finset.le_sup (f := fun k => (x k).1) (Finset.mem_univ j)) (x j).2
    have hcomp : iterLift hN ∘ y₁ = y₂ ∘ f := by
      funext i
      simp only [Function.comp_apply, y₁, y₂]
      exact iterLift_comp _ _ _
    change ((iterPS PS₀ N₁).price hd y₁).eval T = ((iterPS PS₀ N₂).price hd' y₂).eval (relabelObj K f T)
    rw [← iterPS_lift PS₀ hN hd y₁ T hT, hcomp]
    exact (iterPS PS₀ N₂).relabel hd hd' f y₂ T hT

private lemma rawPS_eval_level {K : Type} [Field K] {S₀ : Type}
    (PS₀ : PriceSystem K S₀) {d : ℕ} (hd : 1 < d) (x : Fin d → Σ n : ℕ, IterType S₀ n)
    (N : ℕ) (hN : ∀ i : Fin d, (x i).1 ≤ N) (T : MME.TensorObj K d) (hT : T.t ≠ 0) :
    ((rawPS PS₀).price hd x).eval T =
      ((iterPS PS₀ N).price hd (fun i => iterLift (hN i) (x i).2)).eval T := by
  let N₀ := Finset.univ.sup (fun i : Fin d => (x i).1)
  have hle : N₀ ≤ N := Finset.sup_le fun i _ => hN i
  let y₀ : Fin d → IterType S₀ N₀ := fun i =>
    iterLift (Finset.le_sup (f := fun k => (x k).1) (Finset.mem_univ i)) (x i).2
  have hcomp : iterLift hle ∘ y₀ = fun i => iterLift (hN i) (x i).2 := by
    funext i; exact iterLift_comp _ _ _
  change ((iterPS PS₀ N₀).price hd y₀).eval T = _
  rw [← hcomp]
  exact (iterPS_lift PS₀ hle hd y₀ T hT).symm

private lemma rawPS_zero {K : Type} [Field K] {S₀ : Type}
    (PS₀ : PriceSystem K S₀) {d : ℕ} (hd : 1 < d) (x : Fin d → S₀)
    (T : MME.TensorObj K d) (hT : T.t ≠ 0) :
    ((rawPS PS₀).price hd (fun i => ⟨0, x i⟩)).eval T = (PS₀.price hd x).eval T := by
  rw [rawPS_eval_level PS₀ hd _ 0 (fun _ => le_refl 0) T hT]
  have hfun : (fun i : Fin d => iterLift (le_refl 0) (x i)) = x := funext fun i => iterLift_refl 0 (x i)
  rw [hfun]; rfl

private def rawMid {S₀ : Type} (x y : Σ n : ℕ, IterType S₀ n) : Σ n : ℕ, IterType S₀ n :=
  let N := max x.1 y.1
  ⟨N + 1, Sum.inr (iterLift (le_max_left x.1 y.1) x.2, iterLift (le_max_right x.1 y.1) y.2)⟩

private lemma rawMid_dist {K : Type} [Field K] {S₀ : Type}
    (PS₀ : PriceSystem K S₀) (x y : Σ n : ℕ, IterType S₀ n) :
    (rawPS PS₀).dist x (rawMid x y) = (1 / 2 : ℝ) * (rawPS PS₀).dist x y ∧
    (rawPS PS₀).dist (rawMid x y) y = (1 / 2 : ℝ) * (rawPS PS₀).dist x y := by
  let N := max x.1 y.1
  let x' : IterType S₀ N := iterLift (le_max_left x.1 y.1) x.2
  let y' : IterType S₀ N := iterLift (le_max_right x.1 y.1) y.2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdist_xy : (rawPS PS₀).dist x y = (iterPS PS₀ N).dist x' y' := by
    have h := rawPS_eval_level PS₀ (by omega : 1 < 2) ![x, y] N
      (fun i => by fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _])
      (edgeObj K 2 0 1 2) (edgeObj_t_ne_zero 0 1 (by omega))
    have hfun : (fun i : Fin 2 => iterLift (by fin_cases i <;> [exact le_max_left x.1 y.1; exact le_max_right x.1 y.1])
        ((![x, y] : Fin 2 → Σ n, IterType S₀ n) i).2) = (![x', y'] : Fin 2 → IterType S₀ N) := by
      funext i; fin_cases i <;> rfl
    rw [hfun, price_eval_edgeObj _ 0 1 (by omega), price_eval_edgeObj _ 0 1 (by omega), Nat.cast_ofNat] at h
    exact mul_right_cancel₀ hlog2.ne' h
  have hdist_xm : (rawPS PS₀).dist x (rawMid x y) =
      (adjoinMidpoints (iterPS PS₀ N)).dist (Sum.inl x') (Sum.inr (x', y')) := by
    have h := rawPS_eval_level PS₀ (by omega : 1 < 2) ![x, rawMid x y] (N + 1)
      (fun i => by fin_cases i <;> [exact (le_max_left x.1 y.1).trans (Nat.le_succ N); exact le_refl _])
      (edgeObj K 2 0 1 2) (edgeObj_t_ne_zero 0 1 (by omega))
    have hfun : (fun i : Fin 2 => iterLift (by fin_cases i <;> [exact (le_max_left x.1 y.1).trans (Nat.le_succ N); exact le_refl (N + 1)])
        ((![x, rawMid x y] : Fin 2 → Σ n, IterType S₀ n) i).2) =
        (![Sum.inl x', Sum.inr (x', y')] : Fin 2 → IterType S₀ (N + 1)) := by
      funext i; fin_cases i
      · exact iterLift_succ (le_max_left x.1 y.1) x.2
      · exact iterLift_refl (N + 1) (Sum.inr (x', y'))
    rw [hfun, price_eval_edgeObj _ 0 1 (by omega), price_eval_edgeObj _ 0 1 (by omega), Nat.cast_ofNat] at h
    exact mul_right_cancel₀ hlog2.ne' h
  have hdist_my : (rawPS PS₀).dist (rawMid x y) y =
      (adjoinMidpoints (iterPS PS₀ N)).dist (Sum.inr (x', y')) (Sum.inl y') := by
    have h := rawPS_eval_level PS₀ (by omega : 1 < 2) ![rawMid x y, y] (N + 1)
      (fun i => by fin_cases i <;> [exact le_refl _; exact (le_max_right x.1 y.1).trans (Nat.le_succ N)])
      (edgeObj K 2 0 1 2) (edgeObj_t_ne_zero 0 1 (by omega))
    have hfun : (fun i : Fin 2 => iterLift (by fin_cases i <;> [exact le_refl (N + 1); exact (le_max_right x.1 y.1).trans (Nat.le_succ N)])
        ((![rawMid x y, y] : Fin 2 → Σ n, IterType S₀ n) i).2) =
        (![Sum.inr (x', y'), Sum.inl y'] : Fin 2 → IterType S₀ (N + 1)) := by
      funext i; fin_cases i
      · exact iterLift_refl (N + 1) (Sum.inr (x', y'))
      · exact iterLift_succ (le_max_right x.1 y.1) y.2
    rw [hfun, price_eval_edgeObj _ 0 1 (by omega), price_eval_edgeObj _ 0 1 (by omega), Nat.cast_ofNat] at h
    exact mul_right_cancel₀ hlog2.ne' h
  rw [hdist_xy, hdist_xm, hdist_my]
  exact adjoinMidpoints_mid_dist (iterPS PS₀ N) x' y'

private lemma rawMid_busemann {K : Type} [Field K] {S₀ : Type}
    (PS₀ : PriceSystem K S₀) (a b a' b' : Σ n : ℕ, IterType S₀ n) :
    (rawPS PS₀).dist (rawMid a b) (rawMid a' b') ≤
      (1 / 2 : ℝ) * (rawPS PS₀).dist a a' + (1 / 2 : ℝ) * (rawPS PS₀).dist b b' := by
  let pts : Fin 6 → Σ n : ℕ, IterType S₀ n := ![a, b, a', b', rawMid a b, rawMid a' b']
  let P := (rawPS PS₀).price (by omega : 1 < 6) pts
  have hd : ∀ i j : Fin 6, P.dist i j = (rawPS PS₀).dist (pts i) (pts j) :=
    (rawPS PS₀).price_dist_eq _ pts
  have h1 := rawMid_dist PS₀ a b
  have h2 := rawMid_dist PS₀ a' b'
  have hb := price_busemann_ineq P (1 / 2) (by norm_num) (by norm_num)
    (by rw [hd, hd]; exact h1.1)
    (by rw [hd, hd]; dsimp only [pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith [h1.2])
    (by rw [hd, hd]; exact h2.1)
    (by rw [hd, hd]; dsimp only [pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith [h2.2])
  rw [hd 4 5, hd 0 2, hd 1 3] at hb
  dsimp only [pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hb
  linarith

/-! ### Metric completion and geodesic segment construction -/

/-- Completes a midpoint-closed `PriceSystem` into a complete geodesic `SpectralSpace K`. -/
private lemma complete_spectral_space {K : Type} [Field K] {S : Type}
    (PS : PriceSystem K S) (mid : S → S → S)
    (hmid_dist : ∀ x y : S, PS.dist x (mid x y) = (1 / 2 : ℝ) * PS.dist x y ∧
      PS.dist (mid x y) y = (1 / 2 : ℝ) * PS.dist x y)
    (hmid_bus : ∀ a b a' b' : S,
      PS.dist (mid a b) (mid a' b') ≤ (1 / 2 : ℝ) * PS.dist a a' + (1 / 2 : ℝ) * PS.dist b b') :
    ∃ (X : SpectralSpace K) (ι : S → X.carrier),
      ∀ {d : ℕ} (hd : 1 < d) (x : Fin d → S) (T : MME.TensorObj K d),
        T.t ≠ 0 → (X.price hd (ι ∘ x)).eval T = (PS.price hd x).eval T := by
  let _ : PseudoMetricSpace S := PS.pseudoMetric
  let C := UniformSpace.Completion S
  let coeC : S → C := UniformSpace.Completion.coe'
  have hdist_coe : ∀ a b : S, dist (coeC a) (coeC b) = PS.dist a b :=
    fun a b => UniformSpace.Completion.dist_eq a b
  -- Choose an approximating sequence in `S` for every point `p : C`.
  have happrox_ex : ∀ p : C, ∃ s : ℕ → S, ∀ n : ℕ, dist (coeC (s n)) p < 1 / ((n : ℝ) + 1) := by
    intro p
    have hdense := Metric.denseRange_iff.mp (UniformSpace.Completion.denseRange_coe (α := S)) p
    have hstep : ∀ n : ℕ, ∃ y : S, dist (coeC y) p < 1 / ((n : ℝ) + 1) := fun n => by
      obtain ⟨y, hy⟩ := hdense (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨y, by rwa [dist_comm]⟩
    exact ⟨fun n => Classical.choose (hstep n), fun n => Classical.choose_spec (hstep n)⟩
  let seqOf : C → ℕ → S := fun p => Classical.choose (happrox_ex p)
  have hseq_dist : ∀ (p : C) (n : ℕ), dist (coeC (seqOf p n)) p < 1 / ((n : ℝ) + 1) :=
    fun p => Classical.choose_spec (happrox_ex p)
  have hseq_tendsto : ∀ p : C, Tendsto (fun n => coeC (seqOf p n)) atTop (𝓝 p) := by
    intro p
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => (hseq_dist p n).trans ?_⟩
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have h1 : 1 / ε < (N : ℝ) := hN
    have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h3 : 1 < ε * (N : ℝ) := (div_lt_iff₀ hε).mp h1 |> fun h => by linarith
    nlinarith
  -- Define limiting prices on `C` via `price_basics (5)` along `Ultrafilter.of atTop`.
  let uAt : Ultrafilter ℕ := Ultrafilter.of atTop
  have hprice_ex : ∀ {d : ℕ} (hd : 1 < d) (x : Fin d → C),
      ∃ P_lim : Price K d hd,
        ∀ T : MME.TensorObj K d, T.t ≠ 0 →
          Tendsto (fun n => (PS.price hd (fun i => seqOf (x i) n)).eval T) uAt (𝓝 (P_lim.eval T)) := by
    intro d hd x
    let Pn : ℕ → Price K d hd := fun n => PS.price hd (fun i => seqOf (x i) n)
    let M : ℝ := (Pn 0).scale + 2 * (d : ℝ)
    have hM0 : 0 ≤ M := by
      have : 0 ≤ (Pn 0).scale := price_scale_nonneg _
      positivity
    have hscale_le : ∀ n : ℕ, (Pn n).scale ≤ M := by
      intro n
      have hlip := PS.scale_lipschitz hd (fun i => seqOf (x i) n) (fun i => seqOf (x i) 0)
      have hsum : (∑ i : Fin d, PS.dist (seqOf (x i) n) (seqOf (x i) 0)) ≤ 2 * (d : ℝ) := by
        have hterm : ∀ i : Fin d, PS.dist (seqOf (x i) n) (seqOf (x i) 0) ≤ 2 := by
          intro i
          rw [← hdist_coe]
          have h1 := dist_triangle (coeC (seqOf (x i) n)) (x i) (coeC (seqOf (x i) 0))
          have h2 := hseq_dist (x i) n
          have h3 : dist (x i) (coeC (seqOf (x i) 0)) < 1 := by
            rw [dist_comm]; simpa using hseq_dist (x i) 0
          have h4 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
          linarith
        calc (∑ i : Fin d, PS.dist (seqOf (x i) n) (seqOf (x i) 0))
            ≤ ∑ _i : Fin d, (2 : ℝ) := Finset.sum_le_sum fun i _ => hterm i
          _ = 2 * (d : ℝ) := by simp [mul_comm]
      have hsub := (abs_le.mp hlip).2
      dsimp only [M]; linarith
    obtain ⟨Plim, _, _, hlim⟩ := price_basics.2.2.2.2.2.2.2.2 K hd uAt Pn M hM0 hscale_le
    exact ⟨Plim, hlim⟩
  let priceC : ∀ {d : ℕ} (hd : 1 < d), (Fin d → C) → Price K d hd :=
    fun hd x => Classical.choose (hprice_ex hd x)
  have hpriceC_uAt : ∀ {d : ℕ} (hd : 1 < d) (x : Fin d → C) (T : MME.TensorObj K d), T.t ≠ 0 →
      Tendsto (fun n => (PS.price hd (fun i => seqOf (x i) n)).eval T) uAt
        (𝓝 ((priceC hd x).eval T)) :=
    fun hd x => Classical.choose_spec (hprice_ex hd x)
  -- Key convergence lemma: ANY approximating sequence in `S` converges to `priceC` along `atTop`!
  have hpriceC_tendsto : ∀ {d : ℕ} (hd : 1 < d) (x : Fin d → C) (u : ℕ → Fin d → S),
      (∀ i : Fin d, Tendsto (fun n => coeC (u n i)) atTop (𝓝 (x i))) →
      ∀ T : MME.TensorObj K d, T.t ≠ 0 →
        Tendsto (fun n => (PS.price hd (u n)).eval T) atTop (𝓝 ((priceC hd x).eval T)) := by
    intro d hd x u hu T hT
    let L : ℝ := 1 + ∑ i : Fin d, |Real.log (Module.finrank K (T.V i) : ℝ)|
    have hL_pos : 0 < L := by
      have : 0 ≤ ∑ i : Fin d, |Real.log (Module.finrank K (T.V i) : ℝ)| :=
        Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith
    have hlip_u : ∀ a b : Fin d → S,
        dist ((PS.price hd a).eval T) ((PS.price hd b).eval T) ≤
          ∑ i : Fin d, dist (coeC (a i)) (coeC (b i)) * |Real.log (Module.finrank K (T.V i) : ℝ)| := by
      intro a b
      rw [Real.dist_eq]
      refine (PS.eval_lipschitz hd a b T hT).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [hdist_coe]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (PS.dist_nonneg _ _)
    -- First show `n ↦ (PS.price hd (u n)).eval T` is Cauchy in `ℝ`, hence converges to some `val`.
    have hcauchy : CauchySeq (fun n => (PS.price hd (u n)).eval T) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hN_ex : ∀ i : Fin d, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
          dist (coeC (u m i)) (coeC (u n i)) < ε / L := fun i =>
        Metric.cauchySeq_iff.mp (hu i).cauchySeq (ε / L) (div_pos hε hL_pos)
      choose Ni hNi using hN_ex
      refine ⟨Finset.univ.sup Ni, fun m hm n hn => (hlip_u (u m) (u n)).trans_lt ?_⟩
      have hstep : (∑ i : Fin d, dist (coeC (u m i)) (coeC (u n i)) *
            |Real.log (Module.finrank K (T.V i) : ℝ)|) ≤
          ∑ i : Fin d, (ε / L) * |Real.log (Module.finrank K (T.V i) : ℝ)| :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (le_of_lt (hNi i m ((Finset.le_sup (Finset.mem_univ i)).trans hm)
            n ((Finset.le_sup (Finset.mem_univ i)).trans hn))) (abs_nonneg _)
      rw [← Finset.mul_sum] at hstep
      have hsum_lt : (∑ i : Fin d, |Real.log (Module.finrank K (T.V i) : ℝ)|) < L := by
        dsimp only [L]; linarith
      calc _ ≤ (ε / L) * ∑ i : Fin d, |Real.log (Module.finrank K (T.V i) : ℝ)| := hstep
        _ < (ε / L) * L := mul_lt_mul_of_pos_left hsum_lt (div_pos hε hL_pos)
        _ = ε := div_mul_cancel₀ ε hL_pos.ne'
    obtain ⟨val, hval⟩ := cauchySeq_tendsto_of_complete hcauchy
    -- Show the difference between `u n` and `seqOf (x ·) n` tends to `0` along `atTop`.
    have hdiff0 : Tendsto (fun n =>
        (PS.price hd (u n)).eval T - (PS.price hd (fun i => seqOf (x i) n)).eval T)
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hN1 : ∀ i : Fin d, ∃ N : ℕ, ∀ n ≥ N,
          dist (coeC (u n i)) (coeC (seqOf (x i) n)) < ε / L := fun i => by
        have ht : Tendsto (fun n => dist (coeC (u n i)) (coeC (seqOf (x i) n))) atTop (𝓝 0) := by
          simpa [dist_self] using (hu i).dist (hseq_tendsto (x i))
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε / L) (div_pos hε hL_pos)
        refine ⟨N, fun n hn => ?_⟩
        have := hN n hn
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at this
      choose Ni hNi using hN1
      refine ⟨Finset.univ.sup Ni, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hle := hlip_u (u n) (fun i => seqOf (x i) n)
      rw [Real.dist_eq] at hle
      refine hle.trans_lt ?_
      have hstep : (∑ i : Fin d, dist (coeC (u n i)) (coeC (seqOf (x i) n)) *
            |Real.log (Module.finrank K (T.V i) : ℝ)|) ≤
          ∑ i : Fin d, (ε / L) * |Real.log (Module.finrank K (T.V i) : ℝ)| :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (le_of_lt (hNi i n ((Finset.le_sup (Finset.mem_univ i)).trans hn))) (abs_nonneg _)
      rw [← Finset.mul_sum] at hstep
      have hsum_lt : (∑ i : Fin d, |Real.log (Module.finrank K (T.V i) : ℝ)|) < L := by
        dsimp only [L]; linarith
      calc _ ≤ (ε / L) * ∑ i : Fin d, |Real.log (Module.finrank K (T.V i) : ℝ)| := hstep
        _ < (ε / L) * L := mul_lt_mul_of_pos_left hsum_lt (div_pos hε hL_pos)
        _ = ε := div_mul_cancel₀ ε hL_pos.ne'
    -- Compare limits along `uAt ≤ atTop`!
    have hu1 : Tendsto (fun n => (PS.price hd (u n)).eval T) uAt (𝓝 val) :=
      hval.mono_left (Ultrafilter.of_le atTop)
    have hu2 : Tendsto (fun n => (PS.price hd (u n)).eval T) uAt (𝓝 ((priceC hd x).eval T)) := by
      have hsum := (hdiff0.mono_left (Ultrafilter.of_le atTop)).add (hpriceC_uAt hd x T hT)
      simpa using hsum
    have hval_eq : val = (priceC hd x).eval T := tendsto_nhds_unique hu1 hu2
    rwa [hval_eq] at hval
  -- Derive `price_edge`, `price_relabel`, and `coe` preservation immediately!
  have hprice_edge : ∀ {d : ℕ} (hd : 1 < d) (x : Fin d → C) (i j : Fin d),
      (priceC hd x).dist i j = dist (x i) (x j) := by
    intro d hd x i j
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ht1 := hpriceC_tendsto hd x (fun n k => seqOf (x k) n) (fun k => hseq_tendsto (x k))
      (edgeObj K d i j 2) (edgeObj_t_ne_zero i j (by omega))
    have ht2 : Tendsto (fun n => (PS.price hd (fun k => seqOf (x k) n)).eval (edgeObj K d i j 2))
        atTop (𝓝 (dist (x i) (x j) * Real.log 2)) := by
      have hfun : (fun n => (PS.price hd (fun k => seqOf (x k) n)).eval (edgeObj K d i j 2)) =
          (fun n => dist (coeC (seqOf (x i) n)) (coeC (seqOf (x j) n)) * Real.log 2) := by
        funext n
        rw [price_eval_edgeObj _ i j (by omega), Nat.cast_ofNat, PS.price_dist_eq, ← hdist_coe]
      rw [hfun]
      exact ((hseq_tendsto (x i)).dist (hseq_tendsto (x j))).mul_const (Real.log 2)
    have heq := tendsto_nhds_unique ht1 ht2
    rw [price_eval_edgeObj _ i j (by omega), Nat.cast_ofNat] at heq
    exact mul_right_cancel₀ hlog2.ne' heq
  have hprice_relabel : ∀ {d d' : ℕ} (hd : 1 < d) (hd' : 1 < d')
      (f : Fin d → Fin d') (x : Fin d' → C) (T : MME.TensorObj K d),
      T.t ≠ 0 → (priceC hd (x ∘ f)).eval T = (priceC hd' x).eval (relabelObj K f T) := by
    intro d d' hd hd' f x T hT
    have ht1 := hpriceC_tendsto hd (x ∘ f) (fun n i => seqOf (x (f i)) n)
      (fun i => hseq_tendsto (x (f i))) T hT
    have ht2 := hpriceC_tendsto hd' x (fun n j => seqOf (x j) n)
      (fun j => hseq_tendsto (x j)) (relabelObj K f T) ((relabelObj_t_ne_zero_iff f T).mpr hT)
    have hfun : (fun n => (PS.price hd (fun i => seqOf (x (f i)) n)).eval T) =
        (fun n => (PS.price hd' (fun j => seqOf (x j) n)).eval (relabelObj K f T)) := by
      funext n
      exact PS.relabel hd hd' f (fun j => seqOf (x j) n) T hT
    rw [hfun] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have hprice_coe : ∀ {d : ℕ} (hd : 1 < d) (x : Fin d → S) (T : MME.TensorObj K d),
      T.t ≠ 0 → (priceC hd (coeC ∘ x)).eval T = (PS.price hd x).eval T := by
    intro d hd x T hT
    have ht := hpriceC_tendsto hd (coeC ∘ x) (fun _ => x) (fun _ => tendsto_const_nhds) T hT
    exact tendsto_nhds_unique ht tendsto_const_nhds
  -- Construct exact midpoints on `C` via `hmid_bus` and completeness of `C`.
  have hmidC_ex : ∀ a b : C, ∃ m : C,
      dist a m = (1 / 2 : ℝ) * dist a b ∧ dist m b = (1 / 2 : ℝ) * dist a b := by
    intro a b
    let mn : ℕ → C := fun n => coeC (mid (seqOf a n) (seqOf b n))
    have hcauchy : CauchySeq mn := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨Na, hNa⟩ := Metric.cauchySeq_iff.mp (hseq_tendsto a).cauchySeq ε hε
      obtain ⟨Nb, hNb⟩ := Metric.cauchySeq_iff.mp (hseq_tendsto b).cauchySeq ε hε
      refine ⟨max Na Nb, fun m hm n hn => ?_⟩
      have h1 := hmid_bus (seqOf a m) (seqOf b m) (seqOf a n) (seqOf b n)
      rw [← hdist_coe, ← hdist_coe, ← hdist_coe] at h1
      have ha := hNa m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
      have hb := hNb m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
      linarith
    obtain ⟨m, hm⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hL : Tendsto (fun n => dist (coeC (seqOf a n)) (mn n)) atTop
        (𝓝 ((1 / 2 : ℝ) * dist a b)) := by
      have hfun : (fun n => dist (coeC (seqOf a n)) (mn n)) =
          (fun n => (1 / 2 : ℝ) * dist (coeC (seqOf a n)) (coeC (seqOf b n))) := by
        funext n; rw [hdist_coe, hdist_coe]; exact (hmid_dist _ _).1
      rw [hfun]
      exact ((hseq_tendsto a).dist (hseq_tendsto b)).const_mul (1 / 2)
    have hR : Tendsto (fun n => dist (mn n) (coeC (seqOf b n))) atTop
        (𝓝 ((1 / 2 : ℝ) * dist a b)) := by
      have hfun : (fun n => dist (mn n) (coeC (seqOf b n))) =
          (fun n => (1 / 2 : ℝ) * dist (coeC (seqOf a n)) (coeC (seqOf b n))) := by
        funext n; rw [hdist_coe, hdist_coe]; exact (hmid_dist _ _).2
      rw [hfun]
      exact ((hseq_tendsto a).dist (hseq_tendsto b)).const_mul (1 / 2)
    exact ⟨m, tendsto_nhds_unique ((hseq_tendsto a).dist hm) hL,
      tendsto_nhds_unique (hm.dist (hseq_tendsto b)) hR⟩
  let midC : C → C → C := fun a b => Classical.choose (hmidC_ex a b)
  have hmidC_left : ∀ a b : C, dist a (midC a b) = (1 / 2 : ℝ) * dist a b :=
    fun a b => (Classical.choose_spec (hmidC_ex a b)).1
  have hmidC_right : ∀ a b : C, dist (midC a b) b = (1 / 2 : ℝ) * dist a b :=
    fun a b => (Classical.choose_spec (hmidC_ex a b)).2
  -- Construct geodesic segments `segC a b t` by dyadic bisection for `t ∈ [0, 1]`.
  have hsegC_ex : ∀ (a b : C) (t : ℝ), 0 ≤ t → t ≤ 1 →
      ∃ z : C, dist a z = t * dist a b ∧ dist z b = (1 - t) * dist a b := by
    intro a b t ht0 ht1
    let step : ℕ → C × C × ℝ → C × C × ℝ := fun n st =>
      let l := st.1; let r := st.2.1; let α := st.2.2
      if t < α + (1 / 2 : ℝ) ^ (n + 1) then (l, midC l r, α)
      else (midC l r, r, α + (1 / 2 : ℝ) ^ (n + 1))
    let seq : ℕ → C × C × ℝ := Nat.rec (a, b, 0) step
    have hinv : ∀ n : ℕ,
        let l := (seq n).1; let r := (seq n).2.1; let α := (seq n).2.2
        α ≤ t ∧ t ≤ α + (1 / 2 : ℝ) ^ n ∧
        dist a l = α * dist a b ∧
        dist l r = (1 / 2 : ℝ) ^ n * dist a b ∧
        dist r b = (1 - (α + (1 / 2 : ℝ) ^ n)) * dist a b := by
      intro n
      induction n with
      | zero =>
        refine ⟨ht0, by simpa [seq] using ht1, ?_, ?_, ?_⟩
        · change dist a a = 0 * dist a b; rw [dist_self, zero_mul]
        · change dist a b = (1 / 2 : ℝ) ^ 0 * dist a b; simp
        · change dist b b = (1 - (0 + (1 / 2 : ℝ) ^ 0)) * dist a b; rw [dist_self]; norm_num
      | succ n ih =>
        obtain ⟨hαt, htα, hdl, hdlr, hdr⟩ := ih
        set l := (seq n).1; set r := (seq n).2.1; set α := (seq n).2.2
        have hseq : seq (n + 1) = step n (l, r, α) := rfl
        rw [hseq]
        dsimp only [step]
        split_ifs with hlt
        · refine ⟨hαt, hlt.le, hdl, ?_, ?_⟩
          · rw [hmidC_left, hdlr, pow_succ']; ring
          · have h1 := dist_triangle a (midC l r) b
            have h2 := dist_triangle a l (midC l r)
            have h3 := dist_triangle (midC l r) r b
            rw [hdl, hmidC_left, hdlr] at h2
            rw [hmidC_right, hdlr, hdr] at h3
            have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := pow_succ' _ n
            have hup : dist (midC l r) b ≤ (1 - (α + (1 / 2 : ℝ) ^ (n + 1))) * dist a b := by
              rw [hpow]; linarith
            have hupL : dist a (midC l r) ≤ (α + (1 / 2 : ℝ) ^ (n + 1)) * dist a b := by
              rw [hpow]; linarith
            linarith
        · push Not at hlt
          have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := pow_succ' _ n
          refine ⟨hlt, by rw [hpow]; linarith, ?_, ?_, ?_⟩
          · have h1 := dist_triangle a (midC l r) b
            have h2 := dist_triangle a l (midC l r)
            have h3 := dist_triangle (midC l r) r b
            rw [hdl, hmidC_left, hdlr] at h2
            rw [hmidC_right, hdlr, hdr] at h3
            have hupL : dist a (midC l r) ≤ (α + (1 / 2 : ℝ) ^ (n + 1)) * dist a b := by
              rw [hpow]; linarith
            have hupR : dist (midC l r) b ≤ (1 - (α + (1 / 2 : ℝ) ^ (n + 1))) * dist a b := by
              rw [hpow]; linarith
            linarith
          · rw [hmidC_right, hdlr, hpow]; ring
          · rw [hdr, hpow]; ring
    have hstep_dist : ∀ n : ℕ, dist (seq n).1 (seq (n + 1)).1 ≤ (dist a b / 2) * (1 / 2 : ℝ) ^ n := by
      intro n
      have hdlr := (hinv n).2.2.2.1
      change dist (seq n).1 (step n (seq n)).1 ≤ _
      dsimp only [step]
      split_ifs
      · rw [dist_self]; positivity
      · rw [hmidC_left, hdlr]; ring_nf; exact le_refl _
    have hcauchy : CauchySeq (fun n => (seq n).1) :=
      cauchySeq_of_le_geometric (1 / 2 : ℝ) (dist a b / 2) (by norm_num) hstep_dist
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hpow0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hα_lim : Tendsto (fun n => (seq n).2.2) atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow0 ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h1 := (hinv n).1
      have h2 := (hinv n).2.1
      have h3 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith
    have hL : dist a z = t * dist a b := by
      have ht1 : Tendsto (fun n => dist a (seq n).1) atTop (𝓝 (dist a z)) :=
        tendsto_const_nhds.dist hz
      have ht2 : Tendsto (fun n => dist a (seq n).1) atTop (𝓝 (t * dist a b)) := by
        have hfun : (fun n => dist a (seq n).1) = fun n => (seq n).2.2 * dist a b :=
          funext fun n => (hinv n).2.2.1
        rw [hfun]
        exact hα_lim.mul_const (dist a b)
      exact tendsto_nhds_unique ht1 ht2
    have hR : dist z b = (1 - t) * dist a b := by
      have htr : Tendsto (fun n => (seq n).2.1) atTop (𝓝 z) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hz (ε / 2) (by linarith)
        obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp (hpow0.mul_const (dist a b)) (ε / 2) (by linarith)
        refine ⟨max N1 N2, fun n hn => ?_⟩
        have h1 := dist_triangle (seq n).2.1 (seq n).1 z
        have h2 : dist (seq n).2.1 (seq n).1 = (1 / 2 : ℝ) ^ n * dist a b := by
          rw [dist_comm]; exact (hinv n).2.2.2.1
        have h3 := hN1 n ((le_max_left _ _).trans hn)
        have h4 := hN2 n ((le_max_right _ _).trans hn)
        rw [zero_mul, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h4
        linarith
      have ht1 : Tendsto (fun n => dist (seq n).2.1 b) atTop (𝓝 (dist z b)) :=
        htr.dist tendsto_const_nhds
      have ht2 : Tendsto (fun n => dist (seq n).2.1 b) atTop (𝓝 ((1 - t) * dist a b)) := by
        have hfun : (fun n => dist (seq n).2.1 b) =
            fun n => (1 - ((seq n).2.2 + (1 / 2 : ℝ) ^ n)) * dist a b :=
          funext fun n => (hinv n).2.2.2.2
        rw [hfun]
        have hsum : Tendsto (fun n => (seq n).2.2 + (1 / 2 : ℝ) ^ n) atTop (𝓝 t) := by
          simpa using hα_lim.add hpow0
        exact (tendsto_const_nhds.sub hsum).mul_const (dist a b)
      exact tendsto_nhds_unique ht1 ht2
    exact ⟨z, hL, hR⟩
  let segC : C → C → ℝ → C := fun a b t =>
    if h : 0 ≤ t ∧ t ≤ 1 then Classical.choose (hsegC_ex a b t h.1 h.2) else a
  have hseg_left : ∀ a b t, 0 ≤ t → t ≤ 1 → dist a (segC a b t) = t * dist a b := by
    intro a b t ht0 ht1
    simp only [segC, dif_pos (And.intro ht0 ht1)]
    exact (Classical.choose_spec (hsegC_ex a b t ht0 ht1)).1
  have hseg_right : ∀ a b t, 0 ≤ t → t ≤ 1 → dist (segC a b t) b = (1 - t) * dist a b := by
    intro a b t ht0 ht1
    simp only [segC, dif_pos (And.intro ht0 ht1)]
    exact (Classical.choose_spec (hsegC_ex a b t ht0 ht1)).2
  have hseg_unique : ∀ a b z t, 0 ≤ t → t ≤ 1 →
      dist a z = t * dist a b → dist z b = (1 - t) * dist a b → z = segC a b t := by
    intro a b z t ht0 ht1 haz hzb
    let pts : Fin 4 → C := ![a, b, z, segC a b t]
    have hd : ∀ i j : Fin 4, (priceC (by omega : 1 < 4) pts).dist i j = dist (pts i) (pts j) :=
      hprice_edge _ pts
    have h0 := segment_unique (by omega : 1 < 4) (priceC (by omega) pts) 0 1 2 3 t ht0 ht1
      (by simpa [hd, pts] using haz) (by simpa [hd, pts] using hzb)
      (by simpa [hd, pts] using hseg_left a b t ht0 ht1)
      (by simpa [hd, pts] using hseg_right a b t ht0 ht1)
    rw [hd 2 3] at h0
    exact dist_eq_zero.mp h0
  exact ⟨{
    carrier := C
    metric := inferInstance
    complete := inferInstance
    price := fun hd x => priceC hd x
    price_edge := fun hd x i j => hprice_edge hd x i j
    price_relabel := fun hd hd' f x T hT => hprice_relabel hd hd' f x T hT
    seg := segC
    seg_dist_left := hseg_left
    seg_dist_right := hseg_right
    seg_unique := hseg_unique
  }, coeC, fun hd x T hT => hprice_coe hd x T hT⟩

/-- **Part (2c-i) — Embedding any compatible price system into a complete geodesic `SpectralSpace K`.** -/
private lemma embed_price_system {K : Type} [Field K] (S₀ : Type)
    (P : ∀ {d : ℕ} (hd : 1 < d), (Fin d → S₀) → Price K d hd)
    (hrel : ∀ {d d' : ℕ} (hd : 1 < d) (hd' : 1 < d') (f : Fin d → Fin d')
      (x : Fin d' → S₀) (T : MME.TensorObj K d),
      T.t ≠ 0 → (P hd (x ∘ f)).eval T = (P hd' x).eval (relabelObj K f T)) :
    ∃ (X : SpectralSpace K) (ι : S₀ → X.carrier),
      ∀ {d : ℕ} (hd : 1 < d) (x : Fin d → S₀) (T : MME.TensorObj K d),
        T.t ≠ 0 → (X.price hd (ι ∘ x)).eval T = (P hd x).eval T := by
  let PS₀ : PriceSystem K S₀ := ⟨fun hd x => P hd x, fun hd hd' f x T hT => hrel hd hd' f x T hT⟩
  obtain ⟨X, ι_raw, hι_raw⟩ := complete_spectral_space (rawPS PS₀) rawMid
    (rawMid_dist PS₀) (rawMid_busemann PS₀)
  refine ⟨X, fun s => ι_raw ⟨0, s⟩, fun hd x T hT => ?_⟩
  have h1 := hι_raw hd (fun i => ⟨0, x i⟩) T hT
  have h2 := rawPS_zero PS₀ hd x T hT
  exact h1.trans h2

/-- **Part (2c-ii) — Embedding any finite price `P : Price K d hd` into a complete geodesic `SpectralSpace K`.** -/
private lemma embed_finite_price {K : Type} [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd) :
    ∃ (X : SpectralSpace K) (ι : Fin d → X.carrier),
      (∀ T : MME.TensorObj K d, T.t ≠ 0 → (X.price hd ι).eval T = P.eval T) ∧
      (∀ i j : Fin d, dist (ι i) (ι j) = P.dist i j) := by
  let Pf : ∀ {d' : ℕ} (hd' : 1 < d'), (Fin d' → Fin d) → Price K d' hd' := fun hd' f =>
    Classical.choose (price_basics.2.2.2.1 K hd hd' f P)
  have hPf : ∀ {d' : ℕ} (hd' : 1 < d') (f : Fin d' → Fin d) (T : MME.TensorObj K d'),
      T.t ≠ 0 → (Pf hd' f).eval T = P.eval (relabelObj K f T) :=
    fun hd' f => (Classical.choose_spec (price_basics.2.2.2.1 K hd hd' f P)).2
  have hrel : ∀ {d₁ d₂ : ℕ} (hd₁ : 1 < d₁) (hd₂ : 1 < d₂) (f : Fin d₁ → Fin d₂)
      (x : Fin d₂ → Fin d) (T : MME.TensorObj K d₁),
      T.t ≠ 0 → (Pf hd₁ (x ∘ f)).eval T = (Pf hd₂ x).eval (relabelObj K f T) := by
    intro d₁ d₂ hd₁ hd₂ f x T hT
    rw [hPf hd₁ (x ∘ f) T hT, hPf hd₂ x (relabelObj K f T) ((relabelObj_t_ne_zero_iff f T).mpr hT),
      price_eval_relabel_comp P f x T hT]
  obtain ⟨X, ι, hι⟩ := embed_price_system (Fin d) Pf hrel
  refine ⟨X, ι, fun T hT => ?_, fun i j => ?_⟩
  · have h := hι hd id T hT
    rw [hPf hd id T hT, price_eval_relabel_id P T hT] at h
    exact h
  · rw [← X.price_edge hd ι i j]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h := hι hd id (edgeObj K d i j 2) (edgeObj_t_ne_zero i j (by omega))
    rw [hPf hd id _ (edgeObj_t_ne_zero i j (by omega)),
      price_eval_relabel_id P _ (edgeObj_t_ne_zero i j (by omega)),
      price_eval_edgeObj _ i j (by omega), price_eval_edgeObj P i j (by omega),
      Nat.cast_ofNat] at h
    exact mul_right_cancel₀ hlog2.ne' h

end SimpleOmega94.BusemannConvexity

/-! ## Section 6: Top-level theorem `solution` -/

open SimpleOmega94 in
theorem solution :
    -- (0) Unique segment points
    (∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd)
        (a b z z' : Fin d) (t : ℝ),
      0 ≤ t → t ≤ 1 →
      P.dist a z = t * P.dist a b →
      P.dist z b = (1 - t) * P.dist a b →
      P.dist a z' = t * P.dist a b →
      P.dist z' b = (1 - t) * P.dist a b →
      P.dist z z' = 0) ∧
    -- (1) Segment-point persistence
    (∀ (K : Type) [Field K] {d k : ℕ} (hd : 1 < d)
        (w : Fin k → ℝ) (H₀ : Price K (d + 1) (by omega))
        (H_e : Fin k → Price K (d + 1) (by omega)),
      (∀ e : Fin k, 0 ≤ w e) →
      (∀ X : MME.TensorObj K d, X.t ≠ 0 →
        H₀.eval (relabelObj K (Fin.castAdd 1) X) ≤
          ∑ e : Fin k, w e * (H_e e).eval (relabelObj K (Fin.castAdd 1) X)) →
      (∃ a b : Fin d,
        let a' : Fin (d + 1) := Fin.castAdd 1 a
        let b' : Fin (d + 1) := Fin.castAdd 1 b
        let y : Fin (d + 1) := Fin.last d
        H₀.dist a' y + H₀.dist y b' = H₀.dist a' b' ∧
        (∑ e : Fin k, w e * (H_e e).dist a' y) ≤ H₀.dist a' y ∧
        (∑ e : Fin k, w e * (H_e e).dist y b') ≤ H₀.dist y b') →
      ∀ T : MME.TensorObj K (d + 1), T.t ≠ 0 →
        H₀.eval T ≤ ∑ e : Fin k, w e * (H_e e).eval T) ∧
    -- (2a) Coupled convexity
    (∀ (K : Type) [Field K] {d m : ℕ} (hd : 1 < d) (P : Price K d hd)
        (a b z : Fin m → Fin d) (t : Fin m → ℝ) (μ : (Fin m → Bool) → ℝ),
      (∀ r : Fin m, 0 ≤ t r ∧ t r ≤ 1) →
      (∀ r : Fin m, P.dist (a r) (z r) = t r * P.dist (a r) (b r) ∧
        P.dist (z r) (b r) = (1 - t r) * P.dist (a r) (b r)) →
      (∀ x : Fin m → Bool, 0 ≤ μ x) →
      (∑ x : Fin m → Bool, μ x) = 1 →
      (∀ r : Fin m,
        (∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x r = true), μ x) = t r) →
      ∀ T : MME.TensorObj K m, T.t ≠ 0 →
        P.eval (relabelObj K z T) ≤
          ∑ x : Fin m → Bool,
            μ x * P.eval (relabelObj K (fun r => if x r then b r else a r) T)) ∧
    -- (2b) Busemann convexity in every `SpectralSpace K`
    (∀ (K : Type) [Field K] (X : SpectralSpace K) (a b a' b' : X.carrier) (t : ℝ),
      0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b') ∧
    -- (2c-i) Embedding any compatible price system into a complete geodesic `SpectralSpace K`
    (∀ (K : Type) [Field K] (S₀ : Type)
        (P : ∀ {d : ℕ} (hd : 1 < d), (Fin d → S₀) → Price K d hd),
      (∀ {d d' : ℕ} (hd : 1 < d) (hd' : 1 < d') (f : Fin d → Fin d')
          (x : Fin d' → S₀) (T : MME.TensorObj K d),
        T.t ≠ 0 → (P hd (x ∘ f)).eval T = (P hd' x).eval (relabelObj K f T)) →
      ∃ (X : SpectralSpace K) (ι : S₀ → X.carrier),
        ∀ {d : ℕ} (hd : 1 < d) (x : Fin d → S₀) (T : MME.TensorObj K d),
          T.t ≠ 0 → (X.price hd (ι ∘ x)).eval T = (P hd x).eval T) ∧
    -- (2c-ii) Embedding any finite price `P : Price K d hd` into a complete geodesic `SpectralSpace K`
    (∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd),
      ∃ (X : SpectralSpace K) (ι : Fin d → X.carrier),
        (∀ T : MME.TensorObj K d, T.t ≠ 0 → (X.price hd ι).eval T = P.eval T) ∧
        (∀ i j : Fin d, dist (ι i) (ι j) = P.dist i j)) :=
  ⟨fun _ _ _ hd P a b z z' t ht0 ht1 haz hzb haz' hz'b =>
      SimpleOmega94.BusemannConvexity.segment_unique hd P a b z z' t ht0 ht1 haz hzb haz' hz'b,
   fun _ _ _ _ hd w H₀ H_e hw hdom hseg T hT =>
      SimpleOmega94.BusemannConvexity.segment_persistence hd w H₀ H_e hw hdom hseg T hT,
   fun _ _ _ _ hd P a b z t μ ht hseg hμ0 hμ1 hmarg T hT =>
      SimpleOmega94.BusemannConvexity.coupled_convexity hd P a b z t μ ht hseg hμ0 hμ1 hmarg T hT,
   fun _ _ X a b a' b' t ht0 ht1 =>
      SimpleOmega94.BusemannConvexity.busemann_convexity_spectral X a b a' b' t ht0 ht1,
   fun _ _ S₀ P hrel =>
      SimpleOmega94.BusemannConvexity.embed_price_system S₀ P hrel,
   fun _ _ _ hd P =>
      SimpleOmega94.BusemannConvexity.embed_finite_price hd P⟩


