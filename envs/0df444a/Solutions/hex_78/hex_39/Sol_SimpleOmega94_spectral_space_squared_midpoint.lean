-- Prove2me | solution 1 for SimpleOmega94.spectral_space_squared_midpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T12:44:01.458399+00:00
-- url     : https://prove2.me/submissions/ba851b7b-2054-47fb-a3b5-c276ba99c4bb

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Theorems.hex_72.hex_84.Thm_SimpleOmega94_price_basics
import Theorems.hex_9c.hex_49.Thm_SimpleOmega94_wire_crossing
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false

open PiTensorProduct TensorProduct BigOperators Filter Topology
open scoped Classical

namespace SimpleOmega94.SquaredMidpoint

/-! ## Section 1: Tensor, coordinate, and price toolbox -/

private lemma pi_single_fin_eq_self {K : Type} [Zero K] {n : ℕ} {a b : Fin n}
    (h : a.1 = b.1) (c : K) : (Pi.single b c : Fin n → K) a = c := by
  rw [Fin.ext h, Pi.single_eq_same]

private lemma pi_single_fin_eq_zero {K : Type} [Zero K] {n : ℕ} {a b : Fin n}
    (h : a.1 ≠ b.1) (c : K) : (Pi.single b c : Fin n → K) a = 0 :=
  @Pi.single_eq_of_ne (Fin n) (fun _ => K) _ _ _ _ (fun heq => h (congrArg Fin.val heq)) c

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
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀)
      (by simp [Pi.single_eq_of_ne (Ne.symm hs₀)]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma coordTensor_ext_t {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    {t₁ t₂ : PiTensorProduct K (finSpace K n)}
    (h : ∀ idx : ∀ s : Fin d, Fin (n s),
      (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t₁) =
      (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t₂)) :
    t₁ = t₂ := by
  let b : ∀ s : Fin d, Module.Basis (Fin (n s)) K (finSpace K n s) :=
    fun s => Pi.basisFun K (Fin (n s))
  let B := Basis.piTensorProduct b
  apply B.repr.injective
  ext idx
  have hcoord : ∀ t : PiTensorProduct K (finSpace K n),
      (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t) = B.repr t idx := by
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

private lemma coordTensor_t_ne_zero_iff {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s : Fin d, Fin (n s)) → K) :
    (coordTensor K n c).t ≠ 0 ↔ ∃ idx, c idx ≠ 0 := by
  constructor
  · intro hne
    by_contra hall; push Not at hall
    apply hne
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord, hall idx]
    show (0 : K) = (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (0 : PiTensorProduct K (finSpace K n)))
    rw [map_zero, map_zero]
  · rintro ⟨idx, hidx⟩ h0
    have := tprod_basis_coord c idx
    have h0' : (coordTensor K n c).t = (0 : PiTensorProduct K (finSpace K n)) := h0
    rw [h0', map_zero, map_zero] at this
    exact hidx this.symm

private lemma coordTensor_restrict_of_matrix {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K)
    (M : ∀ s : Fin d, Fin (n₁ s) → Fin (n₂ s) → K)
    (hM : ∀ idx₁ : ∀ s : Fin d, Fin (n₁ s),
      c₁ idx₁ = ∑ idx₂ : ∀ s : Fin d, Fin (n₂ s),
        c₂ idx₂ * ∏ s : Fin d, M s (idx₁ s) (idx₂ s)) :
    MME.TensorObj.Restrict (coordTensor K n₁ c₁) (coordTensor K n₂ c₂) := by
  let g : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s := fun s =>
    { toFun := fun v i => ∑ j : Fin (n₂ s), M s i j * v j
      map_add' := fun u v => by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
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
  change ∑ j : Fin (n₂ s), M s (idx₁ s) j *
      (Pi.single (idx₂ s) (1 : K) : finSpace K n₂ s) j = M s (idx₁ s) (idx₂ s)
  rw [Finset.sum_eq_single (idx₂ s)]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma isomorphic_of_linearEquiv {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K d}
    (e : ∀ s : Fin d, X.V s ≃ₗ[K] Y.V s)
    (he : PiTensorProduct.map (fun s => (e s).toLinearMap) X.t = Y.t) :
    MME.TensorObj.Isomorphic X Y := by
  refine ⟨⟨fun s => (e s).symm.toLinearMap, ?_⟩, ⟨fun s => (e s).toLinearMap, he⟩⟩
  rw [← he, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hcomp : (fun s => (e s).symm.toLinearMap ∘ₗ (e s).toLinearMap) = fun _ => LinearMap.id := by
    funext s; ext v; simp
  rw [hcomp, PiTensorProduct.map_id]; rfl

private lemma restrict_ne_zero {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K d} (h : MME.TensorObj.Restrict X Y) (hX : X.t ≠ 0) :
    Y.t ≠ 0 := by
  intro hY
  obtain ⟨f, hf⟩ := h
  rw [hY, map_zero] at hf
  exact hX hf.symm

private lemma iso_ne_zero_iff {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K d} (h : MME.TensorObj.Isomorphic X Y) :
    X.t ≠ 0 ↔ Y.t ≠ 0 :=
  ⟨restrict_ne_zero h.1, restrict_ne_zero h.2⟩

private lemma price_eval_of_iso {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) {X Y : MME.TensorObj K d}
    (h : MME.TensorObj.Isomorphic X Y) (hX : X.t ≠ 0) :
    P.eval X = P.eval Y := by
  have hY : Y.t ≠ 0 := (iso_ne_zero_iff h).mp hX
  have hmono := (price_basics.1 K hd P).2.2.1
  exact le_antisymm (hmono X Y h.1 hX) (hmono Y X h.2 hY)

private lemma interchange_tprod {K : Type} [Field K] {d : ℕ}
    {V W : Fin d → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (v : ∀ i, V i) (w : ∀ i, W i) :
    MME.interchange (tprod K v) (tprod K w) = tprod K (fun i => v i ⊗ₜ[K] w i) := by
  simp only [MME.interchange, PiTensorProduct.lift.tprod, MME.interchangeOuter,
    MME.interchangeInner, MultilinearMap.coe_mk]

private lemma restrict_kron {K : Type} [Field K] {d : ℕ}
    {X₁ X₂ Y₁ Y₂ : MME.TensorObj K d}
    (h₁ : MME.TensorObj.Restrict X₁ Y₁) (h₂ : MME.TensorObj.Restrict X₂ Y₂) :
    MME.TensorObj.Restrict (MME.TensorObj.kron X₁ X₂) (MME.TensorObj.kron Y₁ Y₂) := by
  obtain ⟨f₁, hf₁⟩ := h₁
  obtain ⟨f₂, hf₂⟩ := h₂
  refine ⟨fun s => TensorProduct.map (f₁ s) (f₂ s), ?_⟩
  change PiTensorProduct.map (fun s => TensorProduct.map (f₁ s) (f₂ s))
    (MME.interchange Y₁.t Y₂.t) = MME.interchange X₁.t X₂.t
  rw [← hf₁, ← hf₂]
  have key : ∀ (a : PiTensorProduct K Y₁.V) (b : PiTensorProduct K Y₂.V),
      PiTensorProduct.map (fun s => TensorProduct.map (f₁ s) (f₂ s)) (MME.interchange a b) =
      MME.interchange (PiTensorProduct.map f₁ a) (PiTensorProduct.map f₂ b) := by
    intro a
    refine PiTensorProduct.induction_on a ?_ ?_
    · intro r v b
      refine PiTensorProduct.induction_on b ?_ ?_
      · intro s w
        simp only [map_smul, LinearMap.smul_apply, interchange_tprod,
          PiTensorProduct.map_tprod, TensorProduct.map_tmul]
      · intro b₁ b₂ hb₁ hb₂
        simp only [map_add, hb₁, hb₂]
    · intro a₁ a₂ ha₁ ha₂ b
      simp only [map_add, LinearMap.add_apply, ha₁, ha₂]
  exact key Y₁.t Y₂.t

private lemma iso_kron {K : Type} [Field K] {d : ℕ}
    {X₁ X₂ Y₁ Y₂ : MME.TensorObj K d}
    (h₁ : MME.TensorObj.Isomorphic X₁ Y₁) (h₂ : MME.TensorObj.Isomorphic X₂ Y₂) :
    MME.TensorObj.Isomorphic (MME.TensorObj.kron X₁ X₂) (MME.TensorObj.kron Y₁ Y₂) :=
  ⟨restrict_kron h₁.1 h₂.1, restrict_kron h₁.2 h₂.2⟩

private lemma coordTensor_kron_iso {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K) :
    MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
      (coordTensor K (fun s => n₁ s * n₂ s)
        (fun idx => c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
                    c₂ (fun s => (finProdFinEquiv.symm (idx s)).2))) := by
  let b₁ : ∀ s, Module.Basis (Fin (n₁ s)) K (finSpace K n₁ s) := fun s => Pi.basisFun K _
  let b₂ : ∀ s, Module.Basis (Fin (n₂ s)) K (finSpace K n₂ s) := fun s => Pi.basisFun K _
  let b₁₂ : ∀ s, Module.Basis (Fin (n₁ s * n₂ s)) K (finSpace K (fun s => n₁ s * n₂ s) s) :=
    fun s => Pi.basisFun K _
  let e : ∀ s, (finSpace K n₁ s ⊗[K] finSpace K n₂ s) ≃ₗ[K]
      finSpace K (fun s => n₁ s * n₂ s) s :=
    fun s => ((b₁ s).tensorProduct (b₂ s)).equiv (b₁₂ s) finProdFinEquiv
  refine isomorphic_of_linearEquiv e ?_
  change PiTensorProduct.map (fun s => (e s).toLinearMap)
    (MME.interchange
      (∑ i₁ : ∀ s, Fin (n₁ s), c₁ i₁ • tprod K (s := finSpace K n₁) (fun s => Pi.single (i₁ s) (1 : K)))
      (∑ i₂ : ∀ s, Fin (n₂ s), c₂ i₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (i₂ s) (1 : K)))) = _
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  have hterm : ∀ (i₁ : ∀ s, Fin (n₁ s)) (i₂ : ∀ s, Fin (n₂ s)),
      PiTensorProduct.map (fun s => (e s).toLinearMap)
        (MME.interchange
          (tprod K (s := finSpace K n₁) (fun s => Pi.single (i₁ s) (1 : K)))
          (tprod K (s := finSpace K n₂) (fun s => Pi.single (i₂ s) (1 : K)))) =
      tprod K (s := finSpace K (fun s => n₁ s * n₂ s))
        (fun s => Pi.single (finProdFinEquiv (i₁ s, i₂ s)) (1 : K)) := by
    intro i₁ i₂
    rw [interchange_tprod, PiTensorProduct.map_tprod]
    congr 1; funext s
    have hb1 : (Pi.single (i₁ s) (1 : K) : finSpace K n₁ s) = b₁ s (i₁ s) := by simp [b₁]
    have hb2 : (Pi.single (i₂ s) (1 : K) : finSpace K n₂ s) = b₂ s (i₂ s) := by simp [b₂]
    rw [hb1, hb2]
    change (e s) (b₁ s (i₁ s) ⊗ₜ[K] b₂ s (i₂ s)) = _
    rw [← Module.Basis.tensorProduct_apply, show e s = ((b₁ s).tensorProduct (b₂ s)).equiv (b₁₂ s) finProdFinEquiv from rfl,
      Module.Basis.equiv_apply]
    simp [b₁₂]
  simp_rw [hterm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  let idxEquiv : (∀ s : Fin d, Fin (n₁ s)) × (∀ s : Fin d, Fin (n₂ s)) ≃
      (∀ s : Fin d, Fin (n₁ s * n₂ s)) :=
    { toFun := fun p s => finProdFinEquiv (p.1 s, p.2 s)
      invFun := fun idx => (fun s => (finProdFinEquiv.symm (idx s)).1,
                            fun s => (finProdFinEquiv.symm (idx s)).2)
      left_inv := fun ⟨i₁, i₂⟩ => by ext s <;> simp
      right_inv := fun idx => by ext s; exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply (idx s)) }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv idxEquiv _ _ fun ⟨i₁, i₂⟩ => ?_
  simp [idxEquiv, mul_comm]

private lemma coordTensor_iso_of_equiv {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ : Fin d → ℕ} (eqv : ∀ s : Fin d, Fin (n₁ s) ≃ Fin (n₂ s))
    (c : (∀ s : Fin d, Fin (n₁ s)) → K) :
    MME.TensorObj.Isomorphic
      (coordTensor K n₁ c)
      (coordTensor K n₂ (fun idx => c (fun s => (eqv s).symm (idx s)))) := by
  let b₁ : ∀ s, Module.Basis (Fin (n₁ s)) K (finSpace K n₁ s) := fun s => Pi.basisFun K _
  let b₂ : ∀ s, Module.Basis (Fin (n₂ s)) K (finSpace K n₂ s) := fun s => Pi.basisFun K _
  let e : ∀ s, finSpace K n₁ s ≃ₗ[K] finSpace K n₂ s :=
    fun s => (b₁ s).equiv (b₂ s) (eqv s)
  refine isomorphic_of_linearEquiv e ?_
  change PiTensorProduct.map (fun s => (e s).toLinearMap)
    (∑ idx, c idx • tprod K (s := finSpace K n₁) (fun s => Pi.single (idx s) (1 : K))) = _
  rw [map_sum]
  let idxEqv : (∀ s, Fin (n₁ s)) ≃ (∀ s, Fin (n₂ s)) :=
    { toFun := fun idx s => eqv s (idx s)
      invFun := fun idx s => (eqv s).symm (idx s)
      left_inv := fun idx => by ext s; simp
      right_inv := fun idx => by ext s; simp }
  refine Fintype.sum_equiv idxEqv _ _ fun idx => ?_
  simp only [map_smul, PiTensorProduct.map_tprod]
  congr 1
  · congr 1; funext s; simp [idxEqv]
  · congr 1; funext s
    have hb : (Pi.single (idx s) (1 : K) : finSpace K n₁ s) = b₁ s (idx s) := by simp [b₁]
    rw [hb]; change (e s) (b₁ s (idx s)) = _; simp [e, b₂, idxEqv]

private lemma edgeObj_eq_coord {K : Type} [Field K] {d : ℕ} {i j : Fin d}
    (hij : i ≠ j) (q : ℕ) :
    edgeObj K d i j q =
      coordTensor K (fun s => if s = i ∨ s = j then q else 1)
        (fun idx => if (idx i).1 = (idx j).1 then 1 else 0) := by
  unfold edgeObj coordTensor
  rw [dif_neg hij]
  dsimp only
  congr 1
  let dims : Fin d → ℕ := fun s => if s = i ∨ s = j then q else 1
  apply coordTensor_ext_t; intro idx
  have hrhs := tprod_basis_coord (n := dims)
    (fun idx => if (idx i).1 = (idx j).1 then (1 : K) else 0) idx
  change _ = (constantBaseRingEquiv (Fin d) K)
    (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
      (coordTensor K dims (fun idx => if (idx i).1 = (idx j).1 then 1 else 0)).t)
  rw [hrhs, map_sum, map_sum]
  by_cases hval : (idx i).1 = (idx j).1
  · rw [if_pos hval]
    have hlt : (idx i).1 < q := by
      have h2 : (idx i).1 < dims i := (idx i).2
      dsimp only [dims] at h2; simp only [true_or, ↓reduceIte] at h2; exact h2
    rw [Finset.sum_eq_single (⟨(idx i).1, hlt⟩ : Fin q)]
    · simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
      refine Finset.prod_eq_one fun s _ => ?_
      by_cases hs : s = i ∨ s = j
      · rw [dif_pos hs]
        have heq : (⟨(idx i).1, by dsimp only [dims]; rw [if_pos hs]; exact hlt⟩ :
            Fin (dims s)) = idx s := by
          apply Fin.ext
          rcases hs with hsi | hsj
          · subst hsi; rfl
          · subst hsj; exact hval
        rw [heq, Pi.single_eq_same]
      · rw [dif_neg hs]
        have h0 : (idx s).1 = 0 := by
          have hlt1 : (idx s).1 < dims s := (idx s).2
          simp only [dims, if_neg hs] at hlt1; omega
        exact pi_single_fin_eq_self h0 (1 : K)
    · intro k _ hk
      simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [dif_pos (Or.inl rfl)]
      refine pi_single_fin_eq_zero ?_ (1 : K)
      intro h; exact hk (Fin.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hval]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
    by_cases hki : (idx i).1 = k.1
    · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [dif_pos (Or.inr rfl)]
      refine pi_single_fin_eq_zero ?_ (1 : K)
      intro h; exact hval (hki.trans h.symm)
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [dif_pos (Or.inl rfl)]
      refine pi_single_fin_eq_zero ?_ (1 : K)
      exact hki

private lemma oneObj_t_ne_zero {K : Type} [Field K] {d : ℕ} :
    (MME.TensorObj.oneObj (K := K) (d := d)).t ≠ 0 := by
  intro h0
  have h0' : (MME.TensorObj.oneObj (K := K) (d := d)).t =
      (0 : PiTensorProduct K (fun _ : Fin d => K)) := h0
  have h1 := congrArg (constantBaseRingEquiv (Fin d) K) h0'
  rw [map_zero] at h1
  simp [MME.TensorObj.oneObj] at h1

private lemma edgeObj_t_ne_zero {K : Type} [Field K] {d : ℕ} (i j : Fin d) {q : ℕ}
    (hq : 0 < q) : (edgeObj K d i j q).t ≠ 0 := by
  by_cases hij : i = j
  · subst hij; unfold edgeObj; rw [dif_pos rfl]; exact oneObj_t_ne_zero
  · rw [edgeObj_eq_coord hij q, coordTensor_t_ne_zero_iff]
    refine ⟨fun s => ⟨0, by split_ifs <;> omega⟩, ?_⟩
    simp

private lemma diagObj_t_ne_zero {K : Type} [Field K] {d q : ℕ} (hd : 0 < d) (hq : 0 < q) :
    (MME.TensorObj.diagObj K d q).t ≠ 0 := by
  intro h0
  have h0' : (MME.TensorObj.diagObj K d q).t =
      (0 : PiTensorProduct K (fun _ : Fin d => Fin q → K)) := h0
  have h1 := congrArg (fun t => (constantBaseRingEquiv (Fin d) K)
    (PiTensorProduct.map (fun _ : Fin d => LinearMap.proj (⟨0, hq⟩ : Fin q)) t)) h0'
  rw [map_zero, map_zero] at h1
  change (constantBaseRingEquiv (Fin d) K)
    (PiTensorProduct.map (fun _ : Fin d => LinearMap.proj (⟨0, hq⟩ : Fin q))
      (∑ k : Fin q, tprod K (fun _ : Fin d => (Pi.single k (1 : K) : Fin q → K)))) = 0 at h1
  rw [map_sum, map_sum, Finset.sum_eq_single (⟨0, hq⟩ : Fin q)] at h1
  · simp at h1
  · intro k _ hk
    simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) ?_
    simp [Pi.single_eq_of_ne (Ne.symm hk)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma price_sum_two {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) (n : Fin d → ℕ)
    (t₁ t₂ : PiTensorProduct K (finSpace K n)) (B : ℝ)
    (hsum : t₁ + t₂ ≠ 0)
    (h₁ : t₁ ≠ 0 → P.eval (mkFinObj K n t₁) ≤ B)
    (h₂ : t₂ ≠ 0 → P.eval (mkFinObj K n t₂) ≤ B) :
    P.eval (mkFinObj K n (t₁ + t₂)) ≤ B + P.scale * Real.log 2 := by
  have hsb := (price_basics.1 K hd P).2.2.2.2.2.2 n (by decide : 0 < 2) ![t₁, t₂] B
  have hsum_eq : (∑ j : Fin 2, (![t₁, t₂] : Fin 2 → _) j) = t₁ + t₂ := by
    simp [Fin.sum_univ_two]
  rw [hsum_eq] at hsb
  have hbound := hsb hsum (fun j hj => by fin_cases j; exact h₁ hj; exact h₂ hj)
  simpa using hbound

/-- Relabeled coordinate dimensions along `f : Fin d → Fin d'`. -/
private def relabelDims {d d' : ℕ} (f : Fin d → Fin d') (dims : Fin d → ℕ) (s' : Fin d') : ℕ :=
  ∏ i : { i : Fin d // f i = s' }, dims i.1

/-- Equivalence between fiber tuples and `Fin (relabelDims f dims s')`. -/
private noncomputable def fiberEquiv {d d' : ℕ} (f : Fin d → Fin d') (dims : Fin d → ℕ)
    (s' : Fin d') :
    ((i : { i : Fin d // f i = s' }) → Fin (dims i.1)) ≃ Fin (relabelDims f dims s') :=
  Fintype.equivFinOfCardEq (by simp [relabelDims])

/-- Equivalence between full index tuples before and after relabeling along `f`. -/
private noncomputable def relabelIdxEquiv {d d' : ℕ} (f : Fin d → Fin d') (dims : Fin d → ℕ) :
    (∀ i : Fin d, Fin (dims i)) ≃ (∀ s' : Fin d', Fin (relabelDims f dims s')) where
  toFun idx s' := fiberEquiv f dims s' (fun i => idx i.1)
  invFun idx' i := (fiberEquiv f dims (f i)).symm (idx' (f i)) ⟨i, rfl⟩
  left_inv idx := by funext i; simp
  right_inv idx' := by
    funext s'
    apply (fiberEquiv f dims s').symm.injective
    rw [Equiv.symm_apply_apply]
    funext ⟨i, hi⟩
    subst hi; simp

private lemma relabelIdxEquiv_apply {d d' : ℕ} (f : Fin d → Fin d') (dims : Fin d → ℕ)
    (idx : ∀ i : Fin d, Fin (dims i)) (s' : Fin d') :
    relabelIdxEquiv f dims idx s' = fiberEquiv f dims s' (fun i => idx i.1) := rfl

private lemma relabelIdxEquiv_symm_apply {d d' : ℕ} (f : Fin d → Fin d') (dims : Fin d → ℕ)
    (idx' : ∀ s' : Fin d', Fin (relabelDims f dims s')) (i : Fin d) :
    (relabelIdxEquiv f dims).symm idx' i = (fiberEquiv f dims (f i)).symm (idx' (f i)) ⟨i, rfl⟩ := rfl

private lemma fiberEquiv_symm_eq {d d' : ℕ} (f : Fin d → Fin d') (dims : Fin d → ℕ)
    (idx' : ∀ s' : Fin d', Fin (relabelDims f dims s')) (i : Fin d) (s' : Fin d') (h : f i = s') :
    (relabelIdxEquiv f dims).symm idx' i = (fiberEquiv f dims s').symm (idx' s') ⟨i, h⟩ := by
  subst h; rfl

/-- Coordinate-tensor version of `relabelObj K f (coordTensor K dims c)`. -/
@[reducible]
private noncomputable def relabelCoord (K : Type) [Field K] {d d' : ℕ}
    (f : Fin d → Fin d') (dims : Fin d → ℕ) (c : (∀ i : Fin d, Fin (dims i)) → K) :
    MME.TensorObj K d' :=
  coordTensor K (relabelDims f dims) (c ∘ (relabelIdxEquiv f dims).symm)

private lemma relabelObj_iso_relabelCoord {K : Type} [Field K] {d d' : ℕ}
    (f : Fin d → Fin d') (dims : Fin d → ℕ) (c : (∀ i : Fin d, Fin (dims i)) → K) :
    MME.TensorObj.Isomorphic
      (relabelObj K f (coordTensor K dims c))
      (relabelCoord K f dims c) := by
  let bFib : ∀ (s' : Fin d') (i : { i : Fin d // f i = s' }),
      Module.Basis (Fin (dims i.1)) K (finSpace K dims i.1) :=
    fun _ i => Pi.basisFun K (Fin (dims i.1))
  let Bsrc : ∀ s' : Fin d',
      Module.Basis ((i : { i : Fin d // f i = s' }) → Fin (dims i.1)) K
        (PiTensorProduct K (fun i : { i : Fin d // f i = s' } => finSpace K dims i.1)) :=
    fun s' => Basis.piTensorProduct (bFib s')
  let Btgt : ∀ s' : Fin d',
      Module.Basis (Fin (relabelDims f dims s')) K (finSpace K (relabelDims f dims) s') :=
    fun s' => Pi.basisFun K (Fin (relabelDims f dims s'))
  let e : ∀ s' : Fin d',
      (relabelObj K f (coordTensor K dims c)).V s' ≃ₗ[K] (relabelCoord K f dims c).V s' :=
    fun s' => (Bsrc s').equiv (Btgt s') (fiberEquiv f dims s')
  refine isomorphic_of_linearEquiv e ?_
  let X := coordTensor K dims c
  let Φ : PiTensorProduct K X.V →ₗ[K] PiTensorProduct K (finSpace K (relabelDims f dims)) :=
    (PiTensorProduct.map (fun s' => (e s').toLinearMap)).comp
      (PiTensorProduct.lift (relabelMultilinear K f X))
  have hterm : ∀ idx : ∀ i : Fin d, Fin (dims i),
      Φ (c idx • tprod K (s := X.V) (fun i => (Pi.single (idx i) (1 : K) : finSpace K dims i))) =
      c idx • tprod K (s := finSpace K (relabelDims f dims))
        (fun s' => Pi.single (relabelIdxEquiv f dims idx s') (1 : K)) := by
    intro idx
    rw [map_smul]
    congr 1
    have hlift : PiTensorProduct.lift (relabelMultilinear K f X)
        (tprod K (s := X.V) (fun i => (Pi.single (idx i) (1 : K) : finSpace K dims i))) =
        tprod K (s := (relabelObj K f X).V) (fun s' : Fin d' =>
          tprod K (s := fun i : { i : Fin d // f i = s' } => X.V i.1)
            (fun i => (Pi.single (idx i.1) (1 : K) : X.V i.1))) :=
      PiTensorProduct.lift.tprod (fun i => (Pi.single (idx i) (1 : K) : X.V i))
    change PiTensorProduct.map (fun s' => (e s').toLinearMap)
      (PiTensorProduct.lift (relabelMultilinear K f X)
        (tprod K (s := X.V) (fun i => (Pi.single (idx i) (1 : K) : finSpace K dims i)))) = _
    rw [hlift]
    erw [PiTensorProduct.map_tprod]
    congr 1; funext s'
    have harg : tprod K (s := fun i : { i : Fin d // f i = s' } => X.V i.1)
        (fun i => (Pi.single (idx i.1) (1 : K) : X.V i.1)) =
        Bsrc s' (fun i => idx i.1) := by
      dsimp only [Bsrc, bFib]
      erw [Basis.piTensorProduct_apply]
      congr 1; funext i; simp [Pi.basisFun_apply]
    change ((Bsrc s').equiv (Btgt s') (fiberEquiv f dims s'))
      (tprod K (s := fun i : { i : Fin d // f i = s' } => X.V i.1)
        (fun i => (Pi.single (idx i.1) (1 : K) : X.V i.1))) = _
    rw [harg, Module.Basis.equiv_apply]
    simp [Btgt, relabelIdxEquiv_apply]
  change Φ (∑ idx : ∀ i : Fin d, Fin (dims i),
      c idx • tprod K (s := X.V) (fun i => (Pi.single (idx i) (1 : K) : finSpace K dims i))) = _
  rw [map_sum]
  simp_rw [hterm]
  refine Fintype.sum_equiv (relabelIdxEquiv f dims) _ _ fun idx => ?_
  simp

/-- Equivalence `(Fin n → Fin m) ≃ Fin (m ^ n)`. -/
private noncomputable def finPowEquiv (m n : ℕ) : (Fin n → Fin m) ≃ Fin (m ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Split `(Fin (n + 1) → α) ≃ (Fin n → α) × α` at `Fin.last n`. -/
private def piFinSnocEquiv (α : Type*) (n : ℕ) : (Fin (n + 1) → α) ≃ (Fin n → α) × α where
  toFun f := (fun j => f j.castSucc, f (Fin.last n))
  invFun p := Fin.lastCases p.2 p.1
  left_inv f := by
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv p := by
    rcases p with ⟨g, a⟩; ext <;> simp

private lemma kronPow_iso_coord {K : Type} [Field K] {d : ℕ}
    (dims : Fin d → ℕ) (c : (∀ s : Fin d, Fin (dims s)) → K) (n : ℕ) :
    MME.TensorObj.Isomorphic
      (kronPow (coordTensor K dims c) n)
      (coordTensor K (fun s => dims s ^ n)
        (fun idx => ∏ j : Fin n, c (fun s => (finPowEquiv (dims s) n).symm (idx s) j))) := by
  induction n with
  | zero =>
    change MME.TensorObj.Isomorphic MME.TensorObj.oneObj
      (coordTensor K (fun _ => 1) (fun _ => 1))
    let e : ∀ s : Fin d, K ≃ₗ[K] (Fin 1 → K) := fun _ =>
      { toFun := fun a _ => a
        invFun := fun v => v 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun v => by ext i; fin_cases i; rfl }
    refine isomorphic_of_linearEquiv e ?_
    change PiTensorProduct.map (fun s => (e s).toLinearMap) (tprod K (fun _ => (1 : K))) =
      ∑ idx : ∀ _ : Fin d, Fin 1, (1 : K) •
        tprod K (s := finSpace K (fun _ => 1)) (fun s => Pi.single (idx s) (1 : K))
    rw [PiTensorProduct.map_tprod]
    have huniq : (Finset.univ : Finset (∀ _ : Fin d, Fin 1)) = {fun _ => 0} := by
      ext idx; simp [funext_iff, Fin.eq_zero]
    rw [huniq, Finset.sum_singleton, one_smul]
    congr 1; funext s; ext i; fin_cases i; simp [e]
  | succ n ih =>
    have hk : MME.TensorObj.Isomorphic
        (MME.TensorObj.kron (kronPow (coordTensor K dims c) n) (coordTensor K dims c))
        (coordTensor K (fun s => dims s ^ n * dims s)
          (fun idx =>
            (∏ j : Fin n, c (fun s => (finPowEquiv (dims s) n).symm
              (finProdFinEquiv.symm (idx s)).1 j)) *
            c (fun s => (finProdFinEquiv.symm (idx s)).2))) :=
      MME.TensorObj.Isomorphic.trans
        (iso_kron ih (MME.TensorObj.Isomorphic.refl _))
        (coordTensor_kron_iso _ _)
    let eqv : ∀ s : Fin d, Fin (dims s ^ n * dims s) ≃ Fin (dims s ^ (n + 1)) := fun s =>
      finProdFinEquiv.symm.trans <|
        ((finPowEquiv (dims s) n).symm.prodCongr (Equiv.refl (Fin (dims s)))).trans <|
          (piFinSnocEquiv (Fin (dims s)) n).symm.trans (finPowEquiv (dims s) (n + 1))
    have heqv := coordTensor_iso_of_equiv eqv
      (fun idx =>
        (∏ j : Fin n, c (fun s => (finPowEquiv (dims s) n).symm
          (finProdFinEquiv.symm (idx s)).1 j)) *
        c (fun s => (finProdFinEquiv.symm (idx s)).2))
    refine MME.TensorObj.Isomorphic.trans hk ?_
    convert heqv using 2
    funext idx
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      congr 1; funext s
      simp [eqv, piFinSnocEquiv]
    · congr 1; funext s
      simp [eqv, piFinSnocEquiv]

/-- Partial diagonal tensor on `Fin d` active on the first `k ≤ d` sites (`rank 2`). -/
private noncomputable def partialDiag (K : Type) [Field K] (d k : ℕ) : MME.TensorObj K d :=
  let dims : Fin d → ℕ := fun s => if s.1 < k then 2 else 1
  mkFinObj K dims <|
    ∑ b : Fin 2, tprod K (s := finSpace K dims) fun s =>
      if hs : s.1 < k then
        Pi.single (⟨b.1, by simp only [dims, if_pos hs]; exact b.2⟩ : Fin (dims s)) (1 : K)
      else
        Pi.single (⟨0, by simp only [dims, if_neg hs]; omega⟩ : Fin (dims s)) (1 : K)

private lemma partialDiag_t_ne_zero {K : Type} [Field K] {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    (partialDiag K d k).t ≠ 0 := by
  intro h0
  let dims : Fin d → ℕ := fun s => if s.1 < k then 2 else 1
  have h0' : (partialDiag K d k).t = (0 : PiTensorProduct K (finSpace K dims)) := h0
  let zIdx : ∀ s : Fin d, Fin (dims s) := fun s => ⟨0, by dsimp [dims]; split_ifs <;> omega⟩
  have h1 := congrArg (fun t => (constantBaseRingEquiv (Fin d) K)
    (PiTensorProduct.map (fun s : Fin d => LinearMap.proj (zIdx s)) t)) h0'
  rw [map_zero, map_zero] at h1
  dsimp only [partialDiag, mkFinObj] at h1
  rw [map_sum, map_sum, Finset.sum_eq_single (0 : Fin 2)] at h1
  · simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply] at h1
    have hprod : (∏ s : Fin d,
        ((if hs : s.1 < k then
          Pi.single (⟨(0 : Fin 2).1, by simp only [dims, if_pos hs]; exact (0 : Fin 2).2⟩ :
            Fin (dims s)) (1 : K)
        else
          Pi.single (⟨0, by simp only [dims, if_neg hs]; omega⟩ : Fin (dims s)) (1 : K)) :
          finSpace K dims s) (zIdx s)) = 1 := by
      refine Finset.prod_eq_one fun s _ => ?_
      by_cases hs : s.1 < k
      · rw [dif_pos hs]; have : zIdx s = ⟨(0 : Fin 2).1, _⟩ := Fin.ext rfl; rw [this, Pi.single_eq_same]
      · rw [dif_neg hs]; have : zIdx s = ⟨0, _⟩ := Fin.ext rfl; rw [this, Pi.single_eq_same]
    rw [hprod] at h1; exact one_ne_zero h1
  · intro b _ hb
    simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) ?_
    rw [dif_pos hk]
    have hne : zIdx ⟨0, hd⟩ ≠
        ⟨b.1, by simp only [dims, if_pos hk]; exact b.2⟩ := by
      intro h; exact hb (Fin.ext (congrArg Fin.val h).symm)
    rw [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma partialDiag_one_restrict_oneObj {K : Type} [Field K] {d : ℕ} (hd : 0 < d) :
    MME.TensorObj.Restrict (partialDiag K d 1) MME.TensorObj.oneObj := by
  let dims : Fin d → ℕ := fun s => if s.1 < 1 then 2 else 1
  let f : ∀ s : Fin d, K →ₗ[K] finSpace K dims s := fun s =>
    { toFun := fun a _ => a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨f, ?_⟩
  change PiTensorProduct.map f (tprod K (fun _ => (1 : K))) =
    ∑ b : Fin 2, tprod K (s := finSpace K dims) fun s =>
      if hs : s.1 < 1 then
        Pi.single (⟨b.1, by simp only [dims, if_pos hs]; exact b.2⟩ : Fin (dims s)) (1 : K)
      else
        Pi.single (⟨0, by simp only [dims, if_neg hs]; omega⟩ : Fin (dims s)) (1 : K)
  rw [PiTensorProduct.map_tprod]
  apply coordTensor_ext_t; intro idx
  rw [map_sum, map_sum]
  simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
  have hL : (∏ s : Fin d, f s 1 (idx s)) = 1 := Finset.prod_eq_one fun _ _ => rfl
  rw [hL]
  let s0 : Fin d := ⟨0, hd⟩
  have h0lt : (idx s0).1 < 2 := by
    have h2 := (idx s0).2; dsimp only [dims, s0] at h2; simp only [Nat.zero_lt_one, ↓reduceIte] at h2
    exact h2
  symm
  rw [Finset.sum_eq_single (⟨(idx s0).1, h0lt⟩ : Fin 2)]
  · refine Finset.prod_eq_one fun s _ => ?_
    by_cases hs : s.1 < 1
    · rw [dif_pos hs]
      have hs0 : s = s0 := Fin.ext (by dsimp [s0]; omega)
      subst hs0
      exact pi_single_fin_eq_self rfl (1 : K)
    · rw [dif_neg hs]
      have hidx0 : (idx s).1 = 0 := by
        have h2 : (idx s).1 < dims s := (idx s).2
        simp only [dims, if_neg hs] at h2; omega
      exact pi_single_fin_eq_self hidx0 (1 : K)
  · intro b _ hb
    refine Finset.prod_eq_zero (Finset.mem_univ s0) ?_
    rw [dif_pos (Nat.zero_lt_one)]
    have hne : idx s0 ≠ ⟨b.1, by dsimp only [dims, s0]; simp only [Nat.zero_lt_one, ↓reduceIte]; exact b.2⟩ := by
      intro h; exact hb (Fin.ext (congrArg Fin.val h).symm)
    rw [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Direct bilinear restriction `partialDiag (k + 1) ≤ partialDiag k ⊗ E_{0, k}(2)`. -/
private lemma partialDiag_step_restrict {K : Type} [Field K] {d k : ℕ}
    (hk1 : 1 ≤ k) (hkd : k < d) :
    MME.TensorObj.Restrict (partialDiag K d (k + 1))
      (MME.TensorObj.kron (partialDiag K d k) (edgeObj K d ⟨0, by omega⟩ ⟨k, hkd⟩ 2)) := by
  have h0k : (⟨0, by omega⟩ : Fin d) ≠ ⟨k, hkd⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  let dimsK : Fin d → ℕ := fun s => if s.1 < k then 2 else 1
  let dimsE : Fin d → ℕ := fun s => if s = ⟨0, by omega⟩ ∨ s = ⟨k, hkd⟩ then 2 else 1
  let dims1 : Fin d → ℕ := fun s => if s.1 < k + 1 then 2 else 1
  have hE_eq : edgeObj K d ⟨0, by omega⟩ ⟨k, hkd⟩ 2 =
      mkFinObj K dimsE (∑ b : Fin 2, tprod K (s := finSpace K dimsE) fun s =>
        if hs : s = ⟨0, by omega⟩ ∨ s = ⟨k, hkd⟩ then
          Pi.single (⟨b.1, by simp only [dimsE, if_pos hs]; exact b.2⟩ : Fin (dimsE s)) (1 : K)
        else
          Pi.single (⟨0, by simp only [dimsE, if_neg hs]; omega⟩ : Fin (dimsE s)) (1 : K)) := by
    unfold edgeObj; rw [dif_neg h0k]
  rw [hE_eq]
  let B : ∀ s : Fin d, finSpace K dimsK s →ₗ[K] finSpace K dimsE s →ₗ[K] finSpace K dims1 s :=
    fun s =>
      if hs0 : s.1 = 0 then
        LinearMap.mk₂ K (fun v w i =>
          v ⟨i.1, by
            have := i.2; simp only [dims1, hs0, show 0 < k + 1 by omega, ↓reduceIte] at this
            simp only [dimsK, hs0, show 0 < k by omega, ↓reduceIte]; exact this⟩ *
          w ⟨i.1, by
            have := i.2; simp only [dims1, hs0, show 0 < k + 1 by omega, ↓reduceIte] at this
            have hs' : s = ⟨0, by omega⟩ := Fin.ext hs0
            simp only [dimsE, hs', true_or, ↓reduceIte]; exact this⟩)
          (fun _ _ _ => by ext i; simp [Pi.add_apply]; ring)
          (fun _ _ _ => by ext i; simp [Pi.smul_apply, mul_assoc])
          (fun _ _ _ => by ext i; simp [Pi.add_apply]; ring)
          (fun _ _ _ => by ext i; simp [Pi.smul_apply]; ring)
      else if hsk : s.1 < k then
        LinearMap.mk₂ K (fun v w i =>
          v ⟨i.1, by
            have := i.2; simp only [dims1, show s.1 < k + 1 by omega, ↓reduceIte] at this
            simp only [dimsK, hsk, ↓reduceIte]; exact this⟩ *
          w ⟨0, by dsimp [dimsE]; split_ifs <;> omega⟩)
          (fun _ _ _ => by ext i; simp [Pi.add_apply]; ring)
          (fun _ _ _ => by ext i; simp [Pi.smul_apply, mul_assoc])
          (fun _ _ _ => by ext i; simp [Pi.add_apply]; ring)
          (fun _ _ _ => by ext i; simp [Pi.smul_apply]; ring)
      else if hsek : s.1 = k then
        LinearMap.mk₂ K (fun v w i =>
          v ⟨0, by simp only [dimsK, hsk, ↓reduceIte]; omega⟩ *
          w ⟨i.1, by
            have := i.2; simp only [dims1, hsek, lt_add_one, ↓reduceIte] at this
            have hs' : s = ⟨k, hkd⟩ := Fin.ext hsek
            simp only [dimsE, hs', or_true, ↓reduceIte]; exact this⟩)
          (fun _ _ _ => by ext i; simp [Pi.add_apply]; ring)
          (fun _ _ _ => by ext i; simp [Pi.smul_apply, mul_assoc])
          (fun _ _ _ => by ext i; simp [Pi.add_apply]; ring)
          (fun _ _ _ => by ext i; simp [Pi.smul_apply]; ring)
      else
        LinearMap.mk₂ K (fun v w _ =>
          v ⟨0, by simp only [dimsK, hsk, ↓reduceIte]; omega⟩ *
          w ⟨0, by dsimp [dimsE]; split_ifs <;> omega⟩)
          (fun _ _ _ => by ext i; simp [Pi.add_apply]; ring)
          (fun _ _ _ => by ext i; simp [Pi.smul_apply, mul_assoc])
          (fun _ _ _ => by ext i; simp [Pi.add_apply]; ring)
          (fun _ _ _ => by ext i; simp [Pi.smul_apply]; ring)
  refine ⟨fun s => TensorProduct.lift (B s), ?_⟩
  change PiTensorProduct.map (fun s => TensorProduct.lift (B s))
    (MME.interchange
      (∑ b₁ : Fin 2, tprod K (s := finSpace K dimsK) fun s =>
        if hs : s.1 < k then
          Pi.single (⟨b₁.1, by simp only [dimsK, if_pos hs]; exact b₁.2⟩ : Fin (dimsK s)) (1 : K)
        else
          Pi.single (⟨0, by simp only [dimsK, if_neg hs]; omega⟩ : Fin (dimsK s)) (1 : K))
      (∑ b₂ : Fin 2, tprod K (s := finSpace K dimsE) fun s =>
        if hs : s = ⟨0, by omega⟩ ∨ s = ⟨k, hkd⟩ then
          Pi.single (⟨b₂.1, by simp only [dimsE, if_pos hs]; exact b₂.2⟩ : Fin (dimsE s)) (1 : K)
        else
          Pi.single (⟨0, by simp only [dimsE, if_neg hs]; omega⟩ : Fin (dimsE s)) (1 : K))) =
    ∑ b : Fin 2, tprod K (s := finSpace K dims1) fun s =>
      if hs : s.1 < k + 1 then
        Pi.single (⟨b.1, by simp only [dims1, if_pos hs]; exact b.2⟩ : Fin (dims1 s)) (1 : K)
      else
        Pi.single (⟨0, by simp only [dims1, if_neg hs]; omega⟩ : Fin (dims1 s)) (1 : K)
  simp only [map_sum, LinearMap.sum_apply, interchange_tprod, PiTensorProduct.map_tprod,
    TensorProduct.lift.tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_eq_single b₁]
  · congr 1; funext s
    by_cases hs0 : s.1 = 0
    · have hsk : s.1 < k := by omega
      have hsk1 : s.1 < k + 1 := by omega
      have hse : s = ⟨0, by omega⟩ ∨ s = ⟨k, hkd⟩ := Or.inl (Fin.ext hs0)
      rw [dif_pos hsk, dif_pos hse, dif_pos hsk1]
      dsimp only [B]; rw [dif_pos hs0]
      ext i; simp only [LinearMap.mk₂_apply]
      by_cases hib : i.1 = b₁.1
      · have h1 : (⟨i.1, by
            have := i.2; simp only [dims1, hs0, show 0 < k + 1 by omega, ↓reduceIte] at this
            simp only [dimsK, hs0, show 0 < k by omega, ↓reduceIte]; exact this⟩ : Fin (dimsK s)) =
            ⟨b₁.1, by simp only [dimsK, if_pos hsk]; exact b₁.2⟩ := Fin.ext hib
        have h2 : (⟨i.1, by
            have := i.2; simp only [dims1, hs0, show 0 < k + 1 by omega, ↓reduceIte] at this
            have hs' : s = ⟨0, by omega⟩ := Fin.ext hs0
            simp only [dimsE, hs', true_or, ↓reduceIte]; exact this⟩ : Fin (dimsE s)) =
            ⟨b₁.1, by simp only [dimsE, if_pos hse]; exact b₁.2⟩ := Fin.ext hib
        have h3 : i = ⟨b₁.1, by simp only [dims1, if_pos hsk1]; exact b₁.2⟩ := Fin.ext hib
        rw [h1, h2, h3, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same, mul_one]
      · have h1 : (⟨i.1, by
            have := i.2; simp only [dims1, hs0, show 0 < k + 1 by omega, ↓reduceIte] at this
            simp only [dimsK, hs0, show 0 < k by omega, ↓reduceIte]; exact this⟩ : Fin (dimsK s)) ≠
            ⟨b₁.1, by simp only [dimsK, if_pos hsk]; exact b₁.2⟩ := fun h => hib (congrArg Fin.val h)
        have h3 : i ≠ ⟨b₁.1, by simp only [dims1, if_pos hsk1]; exact b₁.2⟩ :=
          fun h => hib (congrArg Fin.val h)
        rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h3, zero_mul]
    · by_cases hsk : s.1 < k
      · have hsk1 : s.1 < k + 1 := by omega
        have hse : ¬ (s = ⟨0, by omega⟩ ∨ s = ⟨k, hkd⟩) := by
          rintro (h | h) <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
        rw [dif_pos hsk, dif_neg hse, dif_pos hsk1]
        dsimp only [B]; rw [dif_neg hs0, dif_pos hsk]
        ext i; simp only [LinearMap.mk₂_apply, Pi.single_eq_same, mul_one]
        by_cases hib : i.1 = b₁.1
        · rw [pi_single_fin_eq_self hib, pi_single_fin_eq_self hib]
        · rw [pi_single_fin_eq_zero hib, pi_single_fin_eq_zero hib]
      · by_cases hsek : s.1 = k
        · have hsk1 : s.1 < k + 1 := by omega
          have hse : s = ⟨0, by omega⟩ ∨ s = ⟨k, hkd⟩ := Or.inr (Fin.ext hsek)
          rw [dif_neg hsk, dif_pos hse, dif_pos hsk1]
          dsimp only [B]; rw [dif_neg hs0, dif_neg hsk, dif_pos hsek]
          ext i; simp only [LinearMap.mk₂_apply, Pi.single_eq_same, one_mul]
          by_cases hib : i.1 = b₁.1
          · rw [pi_single_fin_eq_self hib, pi_single_fin_eq_self hib]
          · rw [pi_single_fin_eq_zero hib, pi_single_fin_eq_zero hib]
        · have hsk1 : ¬ s.1 < k + 1 := by omega
          have hse : ¬ (s = ⟨0, by omega⟩ ∨ s = ⟨k, hkd⟩) := by
            rintro (h | h) <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
          rw [dif_neg hsk, dif_neg hse, dif_neg hsk1]
          dsimp only [B]; rw [dif_neg hs0, dif_neg hsk, dif_neg hsek]
          ext i; simp only [LinearMap.mk₂_apply, Pi.single_eq_same, mul_one]
          have hi0 : i.1 = 0 := by
            have h2 : i.1 < dims1 s := i.2
            simp only [dims1, if_neg hsk1] at h2; omega
          exact (pi_single_fin_eq_self hi0 (1 : K)).symm
  · intro b₂ _ hbne
    have hzero0 :
        B ⟨0, by omega⟩
          (if hs : (⟨0, by omega⟩ : Fin d).1 < k then
            Pi.single (⟨b₁.1, by simp only [dimsK, if_pos hs]; exact b₁.2⟩ :
              Fin (dimsK ⟨0, by omega⟩)) (1 : K)
           else
            Pi.single (⟨0, by simp only [dimsK, if_neg hs]; omega⟩ :
              Fin (dimsK ⟨0, by omega⟩)) (1 : K))
          (if hs : (⟨0, by omega⟩ : Fin d) = ⟨0, by omega⟩ ∨
              (⟨0, by omega⟩ : Fin d) = ⟨k, hkd⟩ then
            Pi.single (⟨b₂.1, by simp only [dimsE, if_pos hs]; exact b₂.2⟩ :
              Fin (dimsE ⟨0, by omega⟩)) (1 : K)
           else
            Pi.single (⟨0, by simp only [dimsE, if_neg hs]; omega⟩ :
              Fin (dimsE ⟨0, by omega⟩)) (1 : K)) = 0 := by
      rw [dif_pos (show 0 < k by omega), dif_pos (Or.inl rfl)]
      dsimp only [B]; rw [dif_pos rfl]
      ext i; simp only [LinearMap.mk₂_apply, Pi.zero_apply]
      by_cases hi : i.1 = b₁.1
      · refine mul_eq_zero_of_right _ (pi_single_fin_eq_zero ?_ 1)
        intro h; exact hbne (Fin.ext (h.symm.trans hi))
      · refine mul_eq_zero_of_left (pi_single_fin_eq_zero ?_ 1) _
        exact hi
    exact MultilinearMap.map_coord_zero (tprod K) ⟨0, by omega⟩ hzero0
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma partialDiag_d_iso_diagObj {K : Type} [Field K] (d : ℕ) :
    MME.TensorObj.Isomorphic (MME.TensorObj.diagObj K d 2) (partialDiag K d d) := by
  let dims : Fin d → ℕ := fun s => if s.1 < d then 2 else 1
  have hdims : ∀ s : Fin d, dims s = 2 := fun s => if_pos s.2
  let e : ∀ s : Fin d, (Fin 2 → K) ≃ₗ[K] finSpace K dims s := fun s =>
    LinearEquiv.funCongrLeft K K (finCongr (hdims s))
  refine isomorphic_of_linearEquiv e ?_
  change PiTensorProduct.map (fun s => (e s).toLinearMap)
    (∑ b : Fin 2, tprod K (fun _ : Fin d => (Pi.single b (1 : K) : Fin 2 → K))) =
    (partialDiag K d d).t
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [PiTensorProduct.map_tprod]
  congr 1; funext s
  rw [dif_pos s.2]
  ext i
  simp only [e, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  by_cases h : i.1 = b.1
  · have hi1 : finCongr (hdims s) i = b := Fin.ext h
    have hi2 : i = ⟨b.1, by simp only [dims, if_pos s.2]; exact b.2⟩ := Fin.ext h
    rw [hi1, hi2, Pi.single_eq_same, Pi.single_eq_same]
  · have hi1 : finCongr (hdims s) i ≠ b := fun heq => h (congrArg Fin.val heq)
    have hi2 : i ≠ ⟨b.1, by simp only [dims, if_pos s.2]; exact b.2⟩ :=
      fun heq => h (congrArg Fin.val heq)
    rw [Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2]

/-- **Scale bound by spanning star:** For every price `P` on `d ≥ 2` sites,
`P.scale ≤ ∑ i : Fin d, P.dist 0 i`. -/
private lemma price_scale_le_sum_dist {K : Type} [Field K] {d : ℕ} (hd : 1 < d)
    (P : Price K d hd) :
    P.scale ≤ ∑ i : Fin d, P.dist ⟨0, by omega⟩ i := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmono := (price_basics.1 K hd P).2.2.1
  have hkron := (price_basics.1 K hd P).2.2.2.1
  have hdiag := (price_basics.1 K hd P).2.2.2.2.2.1 2 (by decide)
  have hedge := (price_basics.2.2.1 K hd P).2.2.2.2.2
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ d →
      P.eval (partialDiag K d k) ≤
        ∑ j ∈ Finset.univ.filter (fun s : Fin d => s.1 < k),
          P.eval (edgeObj K d ⟨0, by omega⟩ j 2) := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k ih =>
      intro hkd
      by_cases hk0 : k = 0
      · subst hk0
        have h1 := hmono (partialDiag K d 1) MME.TensorObj.oneObj
          (partialDiag_one_restrict_oneObj (by omega))
          (partialDiag_t_ne_zero (by omega) (by omega))
        have hone : P.eval (MME.TensorObj.oneObj (K := K) (d := d)) = 0 := by
          have := (price_basics.1 K hd P).2.2.2.2.1 MME.TensorObj.oneObj 0 oneObj_t_ne_zero
          simpa [kronPow] using this
        have hfilt : Finset.univ.filter (fun s : Fin d => s.1 < 1) = {⟨0, by omega⟩} := by
          ext s; simp [Fin.ext_iff]
        rw [hfilt, Finset.sum_singleton, hedge _ _ 2 (by decide),
          (price_basics.2.2.1 K hd P).1, zero_mul]
        linarith
      · have hk1' : 1 ≤ k := by omega
        have hstep := hmono _ _ (partialDiag_step_restrict hk1' (by omega))
          (partialDiag_t_ne_zero (by omega) (by omega))
        rw [hkron _ _ (partialDiag_t_ne_zero (by omega) (by omega))
          (edgeObj_t_ne_zero _ _ (by decide))] at hstep
        have hih := ih hk1' (by omega)
        have hsplit : Finset.univ.filter (fun s : Fin d => s.1 < k + 1) =
            insert (⟨k, by omega⟩ : Fin d)
              (Finset.univ.filter (fun s : Fin d => s.1 < k)) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnotmem : (⟨k, by omega⟩ : Fin d) ∉
            Finset.univ.filter (fun s : Fin d => s.1 < k) := by simp
        rw [hsplit, Finset.sum_insert hnotmem]
        linarith
  have hd_bound := hind d (by omega) le_rfl
  have hfilt_all : Finset.univ.filter (fun s : Fin d => s.1 < d) = Finset.univ := by
    ext s; simp
  rw [hfilt_all] at hd_bound
  have hiso := price_eval_of_iso P (partialDiag_d_iso_diagObj d)
    (diagObj_t_ne_zero (by omega) (by decide))
  rw [hdiag] at hiso
  have hsum_eq : (∑ j : Fin d, P.eval (edgeObj K d ⟨0, by omega⟩ j 2)) =
      (∑ j : Fin d, P.dist ⟨0, by omega⟩ j) * Real.log 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => hedge ⟨0, by omega⟩ j 2 (by decide)
  rw [hsum_eq, ← hiso] at hd_bound
  exact le_of_mul_le_mul_right hd_bound hlog2_pos

/-- Multiplication map `K ⊗ K →ₗ K`. -/
private noncomputable def mulK (K : Type) [Field K] : (K ⊗[K] K) →ₗ[K] K :=
  TensorProduct.lift (LinearMap.mul K K)

/-- Product of 5 linear functionals times a fixed target vector. -/
private noncomputable def rank1Map5 {K : Type} [Field K] {V₁ V₂ V₃ V₄ V₅ W : Type}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup V₃] [Module K V₃] [AddCommGroup V₄] [Module K V₄]
    [AddCommGroup V₅] [Module K V₅] [AddCommGroup W] [Module K W]
    (φ₁ : V₁ →ₗ[K] K) (φ₂ : V₂ →ₗ[K] K) (φ₃ : V₃ →ₗ[K] K) (φ₄ : V₄ →ₗ[K] K) (φ₅ : V₅ →ₗ[K] K)
    (w : W) : ((((V₁ ⊗[K] V₂) ⊗[K] V₃) ⊗[K] V₄) ⊗[K] V₅) →ₗ[K] W :=
  let m12 := (mulK K).comp (TensorProduct.map φ₁ φ₂)
  let m123 := (mulK K).comp (TensorProduct.map m12 φ₃)
  let m1234 := (mulK K).comp (TensorProduct.map m123 φ₄)
  let m12345 := (mulK K).comp (TensorProduct.map m1234 φ₅)
  m12345.smulRight w

@[simp]
private lemma rank1Map5_tmul {K : Type} [Field K] {V₁ V₂ V₃ V₄ V₅ W : Type}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup V₃] [Module K V₃] [AddCommGroup V₄] [Module K V₄]
    [AddCommGroup V₅] [Module K V₅] [AddCommGroup W] [Module K W]
    (φ₁ : V₁ →ₗ[K] K) (φ₂ : V₂ →ₗ[K] K) (φ₃ : V₃ →ₗ[K] K) (φ₄ : V₄ →ₗ[K] K) (φ₅ : V₅ →ₗ[K] K)
    (w : W) (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) (v₄ : V₄) (v₅ : V₅) :
    rank1Map5 φ₁ φ₂ φ₃ φ₄ φ₅ w ((((v₁ ⊗ₜ[K] v₂) ⊗ₜ[K] v₃) ⊗ₜ[K] v₄) ⊗ₜ[K] v₅) =
      (φ₁ v₁ * φ₂ v₂ * φ₃ v₃ * φ₄ v₄ * φ₅ v₅) • w := by
  simp [rank1Map5, mulK]

private lemma kron_t_ne_zero {K : Type} [Field K] {d : ℕ} {X Y : MME.TensorObj K d}
    (hX : X.t ≠ 0) (hY : Y.t ≠ 0) : (MME.TensorObj.kron X Y).t ≠ 0 := by
  let bx : ∀ s, Module.Basis (Module.Free.ChooseBasisIndex K (X.V s)) K (X.V s) :=
    fun s => Module.Free.chooseBasis K (X.V s)
  let by_ : ∀ s, Module.Basis (Module.Free.ChooseBasisIndex K (Y.V s)) K (Y.V s) :=
    fun s => Module.Free.chooseBasis K (Y.V s)
  let Bx := Basis.piTensorProduct bx
  let By := Basis.piTensorProduct by_
  have hx : ∃ ix, Bx.repr X.t ix ≠ 0 := by
    by_contra h; push Not at h; exact hX (Bx.repr.injective (by ext ix; simp [h ix]))
  have hy : ∃ iy, By.repr Y.t iy ≠ 0 := by
    by_contra h; push Not at h; exact hY (By.repr.injective (by ext iy; simp [h iy]))
  obtain ⟨ix, hix⟩ := hx
  obtain ⟨iy, hiy⟩ := hy
  intro h0
  let φ : ∀ s, (X.V s ⊗[K] Y.V s) →ₗ[K] K := fun s =>
    TensorProduct.lift (LinearMap.mk₂ K (fun u v => (bx s).coord (ix s) u * (by_ s).coord (iy s) v)
      (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp [mul_assoc])
      (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp; ring))
  have hmap : ∀ (a : PiTensorProduct K X.V) (b : PiTensorProduct K Y.V),
      (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map φ (MME.interchange a b)) =
      Bx.repr a ix * By.repr b iy := by
    intro a
    refine PiTensorProduct.induction_on a ?_ ?_
    · intro r v b
      refine PiTensorProduct.induction_on b ?_ ?_
      · intro s w
        simp only [map_smul, LinearMap.smul_apply, interchange_tprod, PiTensorProduct.map_tprod,
          constantBaseRingEquiv_tprod, φ, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          Finset.prod_mul_distrib, smul_eq_mul, Finsupp.smul_apply]
        dsimp only [Bx, By]
        rw [Basis.piTensorProduct_repr_tprod_apply, Basis.piTensorProduct_repr_tprod_apply]
        simp only [Module.Basis.coord_apply]
        ring
      · intro b₁ b₂ hb₁ hb₂
        simp only [map_add, hb₁, hb₂, Finsupp.add_apply, mul_add]
    · intro a₁ a₂ ha₁ ha₂ b
      simp only [map_add, LinearMap.add_apply, ha₁, ha₂, Finsupp.add_apply, add_mul]
  have hval := hmap X.t Y.t
  have h0' : MME.interchange X.t Y.t = 0 := h0
  rw [h0', map_zero, map_zero] at hval
  exact mul_ne_zero hix hiy hval.symm

private lemma kronPow_t_ne_zero {K : Type} [Field K] {d : ℕ}
    {X : MME.TensorObj K d} (hX : X.t ≠ 0) (n : ℕ) : (kronPow X n).t ≠ 0 := by
  induction n with
  | zero => exact oneObj_t_ne_zero
  | succ m ih => exact kron_t_ne_zero ih hX

/-- **5-edge wire-routing bound on `Fin 8`:** A bilinear rank-`R` tensor
`c(idx) = ∑ r, F r (idx s0) (idx s2) * G r (idx s1) (idx s3)` supported on four pairwise
distinct sites `s0, s1, s2, s3` can be routed through two relay sites `sp, sq` distinct from
`s0, s1, s2, s3` and from each other. -/
private lemma rank_routing_bound {K : Type} [Field K]
    (P : Price K 8 (by decide))
    (s0 s1 s2 s3 sp sq : Fin 8)
    (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h03 : s0 ≠ s3) (h0p : s0 ≠ sp) (h0q : s0 ≠ sq)
    (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h1p : s1 ≠ sp) (h1q : s1 ≠ sq)
    (h23 : s2 ≠ s3) (h2p : s2 ≠ sp) (h2q : s2 ≠ sq)
    (h3p : s3 ≠ sp) (h3q : s3 ≠ sq) (hpq : sp ≠ sq)
    {qX qY R : ℕ} (hqX : 0 < qX) (hqY : 0 < qY) (hR : 0 < R)
    (F G : Fin R → Fin qX → Fin qY → K) :
    let dims : Fin 8 → ℕ := fun s =>
      if s = s0 ∨ s = s1 then qX else if s = s2 ∨ s = s3 then qY else 1
    let T := coordTensor K dims (fun idx =>
      ∑ r : Fin R,
        F r ⟨(idx s0).1, by have := (idx s0).2; simp only [dims, true_or, ↓reduceIte] at this; exact this⟩
            ⟨(idx s2).1, by
              have := (idx s2).2
              have hnot : ¬ (s2 = s0 ∨ s2 = s1) := by
                rintro (h | h) <;> [exact h02 h.symm; exact h12 h.symm]
              simp only [dims, if_neg hnot, true_or, ↓reduceIte] at this; exact this⟩ *
        G r ⟨(idx s1).1, by have := (idx s1).2; simp only [dims, or_true, ↓reduceIte] at this; exact this⟩
            ⟨(idx s3).1, by
              have := (idx s3).2
              have hnot : ¬ (s3 = s0 ∨ s3 = s1) := by
                rintro (h | h) <;> [exact h03 h.symm; exact h13 h.symm]
              simp only [dims, if_neg hnot, or_true, ↓reduceIte] at this; exact this⟩)
    T.t ≠ 0 →
      P.eval T ≤
        (P.dist s0 sp + P.dist sq s1) * Real.log (qX : ℝ) +
        (P.dist s2 sp + P.dist sq s3) * Real.log (qY : ℝ) +
        P.dist sp sq * Real.log (R : ℝ) := by
  intro dims T hTne
  let E1 := edgeObj K 8 s0 sp qX
  let E2 := edgeObj K 8 s2 sp qY
  let E3 := edgeObj K 8 sp sq R
  let E4 := edgeObj K 8 sq s1 qX
  let E5 := edgeObj K 8 sq s3 qY
  let W := MME.TensorObj.kron
    (MME.TensorObj.kron
      (MME.TensorObj.kron
        (MME.TensorObj.kron E1 E2) E3) E4) E5
  have hE1 : E1.t ≠ 0 := edgeObj_t_ne_zero s0 sp hqX
  have hE2 : E2.t ≠ 0 := edgeObj_t_ne_zero s2 sp hqY
  have hE3 : E3.t ≠ 0 := edgeObj_t_ne_zero sp sq hR
  have hE4 : E4.t ≠ 0 := edgeObj_t_ne_zero sq s1 hqX
  have hE5 : E5.t ≠ 0 := edgeObj_t_ne_zero sq s3 hqY
  have hWprice : P.eval W =
      (P.dist s0 sp + P.dist sq s1) * Real.log (qX : ℝ) +
      (P.dist s2 sp + P.dist sq s3) * Real.log (qY : ℝ) +
      P.dist sp sq * Real.log (R : ℝ) := by
    have hkron := (price_basics.1 K (by decide) P).2.2.2.1
    have hedge := (price_basics.2.2.1 K (by decide) P).2.2.2.2.2
    have h12 := kron_t_ne_zero hE1 hE2
    have h123 := kron_t_ne_zero h12 hE3
    have h1234 := kron_t_ne_zero h123 hE4
    rw [hkron _ _ h1234 hE5, hkron _ _ h123 hE4, hkron _ _ h12 hE3, hkron _ _ hE1 hE2]
    rw [hedge s0 sp qX hqX, hedge s2 sp qY hqY, hedge sp sq R hR,
      hedge sq s1 qX hqX, hedge sq s3 qY hqY]
    ring
  rw [← hWprice]
  refine (price_basics.1 K (by decide) P).2.2.1 T W ?_ hTne
  let d1 : Fin 8 → ℕ := fun s => if s = s0 ∨ s = sp then qX else 1
  let d2 : Fin 8 → ℕ := fun s => if s = s2 ∨ s = sp then qY else 1
  let d3 : Fin 8 → ℕ := fun s => if s = sp ∨ s = sq then R else 1
  let d4 : Fin 8 → ℕ := fun s => if s = sq ∨ s = s1 then qX else 1
  let d5 : Fin 8 → ℕ := fun s => if s = sq ∨ s = s3 then qY else 1
  let v1 (x1 : Fin qX) (s : Fin 8) : finSpace K d1 s :=
    if hs : s = s0 ∨ s = sp then
      Pi.single (⟨x1.1, by simp only [d1, if_pos hs]; exact x1.2⟩ : Fin (d1 s)) (1 : K)
    else Pi.single (⟨0, by simp only [d1, if_neg hs]; omega⟩ : Fin (d1 s)) (1 : K)
  let v2 (y1 : Fin qY) (s : Fin 8) : finSpace K d2 s :=
    if hs : s = s2 ∨ s = sp then
      Pi.single (⟨y1.1, by simp only [d2, if_pos hs]; exact y1.2⟩ : Fin (d2 s)) (1 : K)
    else Pi.single (⟨0, by simp only [d2, if_neg hs]; omega⟩ : Fin (d2 s)) (1 : K)
  let v3 (r : Fin R) (s : Fin 8) : finSpace K d3 s :=
    if hs : s = sp ∨ s = sq then
      Pi.single (⟨r.1, by simp only [d3, if_pos hs]; exact r.2⟩ : Fin (d3 s)) (1 : K)
    else Pi.single (⟨0, by simp only [d3, if_neg hs]; omega⟩ : Fin (d3 s)) (1 : K)
  let v4 (x2 : Fin qX) (s : Fin 8) : finSpace K d4 s :=
    if hs : s = sq ∨ s = s1 then
      Pi.single (⟨x2.1, by simp only [d4, if_pos hs]; exact x2.2⟩ : Fin (d4 s)) (1 : K)
    else Pi.single (⟨0, by simp only [d4, if_neg hs]; omega⟩ : Fin (d4 s)) (1 : K)
  let v5 (y2 : Fin qY) (s : Fin 8) : finSpace K d5 s :=
    if hs : s = sq ∨ s = s3 then
      Pi.single (⟨y2.1, by simp only [d5, if_pos hs]; exact y2.2⟩ : Fin (d5 s)) (1 : K)
    else Pi.single (⟨0, by simp only [d5, if_neg hs]; omega⟩ : Fin (d5 s)) (1 : K)
  have hE1_eq : E1 = mkFinObj K d1 (∑ x1 : Fin qX, tprod K (v1 x1)) := by
    dsimp only [E1]; unfold edgeObj; rw [dif_neg h0p]
  have hE2_eq : E2 = mkFinObj K d2 (∑ y1 : Fin qY, tprod K (v2 y1)) := by
    dsimp only [E2]; unfold edgeObj; rw [dif_neg h2p]
  have hE3_eq : E3 = mkFinObj K d3 (∑ r : Fin R, tprod K (v3 r)) := by
    dsimp only [E3]; unfold edgeObj; rw [dif_neg hpq]
  have hE4_eq : E4 = mkFinObj K d4 (∑ x2 : Fin qX, tprod K (v4 x2)) := by
    dsimp only [E4]; unfold edgeObj; rw [dif_neg h1q.symm]
  have hE5_eq : E5 = mkFinObj K d5 (∑ y2 : Fin qY, tprod K (v5 y2)) := by
    dsimp only [E5]; unfold edgeObj; rw [dif_neg h3q.symm]
  dsimp only [W]
  rw [hE1_eq, hE2_eq, hE3_eq, hE4_eq, hE5_eq]
  have hd1_pos : ∀ s, 0 < d1 s := fun s => by dsimp [d1]; split_ifs <;> omega
  have hd2_pos : ∀ s, 0 < d2 s := fun s => by dsimp [d2]; split_ifs <;> omega
  have hd3_pos : ∀ s, 0 < d3 s := fun s => by dsimp [d3]; split_ifs <;> omega
  have hd4_pos : ∀ s, 0 < d4 s := fun s => by dsimp [d4]; split_ifs <;> omega
  have hd5_pos : ∀ s, 0 < d5 s := fun s => by dsimp [d5]; split_ifs <;> omega
  have hdims_pos : ∀ s, 0 < dims s := fun s => by dsimp [dims]; split_ifs <;> omega
  let p0 (dk : Fin 8 → ℕ) (s : Fin 8) (h : 0 < dk s) : finSpace K dk s →ₗ[K] K :=
    LinearMap.proj ⟨0, h⟩
  have hn2 : ¬ (s2 = s0 ∨ s2 = s1) := by rintro (h | h) <;> [exact h02 h.symm; exact h12 h.symm]
  have hn3 : ¬ (s3 = s0 ∨ s3 = s1) := by rintro (h | h) <;> [exact h03 h.symm; exact h13 h.symm]
  let g : ∀ s : Fin 8,
      ((((finSpace K d1 s ⊗[K] finSpace K d2 s) ⊗[K] finSpace K d3 s) ⊗[K]
          finSpace K d4 s) ⊗[K] finSpace K d5 s) →ₗ[K] finSpace K dims s := fun s =>
    if hs : s = s0 then
      ∑ x1 : Fin qX,
        rank1Map5
          (LinearMap.proj ⟨x1.1, by simp only [d1, hs, true_or, ↓reduceIte]; exact x1.2⟩)
          (p0 d2 s (hd2_pos s)) (p0 d3 s (hd3_pos s)) (p0 d4 s (hd4_pos s)) (p0 d5 s (hd5_pos s))
          (Pi.single ⟨x1.1, by simp only [dims, hs, true_or, ↓reduceIte]; exact x1.2⟩ (1 : K))
    else if hs : s = s1 then
      ∑ x2 : Fin qX,
        rank1Map5
          (p0 d1 s (hd1_pos s)) (p0 d2 s (hd2_pos s)) (p0 d3 s (hd3_pos s))
          (LinearMap.proj ⟨x2.1, by simp only [d4, hs, or_true, ↓reduceIte]; exact x2.2⟩)
          (p0 d5 s (hd5_pos s))
          (Pi.single ⟨x2.1, by simp only [dims, hs, or_true, ↓reduceIte]; exact x2.2⟩ (1 : K))
    else if hs : s = s2 then
      ∑ y1 : Fin qY,
        rank1Map5
          (p0 d1 s (hd1_pos s))
          (LinearMap.proj ⟨y1.1, by simp only [d2, hs, true_or, ↓reduceIte]; exact y1.2⟩)
          (p0 d3 s (hd3_pos s)) (p0 d4 s (hd4_pos s)) (p0 d5 s (hd5_pos s))
          (Pi.single ⟨y1.1, by simp only [dims, hs, if_neg hn2, true_or, ↓reduceIte]; exact y1.2⟩ (1 : K))
    else if hs : s = s3 then
      ∑ y2 : Fin qY,
        rank1Map5
          (p0 d1 s (hd1_pos s)) (p0 d2 s (hd2_pos s)) (p0 d3 s (hd3_pos s)) (p0 d4 s (hd4_pos s))
          (LinearMap.proj ⟨y2.1, by simp only [d5, hs, or_true, ↓reduceIte]; exact y2.2⟩)
          (Pi.single ⟨y2.1, by simp only [dims, hs, if_neg hn3, or_true, ↓reduceIte]; exact y2.2⟩ (1 : K))
    else if hs : s = sp then
      ∑ r : Fin R, ∑ x1 : Fin qX, ∑ y1 : Fin qY,
        rank1Map5
          (LinearMap.proj ⟨x1.1, by simp only [d1, hs, or_true, ↓reduceIte]; exact x1.2⟩)
          (LinearMap.proj ⟨y1.1, by simp only [d2, hs, or_true, ↓reduceIte]; exact y1.2⟩)
          (LinearMap.proj ⟨r.1, by simp only [d3, hs, true_or, ↓reduceIte]; exact r.2⟩)
          (p0 d4 s (hd4_pos s)) (p0 d5 s (hd5_pos s))
          (F r x1 y1 • Pi.single ⟨0, hdims_pos s⟩ (1 : K))
    else if hs : s = sq then
      ∑ r : Fin R, ∑ x2 : Fin qX, ∑ y2 : Fin qY,
        rank1Map5
          (p0 d1 s (hd1_pos s)) (p0 d2 s (hd2_pos s))
          (LinearMap.proj ⟨r.1, by simp only [d3, hs, or_true, ↓reduceIte]; exact r.2⟩)
          (LinearMap.proj ⟨x2.1, by simp only [d4, hs, true_or, ↓reduceIte]; exact x2.2⟩)
          (LinearMap.proj ⟨y2.1, by simp only [d5, hs, true_or, ↓reduceIte]; exact y2.2⟩)
          (G r x2 y2 • Pi.single ⟨0, hdims_pos s⟩ (1 : K))
    else
      rank1Map5
        (p0 d1 s (hd1_pos s)) (p0 d2 s (hd2_pos s)) (p0 d3 s (hd3_pos s))
        (p0 d4 s (hd4_pos s)) (p0 d5 s (hd5_pos s))
        (Pi.single ⟨0, hdims_pos s⟩ (1 : K))
  refine ⟨g, ?_⟩
  change PiTensorProduct.map g
    (MME.interchange
      (MME.interchange
        (MME.interchange
          (MME.interchange
            (∑ x1 : Fin qX, tprod K (v1 x1))
            (∑ y1 : Fin qY, tprod K (v2 y1)))
          (∑ r : Fin R, tprod K (v3 r)))
        (∑ x2 : Fin qX, tprod K (v4 x2)))
      (∑ y2 : Fin qY, tprod K (v5 y2))) = T.t
  simp only [map_sum, LinearMap.sum_apply, interchange_tprod, PiTensorProduct.map_tprod]
  let targetVec (x1 x2 : Fin qX) (y1 y2 : Fin qY) (s : Fin 8) : finSpace K dims s :=
    if hs : s = s0 then
      Pi.single ⟨x1.1, by simp only [dims, hs, true_or, ↓reduceIte]; exact x1.2⟩ (1 : K)
    else if hs : s = s1 then
      Pi.single ⟨x2.1, by simp only [dims, hs, or_true, ↓reduceIte]; exact x2.2⟩ (1 : K)
    else if hs : s = s2 then
      Pi.single ⟨y1.1, by simp only [dims, hs, if_neg hn2, true_or, ↓reduceIte]; exact y1.2⟩ (1 : K)
    else if hs : s = s3 then
      Pi.single ⟨y2.1, by simp only [dims, hs, if_neg hn3, or_true, ↓reduceIte]; exact y2.2⟩ (1 : K)
    else
      Pi.single ⟨0, hdims_pos s⟩ (1 : K)
  have hg_eval : ∀ (x1 x2 : Fin qX) (y1 y2 : Fin qY) (r : Fin R) (s : Fin 8),
      g s ((((v1 x1 s ⊗ₜ[K] v2 y1 s) ⊗ₜ[K] v3 r s) ⊗ₜ[K] v4 x2 s) ⊗ₜ[K] v5 y2 s) =
        (if s = sp then F r x1 y1 else if s = sq then G r x2 y2 else 1) •
          targetVec x1 x2 y1 y2 s := by
    intro x1 x2 y1 y2 r s
    by_cases hs0 : s = s0
    · have hsp : s ≠ sp := hs0 ▸ h0p
      have hsq : s ≠ sq := hs0 ▸ h0q
      dsimp only [g, targetVec]
      rw [dif_pos hs0, dif_pos hs0, if_neg hsp, if_neg hsq, one_smul]
      simp only [LinearMap.coe_sum, Finset.sum_apply, rank1Map5_tmul, p0, LinearMap.proj_apply]
      rw [Finset.sum_eq_single x1]
      · have h1 : v1 x1 s ⟨x1.1, by simp only [d1, hs0, true_or, ↓reduceIte]; exact x1.2⟩ = 1 := by
          dsimp only [v1]; rw [dif_pos (Or.inl hs0)]; exact pi_single_fin_eq_self rfl 1
        have h2 : v2 y1 s ⟨0, hd2_pos s⟩ = 1 := by
          dsimp only [v2]; rw [dif_neg (by rw [hs0]; rintro (h | h) <;> [exact h02 h; exact h0p h])]
          exact pi_single_fin_eq_self rfl 1
        have h3 : v3 r s ⟨0, hd3_pos s⟩ = 1 := by
          dsimp only [v3]; rw [dif_neg (by rw [hs0]; rintro (h | h) <;> [exact h0p h; exact h0q h])]
          exact pi_single_fin_eq_self rfl 1
        have h4 : v4 x2 s ⟨0, hd4_pos s⟩ = 1 := by
          dsimp only [v4]; rw [dif_neg (by rw [hs0]; rintro (h | h) <;> [exact h0q h; exact h01 h])]
          exact pi_single_fin_eq_self rfl 1
        have h5 : v5 y2 s ⟨0, hd5_pos s⟩ = 1 := by
          dsimp only [v5]; rw [dif_neg (by rw [hs0]; rintro (h | h) <;> [exact h0q h; exact h03 h])]
          exact pi_single_fin_eq_self rfl 1
        rw [h1, h2, h3, h4, h5]; simp
      · intro a _ ha
        have h1 : v1 x1 s ⟨a.1, by simp only [d1, hs0, true_or, ↓reduceIte]; exact a.2⟩ = 0 := by
          dsimp only [v1]; rw [dif_pos (Or.inl hs0)]
          refine pi_single_fin_eq_zero ?_ 1; intro h; exact ha (Fin.ext h)
        rw [h1]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hs1 : s = s1
      · have hsp : s ≠ sp := hs1 ▸ h1p
        have hsq : s ≠ sq := hs1 ▸ h1q
        dsimp only [g, targetVec]
        rw [dif_neg hs0, dif_pos hs1, dif_neg hs0, dif_pos hs1, if_neg hsp, if_neg hsq, one_smul]
        simp only [LinearMap.coe_sum, Finset.sum_apply, rank1Map5_tmul, p0, LinearMap.proj_apply]
        rw [Finset.sum_eq_single x2]
        · have h1 : v1 x1 s ⟨0, hd1_pos s⟩ = 1 := by
            dsimp only [v1]; rw [dif_neg (by rw [hs1]; rintro (h | h) <;> [exact h01 h.symm; exact h1p h])]
            exact pi_single_fin_eq_self rfl 1
          have h2 : v2 y1 s ⟨0, hd2_pos s⟩ = 1 := by
            dsimp only [v2]; rw [dif_neg (by rw [hs1]; rintro (h | h) <;> [exact h12 h; exact h1p h])]
            exact pi_single_fin_eq_self rfl 1
          have h3 : v3 r s ⟨0, hd3_pos s⟩ = 1 := by
            dsimp only [v3]; rw [dif_neg (by rw [hs1]; rintro (h | h) <;> [exact h1p h; exact h1q h])]
            exact pi_single_fin_eq_self rfl 1
          have h4 : v4 x2 s ⟨x2.1, by simp only [d4, hs1, or_true, ↓reduceIte]; exact x2.2⟩ = 1 := by
            dsimp only [v4]; rw [dif_pos (Or.inr hs1)]; exact pi_single_fin_eq_self rfl 1
          have h5 : v5 y2 s ⟨0, hd5_pos s⟩ = 1 := by
            dsimp only [v5]; rw [dif_neg (by rw [hs1]; rintro (h | h) <;> [exact h1q h; exact h13 h])]
            exact pi_single_fin_eq_self rfl 1
          rw [h1, h2, h3, h4, h5]; simp
        · intro a _ ha
          have h4 : v4 x2 s ⟨a.1, by simp only [d4, hs1, or_true, ↓reduceIte]; exact a.2⟩ = 0 := by
            dsimp only [v4]; rw [dif_pos (Or.inr hs1)]
            refine pi_single_fin_eq_zero ?_ 1; intro h; exact ha (Fin.ext h)
          rw [h4]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hs2 : s = s2
        · have hsp : s ≠ sp := hs2 ▸ h2p
          have hsq : s ≠ sq := hs2 ▸ h2q
          dsimp only [g, targetVec]
          rw [dif_neg hs0, dif_neg hs1, dif_pos hs2, dif_neg hs0, dif_neg hs1, dif_pos hs2,
            if_neg hsp, if_neg hsq, one_smul]
          simp only [LinearMap.coe_sum, Finset.sum_apply, rank1Map5_tmul, p0, LinearMap.proj_apply]
          rw [Finset.sum_eq_single y1]
          · have h1 : v1 x1 s ⟨0, hd1_pos s⟩ = 1 := by
              dsimp only [v1]; rw [dif_neg (by rw [hs2]; rintro (h | h) <;> [exact h02 h.symm; exact h2p h])]
              exact pi_single_fin_eq_self rfl 1
            have h2 : v2 y1 s ⟨y1.1, by simp only [d2, hs2, true_or, ↓reduceIte]; exact y1.2⟩ = 1 := by
              dsimp only [v2]; rw [dif_pos (Or.inl hs2)]; exact pi_single_fin_eq_self rfl 1
            have h3 : v3 r s ⟨0, hd3_pos s⟩ = 1 := by
              dsimp only [v3]; rw [dif_neg (by rw [hs2]; rintro (h | h) <;> [exact h2p h; exact h2q h])]
              exact pi_single_fin_eq_self rfl 1
            have h4 : v4 x2 s ⟨0, hd4_pos s⟩ = 1 := by
              dsimp only [v4]; rw [dif_neg (by rw [hs2]; rintro (h | h) <;> [exact h2q h; exact h12 h.symm])]
              exact pi_single_fin_eq_self rfl 1
            have h5 : v5 y2 s ⟨0, hd5_pos s⟩ = 1 := by
              dsimp only [v5]; rw [dif_neg (by rw [hs2]; rintro (h | h) <;> [exact h2q h; exact h23 h])]
              exact pi_single_fin_eq_self rfl 1
            rw [h1, h2, h3, h4, h5]; simp
          · intro a _ ha
            have h2 : v2 y1 s ⟨a.1, by simp only [d2, hs2, true_or, ↓reduceIte]; exact a.2⟩ = 0 := by
              dsimp only [v2]; rw [dif_pos (Or.inl hs2)]
              refine pi_single_fin_eq_zero ?_ 1; intro h; exact ha (Fin.ext h)
            rw [h2]; simp
          · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases hs3 : s = s3
          · have hsp : s ≠ sp := hs3 ▸ h3p
            have hsq : s ≠ sq := hs3 ▸ h3q
            dsimp only [g, targetVec]
            rw [dif_neg hs0, dif_neg hs1, dif_neg hs2, dif_pos hs3,
              dif_neg hs0, dif_neg hs1, dif_neg hs2, dif_pos hs3,
              if_neg hsp, if_neg hsq, one_smul]
            simp only [LinearMap.coe_sum, Finset.sum_apply, rank1Map5_tmul, p0, LinearMap.proj_apply]
            rw [Finset.sum_eq_single y2]
            · have h1 : v1 x1 s ⟨0, hd1_pos s⟩ = 1 := by
                dsimp only [v1]; rw [dif_neg (by rw [hs3]; rintro (h | h) <;> [exact h03 h.symm; exact h3p h])]
                exact pi_single_fin_eq_self rfl 1
              have h2 : v2 y1 s ⟨0, hd2_pos s⟩ = 1 := by
                dsimp only [v2]; rw [dif_neg (by rw [hs3]; rintro (h | h) <;> [exact h23 h.symm; exact h3p h])]
                exact pi_single_fin_eq_self rfl 1
              have h3 : v3 r s ⟨0, hd3_pos s⟩ = 1 := by
                dsimp only [v3]; rw [dif_neg (by rw [hs3]; rintro (h | h) <;> [exact h3p h; exact h3q h])]
                exact pi_single_fin_eq_self rfl 1
              have h4 : v4 x2 s ⟨0, hd4_pos s⟩ = 1 := by
                dsimp only [v4]; rw [dif_neg (by rw [hs3]; rintro (h | h) <;> [exact h3q h; exact h13 h.symm])]
                exact pi_single_fin_eq_self rfl 1
              have h5 : v5 y2 s ⟨y2.1, by simp only [d5, hs3, or_true, ↓reduceIte]; exact y2.2⟩ = 1 := by
                dsimp only [v5]; rw [dif_pos (Or.inr hs3)]; exact pi_single_fin_eq_self rfl 1
              rw [h1, h2, h3, h4, h5]; simp
            · intro a _ ha
              have h5 : v5 y2 s ⟨a.1, by simp only [d5, hs3, or_true, ↓reduceIte]; exact a.2⟩ = 0 := by
                dsimp only [v5]; rw [dif_pos (Or.inr hs3)]
                refine pi_single_fin_eq_zero ?_ 1; intro h; exact ha (Fin.ext h)
              rw [h5]; simp
            · intro h; exact absurd (Finset.mem_univ _) h
          · by_cases hsp : s = sp
            · dsimp only [g, targetVec]
              rw [dif_neg hs0, dif_neg hs1, dif_neg hs2, dif_neg hs3, dif_pos hsp,
                dif_neg hs0, dif_neg hs1, dif_neg hs2, dif_neg hs3, if_pos hsp]
              simp only [LinearMap.coe_sum, Finset.sum_apply, rank1Map5_tmul, p0, LinearMap.proj_apply]
              rw [Finset.sum_eq_single r]
              · rw [Finset.sum_eq_single x1]
                · rw [Finset.sum_eq_single y1]
                  · have h1 : v1 x1 s ⟨x1.1, by simp only [d1, hsp, or_true, ↓reduceIte]; exact x1.2⟩ = 1 := by
                      dsimp only [v1]; rw [dif_pos (Or.inr hsp)]; exact pi_single_fin_eq_self rfl 1
                    have h2 : v2 y1 s ⟨y1.1, by simp only [d2, hsp, or_true, ↓reduceIte]; exact y1.2⟩ = 1 := by
                      dsimp only [v2]; rw [dif_pos (Or.inr hsp)]; exact pi_single_fin_eq_self rfl 1
                    have h3 : v3 r s ⟨r.1, by simp only [d3, hsp, true_or, ↓reduceIte]; exact r.2⟩ = 1 := by
                      dsimp only [v3]; rw [dif_pos (Or.inl hsp)]; exact pi_single_fin_eq_self rfl 1
                    have h4 : v4 x2 s ⟨0, hd4_pos s⟩ = 1 := by
                      dsimp only [v4]; rw [dif_neg (by rw [hsp]; rintro (h | h) <;> [exact hpq h; exact h1p h.symm])]
                      exact pi_single_fin_eq_self rfl 1
                    have h5 : v5 y2 s ⟨0, hd5_pos s⟩ = 1 := by
                      dsimp only [v5]; rw [dif_neg (by rw [hsp]; rintro (h | h) <;> [exact hpq h; exact h3p h.symm])]
                      exact pi_single_fin_eq_self rfl 1
                    rw [h1, h2, h3, h4, h5]; simp
                  · intro b _ hb
                    have h2 : v2 y1 s ⟨b.1, by simp only [d2, hsp, or_true, ↓reduceIte]; exact b.2⟩ = 0 := by
                      dsimp only [v2]; rw [dif_pos (Or.inr hsp)]
                      refine pi_single_fin_eq_zero ?_ 1; intro h; exact hb (Fin.ext h)
                    rw [h2]; simp
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro a _ ha
                  refine Finset.sum_eq_zero fun b _ => ?_
                  have h1 : v1 x1 s ⟨a.1, by simp only [d1, hsp, or_true, ↓reduceIte]; exact a.2⟩ = 0 := by
                    dsimp only [v1]; rw [dif_pos (Or.inr hsp)]
                    refine pi_single_fin_eq_zero ?_ 1; intro h; exact ha (Fin.ext h)
                  rw [h1]; simp
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro r' _ hr'
                refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
                have h3 : v3 r s ⟨r'.1, by simp only [d3, hsp, true_or, ↓reduceIte]; exact r'.2⟩ = 0 := by
                  dsimp only [v3]; rw [dif_pos (Or.inl hsp)]
                  refine pi_single_fin_eq_zero ?_ 1; intro h; exact hr' (Fin.ext h)
                rw [h3]; simp
              · intro h; exact absurd (Finset.mem_univ _) h
            · by_cases hsq : s = sq
              · dsimp only [g, targetVec]
                rw [dif_neg hs0, dif_neg hs1, dif_neg hs2, dif_neg hs3, dif_neg hsp, dif_pos hsq,
                  dif_neg hs0, dif_neg hs1, dif_neg hs2, dif_neg hs3, if_neg hsp, if_pos hsq]
                simp only [LinearMap.coe_sum, Finset.sum_apply, rank1Map5_tmul, p0, LinearMap.proj_apply]
                rw [Finset.sum_eq_single r]
                · rw [Finset.sum_eq_single x2]
                  · rw [Finset.sum_eq_single y2]
                    · have h1 : v1 x1 s ⟨0, hd1_pos s⟩ = 1 := by
                        dsimp only [v1]; rw [dif_neg (by rw [hsq]; rintro (h | h) <;> [exact h0q h.symm; exact hpq h.symm])]
                        exact pi_single_fin_eq_self rfl 1
                      have h2 : v2 y1 s ⟨0, hd2_pos s⟩ = 1 := by
                        dsimp only [v2]; rw [dif_neg (by rw [hsq]; rintro (h | h) <;> [exact h2q h.symm; exact hpq h.symm])]
                        exact pi_single_fin_eq_self rfl 1
                      have h3 : v3 r s ⟨r.1, by simp only [d3, hsq, or_true, ↓reduceIte]; exact r.2⟩ = 1 := by
                        dsimp only [v3]; rw [dif_pos (Or.inr hsq)]; exact pi_single_fin_eq_self rfl 1
                      have h4 : v4 x2 s ⟨x2.1, by simp only [d4, hsq, true_or, ↓reduceIte]; exact x2.2⟩ = 1 := by
                        dsimp only [v4]; rw [dif_pos (Or.inl hsq)]; exact pi_single_fin_eq_self rfl 1
                      have h5 : v5 y2 s ⟨y2.1, by simp only [d5, hsq, true_or, ↓reduceIte]; exact y2.2⟩ = 1 := by
                        dsimp only [v5]; rw [dif_pos (Or.inl hsq)]; exact pi_single_fin_eq_self rfl 1
                      rw [h1, h2, h3, h4, h5]; simp
                    · intro b _ hb
                      have h5 : v5 y2 s ⟨b.1, by simp only [d5, hsq, true_or, ↓reduceIte]; exact b.2⟩ = 0 := by
                        dsimp only [v5]; rw [dif_pos (Or.inl hsq)]
                        refine pi_single_fin_eq_zero ?_ 1; intro h; exact hb (Fin.ext h)
                      rw [h5]; simp
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro a _ ha
                    refine Finset.sum_eq_zero fun b _ => ?_
                    have h4 : v4 x2 s ⟨a.1, by simp only [d4, hsq, true_or, ↓reduceIte]; exact a.2⟩ = 0 := by
                      dsimp only [v4]; rw [dif_pos (Or.inl hsq)]
                      refine pi_single_fin_eq_zero ?_ 1; intro h; exact ha (Fin.ext h)
                    rw [h4]; simp
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro r' _ hr'
                  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
                  have h3 : v3 r s ⟨r'.1, by simp only [d3, hsq, or_true, ↓reduceIte]; exact r'.2⟩ = 0 := by
                    dsimp only [v3]; rw [dif_pos (Or.inr hsq)]
                    refine pi_single_fin_eq_zero ?_ 1; intro h; exact hr' (Fin.ext h)
                  rw [h3]; simp
                · intro h; exact absurd (Finset.mem_univ _) h
              · dsimp only [g, targetVec]
                rw [dif_neg hs0, dif_neg hs1, dif_neg hs2, dif_neg hs3, dif_neg hsp, dif_neg hsq,
                  dif_neg hs0, dif_neg hs1, dif_neg hs2, dif_neg hs3, if_neg hsp, if_neg hsq,
                  one_smul, rank1Map5_tmul]
                have h1 : v1 x1 s ⟨0, hd1_pos s⟩ = 1 := by
                  dsimp only [v1]; rw [dif_neg (by rintro (h | h) <;> [exact hs0 h; exact hsp h])]
                  exact pi_single_fin_eq_self rfl 1
                have h2 : v2 y1 s ⟨0, hd2_pos s⟩ = 1 := by
                  dsimp only [v2]; rw [dif_neg (by rintro (h | h) <;> [exact hs2 h; exact hsp h])]
                  exact pi_single_fin_eq_self rfl 1
                have h3 : v3 r s ⟨0, hd3_pos s⟩ = 1 := by
                  dsimp only [v3]; rw [dif_neg (by rintro (h | h) <;> [exact hsp h; exact hsq h])]
                  exact pi_single_fin_eq_self rfl 1
                have h4 : v4 x2 s ⟨0, hd4_pos s⟩ = 1 := by
                  dsimp only [v4]; rw [dif_neg (by rintro (h | h) <;> [exact hsq h; exact hs1 h])]
                  exact pi_single_fin_eq_self rfl 1
                have h5 : v5 y2 s ⟨0, hd5_pos s⟩ = 1 := by
                  dsimp only [v5]; rw [dif_neg (by rintro (h | h) <;> [exact hsq h; exact hs3 h])]
                  exact pi_single_fin_eq_self rfl 1
                simp only [p0, LinearMap.proj_apply, h1, h2, h3, h4, h5, mul_one, one_smul]
  apply coordTensor_ext_t; intro idx
  rw [tprod_basis_coord]
  simp only [hg_eval, map_sum, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
    LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  have hscal : ∀ (x1 x2 : Fin qX) (y1 y2 : Fin qY) (r : Fin R),
      (∏ s : Fin 8, (if s = sp then F r x1 y1 else if s = sq then G r x2 y2 else 1)) =
      F r x1 y1 * G r x2 y2 := by
    intro x1 x2 y1 y2 r
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ sp)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ sq⟩)]
    have hrest : (∏ s ∈ (Finset.univ.erase sp).erase sq,
        (if s = sp then F r x1 y1 else if s = sq then G r x2 y2 else 1)) = 1 := by
      refine Finset.prod_eq_one fun s hs => ?_
      have h1 : s ≠ sq := (Finset.mem_erase.mp hs).1
      have h2 : s ≠ sp := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      simp [h1, h2]
    simp [hpq.symm, hrest]
  simp_rw [hscal]
  let ix0 : Fin qX := ⟨(idx s0).1, by
    have := (idx s0).2; simp only [dims, true_or, ↓reduceIte] at this; exact this⟩
  let ix1 : Fin qX := ⟨(idx s1).1, by
    have := (idx s1).2; simp only [dims, or_true, ↓reduceIte] at this; exact this⟩
  let iy2 : Fin qY := ⟨(idx s2).1, by
    have := (idx s2).2; simp only [dims, if_neg hn2, true_or, ↓reduceIte] at this; exact this⟩
  let iy3 : Fin qY := ⟨(idx s3).1, by
    have := (idx s3).2; simp only [dims, if_neg hn3, or_true, ↓reduceIte] at this; exact this⟩
  rw [Finset.sum_eq_single iy3]
  · rw [Finset.sum_eq_single ix1]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single iy2]
      · rw [Finset.sum_eq_single ix0]
        · have hprod1 : (∏ s : Fin 8, targetVec ix0 ix1 iy2 iy3 s (idx s)) = 1 := by
            refine Finset.prod_eq_one fun s _ => ?_
            dsimp only [targetVec]
            by_cases hs0 : s = s0
            · rw [dif_pos hs0]; subst hs0; exact pi_single_fin_eq_self rfl 1
            · by_cases hs1 : s = s1
              · rw [dif_neg hs0, dif_pos hs1]; subst hs1; exact pi_single_fin_eq_self rfl 1
              · by_cases hs2 : s = s2
                · rw [dif_neg hs0, dif_neg hs1, dif_pos hs2]; subst hs2; exact pi_single_fin_eq_self rfl 1
                · by_cases hs3 : s = s3
                  · rw [dif_neg hs0, dif_neg hs1, dif_neg hs2, dif_pos hs3]; subst hs3
                    exact pi_single_fin_eq_self rfl 1
                  · rw [dif_neg hs0, dif_neg hs1, dif_neg hs2, dif_neg hs3]
                    have h0 : (idx s).1 = 0 := by
                      have h2 : (idx s).1 < dims s := (idx s).2
                      have hn1' : ¬ (s = s0 ∨ s = s1) := by rintro (h | h) <;> [exact hs0 h; exact hs1 h]
                      have hn2' : ¬ (s = s2 ∨ s = s3) := by rintro (h | h) <;> [exact hs2 h; exact hs3 h]
                      simp only [dims, if_neg hn1', if_neg hn2'] at h2; omega
                    exact pi_single_fin_eq_self h0 1
          rw [hprod1, mul_one]
        · intro x1 _ hx1
          suffices h0 : (∏ s : Fin 8, targetVec x1 ix1 iy2 iy3 s (idx s)) = 0 by rw [h0, mul_zero]
          refine Finset.prod_eq_zero (Finset.mem_univ s0) ?_
          dsimp only [targetVec]; rw [dif_pos rfl]
          refine pi_single_fin_eq_zero ?_ 1; intro h; exact hx1 (Fin.ext h.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y1 _ hy1
        refine Finset.sum_eq_zero fun x1 _ => ?_
        suffices h0 : (∏ s : Fin 8, targetVec x1 ix1 y1 iy3 s (idx s)) = 0 by rw [h0, mul_zero]
        refine Finset.prod_eq_zero (Finset.mem_univ s2) ?_
        dsimp only [targetVec]; rw [dif_neg h02.symm, dif_neg h12.symm, dif_pos rfl]
        refine pi_single_fin_eq_zero ?_ 1; intro h; exact hy1 (Fin.ext h.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x2 _ hx2
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun y1 _ =>
        Finset.sum_eq_zero fun x1 _ => ?_
      suffices h0 : (∏ s : Fin 8, targetVec x1 x2 y1 iy3 s (idx s)) = 0 by rw [h0, mul_zero]
      refine Finset.prod_eq_zero (Finset.mem_univ s1) ?_
      dsimp only [targetVec]; rw [dif_neg h01.symm, dif_pos rfl]
      refine pi_single_fin_eq_zero ?_ 1; intro h; exact hx2 (Fin.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y2 _ hy2
    refine Finset.sum_eq_zero fun x2 _ => Finset.sum_eq_zero fun r _ =>
      Finset.sum_eq_zero fun y1 _ => Finset.sum_eq_zero fun x1 _ => ?_
    suffices h0 : (∏ s : Fin 8, targetVec x1 x2 y1 y2 s (idx s)) = 0 by rw [h0, mul_zero]
    refine Finset.prod_eq_zero (Finset.mem_univ s3) ?_
    dsimp only [targetVec]; rw [dif_neg h03.symm, dif_neg h13.symm, dif_neg h23.symm, dif_pos rfl]
    refine pi_single_fin_eq_zero ?_ 1; intro h; exact hy2 (Fin.ext h.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Section 2: Segment uniqueness in any 4-point price (Proposition 3.2, Steps 1–2) -/

/-- Sign `(-1)^{|{i ∈ S | i < p}|}` in the exterior algebra on `Fin Q`. -/
private def cliffSign (K : Type) [Field K] {Q : ℕ} (S : Finset (Fin Q)) (p : Fin Q) : K :=
  (-1 : K) ^ (S.filter (· < p)).card

/-- Left wedging matrix entry `(L_p)_{T, S}` on `Finset (Fin Q)`. -/
private def cliffL (K : Type) [Field K] {Q : ℕ} (p : Fin Q) (T S : Finset (Fin Q)) : K :=
  if p ∉ S ∧ insert p S = T then cliffSign K S p else 0

/-- Contraction matrix entry `(D_r)_{S, T}` on `Finset (Fin Q)`. -/
private def cliffD (K : Type) [Field K] {Q : ℕ} (r : Fin Q) (S T : Finset (Fin Q)) : K :=
  if r ∈ T ∧ T.erase r = S then cliffSign K T r else 0

private lemma cliffSign_sq {K : Type} [Field K] {Q : ℕ} (S : Finset (Fin Q)) (p : Fin Q) :
    cliffSign K S p * cliffSign K S p = 1 := by
  simp only [cliffSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma cliff_anticomm {K : Type} [Field K] {Q k : ℕ}
    (p r : Fin Q) (S T : Finset (Fin Q)) (hS : S.card = k) :
    (∑ γ ∈ (Finset.univ : Finset (Fin Q)).powersetCard (k + 1),
      cliffD K r T γ * cliffL K p γ S) +
    (if k = 0 then 0 else
      ∑ γ ∈ (Finset.univ : Finset (Fin Q)).powersetCard (k - 1),
        cliffL K p T γ * cliffD K r γ S) =
    if p = r ∧ T = S then 1 else 0 := by
  -- Evaluate the first sum (`γ = insert p S`).
  have hsum1 :
      (∑ γ ∈ (Finset.univ : Finset (Fin Q)).powersetCard (k + 1),
        cliffD K r T γ * cliffL K p γ S) =
      if p ∉ S ∧ r ∈ insert p S ∧ (insert p S).erase r = T then
        cliffSign K (insert p S) r * cliffSign K S p
      else 0 := by
    by_cases hpS : p ∉ S
    · have hmem : insert p S ∈ (Finset.univ : Finset (Fin Q)).powersetCard (k + 1) := by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hpS, hS]⟩
      rw [Finset.sum_eq_single (insert p S)]
      · dsimp only [cliffL, cliffD]
        rw [if_pos (⟨hpS, rfl⟩ : p ∉ S ∧ insert p S = insert p S)]
        by_cases hr : r ∈ insert p S ∧ (insert p S).erase r = T
        · have hboth : p ∉ S ∧ r ∈ insert p S ∧ (insert p S).erase r = T := ⟨hpS, hr⟩
          rw [if_pos hr, if_pos hboth]
        · have hnot : ¬ (p ∉ S ∧ r ∈ insert p S ∧ (insert p S).erase r = T) := fun h => hr h.2
          rw [if_neg hr, zero_mul, if_neg hnot]
      · intro γ _ hγ
        dsimp only [cliffL]
        rw [if_neg (fun h => hγ h.2.symm), mul_zero]
      · intro h; exact absurd hmem h
    · rw [if_neg (fun h => hpS h.1)]
      refine Finset.sum_eq_zero fun γ _ => ?_
      dsimp only [cliffL]; rw [if_neg (fun h => hpS h.1), mul_zero]
  -- Evaluate the second sum (`γ = S.erase r`).
  have hsum2 :
      (if k = 0 then (0 : K) else
        ∑ γ ∈ (Finset.univ : Finset (Fin Q)).powersetCard (k - 1),
          cliffL K p T γ * cliffD K r γ S) =
      if r ∈ S ∧ p ∉ S.erase r ∧ insert p (S.erase r) = T then
        cliffSign K (S.erase r) p * cliffSign K S r
      else 0 := by
    by_cases hrS : r ∈ S
    · have hkpos : k ≠ 0 := by
        intro hk0; rw [hk0] at hS
        exact Finset.notMem_empty r (Finset.card_eq_zero.mp hS ▸ hrS)
      rw [if_neg hkpos]
      have hmem : S.erase r ∈ (Finset.univ : Finset (Fin Q)).powersetCard (k - 1) := by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hrS, hS]⟩
      rw [Finset.sum_eq_single (S.erase r)]
      · dsimp only [cliffL, cliffD]
        rw [if_pos (⟨hrS, rfl⟩ : r ∈ S ∧ S.erase r = S.erase r)]
        by_cases hp : p ∉ S.erase r ∧ insert p (S.erase r) = T
        · have hboth : r ∈ S ∧ p ∉ S.erase r ∧ insert p (S.erase r) = T := ⟨hrS, hp⟩
          rw [if_pos hp, if_pos hboth]
        · have hnot : ¬ (r ∈ S ∧ p ∉ S.erase r ∧ insert p (S.erase r) = T) := fun h => hp h.2
          rw [if_neg hp, zero_mul, if_neg hnot]
      · intro γ _ hγ
        dsimp only [cliffD]
        rw [if_neg (fun h => hγ h.2.symm), mul_zero]
      · intro h; exact absurd hmem h
    · have hnot : ¬ (r ∈ S ∧ p ∉ S.erase r ∧ insert p (S.erase r) = T) := fun h => hrS h.1
      rw [if_neg hnot]
      by_cases hk0 : k = 0
      · rw [if_pos hk0]
      · rw [if_neg hk0]
        refine Finset.sum_eq_zero fun γ _ => ?_
        dsimp only [cliffD]; rw [if_neg (fun h => hrS h.1), mul_zero]
  rw [hsum1, hsum2]
  by_cases hpr : p = r
  · subst hpr
    by_cases hpS : p ∈ S
    · have hnot1 : ¬ (p ∉ S ∧ p ∈ insert p S ∧ (insert p S).erase p = T) := fun h => h.1 hpS
      rw [if_neg hnot1, zero_add]
      have h1 : p ∉ S.erase p := Finset.notMem_erase p S
      have h2 : insert p (S.erase p) = S := Finset.insert_erase hpS
      by_cases hTS : T = S
      · rw [hTS]
        have hpos2 : p ∈ S ∧ p ∉ S.erase p ∧ insert p (S.erase p) = S := ⟨hpS, h1, h2⟩
        rw [if_pos hpos2, if_pos ⟨rfl, rfl⟩]
        have hfilt : (S.erase p).filter (· < p) = S.filter (· < p) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ => ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ => ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩⟩
        unfold cliffSign; rw [hfilt]; exact cliffSign_sq S p
      · have hnot2 : ¬ (p ∈ S ∧ p ∉ S.erase p ∧ insert p (S.erase p) = T) :=
          fun h => hTS (h.2.2.symm.trans h2)
        have hnotr : ¬ (p = p ∧ T = S) := fun h => hTS h.2
        rw [if_neg hnot2, if_neg hnotr]
    · have hnot2 : ¬ (p ∈ S ∧ p ∉ S.erase p ∧ insert p (S.erase p) = T) := fun h => hpS h.1
      rw [if_neg hnot2, add_zero]
      have h1 : p ∈ insert p S := Finset.mem_insert_self p S
      have h2 : (insert p S).erase p = S := Finset.erase_insert hpS
      by_cases hTS : T = S
      · rw [hTS]
        have hpos1 : p ∉ S ∧ p ∈ insert p S ∧ (insert p S).erase p = S := ⟨hpS, h1, h2⟩
        rw [if_pos hpos1, if_pos ⟨rfl, rfl⟩]
        have hfilt : (insert p S).filter (· < p) = S.filter (· < p) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hlt⟩ => ⟨hx.resolve_left (ne_of_lt hlt), hlt⟩,
            fun ⟨hx, hlt⟩ => ⟨Or.inr hx, hlt⟩⟩
        unfold cliffSign; rw [hfilt]; exact cliffSign_sq S p
      · have hnot1 : ¬ (p ∉ S ∧ p ∈ insert p S ∧ (insert p S).erase p = T) :=
          fun h => hTS (h.2.2.symm.trans h2)
        have hnotr : ¬ (p = p ∧ T = S) := fun h => hTS h.2
        rw [if_neg hnot1, if_neg hnotr]
  · have hnotr : ¬ (p = r ∧ T = S) := fun h => hpr h.1
    rw [if_neg hnotr]
    by_cases hcond : p ∉ S ∧ r ∈ S ∧ insert p (S.erase r) = T
    · obtain ⟨hpS, hrS, hT⟩ := hcond
      have heq_set : (insert p S).erase r = insert p (S.erase r) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxr, rfl | hxS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxr, hxS⟩
        · rintro (rfl | ⟨hxr, hxS⟩)
          · exact ⟨hpr, Or.inl rfl⟩
          · exact ⟨hxr, Or.inr hxS⟩
      have hpos1 : p ∉ S ∧ r ∈ insert p S ∧ (insert p S).erase r = T :=
        ⟨hpS, Finset.mem_insert_of_mem hrS, heq_set.trans hT⟩
      have hpos2 : r ∈ S ∧ p ∉ S.erase r ∧ insert p (S.erase r) = T :=
        ⟨hrS, fun h => hpS (Finset.mem_of_mem_erase h), hT⟩
      rw [if_pos hpos1, if_pos hpos2]
      rcases lt_or_gt_of_ne hpr with hlt | hgt
      · have hfilt1 : (insert p S).filter (· < r) = insert p (S.filter (· < r)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hxr⟩; exact Or.inl rfl; exact Or.inr ⟨hx, hxr⟩
          · rintro (rfl | ⟨hx, hxr⟩); exact ⟨Or.inl rfl, hlt⟩; exact ⟨Or.inr hx, hxr⟩
        have hfilt2 : (S.erase r).filter (· < p) = S.filter (· < p) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hx⟩, hxp⟩ => ⟨hx, hxp⟩,
            fun ⟨hx, hxp⟩ => ⟨⟨ne_of_lt (lt_trans hxp hlt), hx⟩, hxp⟩⟩
        have hpnot : p ∉ S.filter (· < r) := fun h => hpS (Finset.mem_filter.mp h).1
        unfold cliffSign
        rw [hfilt1, hfilt2, Finset.card_insert_of_notMem hpnot, pow_succ]
        ring
      · have hfilt1 : (insert p S).filter (· < r) = S.filter (· < r) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hxr⟩; exact absurd (lt_trans hgt hxr) (lt_irrefl _); exact ⟨hx, hxr⟩
          · rintro ⟨hx, hxr⟩; exact ⟨Or.inr hx, hxr⟩
        have hfilt2 : (S.erase r).filter (· < p) = (S.filter (· < p)).erase r := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨hxr, hx⟩, hxp⟩ => ⟨hxr, hx, hxp⟩, fun ⟨hxr, hx, hxp⟩ => ⟨⟨hxr, hx⟩, hxp⟩⟩
        have hrmem : r ∈ S.filter (· < p) := Finset.mem_filter.mpr ⟨hrS, hgt⟩
        have hcard : (S.filter (· < p)).card = ((S.filter (· < p)).erase r).card + 1 := by
          rw [Finset.card_erase_add_one hrmem]
        unfold cliffSign
        rw [hfilt1, hfilt2, hcard, pow_succ]
        ring
    · have hc1 : ¬ (p ∉ S ∧ r ∈ insert p S ∧ (insert p S).erase r = T) := by
        rintro ⟨hpS, hrins, heq⟩
        have hrS : r ∈ S := (Finset.mem_insert.mp hrins).resolve_left (Ne.symm hpr)
        have heq_set : (insert p S).erase r = insert p (S.erase r) := by
          ext x; simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxr, rfl | hxS⟩; exact Or.inl rfl; exact Or.inr ⟨hxr, hxS⟩
          · rintro (rfl | ⟨hxr, hxS⟩); exact ⟨hpr, Or.inl rfl⟩; exact ⟨hxr, Or.inr hxS⟩
        exact hcond ⟨hpS, hrS, heq_set.symm.trans heq⟩
      have hc2 : ¬ (r ∈ S ∧ p ∉ S.erase r ∧ insert p (S.erase r) = T) := by
        rintro ⟨hrS, hpnot, heq⟩
        have hpS : p ∉ S := fun h => hpnot (Finset.mem_erase.mpr ⟨hpr, h⟩)
        exact hcond ⟨hpS, hrS, heq⟩
      rw [if_neg hc1, if_neg hc2, add_zero]

/-- Log-ratio `ρ_k = ln((Q - k) / (k + 1))` of consecutive binomial coefficients. -/
private noncomputable def binomRho (Q k : ℕ) : ℝ :=
  Real.log (((Q - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))

private lemma choose_ratio_log_pos {Q k : ℕ} (hk : k < Q) :
    Real.log (Q.choose (k + 1) : ℝ) - Real.log (Q.choose k : ℝ) = binomRho Q k := by
  have h1 : (Q.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (Q.choose k : ℝ) * ((Q - k : ℕ) : ℝ) := by
    have hnat := Nat.choose_succ_right_eq Q k
    have hcast : ((Q.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((Q.choose k * (Q - k) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_mul] using hcast
  have hck_pos : (0 : ℝ) < (Q.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_of_lt hk)
  have hck1_pos : (0 : ℝ) < (Q.choose (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.succ_le_of_lt hk)
  have hQk_pos : (0 : ℝ) < ((Q - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hdiv : (Q.choose (k + 1) : ℝ) / (Q.choose k : ℝ) =
      ((Q - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    rw [div_eq_div_iff (ne_of_gt hck_pos) (ne_of_gt hk1_pos)]
    linarith
  rw [← Real.log_div (ne_of_gt hck1_pos) (ne_of_gt hck_pos), hdiv, binomRho]

private lemma choose_ratio_log_neg {Q k : ℕ} (hk1 : 1 ≤ k) (hk : k < Q) :
    Real.log (Q.choose (k - 1) : ℝ) - Real.log (Q.choose k : ℝ) ≤ -binomRho Q k := by
  have h1 : (Q.choose k : ℝ) * (k : ℝ) = (Q.choose (k - 1) : ℝ) * ((Q - (k - 1) : ℕ) : ℝ) := by
    have hnat : Q.choose ((k - 1) + 1) * ((k - 1) + 1) = Q.choose (k - 1) * (Q - (k - 1)) :=
      Nat.choose_succ_right_eq Q (k - 1)
    have hkeq : (k - 1) + 1 = k := by omega
    rw [hkeq] at hnat
    have hcast : ((Q.choose k * k : ℕ) : ℝ) = ((Q.choose (k - 1) * (Q - (k - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_mul] using hcast
  have hck_pos : (0 : ℝ) < (Q.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hk)
  have hckm_pos : (0 : ℝ) < (Q.choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hQk_pos : (0 : ℝ) < ((Q - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  have hQkm_pos : (0 : ℝ) < ((Q - (k - 1) : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q - (k - 1) by omega)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hdiv : (Q.choose (k - 1) : ℝ) / (Q.choose k : ℝ) =
      (k : ℝ) / ((Q - (k - 1) : ℕ) : ℝ) := by
    rw [div_eq_div_iff (ne_of_gt hck_pos) (ne_of_gt hQkm_pos)]
    linarith
  have hineq : (k : ℝ) / ((Q - (k - 1) : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / ((Q - k : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hQkm_pos hQk_pos]
    have hsub1 : ((Q - (k - 1) : ℕ) : ℝ) = ((Q - k : ℕ) : ℝ) + 1 := by
      have : Q - (k - 1) = (Q - k) + 1 := by omega
      exact_mod_cast this
    rw [hsub1]; push_cast; nlinarith
  rw [← Real.log_div (ne_of_gt hckm_pos) (ne_of_gt hck_pos), hdiv, binomRho, ← Real.log_inv,
    inv_div]
  exact Real.log_le_log (div_pos (by positivity) hQkm_pos) hineq

private lemma binomRho_step {Q k : ℕ} (hk : k + 1 < Q) :
    0 ≤ binomRho Q k - binomRho Q (k + 1) ∧
    binomRho Q k - binomRho Q (k + 1) ≤ 2 * Real.log 2 := by
  have h1 : (0 : ℝ) < ((Q - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q - k by omega)
  have h2 : (0 : ℝ) < ((Q - (k + 1) : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q - (k + 1) by omega)
  have h3 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h4 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hdiff : binomRho Q k - binomRho Q (k + 1) =
      Real.log ((((Q - k : ℕ) : ℝ) / ((Q - (k + 1) : ℕ) : ℝ)) *
        (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
    unfold binomRho
    rw [← Real.log_div (ne_of_gt (div_pos h1 h3)) (ne_of_gt (div_pos h2 h4))]
    congr 1; field_simp
  rw [hdiff]
  have ha1 : (1 : ℝ) ≤ ((Q - k : ℕ) : ℝ) / ((Q - (k + 1) : ℕ) : ℝ) := by
    rw [one_le_div h2]; exact_mod_cast (show Q - (k + 1) ≤ Q - k by omega)
  have hb1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    rw [one_le_div h3]; exact_mod_cast (show k + 1 ≤ k + 2 by omega)
  have ha2 : ((Q - k : ℕ) : ℝ) / ((Q - (k + 1) : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ h2]; exact_mod_cast (show Q - k ≤ 2 * (Q - (k + 1)) by omega)
  have hb2 : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ h3]; exact_mod_cast (show k + 2 ≤ 2 * (k + 1) by omega)
  constructor
  · exact Real.log_nonneg (by nlinarith)
  · have hprod : (((Q - k : ℕ) : ℝ) / ((Q - (k + 1) : ℕ) : ℝ)) *
        (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ 2 ^ 2 := by nlinarith
    calc Real.log _ ≤ Real.log ((2 : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) hprod
      _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num

private lemma binomRho_bounds {Q k : ℕ} (hk : k < Q) :
    -Real.log (Q : ℝ) ≤ binomRho Q k ∧ binomRho Q k ≤ Real.log (Q : ℝ) := by
  have hQ : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQk : (0 : ℝ) < ((Q - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q - k by omega)
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  constructor
  · rw [← Real.log_inv, binomRho]
    refine Real.log_le_log (inv_pos.mpr hQ) ?_
    rw [inv_eq_one_div, div_le_div_iff₀ hQ hk1]
    have h1 : (1 : ℝ) ≤ ((Q - k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ Q - k by omega)
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show k + 1 ≤ Q by omega)
    nlinarith
  · rw [binomRho]
    refine Real.log_le_log (div_pos hQk hk1) ?_
    rw [div_le_iff₀ hk1]
    have h1 : ((Q - k : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.sub_le Q k
    have h2 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
    nlinarith

private lemma exists_binomRho_near {Q : ℕ} (hQ : 2 ≤ Q) (target : ℝ)
    (hlo : -Real.log (Q : ℝ) ≤ target) (hhi : target ≤ Real.log (Q : ℝ)) :
    ∃ k : ℕ, k < Q ∧ |binomRho Q k - target| ≤ Real.log 2 := by
  have h0 : binomRho Q 0 = Real.log (Q : ℝ) := by
    simp [binomRho]
  have hlast : binomRho Q (Q - 1) = -Real.log (Q : ℝ) := by
    have h1 : Q - (Q - 1) = 1 := by omega
    have h2 : (Q - 1) + 1 = Q := by omega
    simp [binomRho, h1, h2, Real.log_inv]
  let S : Finset ℕ := (Finset.range Q).filter (fun k => target ≤ binomRho Q k)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by linarith⟩⟩
  let k := S.max' hS_ne
  have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
  have hk_lt : k < Q := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
  have hk_ge : target ≤ binomRho Q k := (Finset.mem_filter.mp hk_mem).2
  by_cases hkeq : k = Q - 1
  · refine ⟨k, hk_lt, ?_⟩
    rw [hkeq, hlast] at hk_ge ⊢
    have : target = -Real.log (Q : ℝ) := le_antisymm hk_ge hlo
    rw [this, sub_self, abs_zero]
    exact le_of_lt (Real.log_pos (by norm_num))
  · have hk1_lt : k + 1 < Q := by omega
    have hk1_lt_target : binomRho Q (k + 1) < target := by
      by_contra h
      push Not at h
      have hmem1 : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1_lt, h⟩
      have := Finset.le_max' S (k + 1) hmem1
      omega
    have hstep := (binomRho_step hk1_lt).2
    by_cases hmid : binomRho Q k - target ≤ Real.log 2
    · refine ⟨k, hk_lt, ?_⟩
      rw [abs_of_nonneg (by linarith)]; exact hmid
    · refine ⟨k + 1, hk1_lt, ?_⟩
      rw [abs_of_neg (by linarith)]; linarith

/-- Site-placement map `place x₁ x₂ : Fin 4 → Fin 4` sending `0 ↦ 0, 1 ↦ 1, 2 ↦ x₁, 3 ↦ x₂`. -/
private def place (x₁ x₂ : Fin 4) : Fin 4 → Fin 4 := ![0, 1, x₁, x₂]

/-- Relabeled evaluation `H(coordTensor dims c; x₁, x₂)` for a 4-point price `P`. -/
private noncomputable def eval4 {K : Type} [Field K]
    (P : Price K 4 (by decide)) (dims : Fin 4 → ℕ) (c : (∀ s : Fin 4, Fin (dims s)) → K)
    (x₁ x₂ : Fin 4) : ℝ :=
  P.eval (relabelObj K (place x₁ x₂) (coordTensor K dims c))

private lemma relabelObj_ne_zero_iff {K : Type} [Field K] {d d' : ℕ}
    (f : Fin d → Fin d') (dims : Fin d → ℕ) (c : (∀ i : Fin d, Fin (dims i)) → K) :
    (relabelObj K f (coordTensor K dims c)).t ≠ 0 ↔ (coordTensor K dims c).t ≠ 0 := by
  rw [iso_ne_zero_iff (relabelObj_iso_relabelCoord f dims c)]
  dsimp only [relabelCoord]
  rw [coordTensor_t_ne_zero_iff, coordTensor_t_ne_zero_iff]
  constructor
  · rintro ⟨idx', h⟩; exact ⟨(relabelIdxEquiv f dims).symm idx', h⟩
  · rintro ⟨idx, h⟩; refine ⟨relabelIdxEquiv f dims idx, ?_⟩; simpa using h

private lemma relabelObj_edgeObj_eval {K : Type} [Field K] {d d' : ℕ}
    (hd' : 1 < d') (P : Price K d' hd')
    (f : Fin d → Fin d') (i j : Fin d) {q : ℕ} (hq : 0 < q) :
    P.eval (relabelObj K f (edgeObj K d i j q)) = P.dist (f i) (f j) * Real.log (q : ℝ) := by
  have hedge := (price_basics.2.2.1 K hd' P).2.2.2.2.2
  have hmono := (price_basics.1 K hd' P).2.2.1
  by_cases hij : i = j
  · subst hij
    have heq : edgeObj K d i i q = MME.TensorObj.oneObj := by unfold edgeObj; rw [dif_pos rfl]
    rw [heq, (price_basics.2.2.1 K hd' P).1, zero_mul]
    have h1 : MME.TensorObj.Isomorphic (relabelObj K f (MME.TensorObj.oneObj (K := K) (d := d)))
        (MME.TensorObj.oneObj (K := K) (d := d')) := by
      let e : ∀ s' : Fin d',
          PiTensorProduct K (fun _ : { a : Fin d // f a = s' } => K) ≃ₗ[K] K :=
        fun s' => (constantBaseRingEquiv { a : Fin d // f a = s' } K).toLinearEquiv
      refine isomorphic_of_linearEquiv e ?_
      change PiTensorProduct.map (fun s' => (e s').toLinearMap)
        (PiTensorProduct.lift (relabelMultilinear K f MME.TensorObj.oneObj)
          (tprod K (fun _ : Fin d => (1 : K)))) = tprod K (fun _ : Fin d' => (1 : K))
      have hlift : PiTensorProduct.lift (relabelMultilinear K f MME.TensorObj.oneObj)
          (tprod K (fun _ : Fin d => (1 : K))) =
          tprod K (fun s' : Fin d' => tprod K (fun _ : { a : Fin d // f a = s' } => (1 : K))) :=
        PiTensorProduct.lift.tprod (fun _ => (1 : K))
      rw [hlift]; erw [PiTensorProduct.map_tprod]
      congr 1; funext s'; simp [e]
    rw [price_eval_of_iso P h1 ((iso_ne_zero_iff h1).mpr oneObj_t_ne_zero)]
    have := (price_basics.1 K hd' P).2.2.2.2.1 MME.TensorObj.oneObj 0 oneObj_t_ne_zero
    simpa [kronPow] using this
  · rw [edgeObj_eq_coord hij q]
    have hne : (relabelObj K f (coordTensor K (fun s => if s = i ∨ s = j then q else 1)
        (fun idx => if (idx i).1 = (idx j).1 then 1 else 0))).t ≠ 0 := by
      rw [relabelObj_ne_zero_iff, coordTensor_t_ne_zero_iff]
      exact ⟨fun s => ⟨0, by split_ifs <;> omega⟩, by simp⟩
    rw [price_eval_of_iso P (relabelObj_iso_relabelCoord f _ _) hne]
    by_cases hfij : f i = f j
    · -- Both `i` and `j` land on the same site `f i`: tensor is rank-1 (restricts from `oneObj`)!
      rw [hfij, (price_basics.2.2.1 K hd' P).1, zero_mul]
      have hge0 : 0 ≤ P.eval (relabelCoord K f (fun s => if s = i ∨ s = j then q else 1)
          (fun idx => if (idx i).1 = (idx j).1 then 1 else 0)) :=
        (price_basics.1 K hd' P).2.1 _ ((iso_ne_zero_iff (relabelObj_iso_relabelCoord f _ _)).mp hne)
      have hle0 : P.eval (relabelCoord K f (fun s => if s = i ∨ s = j then q else 1)
          (fun idx => if (idx i).1 = (idx j).1 then 1 else 0)) ≤ 0 := by
        have hone : P.eval (MME.TensorObj.oneObj (K := K) (d := d')) = 0 := by
          have := (price_basics.1 K hd' P).2.2.2.2.1 MME.TensorObj.oneObj 0 oneObj_t_ne_zero
          simpa [kronPow] using this
        rw [← hone]
        refine hmono _ _ ?_ ((iso_ne_zero_iff (relabelObj_iso_relabelCoord f _ _)).mp hne)
        -- Build restriction from `oneObj`: nontrivial only at site `f i`!
        let dims := fun s : Fin d => if s = i ∨ s = j then q else 1
        let c : (∀ s, Fin (dims s)) → K := fun idx => if (idx i).1 = (idx j).1 then 1 else 0
        let v0 : finSpace K (relabelDims f dims) (f i) := fun a =>
          c ((relabelIdxEquiv f dims).symm (fun s' =>
            if hs' : s' = f i then hs' ▸ a
            else ⟨0, by
              dsimp only [relabelDims]
              refine Finset.prod_pos fun ⟨u, hu⟩ _ => ?_
              dsimp [dims]; split_ifs <;> omega⟩))
        let g : ∀ s' : Fin d', K →ₗ[K] finSpace K (relabelDims f dims) s' := fun s' =>
          if hs' : s' = f i then
            LinearMap.smulRight LinearMap.id (hs' ▸ v0)
          else
            LinearMap.smulRight LinearMap.id (fun _ => 1)
        refine ⟨g, ?_⟩
        change PiTensorProduct.map g (tprod K (fun _ : Fin d' => (1 : K))) =
          (coordTensor K (relabelDims f dims) (c ∘ (relabelIdxEquiv f dims).symm)).t
        rw [PiTensorProduct.map_tprod]
        apply coordTensor_ext_t; intro idx'
        rw [tprod_basis_coord]
        simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
        have hprod : (∏ s' : Fin d', g s' 1 (idx' s')) = v0 (idx' (f i)) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (f i))]
          have h1 : g (f i) 1 (idx' (f i)) = v0 (idx' (f i)) := by simp [g]
          have hrest : (∏ s' ∈ Finset.univ.erase (f i), g s' 1 (idx' s')) = 1 := by
            refine Finset.prod_eq_one fun s' hs' => ?_
            have hne' : s' ≠ f i := (Finset.mem_erase.mp hs').1
            simp [g, hne']
          rw [h1, hrest, mul_one]
        rw [hprod]
        dsimp only [v0, Function.comp_apply, c]
        -- Both sides only inspect `idx'` at `f i` and `f j = f i`!
        have hi_eq : (relabelIdxEquiv f dims).symm (fun s' =>
            if hs' : s' = f i then hs' ▸ idx' (f i)
            else ⟨0, by dsimp [relabelDims]; exact Finset.prod_pos fun ⟨u, _⟩ _ => by dsimp [dims]; split_ifs <;> omega⟩) i =
            (relabelIdxEquiv f dims).symm idx' i := by
          simp [relabelIdxEquiv]
        have hj_eq : (relabelIdxEquiv f dims).symm (fun s' =>
            if hs' : s' = f i then hs' ▸ idx' (f i)
            else ⟨0, by dsimp [relabelDims]; exact Finset.prod_pos fun ⟨u, _⟩ _ => by dsimp [dims]; split_ifs <;> omega⟩) j =
            (relabelIdxEquiv f dims).symm idx' j := by
          simp only [relabelIdxEquiv_symm_apply]
          have hfj : f j = f i := hfij.symm
          rw [dif_pos hfj]
          have hgen : ∀ (s' : Fin d') (h : s' = f i),
              (h ▸ idx' (f i) : Fin (relabelDims f dims s')) = idx' s' := fun s' h => by
            subst h; rfl
          rw [hgen (f j) hfj]
        rw [hi_eq, hj_eq]
      exact le_antisymm hle0 hge0
    · -- `f i ≠ f j`: `relabelCoord` is isomorphic to `edgeObj K d' (f i) (f j) q`!
      rw [← hedge (f i) (f j) q hq, edgeObj_eq_coord hfij q]
      let dims := fun s : Fin d => if s = i ∨ s = j then q else 1
      let dims' := fun s' : Fin d' => if s' = f i ∨ s' = f j then q else 1
      have hcard_eq : ∀ s' : Fin d', relabelDims f dims s' = dims' s' := by
        intro s'
        dsimp only [relabelDims, dims, dims']
        by_cases hsi : s' = f i
        · subst hsi
          rw [if_pos (Or.inl rfl)]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨i, rfl⟩ : { u : Fin d // f u = f i }))]
          have h1 : (if i = i ∨ i = j then q else 1) = q := by simp
          have hrest : (∏ u ∈ Finset.univ.erase (⟨i, rfl⟩ : { u : Fin d // f u = f i }),
              (if u.1 = i ∨ u.1 = j then q else 1)) = 1 := by
            refine Finset.prod_eq_one fun u hu => ?_
            have hui : u.1 ≠ i := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
            have huj : u.1 ≠ j := fun h => hfij (u.2.symm.trans (by rw [h]))
            simp [hui, huj]
          rw [h1, hrest, mul_one]
        · by_cases hsj : s' = f j
          · subst hsj
            rw [if_pos (Or.inr rfl)]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨j, rfl⟩ : { u : Fin d // f u = f j }))]
            have h1 : (if j = i ∨ j = j then q else 1) = q := by simp
            have hrest : (∏ u ∈ Finset.univ.erase (⟨j, rfl⟩ : { u : Fin d // f u = f j }),
                (if u.1 = i ∨ u.1 = j then q else 1)) = 1 := by
              refine Finset.prod_eq_one fun u hu => ?_
              have huj : u.1 ≠ j := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
              have hui : u.1 ≠ i := fun h => hfij (by rw [← h, u.2])
              simp [hui, huj]
            rw [h1, hrest, mul_one]
          · rw [if_neg (by tauto)]
            refine Finset.prod_eq_one fun u _ => ?_
            have hui : u.1 ≠ i := fun h => hsi (u.2.symm.trans (by rw [h]))
            have huj : u.1 ≠ j := fun h => hsj (u.2.symm.trans (by rw [h]))
            simp [hui, huj]
      let eqv : ∀ s' : Fin d', Fin (relabelDims f dims s') ≃ Fin (dims' s') := fun s' =>
        if hsi : s' = f i then
          (fiberEquiv f dims s').symm.trans
            { toFun := fun t => ⟨(t ⟨i, hsi.symm⟩).1, by
                have h2 := (t ⟨i, hsi.symm⟩).2
                simp only [dims, true_or, ↓reduceIte] at h2
                simp only [dims', hsi, true_or, ↓reduceIte]; exact h2⟩
              invFun := fun a u => ⟨if u.1 = i then a.1 else 0, by
                split_ifs with hu
                · subst hu
                  have h2 := a.2; simp only [dims', hsi, true_or, ↓reduceIte] at h2
                  simp only [dims, true_or, ↓reduceIte]; exact h2
                · dsimp [dims]; split_ifs <;> omega⟩
              left_inv := fun t => by
                funext ⟨u, hu⟩
                apply Fin.ext
                by_cases hui : u = i
                · subst hui; simp
                · have huj : u ≠ j := fun h => hfij (hsi.symm.trans (hu.symm.trans (by rw [h])))
                  have h2 : (t ⟨u, hu⟩).1 < dims u := (t ⟨u, hu⟩).2
                  simp only [dims, hui, huj, or_self, ↓reduceIte] at h2
                  simp only [hui, ↓reduceIte]; omega
              right_inv := fun a => by apply Fin.ext; simp }
        else if hsj : s' = f j then
          (fiberEquiv f dims s').symm.trans
            { toFun := fun t => ⟨(t ⟨j, hsj.symm⟩).1, by
                have h2 := (t ⟨j, hsj.symm⟩).2
                simp only [dims, or_true, ↓reduceIte] at h2
                simp only [dims', hsj, or_true, ↓reduceIte]; exact h2⟩
              invFun := fun a u => ⟨if u.1 = j then a.1 else 0, by
                split_ifs with hu
                · subst hu
                  have h2 := a.2; simp only [dims', hsj, or_true, ↓reduceIte] at h2
                  simp only [dims, or_true, ↓reduceIte]; exact h2
                · dsimp [dims]; split_ifs <;> omega⟩
              left_inv := fun t => by
                funext ⟨u, hu⟩
                apply Fin.ext
                by_cases huj : u = j
                · subst huj; simp
                · have hui : u ≠ i := fun h => hfij (by rw [← h, hu, hsj])
                  have h2 : (t ⟨u, hu⟩).1 < dims u := (t ⟨u, hu⟩).2
                  simp only [dims, hui, huj, or_self, ↓reduceIte] at h2
                  simp only [huj, ↓reduceIte]; omega
              right_inv := fun a => by apply Fin.ext; simp }
        else finCongr (hcard_eq s')
      have hiso := coordTensor_iso_of_equiv eqv
        ((fun idx : ∀ s : Fin d, Fin (dims s) => if (idx i).1 = (idx j).1 then (1 : K) else 0) ∘
          (relabelIdxEquiv f dims).symm)
      refine price_eval_of_iso P ?_ ((iso_ne_zero_iff (relabelObj_iso_relabelCoord f _ _)).mp hne)
      change MME.TensorObj.Isomorphic
        (coordTensor K (relabelDims f dims)
          ((fun idx : ∀ s : Fin d, Fin (dims s) => if (idx i).1 = (idx j).1 then (1 : K) else 0) ∘
            (relabelIdxEquiv f dims).symm))
        (coordTensor K dims' (fun idx' => if (idx' (f i)).1 = (idx' (f j)).1 then (1 : K) else 0))
      convert hiso using 2
      funext idx'
      simp only [Function.comp_apply, relabelIdxEquiv, Equiv.coe_fn_symm_mk]
      have hvi : ((fiberEquiv f dims (f i)).symm ((eqv (f i)).symm (idx' (f i))) ⟨i, rfl⟩).1 =
          (idx' (f i)).1 := by
        simp [eqv]
      have hvj : ((fiberEquiv f dims (f j)).symm ((eqv (f j)).symm (idx' (f j))) ⟨j, rfl⟩).1 =
          (idx' (f j)).1 := by
        simp [eqv, Ne.symm hfij]
      rw [hvi, hvj]

/-- Dimensions after attaching `Fin R` to sites `0` and `1` of a 4-site tensor. -/
private def dimsOut (dims : Fin 4 → ℕ) (R : ℕ) (s : Fin 4) : ℕ :=
  if s = 0 ∨ s = 1 then dims s * R else dims s

/-- Extract the base index `∀ s, Fin (dims s)` from an index in `dimsOut dims R`. -/
private def projBase {dims : Fin 4 → ℕ} {R : ℕ}
    (idx : ∀ s : Fin 4, Fin (dimsOut dims R s)) (s : Fin 4) : Fin (dims s) :=
  if hs : s = 0 ∨ s = 1 then
    ((finProdFinEquiv (m := dims s) (n := R)).symm (finCongr (by simp [dimsOut, hs]) (idx s))).1
  else finCongr (by simp [dimsOut, hs]) (idx s)

/-- Extract the auxiliary `Fin R` coordinate at site `0` (`α`) or site `1` (`β`). -/
private def projAux0 {dims : Fin 4 → ℕ} {R : ℕ}
    (idx : ∀ s : Fin 4, Fin (dimsOut dims R s)) : Fin R :=
  ((finProdFinEquiv (m := dims 0) (n := R)).symm (finCongr (by simp [dimsOut]) (idx 0))).2

private def projAux1 {dims : Fin 4 → ℕ} {R : ℕ}
    (idx : ∀ s : Fin 4, Fin (dimsOut dims R s)) : Fin R :=
  ((finProdFinEquiv (m := dims 1) (n := R)).symm (finCongr (by simp [dimsOut]) (idx 1))).2

/-- Replace site `2` of a 4-site index tuple by `p : Fin (dims 2)`. -/
private def upd2 {dims : Fin 4 → ℕ} (idx : ∀ s : Fin 4, Fin (dims s))
    (p : Fin (dims 2)) (s : Fin 4) : Fin (dims s) :=
  if hs : s = 2 then hs ▸ p else idx s

/-- Apply a 4-index matrix `M p r β α` to the `2`-leg and auxiliary `(0, 1)` legs. -/
private def applyMat4 {K : Type} [Field K] {dims : Fin 4 → ℕ} {R : ℕ}
    (M : Fin (dims 2) → Fin (dims 2) → Fin R → Fin R → K)
    (c : (∀ s : Fin 4, Fin (dims s)) → K)
    (idx : ∀ s : Fin 4, Fin (dimsOut dims R s)) : K :=
  ∑ p : Fin (dims 2), M p (projBase idx 2) (projAux1 idx) (projAux0 idx) *
    c (upd2 (projBase idx) p)

/-- **Self-side bound at `x₁ = 0`:** Any transform `applyMat4 M c` placed at `(0, x₂)` is
restricted from `c(0, x₂) ⊗ E_{0, 1}(R)`. -/
private lemma eval4_self_zero_bound {K : Type} [Field K]
    (P : Price K 4 (by decide)) (dims : Fin 4 → ℕ)
    (c : (∀ s : Fin 4, Fin (dims s)) → K)
    {R : ℕ} (hR : 0 < R)
    (M : Fin (dims 2) → Fin (dims 2) → Fin R → Fin R → K) (x₂ : Fin 4)
    (hne : (coordTensor K (dimsOut dims R) (applyMat4 M c)).t ≠ 0) :
    eval4 P (dimsOut dims R) (applyMat4 M c) 0 x₂ ≤
      eval4 P dims c 0 x₂ + P.dist 0 1 * Real.log (R : ℝ) := by
  have hc_ne : (coordTensor K dims c).t ≠ 0 := by
    rw [coordTensor_t_ne_zero_iff] at hne ⊢
    obtain ⟨idx, hidx⟩ := hne
    by_contra hall; push Not at hall
    apply hidx; dsimp [applyMat4]
    exact Finset.sum_eq_zero fun p _ => by rw [hall _, mul_zero]
  have hr_ne : (relabelObj K (place 0 x₂) (coordTensor K (dimsOut dims R) (applyMat4 M c))).t ≠ 0 :=
    (relabelObj_ne_zero_iff _ _ _).mpr hne
  have hc0_ne : (relabelObj K (place 0 x₂) (coordTensor K dims c)).t ≠ 0 :=
    (relabelObj_ne_zero_iff _ _ _).mpr hc_ne
  unfold eval4
  rw [price_eval_of_iso P (relabelObj_iso_relabelCoord _ _ _) hr_ne,
    price_eval_of_iso P (relabelObj_iso_relabelCoord _ _ _) hc0_ne]
  have hE : P.eval (edgeObj K 4 0 1 R) = P.dist 0 1 * Real.log (R : ℝ) :=
    (price_basics.2.2.1 K (by decide) P).2.2.2.2.2 0 1 R hR
  have hc0'_ne : (relabelCoord K (place 0 x₂) dims c).t ≠ 0 :=
    (iso_ne_zero_iff (relabelObj_iso_relabelCoord _ _ _)).mp hc0_ne
  have hr'_ne : (relabelCoord K (place 0 x₂) (dimsOut dims R) (applyMat4 M c)).t ≠ 0 :=
    (iso_ne_zero_iff (relabelObj_iso_relabelCoord _ _ _)).mp hr_ne
  rw [← hE, ← (price_basics.1 K (by decide) P).2.2.2.1 _ _ hc0'_ne (edgeObj_t_ne_zero 0 1 hR)]
  refine (price_basics.1 K (by decide) P).2.2.1 _ _ ?_ hr'_ne
  rw [edgeObj_eq_coord (by decide : (0 : Fin 4) ≠ 1) R]
  refine MME.TensorObj.Restrict.trans ?_ (coordTensor_kron_iso _ _).2
  -- Build mode-wise restriction matrix `mat : ∀ s, Fin (relabelDims ...) → Fin (... * ...) → K`.
  let f := place 0 x₂
  let dE : Fin 4 → ℕ := fun s => if s = 0 ∨ s = 1 then R else 1
  -- Site `0`: maps `(fib_base, β)` to `fib_out` by matching `i0` (and `i3` if `x₂ = 0`) and weighing `M p r β α`.
  -- Site `1`: maps `(fib_base, β)` to `fib_out` by matching `i1, β` (and `i3` if `x₂ = 1`).
  -- Sites `2, 3`: identity on `fib_base` (only `i3` if `x₂ = s`).
  let mat : ∀ s : Fin 4, Fin (relabelDims f (dimsOut dims R) s) →
      Fin (relabelDims f dims s * dE s) → K := fun s iOut iIn =>
    let ab := finProdFinEquiv.symm iIn
    let tOut := (fiberEquiv f (dimsOut dims R) s).symm iOut
    let tBase := (fiberEquiv f dims s).symm ab.1
    if hs0 : s = 0 then
      let p0 := (finProdFinEquiv (m := dims 0) (n := R)).symm
        (finCongr (by simp [dimsOut]) (tOut ⟨0, hs0.symm⟩))
      let i0_out := p0.1
      let α_out := p0.2
      let r_out : Fin (dims 2) := finCongr (by simp [dimsOut]) (tOut ⟨2, hs0.symm⟩)
      let i0_in : Fin (dims 0) := tBase ⟨0, hs0.symm⟩
      let p_in : Fin (dims 2) := tBase ⟨2, hs0.symm⟩
      let β_in : Fin R := finCongr (by simp [dE, hs0]) ab.2
      if i0_out = i0_in ∧
          (∀ h3 : x₂ = 0, (finCongr (by simp [dimsOut]) (tOut ⟨3, h3.trans hs0.symm⟩) : Fin (dims 3)) =
            tBase ⟨3, h3.trans hs0.symm⟩) then
        M p_in r_out β_in α_out
      else 0
    else if hs1 : s = 1 then
      let p1 := (finProdFinEquiv (m := dims 1) (n := R)).symm
        (finCongr (by simp [dimsOut]) (tOut ⟨1, hs1.symm⟩))
      let i1_out := p1.1
      let β_out := p1.2
      let i1_in : Fin (dims 1) := tBase ⟨1, hs1.symm⟩
      let β_in : Fin R := finCongr (by simp [dE, hs1]) ab.2
      if i1_out = i1_in ∧ β_out = β_in ∧
          (∀ h3 : x₂ = 1, (finCongr (by simp [dimsOut]) (tOut ⟨3, h3.trans hs1.symm⟩) : Fin (dims 3)) =
            tBase ⟨3, h3.trans hs1.symm⟩) then 1 else 0
    else
      if ∀ u : { u : Fin 4 // f u = s },
          (finCongr (by
            have hu : ¬ (u.1 = 0 ∨ u.1 = 1) := by
              rintro (h | h)
              · exact hs0 (u.2.symm.trans (by simp [f, place, h]))
              · exact hs1 (u.2.symm.trans (by simp [f, place, h]))
            simp [dimsOut, hu]) (tOut u) : Fin (dims u.1)) = tBase u then 1 else 0
  refine coordTensor_restrict_of_matrix _ _ mat ?_
  intro idxOut
  let baseOut := (relabelIdxEquiv f (dimsOut dims R)).symm idxOut
  -- Only `idxIn` matching `projBase baseOut` on modes `0, 1, 3`, `projAux1 baseOut` on `β`,
  -- and any `p : Fin (dims 2)` on mode `2` contributes!
  let mkIn (p : Fin (dims 2)) : ∀ s : Fin 4, Fin (relabelDims f dims s * dE s) := fun s =>
    finProdFinEquiv
      (relabelIdxEquiv f dims (upd2 (projBase baseOut) p) s,
       ⟨if s = 0 ∨ s = 1 then (projAux1 baseOut).1 else 0, by
          dsimp [dE]; split_ifs; exact (projAux1 baseOut).2; omega⟩)
  have hmk_inj : Function.Injective mkIn := by
    intro p₁ p₂ h
    have h0 := congrArg (fun z => (finProdFinEquiv.symm z).1) (congrFun h 0)
    simp only [mkIn, Equiv.symm_apply_apply] at h0
    have hfib := congrArg (fun z => (fiberEquiv f dims 0).symm z ⟨2, rfl⟩) h0
    simp only [relabelIdxEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, upd2, ↓reduceDIte] at hfib
    exact hfib
  have hval : ∀ p : Fin (dims 2),
      ((c ∘ (relabelIdxEquiv f dims).symm)
          (fun s => (finProdFinEquiv.symm (mkIn p s)).1) *
        (if ((finProdFinEquiv.symm (mkIn p 0)).2).1 = ((finProdFinEquiv.symm (mkIn p 1)).2).1
          then (1 : K) else 0)) *
      (∏ s : Fin 4, mat s (idxOut s) (mkIn p s)) =
      M p (projBase baseOut 2) (projAux1 baseOut) (projAux0 baseOut) *
        c (upd2 (projBase baseOut) p) := by
    intro p
    have hleft : (c ∘ (relabelIdxEquiv f dims).symm)
        (fun s => (finProdFinEquiv.symm (mkIn p s)).1) = c (upd2 (projBase baseOut) p) := by
      simp [mkIn]
    have hedge1 : (if ((finProdFinEquiv.symm (mkIn p 0)).2).1 =
        ((finProdFinEquiv.symm (mkIn p 1)).2).1 then (1 : K) else 0) = 1 := by
      simp [mkIn]
    have hm0 : mat 0 (idxOut 0) (mkIn p 0) =
        M p (projBase baseOut 2) (projAux1 baseOut) (projAux0 baseOut) := by
      dsimp only [mat, mkIn]
      rw [dif_pos rfl, Equiv.symm_apply_apply]
      have hcond :
          ((finProdFinEquiv (m := dims 0) (n := R)).symm (finCongr (by simp [dimsOut])
              ((fiberEquiv f (dimsOut dims R) 0).symm (idxOut 0) ⟨0, rfl⟩))).1 =
            (fiberEquiv f dims 0).symm (relabelIdxEquiv f dims (upd2 (projBase baseOut) p) 0) ⟨0, rfl⟩ ∧
          ∀ h3 : x₂ = 0,
            (finCongr (by simp [dimsOut])
              ((fiberEquiv f (dimsOut dims R) 0).symm (idxOut 0) ⟨3, h3⟩) : Fin (dims 3)) =
            (fiberEquiv f dims 0).symm (relabelIdxEquiv f dims (upd2 (projBase baseOut) p) 0) ⟨3, h3⟩ := by
        refine ⟨?_, fun h3 => ?_⟩
        · rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
          dsimp only [upd2, projBase, baseOut]; rw [dif_neg (by decide), dif_pos (Or.inl rfl)]
          rfl
        · rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
          dsimp only [upd2, projBase, baseOut]
          rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq f (dimsOut dims R) idxOut 3 0 h3]
      rw [if_pos hcond]
      congr 1
      rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]; rfl
    have hm1 : mat 1 (idxOut 1) (mkIn p 1) = 1 := by
      dsimp only [mat, mkIn]
      rw [dif_neg (by decide), dif_pos rfl, Equiv.symm_apply_apply, if_pos]
      refine ⟨?_, ?_, fun h3 => ?_⟩
      · rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
        dsimp only [upd2, projBase, baseOut]; rw [dif_neg (by decide), dif_pos (Or.inr rfl)]
        rfl
      · apply Fin.ext; rfl
      · rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
        dsimp only [upd2, projBase, baseOut]
        rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq f (dimsOut dims R) idxOut 3 1 h3]
    have hm2 : mat 2 (idxOut 2) (mkIn p 2) = 1 := by
      dsimp only [mat, mkIn]
      rw [dif_neg (by decide), dif_neg (by decide), Equiv.symm_apply_apply, if_pos]
      intro ⟨u, hu⟩
      have hu3 : u = 3 := by fin_cases u <;> simp [f, place] at hu ⊢
      subst hu3
      rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
      dsimp only [upd2, projBase, baseOut]
      rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq f (dimsOut dims R) idxOut 3 2 hu]
    have hm3 : mat 3 (idxOut 3) (mkIn p 3) = 1 := by
      dsimp only [mat, mkIn]
      rw [dif_neg (by decide), dif_neg (by decide), Equiv.symm_apply_apply, if_pos]
      intro ⟨u, hu⟩
      have hu3 : u = 3 := by fin_cases u <;> simp [f, place] at hu ⊢
      subst hu3
      rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
      dsimp only [upd2, projBase, baseOut]
      rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq f (dimsOut dims R) idxOut 3 3 hu]
    rw [hleft, hedge1, mul_one, Fin.prod_univ_four, hm0, hm1, hm2, hm3]
    ring
  have hout : ∀ idxIn : ∀ s : Fin 4, Fin (relabelDims f dims s * dE s),
      idxIn ∉ Finset.univ.image mkIn →
      ((c ∘ (relabelIdxEquiv f dims).symm)
          (fun s => (finProdFinEquiv.symm (idxIn s)).1) *
        (if ((finProdFinEquiv.symm (idxIn 0)).2).1 = ((finProdFinEquiv.symm (idxIn 1)).2).1
          then (1 : K) else 0)) *
      (∏ s : Fin 4, mat s (idxOut s) (idxIn s)) = 0 := by
    intro idxIn hnot
    by_contra hnz
    have hcoeff := left_ne_zero_of_mul hnz
    have hprod := right_ne_zero_of_mul hnz
    have heq01 : ((finProdFinEquiv.symm (idxIn 0)).2).1 = ((finProdFinEquiv.symm (idxIn 1)).2).1 := by
      by_contra h; exact hcoeff (by rw [if_neg h, mul_zero])
    have hm0_nz : mat 0 (idxOut 0) (idxIn 0) ≠ 0 := fun h =>
      hprod (Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) h)
    have hm1_nz : mat 1 (idxOut 1) (idxIn 1) ≠ 0 := fun h =>
      hprod (Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 4)) h)
    have hm2_nz : mat 2 (idxOut 2) (idxIn 2) ≠ 0 := fun h =>
      hprod (Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 4)) h)
    have hm3_nz : mat 3 (idxOut 3) (idxIn 3) ≠ 0 := fun h =>
      hprod (Finset.prod_eq_zero (Finset.mem_univ (3 : Fin 4)) h)
    let p : Fin (dims 2) := (fiberEquiv f dims 0).symm (finProdFinEquiv.symm (idxIn 0)).1 ⟨2, rfl⟩
    apply hnot
    refine Finset.mem_image.mpr ⟨p, Finset.mem_univ p, ?_⟩
    -- Extract matching equations from `hm0_nz, hm1_nz, hm2_nz, hm3_nz`.
    have hc0 :
        ((finProdFinEquiv (m := dims 0) (n := R)).symm (finCongr (by simp [dimsOut])
            ((fiberEquiv f (dimsOut dims R) 0).symm (idxOut 0) ⟨0, rfl⟩))).1 =
          (fiberEquiv f dims 0).symm (finProdFinEquiv.symm (idxIn 0)).1 ⟨0, rfl⟩ ∧
        ∀ h3 : x₂ = 0,
          (finCongr (by simp [dimsOut])
            ((fiberEquiv f (dimsOut dims R) 0).symm (idxOut 0) ⟨3, h3⟩) : Fin (dims 3)) =
          (fiberEquiv f dims 0).symm (finProdFinEquiv.symm (idxIn 0)).1 ⟨3, h3⟩ := by
      by_contra h; exact hm0_nz (by dsimp only [mat]; rw [dif_pos rfl, if_neg h])
    have hc1 :
        ((finProdFinEquiv (m := dims 1) (n := R)).symm (finCongr (by simp [dimsOut])
            ((fiberEquiv f (dimsOut dims R) 1).symm (idxOut 1) ⟨1, rfl⟩))).1 =
          (fiberEquiv f dims 1).symm (finProdFinEquiv.symm (idxIn 1)).1 ⟨1, rfl⟩ ∧
        ((finProdFinEquiv (m := dims 1) (n := R)).symm (finCongr (by simp [dimsOut])
            ((fiberEquiv f (dimsOut dims R) 1).symm (idxOut 1) ⟨1, rfl⟩))).2 =
          finCongr (by simp [dE]) (finProdFinEquiv.symm (idxIn 1)).2 ∧
        ∀ h3 : x₂ = 1,
          (finCongr (by simp [dimsOut])
            ((fiberEquiv f (dimsOut dims R) 1).symm (idxOut 1) ⟨3, h3⟩) : Fin (dims 3)) =
          (fiberEquiv f dims 1).symm (finProdFinEquiv.symm (idxIn 1)).1 ⟨3, h3⟩ := by
      by_contra h
      exact hm1_nz (by dsimp only [mat]; rw [dif_neg (by decide), dif_pos rfl, if_neg h])
    have hc2 : ∀ u : { u : Fin 4 // f u = 2 },
        (finCongr (by
          have hu : ¬ (u.1 = 0 ∨ u.1 = 1) := by
            rintro (h | h) <;> (have hu2 := u.2; simp [f, place, h] at hu2)
          simp [dimsOut, hu]) ((fiberEquiv f (dimsOut dims R) 2).symm (idxOut 2) u) : Fin (dims u.1)) =
        (fiberEquiv f dims 2).symm (finProdFinEquiv.symm (idxIn 2)).1 u := by
      by_contra h
      exact hm2_nz (by dsimp only [mat]; rw [dif_neg (by decide), dif_neg (by decide), if_neg h])
    have hc3 : ∀ u : { u : Fin 4 // f u = 3 },
        (finCongr (by
          have hu : ¬ (u.1 = 0 ∨ u.1 = 1) := by
            rintro (h | h) <;> (have hu2 := u.2; simp [f, place, h] at hu2)
          simp [dimsOut, hu]) ((fiberEquiv f (dimsOut dims R) 3).symm (idxOut 3) u) : Fin (dims u.1)) =
        (fiberEquiv f dims 3).symm (finProdFinEquiv.symm (idxIn 3)).1 u := by
      by_contra h
      exact hm3_nz (by dsimp only [mat]; rw [dif_neg (by decide), dif_neg (by decide), if_neg h])
    funext s
    apply finProdFinEquiv.symm.injective
    dsimp only [mkIn]; rw [Equiv.symm_apply_apply]
    ext
    · -- Compare `.1 : Fin (relabelDims f dims s)` via `fiberEquiv.symm`.
      apply congrArg Fin.val
      apply (fiberEquiv f dims s).symm.injective
      funext ⟨u, hu⟩
      simp only [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
      fin_cases s
      · fin_cases u
        · exact hc0.1
        · simp [f, place] at hu
        · rfl
        · have hx₂ : x₂ = 0 := by simpa [f, place] using hu
          change upd2 (projBase baseOut) p 3 = (fiberEquiv f dims 0).symm (finProdFinEquiv.symm (idxIn 0)).1 ⟨3, hx₂⟩
          dsimp only [upd2, projBase, baseOut]
          rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq f (dimsOut dims R) idxOut 3 0 hx₂]
          exact hc0.2 hx₂
      · fin_cases u
        · simp [f, place] at hu
        · exact hc1.1
        · simp [f, place] at hu
        · have hx₂ : x₂ = 1 := by simpa [f, place] using hu
          change upd2 (projBase baseOut) p 3 = (fiberEquiv f dims 1).symm (finProdFinEquiv.symm (idxIn 1)).1 ⟨3, hx₂⟩
          dsimp only [upd2, projBase, baseOut]
          rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq f (dimsOut dims R) idxOut 3 1 hx₂]
          exact hc1.2.2 hx₂
      · have hu3 : u = 3 := by fin_cases u <;> simp [f, place] at hu ⊢
        subst hu3
        dsimp only [upd2, projBase, baseOut]
        rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq f (dimsOut dims R) idxOut 3 2 hu]
        exact hc2 ⟨3, hu⟩
      · have hu3 : u = 3 := by fin_cases u <;> simp [f, place] at hu ⊢
        subst hu3
        dsimp only [upd2, projBase, baseOut]
        rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq f (dimsOut dims R) idxOut 3 3 hu]
        exact hc3 ⟨3, hu⟩
    · -- Compare `.2 : Fin (dE s)`.
      fin_cases s
      · have hβ1 : (projAux1 baseOut).1 = ((finProdFinEquiv.symm (idxIn 1)).2).1 :=
          congrArg Fin.val hc1.2.1
        exact hβ1.trans heq01.symm
      · exact congrArg Fin.val hc1.2.1
      · change (0 : ℕ) = ((finProdFinEquiv.symm (idxIn 2)).2).1
        have h2 : ((finProdFinEquiv.symm (idxIn 2)).2).1 < 1 := (finProdFinEquiv.symm (idxIn 2)).2.2
        omega
      · change (0 : ℕ) = ((finProdFinEquiv.symm (idxIn 3)).2).1
        have h2 : ((finProdFinEquiv.symm (idxIn 3)).2).1 < 1 := (finProdFinEquiv.symm (idxIn 3)).2.2
        omega
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkIn)) (fun x _ h => hout x h),
    Finset.sum_image (fun a _ b _ h => hmk_inj h)]
  change applyMat4 M c baseOut = _
  dsimp only [applyMat4]
  refine Finset.sum_congr rfl fun p _ => (hval p).symm

private lemma relabelObj_restrict_of_restrict {K : Type} [Field K] {d d' : ℕ}
    (f : Fin d → Fin d') {X Y : MME.TensorObj K d}
    (h : MME.TensorObj.Restrict X Y) :
    MME.TensorObj.Restrict (relabelObj K f X) (relabelObj K f Y) := by
  obtain ⟨g, hg⟩ := h
  let := X.acg; let := X.mod; let := Y.acg; let := Y.mod
  let G : ∀ s' : Fin d', (⨂[K] i : { i : Fin d // f i = s' }, Y.V i.1) →ₗ[K]
      (⨂[K] i : { i : Fin d // f i = s' }, X.V i.1) :=
    fun s' => PiTensorProduct.map (fun i : { i : Fin d // f i = s' } => g i.1)
  refine ⟨G, ?_⟩
  change PiTensorProduct.map G (PiTensorProduct.lift (relabelMultilinear K f Y) Y.t) =
    PiTensorProduct.lift (relabelMultilinear K f X) X.t
  rw [← hg]
  have key : ∀ t : PiTensorProduct K Y.V,
      PiTensorProduct.map G (PiTensorProduct.lift (relabelMultilinear K f Y) t) =
      PiTensorProduct.lift (relabelMultilinear K f X) (PiTensorProduct.map g t) := by
    intro t
    refine PiTensorProduct.induction_on t ?_ ?_
    · intro r v
      rw [map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
      dsimp only [relabelMultilinear, MultilinearMap.coe_mk, G]
      rw [PiTensorProduct.map_tprod]
      congr 1; funext s'; exact PiTensorProduct.map_tprod _ _
    · intro a b ha hb
      rw [map_add, map_add, map_add, map_add, ha, hb]
  exact key Y.t

private lemma relabelObj_iso_of_iso {K : Type} [Field K] {d d' : ℕ}
    (f : Fin d → Fin d') {X Y : MME.TensorObj K d}
    (h : MME.TensorObj.Isomorphic X Y) :
    MME.TensorObj.Isomorphic (relabelObj K f X) (relabelObj K f Y) :=
  ⟨relabelObj_restrict_of_restrict f h.1, relabelObj_restrict_of_restrict f h.2⟩

private lemma relabelObj_comp_iso {K : Type} [Field K] {d₁ d₂ d₃ : ℕ}
    (g : Fin d₂ → Fin d₃) (f : Fin d₁ → Fin d₂) (dims : Fin d₁ → ℕ)
    (c : (∀ i : Fin d₁, Fin (dims i)) → K) :
    MME.TensorObj.Isomorphic
      (relabelObj K g (relabelObj K f (coordTensor K dims c)))
      (relabelObj K (g ∘ f) (coordTensor K dims c)) := by
  have h1 := relabelObj_iso_of_iso g (relabelObj_iso_relabelCoord f dims c)
  have h2 := relabelObj_iso_relabelCoord g (relabelDims f dims) (c ∘ (relabelIdxEquiv f dims).symm)
  have h3 := (relabelObj_iso_relabelCoord (g ∘ f) dims c).symm
  -- Build equivalence between iterated fibers and direct fibers over each `s3 : Fin d₃`.
  let fibComp (s3 : Fin d₃) :
      ((j : { j : Fin d₂ // g j = s3 }) → Fin (relabelDims f dims j.1)) ≃
      ((i : { i : Fin d₁ // (g ∘ f) i = s3 }) → Fin (dims i.1)) :=
    { toFun := fun t i => (fiberEquiv f dims (f i.1)).symm (t ⟨f i.1, i.2⟩) ⟨i.1, rfl⟩
      invFun := fun t j => fiberEquiv f dims j.1 (fun i => t ⟨i.1, by simp [Function.comp_apply, i.2, j.2]⟩)
      left_inv := fun t => by
        funext ⟨j, hj⟩
        apply (fiberEquiv f dims j).symm.injective
        rw [Equiv.symm_apply_apply]
        funext ⟨i, hi⟩
        have hgen : ∀ (j' : Fin d₂) (h1 : f i = j') (h2 : g j' = s3),
            (fiberEquiv f dims j').symm (t ⟨j', h2⟩) ⟨i, h1⟩ =
            (fiberEquiv f dims (f i)).symm (t ⟨f i, by rw [h1, h2]⟩) ⟨i, rfl⟩ := by
          intro j' h1 h2; subst h1; rfl
        exact (hgen j hi hj).symm
      right_inv := fun t => by
        funext ⟨i, hi⟩; simp }
  let eqv : ∀ s3 : Fin d₃,
      Fin (relabelDims g (relabelDims f dims) s3) ≃ Fin (relabelDims (g ∘ f) dims s3) :=
    fun s3 => (fiberEquiv g (relabelDims f dims) s3).symm.trans <|
      (fibComp s3).trans (fiberEquiv (g ∘ f) dims s3)
  have hmid : MME.TensorObj.Isomorphic
      (relabelCoord K g (relabelDims f dims) (c ∘ (relabelIdxEquiv f dims).symm))
      (relabelCoord K (g ∘ f) dims c) := by
    have heqv := coordTensor_iso_of_equiv eqv
      ((c ∘ (relabelIdxEquiv f dims).symm) ∘ (relabelIdxEquiv g (relabelDims f dims)).symm)
    convert heqv using 2
    funext idx3
    simp only [Function.comp_apply]
    congr 1; funext i
    simp [relabelIdxEquiv, eqv, fibComp]
  exact MME.TensorObj.Isomorphic.trans h1 (MME.TensorObj.Isomorphic.trans h2
    (MME.TensorObj.Isomorphic.trans hmid h3))

/-- **Factored bound at `x₁ = 1`:** When `M p r β α = ∑ γ, V r β γ * U p γ α`,
`applyMat4 M c` at `(1, x₂)` is restricted from `c(0, x₂) ⊗ E_{0, 1}(R')`. -/
private lemma eval4_factored_one_bound {K : Type} [Field K]
    (P : Price K 4 (by decide)) (dims : Fin 4 → ℕ)
    (c : (∀ s : Fin 4, Fin (dims s)) → K)
    {R R' : ℕ} (hR' : 0 < R')
    (U : Fin (dims 2) → Fin R' → Fin R → K)
    (V : Fin (dims 2) → Fin R → Fin R' → K) (x₂ : Fin 4)
    (hne : (coordTensor K (dimsOut dims R)
      (applyMat4 (fun p r β α => ∑ γ : Fin R', V r β γ * U p γ α) c)).t ≠ 0) :
    eval4 P (dimsOut dims R)
        (applyMat4 (fun p r β α => ∑ γ : Fin R', V r β γ * U p γ α) c) 1 x₂ ≤
      eval4 P dims c 0 x₂ + P.dist 0 1 * Real.log (R' : ℝ) := by
  let M : Fin (dims 2) → Fin (dims 2) → Fin R → Fin R → K :=
    fun p r β α => ∑ γ : Fin R', V r β γ * U p γ α
  have hc_ne : (coordTensor K dims c).t ≠ 0 := by
    rw [coordTensor_t_ne_zero_iff] at hne ⊢
    obtain ⟨idx, hidx⟩ := hne
    by_contra hall; push Not at hall
    apply hidx; dsimp [applyMat4]
    exact Finset.sum_eq_zero fun p _ => by rw [hall _, mul_zero]
  have hr_ne : (relabelObj K (place 1 x₂) (coordTensor K (dimsOut dims R) (applyMat4 M c))).t ≠ 0 :=
    (relabelObj_ne_zero_iff _ _ _).mpr hne
  have hc0_ne : (relabelObj K (place 0 x₂) (coordTensor K dims c)).t ≠ 0 :=
    (relabelObj_ne_zero_iff _ _ _).mpr hc_ne
  unfold eval4
  rw [price_eval_of_iso P (relabelObj_iso_relabelCoord _ _ _) hr_ne,
    price_eval_of_iso P (relabelObj_iso_relabelCoord _ _ _) hc0_ne]
  have hE : P.eval (edgeObj K 4 0 1 R') = P.dist 0 1 * Real.log (R' : ℝ) :=
    (price_basics.2.2.1 K (by decide) P).2.2.2.2.2 0 1 R' hR'
  have hc0'_ne : (relabelCoord K (place 0 x₂) dims c).t ≠ 0 :=
    (iso_ne_zero_iff (relabelObj_iso_relabelCoord _ _ _)).mp hc0_ne
  have hr'_ne : (relabelCoord K (place 1 x₂) (dimsOut dims R) (applyMat4 M c)).t ≠ 0 :=
    (iso_ne_zero_iff (relabelObj_iso_relabelCoord _ _ _)).mp hr_ne
  rw [← hE, ← (price_basics.1 K (by decide) P).2.2.2.1 _ _ hc0'_ne (edgeObj_t_ne_zero 0 1 hR')]
  refine (price_basics.1 K (by decide) P).2.2.1 _ _ ?_ hr'_ne
  rw [edgeObj_eq_coord (by decide : (0 : Fin 4) ≠ 1) R']
  refine MME.TensorObj.Restrict.trans ?_ (coordTensor_kron_iso _ _).2
  let fOut := place 1 x₂
  let fIn := place 0 x₂
  let dE : Fin 4 → ℕ := fun s => if s = 0 ∨ s = 1 then R' else 1
  let mat : ∀ s : Fin 4, Fin (relabelDims fOut (dimsOut dims R) s) →
      Fin (relabelDims fIn dims s * dE s) → K := fun s iOut iIn =>
    let ab := finProdFinEquiv.symm iIn
    let tOut := (fiberEquiv fOut (dimsOut dims R) s).symm iOut
    let tIn := (fiberEquiv fIn dims s).symm ab.1
    if hs0 : s = 0 then
      let p0 := (finProdFinEquiv (m := dims 0) (n := R)).symm
        (finCongr (by simp [dimsOut]) (tOut ⟨0, hs0.symm⟩))
      let i0_out := p0.1
      let α_out := p0.2
      let i0_in : Fin (dims 0) := tIn ⟨0, hs0.symm⟩
      let p_in : Fin (dims 2) := tIn ⟨2, hs0.symm⟩
      let γ_in : Fin R' := finCongr (by simp [dE, hs0]) ab.2
      if i0_out = i0_in ∧
          (∀ h3 : x₂ = 0, (finCongr (by simp [dimsOut]) (tOut ⟨3, h3.trans hs0.symm⟩) : Fin (dims 3)) =
            tIn ⟨3, h3.trans hs0.symm⟩) then
        U p_in γ_in α_out
      else 0
    else if hs1 : s = 1 then
      let p1 := (finProdFinEquiv (m := dims 1) (n := R)).symm
        (finCongr (by simp [dimsOut]) (tOut ⟨1, hs1.symm⟩))
      let i1_out := p1.1
      let β_out := p1.2
      let r_out : Fin (dims 2) := finCongr (by simp [dimsOut]) (tOut ⟨2, hs1.symm⟩)
      let i1_in : Fin (dims 1) := tIn ⟨1, hs1.symm⟩
      let γ_in : Fin R' := finCongr (by simp [dE, hs1]) ab.2
      if i1_out = i1_in ∧
          (∀ h3 : x₂ = 1, (finCongr (by simp [dimsOut]) (tOut ⟨3, h3.trans hs1.symm⟩) : Fin (dims 3)) =
            tIn ⟨3, h3.trans hs1.symm⟩) then
        V r_out β_out γ_in
      else 0
    else
      if ∀ h3 : x₂ = s,
          (finCongr (by simp [dimsOut]) (tOut ⟨3, h3⟩) : Fin (dims 3)) = tIn ⟨3, h3⟩ then 1 else 0
  refine coordTensor_restrict_of_matrix _ _ mat ?_
  intro idxOut
  let baseOut := (relabelIdxEquiv fOut (dimsOut dims R)).symm idxOut
  let mkIn (pγ : Fin (dims 2) × Fin R') : ∀ s : Fin 4, Fin (relabelDims fIn dims s * dE s) := fun s =>
    finProdFinEquiv
      (relabelIdxEquiv fIn dims (upd2 (projBase baseOut) pγ.1) s,
       ⟨if s = 0 ∨ s = 1 then pγ.2.1 else 0, by dsimp [dE]; split_ifs; exact pγ.2.2; omega⟩)
  have hmk_inj : Function.Injective mkIn := by
    intro a b h
    have h0 := congrArg finProdFinEquiv.symm (congrFun h 0)
    simp only [mkIn, Equiv.symm_apply_apply] at h0
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    have hp : a.1 = b.1 := by
      have hf := congrArg (fun z => (fiberEquiv fIn dims 0).symm z ⟨2, rfl⟩) h1
      simpa [relabelIdxEquiv, upd2] using hf
    have hγ : a.2 = b.2 := Fin.ext (by simpa using congrArg Fin.val h2)
    exact Prod.ext hp hγ
  have hval : ∀ pγ : Fin (dims 2) × Fin R',
      ((c ∘ (relabelIdxEquiv fIn dims).symm)
          (fun s => (finProdFinEquiv.symm (mkIn pγ s)).1) *
        (if ((finProdFinEquiv.symm (mkIn pγ 0)).2).1 = ((finProdFinEquiv.symm (mkIn pγ 1)).2).1
          then (1 : K) else 0)) *
      (∏ s : Fin 4, mat s (idxOut s) (mkIn pγ s)) =
      (V (projBase baseOut 2) (projAux1 baseOut) pγ.2 * U pγ.1 pγ.2 (projAux0 baseOut)) *
        c (upd2 (projBase baseOut) pγ.1) := by
    intro ⟨p, γ⟩
    have hleft : (c ∘ (relabelIdxEquiv fIn dims).symm)
        (fun s => (finProdFinEquiv.symm (mkIn (p, γ) s)).1) = c (upd2 (projBase baseOut) p) := by
      simp [mkIn]
    have hedge1 : (if ((finProdFinEquiv.symm (mkIn (p, γ) 0)).2).1 =
        ((finProdFinEquiv.symm (mkIn (p, γ) 1)).2).1 then (1 : K) else 0) = 1 := by
      simp [mkIn]
    have hm0 : mat 0 (idxOut 0) (mkIn (p, γ) 0) = U p γ (projAux0 baseOut) := by
      dsimp only [mat, mkIn]
      rw [dif_pos rfl, Equiv.symm_apply_apply]
      have hcond :
          ((finProdFinEquiv (m := dims 0) (n := R)).symm (finCongr (by simp [dimsOut])
              ((fiberEquiv fOut (dimsOut dims R) 0).symm (idxOut 0) ⟨0, rfl⟩))).1 =
            (fiberEquiv fIn dims 0).symm (relabelIdxEquiv fIn dims (upd2 (projBase baseOut) p) 0) ⟨0, rfl⟩ ∧
          ∀ h3 : x₂ = 0,
            (finCongr (by simp [dimsOut])
              ((fiberEquiv fOut (dimsOut dims R) 0).symm (idxOut 0) ⟨3, h3⟩) : Fin (dims 3)) =
            (fiberEquiv fIn dims 0).symm (relabelIdxEquiv fIn dims (upd2 (projBase baseOut) p) 0) ⟨3, h3⟩ := by
        refine ⟨?_, fun h3 => ?_⟩
        · rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
          dsimp only [upd2, projBase, baseOut]; rw [dif_neg (by decide), dif_pos (Or.inl rfl)]
          rfl
        · rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
          dsimp only [upd2, projBase, baseOut]
          rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq fOut (dimsOut dims R) idxOut 3 0 h3]
      rw [if_pos hcond]
      congr 1
      rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]; rfl
    have hm1 : mat 1 (idxOut 1) (mkIn (p, γ) 1) = V (projBase baseOut 2) (projAux1 baseOut) γ := by
      dsimp only [mat, mkIn]
      rw [dif_neg (by decide), dif_pos rfl, Equiv.symm_apply_apply]
      have hcond :
          ((finProdFinEquiv (m := dims 1) (n := R)).symm (finCongr (by simp [dimsOut])
              ((fiberEquiv fOut (dimsOut dims R) 1).symm (idxOut 1) ⟨1, rfl⟩))).1 =
            (fiberEquiv fIn dims 1).symm (relabelIdxEquiv fIn dims (upd2 (projBase baseOut) p) 1) ⟨1, rfl⟩ ∧
          ∀ h3 : x₂ = 1,
            (finCongr (by simp [dimsOut])
              ((fiberEquiv fOut (dimsOut dims R) 1).symm (idxOut 1) ⟨3, h3⟩) : Fin (dims 3)) =
            (fiberEquiv fIn dims 1).symm (relabelIdxEquiv fIn dims (upd2 (projBase baseOut) p) 1) ⟨3, h3⟩ := by
        refine ⟨?_, fun h3 => ?_⟩
        · rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
          dsimp only [upd2, projBase, baseOut]; rw [dif_neg (by decide), dif_pos (Or.inr rfl)]
          rfl
        · rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
          dsimp only [upd2, projBase, baseOut]
          rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq fOut (dimsOut dims R) idxOut 3 1 h3]
      rw [if_pos hcond]
      rfl
    have hm2 : mat 2 (idxOut 2) (mkIn (p, γ) 2) = 1 := by
      dsimp only [mat, mkIn]
      rw [dif_neg (by decide), dif_neg (by decide), Equiv.symm_apply_apply, if_pos]
      intro h3
      rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
      dsimp only [upd2, projBase, baseOut]
      rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq fOut (dimsOut dims R) idxOut 3 2 h3]
    have hm3 : mat 3 (idxOut 3) (mkIn (p, γ) 3) = 1 := by
      dsimp only [mat, mkIn]
      rw [dif_neg (by decide), dif_neg (by decide), Equiv.symm_apply_apply, if_pos]
      intro h3
      rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
      dsimp only [upd2, projBase, baseOut]
      rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq fOut (dimsOut dims R) idxOut 3 3 h3]
    rw [hleft, hedge1, mul_one, Fin.prod_univ_four, hm0, hm1, hm2, hm3]
    ring
  have hout : ∀ idxIn : ∀ s : Fin 4, Fin (relabelDims fIn dims s * dE s),
      idxIn ∉ Finset.univ.image mkIn →
      ((c ∘ (relabelIdxEquiv fIn dims).symm)
          (fun s => (finProdFinEquiv.symm (idxIn s)).1) *
        (if ((finProdFinEquiv.symm (idxIn 0)).2).1 = ((finProdFinEquiv.symm (idxIn 1)).2).1
          then (1 : K) else 0)) *
      (∏ s : Fin 4, mat s (idxOut s) (idxIn s)) = 0 := by
    intro idxIn hnot
    by_contra hnz
    have hcoeff := left_ne_zero_of_mul hnz
    have hprod := right_ne_zero_of_mul hnz
    have heq01 : ((finProdFinEquiv.symm (idxIn 0)).2).1 = ((finProdFinEquiv.symm (idxIn 1)).2).1 := by
      by_contra h; exact hcoeff (by rw [if_neg h, mul_zero])
    have hm0_nz : mat 0 (idxOut 0) (idxIn 0) ≠ 0 := fun h =>
      hprod (Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) h)
    have hm1_nz : mat 1 (idxOut 1) (idxIn 1) ≠ 0 := fun h =>
      hprod (Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 4)) h)
    have hm2_nz : mat 2 (idxOut 2) (idxIn 2) ≠ 0 := fun h =>
      hprod (Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 4)) h)
    have hm3_nz : mat 3 (idxOut 3) (idxIn 3) ≠ 0 := fun h =>
      hprod (Finset.prod_eq_zero (Finset.mem_univ (3 : Fin 4)) h)
    let p : Fin (dims 2) := (fiberEquiv fIn dims 0).symm (finProdFinEquiv.symm (idxIn 0)).1 ⟨2, rfl⟩
    let γ : Fin R' := finCongr (by simp [dE]) (finProdFinEquiv.symm (idxIn 0)).2
    have hc0 :
        ((finProdFinEquiv (m := dims 0) (n := R)).symm (finCongr (by simp [dimsOut])
            ((fiberEquiv fOut (dimsOut dims R) 0).symm (idxOut 0) ⟨0, rfl⟩))).1 =
          (fiberEquiv fIn dims 0).symm (finProdFinEquiv.symm (idxIn 0)).1 ⟨0, rfl⟩ ∧
        ∀ h3 : x₂ = 0,
          (finCongr (by simp [dimsOut])
            ((fiberEquiv fOut (dimsOut dims R) 0).symm (idxOut 0) ⟨3, h3⟩) : Fin (dims 3)) =
          (fiberEquiv fIn dims 0).symm (finProdFinEquiv.symm (idxIn 0)).1 ⟨3, h3⟩ := by
      by_contra h; exact hm0_nz (by dsimp only [mat]; rw [dif_pos rfl, if_neg h])
    have hc1 :
        ((finProdFinEquiv (m := dims 1) (n := R)).symm (finCongr (by simp [dimsOut])
            ((fiberEquiv fOut (dimsOut dims R) 1).symm (idxOut 1) ⟨1, rfl⟩))).1 =
          (fiberEquiv fIn dims 1).symm (finProdFinEquiv.symm (idxIn 1)).1 ⟨1, rfl⟩ ∧
        ∀ h3 : x₂ = 1,
          (finCongr (by simp [dimsOut])
            ((fiberEquiv fOut (dimsOut dims R) 1).symm (idxOut 1) ⟨3, h3⟩) : Fin (dims 3)) =
          (fiberEquiv fIn dims 1).symm (finProdFinEquiv.symm (idxIn 1)).1 ⟨3, h3⟩ := by
      by_contra h
      exact hm1_nz (by dsimp only [mat]; rw [dif_neg (by decide), dif_pos rfl, if_neg h])
    have hc2 : ∀ h3 : x₂ = 2,
        (finCongr (by simp [dimsOut])
          ((fiberEquiv fOut (dimsOut dims R) 2).symm (idxOut 2) ⟨3, h3⟩) : Fin (dims 3)) =
        (fiberEquiv fIn dims 2).symm (finProdFinEquiv.symm (idxIn 2)).1 ⟨3, h3⟩ := by
      by_contra h
      exact hm2_nz (by dsimp only [mat]; rw [dif_neg (by decide), dif_neg (by decide), if_neg h])
    have hc3 : ∀ h3 : x₂ = 3,
        (finCongr (by simp [dimsOut])
          ((fiberEquiv fOut (dimsOut dims R) 3).symm (idxOut 3) ⟨3, h3⟩) : Fin (dims 3)) =
        (fiberEquiv fIn dims 3).symm (finProdFinEquiv.symm (idxIn 3)).1 ⟨3, h3⟩ := by
      by_contra h
      exact hm3_nz (by dsimp only [mat]; rw [dif_neg (by decide), dif_neg (by decide), if_neg h])
    apply hnot
    refine Finset.mem_image.mpr ⟨(p, γ), Finset.mem_univ _, ?_⟩
    funext s
    apply finProdFinEquiv.symm.injective
    dsimp only [mkIn]; rw [Equiv.symm_apply_apply]
    ext
    · apply congrArg Fin.val
      apply (fiberEquiv fIn dims s).symm.injective
      funext ⟨u, hu⟩
      simp only [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
      fin_cases s
      · fin_cases u
        · exact hc0.1
        · simp [fIn, place] at hu
        · rfl
        · have hx2 : x₂ = 0 := by simpa [fIn, place] using hu
          change upd2 (projBase baseOut) p 3 = (fiberEquiv fIn dims 0).symm (finProdFinEquiv.symm (idxIn 0)).1 ⟨3, hx2⟩
          dsimp only [upd2, projBase, baseOut]
          rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq fOut (dimsOut dims R) idxOut 3 0 hx2]
          exact hc0.2 hx2
      · fin_cases u
        · simp [fIn, place] at hu
        · exact hc1.1
        · simp [fIn, place] at hu
        · have hx2 : x₂ = 1 := by simpa [fIn, place] using hu
          change upd2 (projBase baseOut) p 3 = (fiberEquiv fIn dims 1).symm (finProdFinEquiv.symm (idxIn 1)).1 ⟨3, hx2⟩
          dsimp only [upd2, projBase, baseOut]
          rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq fOut (dimsOut dims R) idxOut 3 1 hx2]
          exact hc1.2 hx2
      · have hu3 : u = 3 := by fin_cases u <;> simp [fIn, place] at hu ⊢
        subst hu3
        have hx2 : x₂ = 2 := by simpa [fIn, place] using hu
        dsimp only [upd2, projBase, baseOut]
        rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq fOut (dimsOut dims R) idxOut 3 2 hx2]
        exact hc2 hx2
      · have hu3 : u = 3 := by fin_cases u <;> simp [fIn, place] at hu ⊢
        subst hu3
        have hx2 : x₂ = 3 := by simpa [fIn, place] using hu
        dsimp only [upd2, projBase, baseOut]
        rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq fOut (dimsOut dims R) idxOut 3 3 hx2]
        exact hc3 hx2
    · fin_cases s
      · rfl
      · exact heq01
      · change (0 : ℕ) = ((finProdFinEquiv.symm (idxIn 2)).2).1
        have h2 : ((finProdFinEquiv.symm (idxIn 2)).2).1 < 1 := (finProdFinEquiv.symm (idxIn 2)).2.2
        omega
      · change (0 : ℕ) = ((finProdFinEquiv.symm (idxIn 3)).2).1
        have h2 : ((finProdFinEquiv.symm (idxIn 3)).2).1 < 1 := (finProdFinEquiv.symm (idxIn 3)).2.2
        omega
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkIn)) (fun x _ h => hout x h),
    Finset.sum_image (fun a _ b _ h => hmk_inj h)]
  change applyMat4 M c baseOut = _
  dsimp only [applyMat4, M]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ => (hval (p, γ)).symm

/-- **Factored bound at `x₁ = 2` (`x₂ ≠ 2`):** When `M p r β α = ∑ γ, V r β γ * U p γ α`,
`applyMat4 M c` at `(2, x₂)` is restricted from `c(0, x₂) ⊗ E_{0, 2}(R') ⊗ E_{2, 1}(R)`. -/
private lemma eval4_factored_two_bound {K : Type} [Field K]
    (P : Price K 4 (by decide)) (dims : Fin 4 → ℕ)
    (c : (∀ s : Fin 4, Fin (dims s)) → K)
    {R R' : ℕ} (hR : 0 < R) (hR' : 0 < R')
    (U : Fin (dims 2) → Fin R' → Fin R → K)
    (V : Fin (dims 2) → Fin R → Fin R' → K) (x₂ : Fin 4) (hx₂ : x₂ ≠ 2)
    (hne : (coordTensor K (dimsOut dims R)
      (applyMat4 (fun p r β α => ∑ γ : Fin R', V r β γ * U p γ α) c)).t ≠ 0) :
    eval4 P (dimsOut dims R)
        (applyMat4 (fun p r β α => ∑ γ : Fin R', V r β γ * U p γ α) c) 2 x₂ ≤
      eval4 P dims c 0 x₂ + P.dist 0 2 * Real.log (R' : ℝ) + P.dist 2 1 * Real.log (R : ℝ) := by
  let M : Fin (dims 2) → Fin (dims 2) → Fin R → Fin R → K :=
    fun p r β α => ∑ γ : Fin R', V r β γ * U p γ α
  have hc_ne : (coordTensor K dims c).t ≠ 0 := by
    rw [coordTensor_t_ne_zero_iff] at hne ⊢
    obtain ⟨idx, hidx⟩ := hne
    by_contra hall; push Not at hall
    apply hidx; dsimp [applyMat4]
    exact Finset.sum_eq_zero fun p _ => by rw [hall _, mul_zero]
  have hr_ne : (relabelObj K (place 2 x₂) (coordTensor K (dimsOut dims R) (applyMat4 M c))).t ≠ 0 :=
    (relabelObj_ne_zero_iff _ _ _).mpr hne
  have hc0_ne : (relabelObj K (place 0 x₂) (coordTensor K dims c)).t ≠ 0 :=
    (relabelObj_ne_zero_iff _ _ _).mpr hc_ne
  unfold eval4
  rw [price_eval_of_iso P (relabelObj_iso_relabelCoord _ _ _) hr_ne,
    price_eval_of_iso P (relabelObj_iso_relabelCoord _ _ _) hc0_ne]
  have hE1 : P.eval (edgeObj K 4 0 2 R') = P.dist 0 2 * Real.log (R' : ℝ) :=
    (price_basics.2.2.1 K (by decide) P).2.2.2.2.2 0 2 R' hR'
  have hE2 : P.eval (edgeObj K 4 2 1 R) = P.dist 2 1 * Real.log (R : ℝ) :=
    (price_basics.2.2.1 K (by decide) P).2.2.2.2.2 2 1 R hR
  have hc0'_ne : (relabelCoord K (place 0 x₂) dims c).t ≠ 0 :=
    (iso_ne_zero_iff (relabelObj_iso_relabelCoord _ _ _)).mp hc0_ne
  have hr'_ne : (relabelCoord K (place 2 x₂) (dimsOut dims R) (applyMat4 M c)).t ≠ 0 :=
    (iso_ne_zero_iff (relabelObj_iso_relabelCoord _ _ _)).mp hr_ne
  have hkron := (price_basics.1 K (by decide) P).2.2.2.1
  have h12_ne := kron_t_ne_zero hc0'_ne (edgeObj_t_ne_zero 0 2 hR')
  rw [← hE1, ← hE2, ← hkron _ _ hc0'_ne (edgeObj_t_ne_zero 0 2 hR'),
    ← hkron _ _ h12_ne (edgeObj_t_ne_zero 2 1 hR)]
  refine (price_basics.1 K (by decide) P).2.2.1 _ _ ?_ hr'_ne
  -- Convert `kron (kron (relabelCoord (place 0 x₂) dims c) E_{0,2}(R')) E_{2,1}(R)` to `coordTensor`.
  let fOut := place 2 x₂
  let fIn := place 0 x₂
  let dE1 : Fin 4 → ℕ := fun s => if s = 0 ∨ s = 2 then R' else 1
  let dE2 : Fin 4 → ℕ := fun s => if s = 2 ∨ s = 1 then R else 1
  have hW_iso : MME.TensorObj.Isomorphic
      (MME.TensorObj.kron
        (MME.TensorObj.kron (relabelCoord K fIn dims c) (edgeObj K 4 0 2 R'))
        (edgeObj K 4 2 1 R))
      (coordTensor K (fun s => (relabelDims fIn dims s * dE1 s) * dE2 s)
        (fun idx =>
          let p2 := fun s => finProdFinEquiv.symm (idx s)
          let p1 := fun s => finProdFinEquiv.symm (p2 s).1
          ((c ∘ (relabelIdxEquiv fIn dims).symm) (fun s => (p1 s).1) *
            if ((p1 0).2).1 = ((p1 2).2).1 then (1 : K) else 0) *
            if ((p2 2).2).1 = ((p2 1).2).1 then (1 : K) else 0)) := by
    have he1 : edgeObj K 4 0 2 R' = coordTensor K dE1
        (fun idx => if (idx 0).1 = (idx 2).1 then 1 else 0) :=
      edgeObj_eq_coord (by decide) R'
    have he2 : edgeObj K 4 2 1 R = coordTensor K dE2
        (fun idx => if (idx 2).1 = (idx 1).1 then 1 else 0) :=
      edgeObj_eq_coord (by decide) R
    rw [he1, he2]
    exact MME.TensorObj.Isomorphic.trans
      (iso_kron (coordTensor_kron_iso _ _) (MME.TensorObj.Isomorphic.refl _))
      (coordTensor_kron_iso _ _)
  refine MME.TensorObj.Restrict.trans ?_ hW_iso.2
  -- Mode-wise restriction matrix on `Fin 4`:
  let mat : ∀ s : Fin 4, Fin (relabelDims fOut (dimsOut dims R) s) →
      Fin ((relabelDims fIn dims s * dE1 s) * dE2 s) → K := fun s iOut iIn =>
    let q2 := finProdFinEquiv.symm iIn
    let q1 := finProdFinEquiv.symm q2.1
    let tOut := (fiberEquiv fOut (dimsOut dims R) s).symm iOut
    let tIn := (fiberEquiv fIn dims s).symm q1.1
    if hs0 : s = 0 then
      let p0 := (finProdFinEquiv (m := dims 0) (n := R)).symm
        (finCongr (by simp [dimsOut]) (tOut ⟨0, hs0.symm⟩))
      let i0_out := p0.1
      let α_out := p0.2
      let i0_in : Fin (dims 0) := tIn ⟨0, hs0.symm⟩
      let p_in : Fin (dims 2) := tIn ⟨2, hs0.symm⟩
      let γ_in : Fin R' := finCongr (by simp [dE1, hs0]) q1.2
      if i0_out = i0_in ∧
          (∀ h3 : x₂ = 0, (finCongr (by simp [dimsOut]) (tOut ⟨3, h3.trans hs0.symm⟩) : Fin (dims 3)) =
            tIn ⟨3, h3.trans hs0.symm⟩) then
        U p_in γ_in α_out
      else 0
    else if hs1 : s = 1 then
      let p1 := (finProdFinEquiv (m := dims 1) (n := R)).symm
        (finCongr (by simp [dimsOut]) (tOut ⟨1, hs1.symm⟩))
      let i1_out := p1.1
      let β_out := p1.2
      let i1_in : Fin (dims 1) := tIn ⟨1, hs1.symm⟩
      let β_in : Fin R := finCongr (by simp [dE2, hs1]) q2.2
      if i1_out = i1_in ∧ β_out = β_in ∧
          (∀ h3 : x₂ = 1, (finCongr (by simp [dimsOut]) (tOut ⟨3, h3.trans hs1.symm⟩) : Fin (dims 3)) =
            tIn ⟨3, h3.trans hs1.symm⟩) then 1 else 0
    else if hs2 : s = 2 then
      let r_out : Fin (dims 2) := finCongr (by simp [dimsOut]) (tOut ⟨2, hs2.symm⟩)
      let γ_in : Fin R' := finCongr (by simp [dE1, hs2]) q1.2
      let β_in : Fin R := finCongr (by simp [dE2, hs2]) q2.2
      V r_out β_in γ_in
    else
      if ∀ h3 : x₂ = s,
          (finCongr (by simp [dimsOut]) (tOut ⟨3, h3⟩) : Fin (dims 3)) = tIn ⟨3, h3⟩ then 1 else 0
  refine coordTensor_restrict_of_matrix _ _ mat ?_
  intro idxOut
  let baseOut := (relabelIdxEquiv fOut (dimsOut dims R)).symm idxOut
  let mkIn (pγ : Fin (dims 2) × Fin R') :
      ∀ s : Fin 4, Fin ((relabelDims fIn dims s * dE1 s) * dE2 s) := fun s =>
    finProdFinEquiv
      (finProdFinEquiv
        (relabelIdxEquiv fIn dims (upd2 (projBase baseOut) pγ.1) s,
         ⟨if s = 0 ∨ s = 2 then pγ.2.1 else 0, by dsimp [dE1]; split_ifs; exact pγ.2.2; omega⟩),
       ⟨if s = 2 ∨ s = 1 then (projAux1 baseOut).1 else 0, by
          dsimp [dE2]; split_ifs; exact (projAux1 baseOut).2; omega⟩)
  have hmk_inj : Function.Injective mkIn := by
    intro a b h
    have h0 := congrArg (fun z => finProdFinEquiv.symm (finProdFinEquiv.symm z).1) (congrFun h 0)
    simp only [mkIn, Equiv.symm_apply_apply] at h0
    have hp : a.1 = b.1 := by
      have hf := congrArg (fun z => (fiberEquiv fIn dims 0).symm z ⟨2, rfl⟩) (congrArg Prod.fst h0)
      simpa [relabelIdxEquiv, upd2] using hf
    have hγ : a.2 = b.2 := Fin.ext (by simpa using congrArg (fun z => z.2.1) h0)
    exact Prod.ext hp hγ
  have hval : ∀ pγ : Fin (dims 2) × Fin R',
      (let p2 := fun s => finProdFinEquiv.symm (mkIn pγ s)
       let p1 := fun s => finProdFinEquiv.symm (p2 s).1
       ((c ∘ (relabelIdxEquiv fIn dims).symm) (fun s => (p1 s).1) *
         if ((p1 0).2).1 = ((p1 2).2).1 then (1 : K) else 0) *
         if ((p2 2).2).1 = ((p2 1).2).1 then (1 : K) else 0) *
      (∏ s : Fin 4, mat s (idxOut s) (mkIn pγ s)) =
      (V (projBase baseOut 2) (projAux1 baseOut) pγ.2 * U pγ.1 pγ.2 (projAux0 baseOut)) *
        c (upd2 (projBase baseOut) pγ.1) := by
    intro ⟨p, γ⟩
    have hcoeff :
        (let p2 := fun s => finProdFinEquiv.symm (mkIn (p, γ) s)
         let p1 := fun s => finProdFinEquiv.symm (p2 s).1
         ((c ∘ (relabelIdxEquiv fIn dims).symm) (fun s => (p1 s).1) *
           if ((p1 0).2).1 = ((p1 2).2).1 then (1 : K) else 0) *
           if ((p2 2).2).1 = ((p2 1).2).1 then (1 : K) else 0) =
        c (upd2 (projBase baseOut) p) := by
      simp [mkIn]
    have hm0 : mat 0 (idxOut 0) (mkIn (p, γ) 0) = U p γ (projAux0 baseOut) := by
      dsimp only [mat, mkIn]
      rw [dif_pos rfl, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      have hcond :
          ((finProdFinEquiv (m := dims 0) (n := R)).symm (finCongr (by simp [dimsOut])
              ((fiberEquiv fOut (dimsOut dims R) 0).symm (idxOut 0) ⟨0, rfl⟩))).1 =
            (fiberEquiv fIn dims 0).symm (relabelIdxEquiv fIn dims (upd2 (projBase baseOut) p) 0) ⟨0, rfl⟩ ∧
          ∀ h3 : x₂ = 0,
            (finCongr (by simp [dimsOut])
              ((fiberEquiv fOut (dimsOut dims R) 0).symm (idxOut 0) ⟨3, h3⟩) : Fin (dims 3)) =
            (fiberEquiv fIn dims 0).symm (relabelIdxEquiv fIn dims (upd2 (projBase baseOut) p) 0) ⟨3, h3⟩ := by
        refine ⟨?_, fun h3 => ?_⟩
        · rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
          dsimp only [upd2, projBase, baseOut]; rw [dif_neg (by decide), dif_pos (Or.inl rfl)]
          rfl
        · rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
          dsimp only [upd2, projBase, baseOut]
          rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq fOut (dimsOut dims R) idxOut 3 0 h3]
      rw [if_pos hcond]
      congr 1
      rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]; rfl
    have hm1 : mat 1 (idxOut 1) (mkIn (p, γ) 1) = 1 := by
      dsimp only [mat, mkIn]
      rw [dif_neg (by decide), dif_pos rfl, Equiv.symm_apply_apply, Equiv.symm_apply_apply, if_pos]
      refine ⟨?_, ?_, fun h3 => ?_⟩
      · rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
        dsimp only [upd2, projBase, baseOut]; rw [dif_neg (by decide), dif_pos (Or.inr rfl)]
        rfl
      · apply Fin.ext; rfl
      · rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
        dsimp only [upd2, projBase, baseOut]
        rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq fOut (dimsOut dims R) idxOut 3 1 h3]
    have hm2 : mat 2 (idxOut 2) (mkIn (p, γ) 2) = V (projBase baseOut 2) (projAux1 baseOut) γ := by
      dsimp only [mat, mkIn]
      rw [dif_neg (by decide), dif_neg (by decide), dif_pos rfl,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl
    have hm3 : mat 3 (idxOut 3) (mkIn (p, γ) 3) = 1 := by
      dsimp only [mat, mkIn]
      rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide),
        Equiv.symm_apply_apply, Equiv.symm_apply_apply, if_pos]
      intro h3
      rw [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
      dsimp only [upd2, projBase, baseOut]
      rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq fOut (dimsOut dims R) idxOut 3 3 h3]
    rw [hcoeff, Fin.prod_univ_four, hm0, hm1, hm2, hm3]
    ring
  have hout : ∀ idxIn : ∀ s : Fin 4, Fin ((relabelDims fIn dims s * dE1 s) * dE2 s),
      idxIn ∉ Finset.univ.image mkIn →
      (let p2 := fun s => finProdFinEquiv.symm (idxIn s)
       let p1 := fun s => finProdFinEquiv.symm (p2 s).1
       ((c ∘ (relabelIdxEquiv fIn dims).symm) (fun s => (p1 s).1) *
         if ((p1 0).2).1 = ((p1 2).2).1 then (1 : K) else 0) *
         if ((p2 2).2).1 = ((p2 1).2).1 then (1 : K) else 0) *
      (∏ s : Fin 4, mat s (idxOut s) (idxIn s)) = 0 := by
    intro idxIn hnot
    by_contra hnz
    have hcoeff := left_ne_zero_of_mul hnz
    have hprod := right_ne_zero_of_mul hnz
    set p2 := fun s => finProdFinEquiv.symm (idxIn s)
    set p1 := fun s => finProdFinEquiv.symm (p2 s).1
    have he1 : ((p1 0).2).1 = ((p1 2).2).1 := by
      by_contra h; exact hcoeff (by dsimp only; rw [if_neg h, mul_zero, zero_mul])
    have he2 : ((p2 2).2).1 = ((p2 1).2).1 := by
      by_contra h; exact hcoeff (by dsimp only; rw [if_neg h, mul_zero])
    have hm0_nz : mat 0 (idxOut 0) (idxIn 0) ≠ 0 := fun h =>
      hprod (Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) h)
    have hm1_nz : mat 1 (idxOut 1) (idxIn 1) ≠ 0 := fun h =>
      hprod (Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 4)) h)
    have hm3_nz : mat 3 (idxOut 3) (idxIn 3) ≠ 0 := fun h =>
      hprod (Finset.prod_eq_zero (Finset.mem_univ (3 : Fin 4)) h)
    have hc0 :
        ((finProdFinEquiv (m := dims 0) (n := R)).symm (finCongr (by simp [dimsOut])
            ((fiberEquiv fOut (dimsOut dims R) 0).symm (idxOut 0) ⟨0, rfl⟩))).1 =
          (fiberEquiv fIn dims 0).symm (p1 0).1 ⟨0, rfl⟩ ∧
        ∀ h3 : x₂ = 0,
          (finCongr (by simp [dimsOut])
            ((fiberEquiv fOut (dimsOut dims R) 0).symm (idxOut 0) ⟨3, h3⟩) : Fin (dims 3)) =
          (fiberEquiv fIn dims 0).symm (p1 0).1 ⟨3, h3⟩ := by
      by_contra h; exact hm0_nz (by dsimp only [mat]; rw [dif_pos rfl, if_neg h])
    have hc1 :
        ((finProdFinEquiv (m := dims 1) (n := R)).symm (finCongr (by simp [dimsOut])
            ((fiberEquiv fOut (dimsOut dims R) 1).symm (idxOut 1) ⟨1, rfl⟩))).1 =
          (fiberEquiv fIn dims 1).symm (p1 1).1 ⟨1, rfl⟩ ∧
        ((finProdFinEquiv (m := dims 1) (n := R)).symm (finCongr (by simp [dimsOut])
            ((fiberEquiv fOut (dimsOut dims R) 1).symm (idxOut 1) ⟨1, rfl⟩))).2 =
          finCongr (by simp [dE2]) (p2 1).2 ∧
        ∀ h3 : x₂ = 1,
          (finCongr (by simp [dimsOut])
            ((fiberEquiv fOut (dimsOut dims R) 1).symm (idxOut 1) ⟨3, h3⟩) : Fin (dims 3)) =
          (fiberEquiv fIn dims 1).symm (p1 1).1 ⟨3, h3⟩ := by
      by_contra h
      exact hm1_nz (by dsimp only [mat]; rw [dif_neg (by decide), dif_pos rfl, if_neg h])
    have hc3 : ∀ h3 : x₂ = 3,
        (finCongr (by simp [dimsOut])
          ((fiberEquiv fOut (dimsOut dims R) 3).symm (idxOut 3) ⟨3, h3⟩) : Fin (dims 3)) =
        (fiberEquiv fIn dims 3).symm (p1 3).1 ⟨3, h3⟩ := by
      by_contra h
      exact hm3_nz (by
        dsimp only [mat]
        rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), if_neg h])
    let p : Fin (dims 2) := (fiberEquiv fIn dims 0).symm (p1 0).1 ⟨2, rfl⟩
    let γ : Fin R' := finCongr (by simp [dE1]) (p1 0).2
    apply hnot
    refine Finset.mem_image.mpr ⟨(p, γ), Finset.mem_univ _, ?_⟩
    funext s
    apply finProdFinEquiv.symm.injective
    dsimp only [mkIn]; rw [Equiv.symm_apply_apply]
    change (_, _) = p2 s
    ext
    · apply congrArg Fin.val
      apply finProdFinEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      change (_, _) = p1 s
      ext
      · apply congrArg Fin.val
        apply (fiberEquiv fIn dims s).symm.injective
        funext ⟨u, hu⟩
        simp only [relabelIdxEquiv_apply, Equiv.symm_apply_apply]
        fin_cases s
        · fin_cases u
          · exact hc0.1
          · simp [fIn, place] at hu
          · rfl
          · have hx2 : x₂ = 0 := by simpa [fIn, place] using hu
            change upd2 (projBase baseOut) p 3 = (fiberEquiv fIn dims 0).symm (p1 0).1 ⟨3, hx2⟩
            dsimp only [upd2, projBase, baseOut]
            rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq fOut (dimsOut dims R) idxOut 3 0 hx2]
            exact hc0.2 hx2
        · fin_cases u
          · simp [fIn, place] at hu
          · exact hc1.1
          · simp [fIn, place] at hu
          · have hx2 : x₂ = 1 := by simpa [fIn, place] using hu
            change upd2 (projBase baseOut) p 3 = (fiberEquiv fIn dims 1).symm (p1 1).1 ⟨3, hx2⟩
            dsimp only [upd2, projBase, baseOut]
            rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq fOut (dimsOut dims R) idxOut 3 1 hx2]
            exact hc1.2.2 hx2
        · exfalso; fin_cases u <;> simp [fIn, place, hx₂] at hu
        · have hu3 : u = 3 := by fin_cases u <;> simp [fIn, place] at hu ⊢
          subst hu3
          have hx2 : x₂ = 3 := by simpa [fIn, place] using hu
          dsimp only [upd2, projBase, baseOut]
          rw [dif_neg (by decide), dif_neg (by decide), fiberEquiv_symm_eq fOut (dimsOut dims R) idxOut 3 3 hx2]
          exact hc3 hx2
      · fin_cases s
        · rfl
        · change (0 : ℕ) = (p1 1).2.1
          have h2 : (p1 1).2.1 < 1 := (p1 1).2.2
          omega
        · exact he1
        · change (0 : ℕ) = (p1 3).2.1
          have h2 : (p1 3).2.1 < 1 := (p1 3).2.2
          omega
    · fin_cases s
      · change (0 : ℕ) = (p2 0).2.1
        have h2 : (p2 0).2.1 < 1 := (p2 0).2.2
        omega
      · exact congrArg Fin.val hc1.2.1
      · have hβ1 : (projAux1 baseOut).1 = (p2 1).2.1 := congrArg Fin.val hc1.2.1
        exact hβ1.trans he2.symm
      · change (0 : ℕ) = (p2 3).2.1
        have h2 : (p2 3).2.1 < 1 := (p2 3).2.2
        omega
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkIn)) (fun x _ h => hout x h),
    Finset.sum_image (fun a _ b _ h => hmk_inj h)]
  change applyMat4 M c baseOut = _
  dsimp only [applyMat4, M]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ => (hval (p, γ)).symm

/-- Swap map `0 ↔ 1` on `Fin 4`. -/
private def swap01 : Fin 4 → Fin 4 := ![1, 0, 2, 3]

private lemma swap01_invol (s : Fin 4) : swap01 (swap01 s) = s := by
  fin_cases s <;> rfl

/-- Swap map `2 ↔ 3` on `Fin 4`. -/
private def swap23 : Fin 4 → Fin 4 := ![0, 1, 3, 2]

private lemma swap23_invol (s : Fin 4) : swap23 (swap23 s) = s := by
  fin_cases s <;> rfl

/-- Relabel `eval4` along an involution `σ : Fin 4 → Fin 4` (`σ ∘ σ = id`). -/
private lemma eval4_pullback_price {K : Type} [Field K]
    (P : Price K 4 (by decide)) (σ : Fin 4 → Fin 4) :
    ∃ P' : Price K 4 (by decide),
      P'.scale ≤ P.scale ∧
      (∀ i j : Fin 4, P'.dist i j = P.dist (σ i) (σ j)) ∧
      (∀ (dims : Fin 4 → ℕ) (c : (∀ s : Fin 4, Fin (dims s)) → K) (x₁ x₂ : Fin 4),
        (coordTensor K dims c).t ≠ 0 →
        eval4 P' dims c x₁ x₂ = P.eval (relabelObj K (σ ∘ place x₁ x₂) (coordTensor K dims c))) := by
  obtain ⟨P', hscale, heval⟩ := price_basics.2.2.2.1 K (by decide) (by decide) σ P
  refine ⟨P', hscale, ?_, ?_⟩
  · intro i j
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h1 := (price_basics.2.2.1 K (by decide) P').2.2.2.2.2 i j 2 (by decide)
    rw [heval _ (edgeObj_t_ne_zero i j (by decide)),
      relabelObj_edgeObj_eval (by decide) P σ i j (by decide)] at h1
    exact mul_right_cancel₀ (ne_of_gt hlog2) h1.symm
  · intro dims c x₁ x₂ hne
    unfold eval4
    rw [heval _ ((relabelObj_ne_zero_iff _ _ _).mpr hne)]
    exact price_eval_of_iso P (relabelObj_comp_iso σ (place x₁ x₂) dims c)
      ((iso_ne_zero_iff (relabelObj_comp_iso σ (place x₁ x₂) dims c)).mpr
        ((relabelObj_ne_zero_iff (σ ∘ place x₁ x₂) dims c).mpr hne))

/-- Permuting the 4 modes of a `coordTensor` along an involution `σ` preserves `relabelObj`. -/
private lemma relabelObj_perm_iso {K : Type} [Field K]
    (f : Fin 4 → Fin 4) (σ : Fin 4 → Fin 4) (hσ : ∀ s, σ (σ s) = s)
    (dims : Fin 4 → ℕ) (c : (∀ s : Fin 4, Fin (dims s)) → K) :
    MME.TensorObj.Isomorphic
      (relabelObj K f (coordTensor K (fun s => dims (σ s))
        (fun idx => c (fun s => finCongr (by rw [hσ s]) (idx (σ s))))))
      (relabelObj K (f ∘ σ) (coordTensor K dims c)) := by
  have h1 := relabelObj_iso_relabelCoord f (fun s => dims (σ s))
    (fun idx => c (fun s => finCongr (by rw [hσ s]) (idx (σ s))))
  have h2 := (relabelObj_iso_relabelCoord (f ∘ σ) dims c).symm
  let fibEq (s' : Fin 4) :
      ((i : { i : Fin 4 // f i = s' }) → Fin (dims (σ i.1))) ≃
      ((j : { j : Fin 4 // (f ∘ σ) j = s' }) → Fin (dims j.1)) :=
    { toFun := fun t j => finCongr (by rw [hσ j.1]) (t ⟨σ j.1, j.2⟩)
      invFun := fun t i => t ⟨σ i.1, by simp [Function.comp_apply, hσ i.1, i.2]⟩
      left_inv := fun t => by
        funext ⟨i, hi⟩; apply Fin.ext
        have h := congrArg (fun x => (t x).1) (Subtype.ext (hσ i) :
          (⟨σ (σ i), by simp [hσ i, hi]⟩ : { x : Fin 4 // f x = s' }) = ⟨i, hi⟩)
        simpa using h
      right_inv := fun t => by
        funext ⟨j, hj⟩; apply Fin.ext
        have h := congrArg (fun x => (t x).1) (Subtype.ext (hσ j) :
          (⟨σ (σ j), by change f (σ (σ (σ j))) = s'; rw [hσ j]; exact hj⟩ :
            { x : Fin 4 // (f ∘ σ) x = s' }) = ⟨j, hj⟩)
        simpa using h }
  let eqv : ∀ s' : Fin 4,
      Fin (relabelDims f (fun s => dims (σ s)) s') ≃ Fin (relabelDims (f ∘ σ) dims s') :=
    fun s' => (fiberEquiv f _ s').symm.trans ((fibEq s').trans (fiberEquiv (f ∘ σ) dims s'))
  have hmid : MME.TensorObj.Isomorphic
      (relabelCoord K f (fun s => dims (σ s))
        (fun idx => c (fun s => finCongr (by rw [hσ s]) (idx (σ s)))))
      (relabelCoord K (f ∘ σ) dims c) := by
    have heqv := coordTensor_iso_of_equiv eqv
      ((fun idx : ∀ s, Fin (dims (σ s)) => c (fun s => finCongr (by rw [hσ s]) (idx (σ s)))) ∘
        (relabelIdxEquiv f _).symm)
    convert heqv using 2
    funext idx'
    simp only [Function.comp_apply]
    congr 1; funext s
    apply Fin.ext
    simp only [relabelIdxEquiv, Equiv.coe_fn_symm_mk, eqv, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.symm_apply_apply, fibEq, finCongr_apply, Fin.val_cast]
    exact congrArg (fun x => ((fiberEquiv (f ∘ σ) dims (f (σ s))).symm (idx' (f (σ s))) x).1)
      (Subtype.ext (hσ s).symm)
  exact MME.TensorObj.Isomorphic.trans h1 (MME.TensorObj.Isomorphic.trans hmid h2)

/-- Swap-`0 ↔ 1` symmetry for `eval4`: transforms `applyMat4 M c` into `applyMat4 M^T cSwap`. -/
private lemma eval4_swap01_bounds {K : Type} [Field K]
    (P : Price K 4 (by decide)) (dims : Fin 4 → ℕ)
    (c : (∀ s : Fin 4, Fin (dims s)) → K)
    {R : ℕ} (hR : 0 < R)
    (M : Fin (dims 2) → Fin (dims 2) → Fin R → Fin R → K) (x₂ : Fin 4)
    (hne : (coordTensor K (dimsOut dims R) (applyMat4 M c)).t ≠ 0) :
    eval4 P (dimsOut dims R) (applyMat4 M c) 1 x₂ ≤
      eval4 P dims c 1 x₂ + P.dist 0 1 * Real.log (R : ℝ) := by
  obtain ⟨P', _, hdist', heval'⟩ := eval4_pullback_price P swap01
  let dimsS : Fin 4 → ℕ := fun s => dims (swap01 s)
  let cS : (∀ s : Fin 4, Fin (dimsS s)) → K :=
    fun idx => c (fun s => finCongr (by dsimp only [dimsS]; rw [swap01_invol s]) (idx (swap01 s)))
  have hdims2 : dimsS 2 = dims 2 := rfl
  let MS : Fin (dimsS 2) → Fin (dimsS 2) → Fin R → Fin R → K := fun p r β α => M p r α β
  -- Relate `dimsOut dimsS R` to `(dimsOut dims R) ∘ swap01`.
  have hd_eq : ∀ s : Fin 4, dimsOut dimsS R s = dimsOut dims R (swap01 s) := by
    intro s; fin_cases s <;> rfl
  have hcomp1 : swap01 ∘ place 0 (swap01 x₂) = place 1 x₂ ∘ swap01 := by
    funext s; fin_cases s <;> first | rfl | exact swap01_invol x₂
  -- Show `relabelObj (place 0 (swap01 x₂)) (applyMat4 MS cS)` is isomorphic to
  -- `relabelObj (place 0 (swap01 x₂) ∘ swap01) (applyMat4 M c)`!
  have hiso_out : MME.TensorObj.Isomorphic
      (coordTensor K (dimsOut dimsS R) (applyMat4 MS cS))
      (coordTensor K (fun s => dimsOut dims R (swap01 s))
        (fun idx => applyMat4 M c (fun s => finCongr (by rw [swap01_invol s]) (idx (swap01 s))))) := by
    have he := coordTensor_iso_of_equiv (fun s => finCongr (hd_eq s)) (applyMat4 MS cS)
    convert he using 2
    funext idx
    dsimp only [applyMat4, MS]
    refine Finset.sum_congr rfl fun p _ => ?_
    have haux0 : projAux0 (fun s => (finCongr (hd_eq s)).symm (idx s)) =
        projAux1 (fun s => finCongr (by rw [swap01_invol s]) (idx (swap01 s))) := by
      apply Fin.ext; rfl
    have haux1 : projAux1 (fun s => (finCongr (hd_eq s)).symm (idx s)) =
        projAux0 (fun s => finCongr (by rw [swap01_invol s]) (idx (swap01 s))) := by
      apply Fin.ext; rfl
    have hbase2 : (projBase (dims := dimsS) (R := R) (fun s => (finCongr (hd_eq s)).symm (idx s)) 2 : Fin (dims 2)) =
        projBase (dims := dims) (R := R) (fun s => finCongr (by rw [swap01_invol s]) (idx (swap01 s))) 2 := by
      apply Fin.ext; rfl
    have hc_eq : cS (upd2 (projBase (dims := dimsS) (R := R) (fun s => (finCongr (hd_eq s)).symm (idx s))) p) =
        c (upd2 (projBase (dims := dims) (R := R) (fun s => finCongr (by rw [swap01_invol s]) (idx (swap01 s)))) p) := by
      dsimp only [cS]; congr 1; funext s
      fin_cases s <;> apply Fin.ext <;> rfl
    rw [haux0, haux1, hbase2, hc_eq]
  have hneS : (coordTensor K (dimsOut dimsS R) (applyMat4 MS cS)).t ≠ 0 := by
    rw [iso_ne_zero_iff hiso_out, coordTensor_t_ne_zero_iff]
    rw [coordTensor_t_ne_zero_iff] at hne
    obtain ⟨idx, hidx⟩ := hne
    refine ⟨fun s => idx (swap01 s), ?_⟩
    convert hidx using 1
    congr 1; funext s; fin_cases s <;> rfl
  have hc_ne : (coordTensor K dims c).t ≠ 0 := by
    rw [coordTensor_t_ne_zero_iff] at hne ⊢
    obtain ⟨idx, hidx⟩ := hne
    by_contra hall; push Not at hall
    apply hidx; dsimp [applyMat4]
    exact Finset.sum_eq_zero fun p _ => by rw [hall _, mul_zero]
  have hcS_ne : (coordTensor K dimsS cS).t ≠ 0 := by
    rw [coordTensor_t_ne_zero_iff] at hc_ne ⊢
    obtain ⟨idx, hidx⟩ := hc_ne
    refine ⟨fun s => idx (swap01 s), ?_⟩
    dsimp only [cS]
    convert hidx using 1
    congr 1; funext s; fin_cases s <;> rfl
  have hbound := eval4_self_zero_bound P' dimsS cS hR MS (swap01 x₂) hneS
  rw [hdist' 0 1, show swap01 0 = 1 from rfl, show swap01 1 = 0 from rfl,
    (price_basics.2.2.1 K (by decide) P).2.2.1 1 0] at hbound
  rw [heval' _ _ _ _ hneS, heval' _ _ _ _ hcS_ne, hcomp1] at hbound
  have heqL : P.eval (relabelObj K (place 1 x₂ ∘ swap01)
      (coordTensor K (dimsOut dimsS R) (applyMat4 MS cS))) =
      eval4 P (dimsOut dims R) (applyMat4 M c) 1 x₂ := by
    have hi := MME.TensorObj.Isomorphic.trans (relabelObj_iso_of_iso (place 1 x₂ ∘ swap01) hiso_out)
      (relabelObj_perm_iso (place 1 x₂ ∘ swap01) swap01 swap01_invol (dimsOut dims R) (applyMat4 M c))
    have hff : (place 1 x₂ ∘ swap01) ∘ swap01 = place 1 x₂ := by
      funext s; simp [Function.comp_apply, swap01_invol]
    rw [hff] at hi
    exact price_eval_of_iso P hi ((relabelObj_ne_zero_iff _ _ _).mpr hneS)
  have heqR : P.eval (relabelObj K (place 1 x₂ ∘ swap01) (coordTensor K dimsS cS)) =
      eval4 P dims c 1 x₂ := by
    have hi := relabelObj_perm_iso (place 1 x₂ ∘ swap01) swap01 swap01_invol dims c
    have hff : (place 1 x₂ ∘ swap01) ∘ swap01 = place 1 x₂ := by
      funext s; simp [Function.comp_apply, swap01_invol]
    rw [hff] at hi
    exact price_eval_of_iso P hi ((relabelObj_ne_zero_iff _ _ _).mpr hcS_ne)
  linarith

/-- Swap-`0 ↔ 1` version of `eval4_factored_one_bound` (for `P_2` at `x₁ = 0`). -/
private lemma eval4_factored_zero_bound {K : Type} [Field K]
    (P : Price K 4 (by decide)) (dims : Fin 4 → ℕ)
    (c : (∀ s : Fin 4, Fin (dims s)) → K)
    {R R' : ℕ} (hR' : 0 < R')
    (U : Fin (dims 2) → Fin R → Fin R' → K)
    (V : Fin (dims 2) → Fin R' → Fin R → K) (x₂ : Fin 4)
    (hne : (coordTensor K (dimsOut dims R)
      (applyMat4 (fun p r β α => ∑ γ : Fin R', U p β γ * V r γ α) c)).t ≠ 0) :
    eval4 P (dimsOut dims R)
        (applyMat4 (fun p r β α => ∑ γ : Fin R', U p β γ * V r γ α) c) 0 x₂ ≤
      eval4 P dims c 1 x₂ + P.dist 0 1 * Real.log (R' : ℝ) := by
  obtain ⟨P', _, hdist', heval'⟩ := eval4_pullback_price P swap01
  let dimsS : Fin 4 → ℕ := fun s => dims (swap01 s)
  let cS : (∀ s : Fin 4, Fin (dimsS s)) → K :=
    fun idx => c (fun s => finCongr (by dsimp only [dimsS]; rw [swap01_invol s]) (idx (swap01 s)))
  let US : Fin (dimsS 2) → Fin R' → Fin R → K := fun p γ β => U p β γ
  let VS : Fin (dimsS 2) → Fin R → Fin R' → K := fun r α γ => V r γ α
  let M : Fin (dims 2) → Fin (dims 2) → Fin R → Fin R → K :=
    fun p r β α => ∑ γ : Fin R', U p β γ * V r γ α
  let MS : Fin (dimsS 2) → Fin (dimsS 2) → Fin R → Fin R → K :=
    fun p r α β => ∑ γ : Fin R', VS r α γ * US p γ β
  have hd_eq : ∀ s : Fin 4, dimsOut dimsS R s = dimsOut dims R (swap01 s) := by
    intro s; fin_cases s <;> rfl
  have hcomp0 : swap01 ∘ place 1 (swap01 x₂) = place 0 x₂ ∘ swap01 := by
    funext s; fin_cases s <;> first | rfl | exact swap01_invol x₂
  have hcomp1 : swap01 ∘ place 0 (swap01 x₂) = place 1 x₂ ∘ swap01 := by
    funext s; fin_cases s <;> first | rfl | exact swap01_invol x₂
  have hiso_out : MME.TensorObj.Isomorphic
      (coordTensor K (dimsOut dimsS R) (applyMat4 MS cS))
      (coordTensor K (fun s => dimsOut dims R (swap01 s))
        (fun idx => applyMat4 M c (fun s => finCongr (by rw [swap01_invol s]) (idx (swap01 s))))) := by
    have he := coordTensor_iso_of_equiv (fun s => finCongr (hd_eq s)) (applyMat4 MS cS)
    convert he using 2
    funext idx
    dsimp only [applyMat4, MS, M, US, VS]
    refine Finset.sum_congr rfl fun p _ => ?_
    have haux0 : projAux0 (fun s => (finCongr (hd_eq s)).symm (idx s)) =
        projAux1 (fun s => finCongr (by rw [swap01_invol s]) (idx (swap01 s))) := by
      apply Fin.ext; rfl
    have haux1 : projAux1 (fun s => (finCongr (hd_eq s)).symm (idx s)) =
        projAux0 (fun s => finCongr (by rw [swap01_invol s]) (idx (swap01 s))) := by
      apply Fin.ext; rfl
    have hbase2 : (projBase (dims := dimsS) (R := R) (fun s => (finCongr (hd_eq s)).symm (idx s)) 2 : Fin (dims 2)) =
        projBase (dims := dims) (R := R) (fun s => finCongr (by rw [swap01_invol s]) (idx (swap01 s))) 2 := by
      apply Fin.ext; rfl
    have hc_eq : cS (upd2 (projBase (dims := dimsS) (R := R) (fun s => (finCongr (hd_eq s)).symm (idx s))) p) =
        c (upd2 (projBase (dims := dims) (R := R) (fun s => finCongr (by rw [swap01_invol s]) (idx (swap01 s)))) p) := by
      dsimp only [cS]; congr 1; funext s
      fin_cases s <;> apply Fin.ext <;> rfl
    rw [haux0, haux1, hbase2, hc_eq]
    congr 1; refine Finset.sum_congr rfl fun γ _ => mul_comm _ _
  have hneS : (coordTensor K (dimsOut dimsS R) (applyMat4 MS cS)).t ≠ 0 := by
    rw [iso_ne_zero_iff hiso_out, coordTensor_t_ne_zero_iff]
    rw [coordTensor_t_ne_zero_iff] at hne
    obtain ⟨idx, hidx⟩ := hne
    refine ⟨fun s => idx (swap01 s), ?_⟩
    convert hidx using 1; congr 1; funext s; fin_cases s <;> rfl
  have hc_ne : (coordTensor K dims c).t ≠ 0 := by
    rw [coordTensor_t_ne_zero_iff] at hne ⊢
    obtain ⟨idx, hidx⟩ := hne
    by_contra hall; push Not at hall
    apply hidx; dsimp [applyMat4]
    exact Finset.sum_eq_zero fun p _ => by rw [hall _, mul_zero]
  have hcS_ne : (coordTensor K dimsS cS).t ≠ 0 := by
    rw [coordTensor_t_ne_zero_iff] at hc_ne ⊢
    obtain ⟨idx, hidx⟩ := hc_ne
    refine ⟨fun s => idx (swap01 s), ?_⟩
    dsimp only [cS]; convert hidx using 1; congr 1; funext s; fin_cases s <;> rfl
  have hbound := eval4_factored_one_bound P' dimsS cS hR' US VS (swap01 x₂) hneS
  rw [hdist' 0 1, show swap01 0 = 1 from rfl, show swap01 1 = 0 from rfl,
    (price_basics.2.2.1 K (by decide) P).2.2.1 1 0] at hbound
  rw [heval' _ _ _ _ hneS, heval' _ _ _ _ hcS_ne, hcomp0, hcomp1] at hbound
  have heqL : P.eval (relabelObj K (place 0 x₂ ∘ swap01)
      (coordTensor K (dimsOut dimsS R) (applyMat4 MS cS))) =
      eval4 P (dimsOut dims R) (applyMat4 M c) 0 x₂ := by
    have hi := MME.TensorObj.Isomorphic.trans (relabelObj_iso_of_iso (place 0 x₂ ∘ swap01) hiso_out)
      (relabelObj_perm_iso (place 0 x₂ ∘ swap01) swap01 swap01_invol (dimsOut dims R) (applyMat4 M c))
    have hff : (place 0 x₂ ∘ swap01) ∘ swap01 = place 0 x₂ := by
      funext s; simp [Function.comp_apply, swap01_invol]
    rw [hff] at hi
    exact price_eval_of_iso P hi ((relabelObj_ne_zero_iff _ _ _).mpr hneS)
  have heqR : P.eval (relabelObj K (place 1 x₂ ∘ swap01) (coordTensor K dimsS cS)) =
      eval4 P dims c 1 x₂ := by
    have hi := relabelObj_perm_iso (place 1 x₂ ∘ swap01) swap01 swap01_invol dims c
    have hff : (place 1 x₂ ∘ swap01) ∘ swap01 = place 1 x₂ := by
      funext s; simp [Function.comp_apply, swap01_invol]
    rw [hff] at hi
    exact price_eval_of_iso P hi ((relabelObj_ne_zero_iff _ _ _).mpr hcS_ne)
  linarith

/-- Swap-`0 ↔ 1` version of `eval4_factored_two_bound` (for `P_2` at `x₁ = 2`, `x₂ ≠ 2`). -/
private lemma eval4_factored_two_right_bound {K : Type} [Field K]
    (P : Price K 4 (by decide)) (dims : Fin 4 → ℕ)
    (c : (∀ s : Fin 4, Fin (dims s)) → K)
    {R R' : ℕ} (hR : 0 < R) (hR' : 0 < R')
    (U : Fin (dims 2) → Fin R → Fin R' → K)
    (V : Fin (dims 2) → Fin R' → Fin R → K) (x₂ : Fin 4) (hx₂ : x₂ ≠ 2)
    (hne : (coordTensor K (dimsOut dims R)
      (applyMat4 (fun p r β α => ∑ γ : Fin R', U p β γ * V r γ α) c)).t ≠ 0) :
    eval4 P (dimsOut dims R)
        (applyMat4 (fun p r β α => ∑ γ : Fin R', U p β γ * V r γ α) c) 2 x₂ ≤
      eval4 P dims c 1 x₂ + P.dist 0 2 * Real.log (R : ℝ) + P.dist 2 1 * Real.log (R' : ℝ) := by
  obtain ⟨P', _, hdist', heval'⟩ := eval4_pullback_price P swap01
  let dimsS : Fin 4 → ℕ := fun s => dims (swap01 s)
  let cS : (∀ s : Fin 4, Fin (dimsS s)) → K :=
    fun idx => c (fun s => finCongr (by dsimp only [dimsS]; rw [swap01_invol s]) (idx (swap01 s)))
  let US : Fin (dimsS 2) → Fin R' → Fin R → K := fun p γ β => U p β γ
  let VS : Fin (dimsS 2) → Fin R → Fin R' → K := fun r α γ => V r γ α
  let M : Fin (dims 2) → Fin (dims 2) → Fin R → Fin R → K :=
    fun p r β α => ∑ γ : Fin R', U p β γ * V r γ α
  let MS : Fin (dimsS 2) → Fin (dimsS 2) → Fin R → Fin R → K :=
    fun p r α β => ∑ γ : Fin R', VS r α γ * US p γ β
  have hd_eq : ∀ s : Fin 4, dimsOut dimsS R s = dimsOut dims R (swap01 s) := by
    intro s; fin_cases s <;> rfl
  have hcomp2 : swap01 ∘ place 2 (swap01 x₂) = place 2 x₂ ∘ swap01 := by
    funext s; fin_cases s <;> first | rfl | exact swap01_invol x₂
  have hcomp1 : swap01 ∘ place 0 (swap01 x₂) = place 1 x₂ ∘ swap01 := by
    funext s; fin_cases s <;> first | rfl | exact swap01_invol x₂
  have hiso_out : MME.TensorObj.Isomorphic
      (coordTensor K (dimsOut dimsS R) (applyMat4 MS cS))
      (coordTensor K (fun s => dimsOut dims R (swap01 s))
        (fun idx => applyMat4 M c (fun s => finCongr (by rw [swap01_invol s]) (idx (swap01 s))))) := by
    have he := coordTensor_iso_of_equiv (fun s => finCongr (hd_eq s)) (applyMat4 MS cS)
    convert he using 2
    funext idx
    dsimp only [applyMat4, MS, M, US, VS]
    refine Finset.sum_congr rfl fun p _ => ?_
    have haux0 : projAux0 (fun s => (finCongr (hd_eq s)).symm (idx s)) =
        projAux1 (fun s => finCongr (by rw [swap01_invol s]) (idx (swap01 s))) := by
      apply Fin.ext; rfl
    have haux1 : projAux1 (fun s => (finCongr (hd_eq s)).symm (idx s)) =
        projAux0 (fun s => finCongr (by rw [swap01_invol s]) (idx (swap01 s))) := by
      apply Fin.ext; rfl
    have hbase2 : (projBase (dims := dimsS) (R := R) (fun s => (finCongr (hd_eq s)).symm (idx s)) 2 : Fin (dims 2)) =
        projBase (dims := dims) (R := R) (fun s => finCongr (by rw [swap01_invol s]) (idx (swap01 s))) 2 := by
      apply Fin.ext; rfl
    have hc_eq : cS (upd2 (projBase (dims := dimsS) (R := R) (fun s => (finCongr (hd_eq s)).symm (idx s))) p) =
        c (upd2 (projBase (dims := dims) (R := R) (fun s => finCongr (by rw [swap01_invol s]) (idx (swap01 s)))) p) := by
      dsimp only [cS]; congr 1; funext s
      fin_cases s <;> apply Fin.ext <;> rfl
    rw [haux0, haux1, hbase2, hc_eq]
    congr 1; refine Finset.sum_congr rfl fun γ _ => mul_comm _ _
  have hneS : (coordTensor K (dimsOut dimsS R) (applyMat4 MS cS)).t ≠ 0 := by
    rw [iso_ne_zero_iff hiso_out, coordTensor_t_ne_zero_iff]
    rw [coordTensor_t_ne_zero_iff] at hne
    obtain ⟨idx, hidx⟩ := hne
    refine ⟨fun s => idx (swap01 s), ?_⟩
    convert hidx using 1; congr 1; funext s; fin_cases s <;> rfl
  have hc_ne : (coordTensor K dims c).t ≠ 0 := by
    rw [coordTensor_t_ne_zero_iff] at hne ⊢
    obtain ⟨idx, hidx⟩ := hne
    by_contra hall; push Not at hall
    apply hidx; dsimp [applyMat4]
    exact Finset.sum_eq_zero fun p _ => by rw [hall _, mul_zero]
  have hcS_ne : (coordTensor K dimsS cS).t ≠ 0 := by
    rw [coordTensor_t_ne_zero_iff] at hc_ne ⊢
    obtain ⟨idx, hidx⟩ := hc_ne
    refine ⟨fun s => idx (swap01 s), ?_⟩
    dsimp only [cS]; convert hidx using 1; congr 1; funext s; fin_cases s <;> rfl
  have hx₂' : swap01 x₂ ≠ 2 := by fin_cases x₂ <;> simp [swap01] at hx₂ ⊢
  have hbound := eval4_factored_two_bound P' dimsS cS hR hR' US VS (swap01 x₂) hx₂' hneS
  rw [hdist' 0 2, hdist' 2 1, show swap01 0 = 1 from rfl, show swap01 1 = 0 from rfl,
    show swap01 2 = 2 from rfl, (price_basics.2.2.1 K (by decide) P).2.2.1 1 2,
    (price_basics.2.2.1 K (by decide) P).2.2.1 2 0] at hbound
  rw [heval' _ _ _ _ hneS, heval' _ _ _ _ hcS_ne, hcomp2, hcomp1] at hbound
  have heqL : P.eval (relabelObj K (place 2 x₂ ∘ swap01)
      (coordTensor K (dimsOut dimsS R) (applyMat4 MS cS))) =
      eval4 P (dimsOut dims R) (applyMat4 M c) 2 x₂ := by
    have hi := MME.TensorObj.Isomorphic.trans (relabelObj_iso_of_iso (place 2 x₂ ∘ swap01) hiso_out)
      (relabelObj_perm_iso (place 2 x₂ ∘ swap01) swap01 swap01_invol (dimsOut dims R) (applyMat4 M c))
    have hff : (place 2 x₂ ∘ swap01) ∘ swap01 = place 2 x₂ := by
      funext s; simp [Function.comp_apply, swap01_invol]
    rw [hff] at hi
    exact price_eval_of_iso P hi ((relabelObj_ne_zero_iff _ _ _).mpr hneS)
  have heqR : P.eval (relabelObj K (place 1 x₂ ∘ swap01) (coordTensor K dimsS cS)) =
      eval4 P dims c 1 x₂ := by
    have hi := relabelObj_perm_iso (place 1 x₂ ∘ swap01) swap01 swap01_invol dims c
    have hff : (place 1 x₂ ∘ swap01) ∘ swap01 = place 1 x₂ := by
      funext s; simp [Function.comp_apply, swap01_invol]
    rw [hff] at hi
    exact price_eval_of_iso P hi ((relabelObj_ne_zero_iff _ _ _).mpr hcS_ne)
  linarith

/-- Moving site `2` (dimension `q = dims 2 ≥ 1`) between sites `0` and `1` changes `eval4` by
at most `P.dist 0 1 * ln q`. -/
private lemma eval4_move_bound {K : Type} [Field K]
    (P : Price K 4 (by decide)) (dims : Fin 4 → ℕ)
    (c : (∀ s : Fin 4, Fin (dims s)) → K) (x₂ : Fin 4)
    (hne : (coordTensor K dims c).t ≠ 0) :
    |eval4 P dims c 1 x₂ - eval4 P dims c 0 x₂| ≤ P.dist 0 1 * Real.log (dims 2 : ℝ) := by
  have hqpos : 0 < dims 2 := by
    rw [coordTensor_t_ne_zero_iff] at hne
    obtain ⟨idx, _⟩ := hne; exact Nat.pos_of_ne_zero (Fin.pos (idx 2)).ne'
  let U : Fin (dims 2) → Fin (dims 2) → Fin 1 → K := fun p γ _ => if p = γ then 1 else 0
  let V : Fin (dims 2) → Fin 1 → Fin (dims 2) → K := fun r _ γ => if r = γ then 1 else 0
  let M : Fin (dims 2) → Fin (dims 2) → Fin 1 → Fin 1 → K :=
    fun p r β α => ∑ γ : Fin (dims 2), V r β γ * U p γ α
  have hM_id : ∀ p r β α, M p r β α = if p = r then 1 else 0 := by
    intro p r β α; dsimp only [M, U, V]
    rw [Finset.sum_eq_single p]
    · by_cases h : p = r
      · subst h; simp
      · rw [if_neg h, if_neg (Ne.symm h), zero_mul]
    · intro γ _ hγ; rw [if_neg (Ne.symm hγ), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hd_eq : ∀ s : Fin 4, dimsOut dims 1 s = dims s := by
    intro s; dsimp [dimsOut]; split_ifs <;> simp
  have hiso : MME.TensorObj.Isomorphic
      (coordTensor K (dimsOut dims 1) (applyMat4 M c))
      (coordTensor K dims c) := by
    have he := coordTensor_iso_of_equiv (fun s => finCongr (hd_eq s)) (applyMat4 M c)
    convert he using 2
    funext idx
    dsimp only [applyMat4]
    simp_rw [hM_id]
    rw [Finset.sum_eq_single (projBase (fun s => (finCongr (hd_eq s)).symm (idx s)) 2)]
    · rw [if_pos rfl, one_mul]
      congr 1; funext s
      fin_cases s <;> apply Fin.ext <;> simp [upd2, projBase, finProdFinEquiv]
    · intro p _ hp; rw [if_neg hp, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hne' : (coordTensor K (dimsOut dims 1) (applyMat4 M c)).t ≠ 0 :=
    (iso_ne_zero_iff hiso).mpr hne
  have heq : ∀ x₁ : Fin 4,
      eval4 P (dimsOut dims 1) (applyMat4 M c) x₁ x₂ = eval4 P dims c x₁ x₂ := fun x₁ =>
    price_eval_of_iso P (relabelObj_iso_of_iso (place x₁ x₂) hiso)
      ((relabelObj_ne_zero_iff _ _ _).mpr hne')
  have h1 := eval4_factored_one_bound P dims c hqpos U V x₂ hne'
  rw [heq 1] at h1
  have h2 := eval4_factored_zero_bound P dims c (R := 1) hqpos
    (fun p _ γ => if p = γ then 1 else 0)
    (fun r γ _ => if r = γ then 1 else 0) x₂
    (by
      have hMeq : (fun p r (_ _ : Fin 1) => ∑ γ : Fin (dims 2),
          (if p = γ then (1 : K) else 0) * (if r = γ then 1 else 0)) = M := by
        funext p r β α; dsimp only [M, U, V]; exact Finset.sum_congr rfl fun γ _ => mul_comm _ _
      rwa [hMeq])
  have heq0 : eval4 P (dimsOut dims 1)
      (applyMat4 (fun p r (_ _ : Fin 1) => ∑ γ : Fin (dims 2),
        (if p = γ then (1 : K) else 0) * (if r = γ then 1 else 0)) c) 0 x₂ =
      eval4 P dims c 0 x₂ := by
    have hMeq : (fun p r (_ _ : Fin 1) => ∑ γ : Fin (dims 2),
        (if p = γ then (1 : K) else 0) * (if r = γ then 1 else 0)) = M := by
      funext p r β α; dsimp only [M, U, V]; exact Finset.sum_congr rfl fun γ _ => mul_comm _ _
    rw [hMeq]; exact heq 0
  rw [heq0] at h2
  rw [abs_le]; constructor <;> linarith

/-- **One-step Clifford split** of `(coordTensor K dims c)^{⊗ n} ⊗ E_{0, 1}(R)` at cardinality
`k < dims 2 ^ n`, packaging the sum decomposition `P₁ + P₂` and all 8 price bounds. -/
private lemma clifford_split_step {K : Type} [Field K]
    (P : Price K 4 (by decide)) (dims : Fin 4 → ℕ)
    (c : (∀ s : Fin 4, Fin (dims s)) → K)
    {n k : ℕ} (_hn : 1 ≤ n) (hk : k < dims 2 ^ n)
    (hne : (coordTensor K dims c).t ≠ 0) :
    let Q := dims 2 ^ n
    let R := Q.choose k
    let Rpos := Q.choose (k + 1)
    let Rneg := Q.choose (k - 1)
    let dimsN : Fin 4 → ℕ := fun s => dims s ^ n
    let dims' : Fin 4 → ℕ := dimsOut dimsN R
    ∃ c₁ c₂ : (∀ s : Fin 4, Fin (dims' s)) → K,
      ((coordTensor K dims' c₁).t ≠ 0 ∨ (coordTensor K dims' c₂).t ≠ 0) ∧
      (∀ x₁ x₂ : Fin 4,
        (n : ℝ) * eval4 P dims c x₁ x₂ + P.dist 0 1 * Real.log (R : ℝ) ≤
          max (if (coordTensor K dims' c₁).t ≠ 0 then eval4 P dims' c₁ x₁ x₂ else -1)
              (if (coordTensor K dims' c₂).t ≠ 0 then eval4 P dims' c₂ x₁ x₂ else -1) +
            P.scale * Real.log 2) ∧
      (∀ x₂ : Fin 4, (coordTensor K dims' c₁).t ≠ 0 →
        eval4 P dims' c₁ 0 x₂ ≤ (n : ℝ) * eval4 P dims c 0 x₂ + P.dist 0 1 * Real.log (R : ℝ) ∧
        eval4 P dims' c₁ 1 x₂ ≤ (n : ℝ) * eval4 P dims c 1 x₂ + P.dist 0 1 * Real.log (R : ℝ) ∧
        eval4 P dims' c₁ 1 x₂ ≤ (n : ℝ) * eval4 P dims c 0 x₂ + P.dist 0 1 * Real.log (Rpos : ℝ) ∧
        (x₂ ≠ 2 → eval4 P dims' c₁ 2 x₂ ≤
          (n : ℝ) * eval4 P dims c 0 x₂ + P.dist 0 2 * Real.log (Rpos : ℝ) +
            P.dist 2 1 * Real.log (R : ℝ))) ∧
      (k = 0 → (coordTensor K dims' c₂).t = 0) ∧
      (∀ x₂ : Fin 4, 1 ≤ k → (coordTensor K dims' c₂).t ≠ 0 →
        eval4 P dims' c₂ 1 x₂ ≤ (n : ℝ) * eval4 P dims c 1 x₂ + P.dist 0 1 * Real.log (R : ℝ) ∧
        eval4 P dims' c₂ 0 x₂ ≤ (n : ℝ) * eval4 P dims c 0 x₂ + P.dist 0 1 * Real.log (R : ℝ) ∧
        eval4 P dims' c₂ 0 x₂ ≤ (n : ℝ) * eval4 P dims c 1 x₂ + P.dist 0 1 * Real.log (Rneg : ℝ) ∧
        (x₂ ≠ 2 → eval4 P dims' c₂ 2 x₂ ≤
          (n : ℝ) * eval4 P dims c 1 x₂ + P.dist 0 2 * Real.log (R : ℝ) +
            P.dist 2 1 * Real.log (Rneg : ℝ))) := by
  intro Q R Rpos Rneg dimsN dims'
  have hR : 0 < R := Nat.choose_pos (le_of_lt hk)
  have hRpos : 0 < Rpos := Nat.choose_pos (Nat.succ_le_of_lt hk)
  let cN : (∀ s : Fin 4, Fin (dimsN s)) → K :=
    fun idx => ∏ j : Fin n, c (fun s => (finPowEquiv (dims s) n).symm (idx s) j)
  have hpow_iso : MME.TensorObj.Isomorphic
      (kronPow (coordTensor K dims c) n) (coordTensor K dimsN cN) :=
    kronPow_iso_coord dims c n
  have hcN_ne : (coordTensor K dimsN cN).t ≠ 0 :=
    (iso_ne_zero_iff hpow_iso).mp (kronPow_t_ne_zero hne n)
  -- Compute `eval4 P dimsN cN x₁ x₂ = n * eval4 P dims c x₁ x₂` via `price_basics` part (2)!
  have hevalN : ∀ x₁ x₂ : Fin 4,
      eval4 P dimsN cN x₁ x₂ = (n : ℝ) * eval4 P dims c x₁ x₂ := by
    intro x₁ x₂
    obtain ⟨P', _, heval'⟩ := price_basics.2.2.2.1 K (by decide) (by decide) (place x₁ x₂) P
    have h1 : eval4 P dimsN cN x₁ x₂ = P'.eval (coordTensor K dimsN cN) :=
      (heval' _ hcN_ne).symm
    have h2 : eval4 P dims c x₁ x₂ = P'.eval (coordTensor K dims c) :=
      (heval' _ hne).symm
    rw [h1, h2, ← price_eval_of_iso P' hpow_iso (kronPow_t_ne_zero hne n)]
    exact (price_basics.1 K (by decide) P').2.2.2.2.1 _ n hne
  -- Bijections between `Fin R`, `Fin Rpos`, `Fin Rneg` and subsets of `Fin Q`.
  let eqk : Fin R ≃ { S : Finset (Fin Q) // S ∈ (Finset.univ : Finset (Fin Q)).powersetCard k } :=
    (Fintype.equivFinOfCardEq (by simp [R])).symm
  let eqpos : Fin Rpos ≃ { S : Finset (Fin Q) // S ∈ (Finset.univ : Finset (Fin Q)).powersetCard (k + 1) } :=
    (Fintype.equivFinOfCardEq (by simp [Rpos])).symm
  let eqneg : Fin Rneg ≃ { S : Finset (Fin Q) // S ∈ (Finset.univ : Finset (Fin Q)).powersetCard (k - 1) } :=
    (Fintype.equivFinOfCardEq (by simp [Rneg])).symm
  let U1 : Fin (dimsN 2) → Fin Rpos → Fin R → K := fun p γ α => cliffL K p (eqpos γ).1 (eqk α).1
  let V1 : Fin (dimsN 2) → Fin R → Fin Rpos → K := fun r β γ => cliffD K r (eqk β).1 (eqpos γ).1
  let M1 : Fin (dimsN 2) → Fin (dimsN 2) → Fin R → Fin R → K :=
    fun p r β α => ∑ γ : Fin Rpos, V1 r β γ * U1 p γ α
  let U2 : Fin (dimsN 2) → Fin R → Fin Rneg → K := fun p β γ => cliffL K p (eqk β).1 (eqneg γ).1
  let V2 : Fin (dimsN 2) → Fin Rneg → Fin R → K := fun r γ α => cliffD K r (eqneg γ).1 (eqk α).1
  let M2 : Fin (dimsN 2) → Fin (dimsN 2) → Fin R → Fin R → K :=
    fun p r β α => if k = 0 then 0 else ∑ γ : Fin Rneg, U2 p β γ * V2 r γ α
  let c₁ := applyMat4 M1 cN
  let c₂ := applyMat4 M2 cN
  let Msum : Fin (dimsN 2) → Fin (dimsN 2) → Fin R → Fin R → K :=
    fun p r β α => if p = r ∧ β = α then 1 else 0
  let cSum := applyMat4 Msum cN
  -- Pointwise Clifford sum identity `M1 + M2 = Msum`, hence `c₁ + c₂ = cSum`.
  have hMsum : ∀ p r β α, M1 p r β α + M2 p r β α = Msum p r β α := by
    intro p r β α
    dsimp only [M1, M2, U1, V1, U2, V2, Msum]
    have hS : (eqk α).1.card = k := (Finset.mem_powersetCard.mp (eqk α).2).2
    have h1 : (∑ γ : Fin Rpos, cliffD K r (eqk β).1 (eqpos γ).1 * cliffL K p (eqpos γ).1 (eqk α).1) =
        ∑ γ ∈ (Finset.univ : Finset (Fin Q)).powersetCard (k + 1),
          cliffD K r (eqk β).1 γ * cliffL K p γ (eqk α).1 := by
      rw [← Finset.sum_attach ((Finset.univ : Finset (Fin Q)).powersetCard (k + 1))]
      exact Fintype.sum_equiv eqpos _ _ (fun _ => rfl)
    have h2 : (if k = 0 then (0 : K) else
        ∑ γ : Fin Rneg, cliffL K p (eqk β).1 (eqneg γ).1 * cliffD K r (eqneg γ).1 (eqk α).1) =
        if k = 0 then 0 else
          ∑ γ ∈ (Finset.univ : Finset (Fin Q)).powersetCard (k - 1),
            cliffL K p (eqk β).1 γ * cliffD K r γ (eqk α).1 := by
      split_ifs with hk0
      · rfl
      · rw [← Finset.sum_attach ((Finset.univ : Finset (Fin Q)).powersetCard (k - 1))]
        exact Fintype.sum_equiv eqneg _ _ (fun _ => rfl)
    rw [h1, h2, cliff_anticomm p r (eqk α).1 (eqk β).1 hS]
    have heq_iff : (eqk β).1 = (eqk α).1 ↔ β = α := by
      constructor
      · intro h; exact eqk.injective (Subtype.ext h)
      · intro h; rw [h]
    simp only [heq_iff]
  have hcSum_eq : ∀ idx, c₁ idx + c₂ idx = cSum idx := by
    intro idx; dsimp only [c₁, c₂, cSum, applyMat4]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by rw [← add_mul, hMsum]
  let t₁ : PiTensorProduct K (finSpace K dims') := (coordTensor K dims' c₁).t
  let t₂ : PiTensorProduct K (finSpace K dims') := (coordTensor K dims' c₂).t
  let tSum : PiTensorProduct K (finSpace K dims') := (coordTensor K dims' cSum).t
  have ht_sum : t₁ + t₂ = tSum := by
    apply coordTensor_ext_t; intro idx
    rw [map_add, map_add]
    dsimp only [t₁, t₂, tSum]
    rw [tprod_basis_coord, tprod_basis_coord, tprod_basis_coord, hcSum_eq]
  -- `coordTensor K dims' cSum` is isomorphic to `kron (coordTensor K dimsN cN) (edgeObj K 4 0 1 R)`.
  have hSum_iso : MME.TensorObj.Isomorphic
      (coordTensor K dims' cSum)
      (MME.TensorObj.kron (coordTensor K dimsN cN) (edgeObj K 4 0 1 R)) := by
    rw [edgeObj_eq_coord (by decide : (0 : Fin 4) ≠ 1) R]
    refine MME.TensorObj.Isomorphic.trans ?_ (coordTensor_kron_iso _ _).symm
    let eqv : ∀ s : Fin 4, Fin (dims' s) ≃ Fin (dimsN s * if s = 0 ∨ s = 1 then R else 1) :=
      fun s => finCongr (by dsimp [dims', dimsOut]; split_ifs <;> simp)
    have he := coordTensor_iso_of_equiv eqv cSum
    convert he using 2
    funext idx
    dsimp only [cSum, applyMat4, Msum]
    rw [Finset.sum_eq_single (projBase (fun s => (eqv s).symm (idx s)) 2)]
    · have hα : (projAux0 (fun s => (eqv s).symm (idx s))).1 =
          ((finProdFinEquiv.symm (idx 0)).2).1 := by
        simp [projAux0, eqv, finProdFinEquiv]
      have hβ : (projAux1 (fun s => (eqv s).symm (idx s))).1 =
          ((finProdFinEquiv.symm (idx 1)).2).1 := by
        simp [projAux1, eqv, finProdFinEquiv]
      have hupd : upd2 (projBase (fun s => (eqv s).symm (idx s)))
          (projBase (fun s => (eqv s).symm (idx s)) 2) =
          fun s => (finProdFinEquiv.symm (idx s)).1 := by
        funext s; fin_cases s <;> apply Fin.ext <;> simp [upd2, projBase, eqv, finProdFinEquiv]
      rw [hupd]
      by_cases hab : ((finProdFinEquiv.symm (idx 0)).2).1 = ((finProdFinEquiv.symm (idx 1)).2).1
      · have hba : projAux1 (fun s => (eqv s).symm (idx s)) =
            projAux0 (fun s => (eqv s).symm (idx s)) := Fin.ext (hβ.trans (hab.symm.trans hα.symm))
        rw [if_pos hab, if_pos ⟨rfl, hba⟩, mul_one, one_mul]
      · have hba : projAux1 (fun s => (eqv s).symm (idx s)) ≠
            projAux0 (fun s => (eqv s).symm (idx s)) :=
          fun h => hab (hα.symm.trans ((congrArg Fin.val h).symm.trans hβ))
        rw [if_neg hab, if_neg (fun h => hba h.2), mul_zero, zero_mul]
    · intro p _ hp; rw [if_neg (fun h => hp h.1), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcSum_ne : (coordTensor K dims' cSum).t ≠ 0 :=
    (iso_ne_zero_iff hSum_iso).mpr (kron_t_ne_zero hcN_ne (edgeObj_t_ne_zero 0 1 hR))
  refine ⟨c₁, c₂, ?_, ?_, ?_, ?_, ?_⟩
  · -- At least one of `c₁, c₂` is nonzero since `c₁ + c₂ = cSum ≠ 0`.
    by_contra hall; push Not at hall
    have ht1 : t₁ = 0 := hall.1
    have ht2 : t₂ = 0 := hall.2
    rw [ht1, ht2, add_zero] at ht_sum
    exact hcSum_ne ht_sum.symm
  · -- Sum bound at any `(x₁, x₂)` using the relabeled price `P'` along `place x₁ x₂`.
    intro x₁ x₂
    obtain ⟨P', hscale', heval'⟩ := price_basics.2.2.2.1 K (by decide) (by decide) (place x₁ x₂) P
    have hsum_eval : P'.eval (coordTensor K dims' cSum) =
        (n : ℝ) * eval4 P dims c x₁ x₂ + P.dist 0 1 * Real.log (R : ℝ) := by
      rw [price_eval_of_iso P' hSum_iso hcSum_ne,
        (price_basics.1 K (by decide) P').2.2.2.1 _ _ hcN_ne (edgeObj_t_ne_zero 0 1 hR),
        heval' _ hcN_ne, heval' _ (edgeObj_t_ne_zero 0 1 hR),
        relabelObj_edgeObj_eval (by decide) P (place x₁ x₂) 0 1 hR]
      show eval4 P dimsN cN x₁ x₂ + P.dist 0 1 * Real.log (R : ℝ) = _
      rw [hevalN x₁ x₂]
    set B := max (if (coordTensor K dims' c₁).t ≠ 0 then eval4 P dims' c₁ x₁ x₂ else -1)
                 (if (coordTensor K dims' c₂).t ≠ 0 then eval4 P dims' c₂ x₁ x₂ else -1)
    have hsb := price_sum_two P' dims' t₁ t₂ B
      (by rw [ht_sum]; exact hcSum_ne)
      (fun h1 => by
        show P'.eval (coordTensor K dims' c₁) ≤ B
        rw [heval' _ h1]; exact le_trans (le_of_eq (if_pos h1).symm) (le_max_left _ _))
      (fun h2 => by
        show P'.eval (coordTensor K dims' c₂) ≤ B
        rw [heval' _ h2]; exact le_trans (le_of_eq (if_pos h2).symm) (le_max_right _ _))
    rw [ht_sum] at hsb
    change P'.eval (coordTensor K dims' cSum) ≤ B + P'.scale * Real.log 2 at hsb
    rw [hsum_eval] at hsb
    have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
    nlinarith
  · -- Bounds on `c₁`.
    intro x₂ hne1
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := eval4_self_zero_bound P dimsN cN hR M1 x₂ hne1
      rw [hevalN 0 x₂] at h; exact h
    · have h := eval4_swap01_bounds P dimsN cN hR M1 x₂ hne1
      rw [hevalN 1 x₂] at h; exact h
    · have h := eval4_factored_one_bound P dimsN cN hRpos U1 V1 x₂ hne1
      rw [hevalN 0 x₂] at h; exact h
    · intro hx₂
      have h := eval4_factored_two_bound P dimsN cN hR hRpos U1 V1 x₂ hx₂ hne1
      rw [hevalN 0 x₂] at h; exact h
  · -- If `k = 0`, `c₂ = 0`.
    intro hk0
    by_contra hnz
    change (coordTensor K dims' c₂).t ≠ 0 at hnz
    rw [coordTensor_t_ne_zero_iff] at hnz
    obtain ⟨idx, hidx⟩ := hnz
    apply hidx
    dsimp only [c₂, applyMat4, M2]
    exact Finset.sum_eq_zero fun p _ => by rw [if_pos hk0, zero_mul]
  · -- Bounds on `c₂` when `1 ≤ k`.
    intro x₂ hk1 hne2
    have hk0 : k ≠ 0 := by omega
    have hRneg : 0 < Rneg := Nat.choose_pos (by omega)
    have hM2_eq : M2 = fun p r β α => ∑ γ : Fin Rneg, U2 p β γ * V2 r γ α := by
      funext p r β α; dsimp only [M2]; rw [if_neg hk0]
    have hne2' : (coordTensor K (dimsOut dimsN R)
        (applyMat4 (fun p r β α => ∑ γ : Fin Rneg, U2 p β γ * V2 r γ α) cN)).t ≠ 0 := by
      rwa [← hM2_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := eval4_swap01_bounds P dimsN cN hR M2 x₂ hne2
      rw [hevalN 1 x₂] at h; exact h
    · have h := eval4_self_zero_bound P dimsN cN hR M2 x₂ hne2
      rw [hevalN 0 x₂] at h; exact h
    · have h := eval4_factored_zero_bound P dimsN cN hRneg U2 V2 x₂ hne2'
      rw [← hM2_eq, hevalN 1 x₂] at h; exact h
    · intro hx₂
      have h := eval4_factored_two_right_bound P dimsN cN hR hRneg U2 V2 x₂ hx₂ hne2'
      rw [← hM2_eq, hevalN 1 x₂] at h; exact h

/-- **Proposition 3.2, Step 1 (moving leg `2` along segment `[0, 1]`):**
If `d(0, 2) = t d(0, 1)` and `d(2, 1) = (1 - t) d(0, 1)` with `x₂ ≠ 2`, then
`eval4 P dims c 2 x₂ ≤ (1 - t) * eval4 P dims c 0 x₂ + t * eval4 P dims c 1 x₂`. -/
private lemma price_move_leg2 {K : Type} [Field K]
    (P : Price K 4 (by decide)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h02 : P.dist 0 2 = t * P.dist 0 1) (h21 : P.dist 2 1 = (1 - t) * P.dist 0 1)
    (dims : Fin 4 → ℕ) (c : (∀ s : Fin 4, Fin (dims s)) → K) (x₂ : Fin 4) (hx₂ : x₂ ≠ 2)
    (hne : (coordTensor K dims c).t ≠ 0) :
    eval4 P dims c 2 x₂ ≤ (1 - t) * eval4 P dims c 0 x₂ + t * eval4 P dims c 1 x₂ := by
  have hqpos : 0 < dims 2 := by
    rw [coordTensor_t_ne_zero_iff] at hne
    obtain ⟨idx, _⟩ := hne; exact Fin.pos (idx 2)
  have hd_nonneg : 0 ≤ P.dist 0 1 := (price_basics.2.2.1 K (by decide) P).2.1 0 1
  have hA_nonneg : 0 ≤ eval4 P dims c 0 x₂ :=
    (price_basics.1 K (by decide) P).2.1 _ ((relabelObj_ne_zero_iff _ _ _).mpr hne)
  have hB_nonneg : 0 ≤ eval4 P dims c 1 x₂ :=
    (price_basics.1 K (by decide) P).2.1 _ ((relabelObj_ne_zero_iff _ _ _).mpr hne)
  have hD_nonneg : 0 ≤ P.scale := (price_basics.1 K (by decide) P).1
  by_cases hdeg : dims 2 = 1 ∨ P.dist 0 1 = 0
  · -- Degenerate case `dims 2 = 1` or `P.dist 0 1 = 0`: `eval4 2 x₂ ≤ min(eval4 0 x₂, eval4 1 x₂)`.
    let U : Fin (dims 2) → Fin (dims 2) → Fin 1 → K := fun p γ _ => if p = γ then 1 else 0
    let V : Fin (dims 2) → Fin 1 → Fin (dims 2) → K := fun r _ γ => if r = γ then 1 else 0
    let M : Fin (dims 2) → Fin (dims 2) → Fin 1 → Fin 1 → K :=
      fun p r β α => ∑ γ : Fin (dims 2), V r β γ * U p γ α
    have hM_id : ∀ p r β α, M p r β α = if p = r then 1 else 0 := by
      intro p r β α; dsimp only [M, U, V]
      rw [Finset.sum_eq_single p]
      · by_cases h : p = r
        · subst h; simp
        · rw [if_neg h, if_neg (Ne.symm h), zero_mul]
      · intro γ _ hγ; rw [if_neg (Ne.symm hγ), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hd_eq : ∀ s : Fin 4, dimsOut dims 1 s = dims s := by
      intro s; dsimp [dimsOut]; split_ifs <;> simp
    have hiso : MME.TensorObj.Isomorphic
        (coordTensor K (dimsOut dims 1) (applyMat4 M c)) (coordTensor K dims c) := by
      have he := coordTensor_iso_of_equiv (fun s => finCongr (hd_eq s)) (applyMat4 M c)
      convert he using 2
      funext idx; dsimp only [applyMat4]; simp_rw [hM_id]
      rw [Finset.sum_eq_single (projBase (fun s => (finCongr (hd_eq s)).symm (idx s)) 2)]
      · rw [if_pos rfl, one_mul]; congr 1; funext s
        fin_cases s <;> apply Fin.ext <;> simp [upd2, projBase, finProdFinEquiv]
      · intro p _ hp; rw [if_neg hp, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hne' : (coordTensor K (dimsOut dims 1) (applyMat4 M c)).t ≠ 0 :=
      (iso_ne_zero_iff hiso).mpr hne
    have heq2 : eval4 P (dimsOut dims 1) (applyMat4 M c) 2 x₂ = eval4 P dims c 2 x₂ :=
      price_eval_of_iso P (relabelObj_iso_of_iso (place 2 x₂) hiso)
        ((relabelObj_ne_zero_iff _ _ _).mpr hne')
    have h1 := eval4_factored_two_bound P dims c (by decide : 0 < 1) hqpos U V x₂ hx₂ hne'
    have hMeq : (fun p r (_ _ : Fin 1) => ∑ γ : Fin (dims 2),
        (if p = γ then (1 : K) else 0) * (if r = γ then 1 else 0)) = M := by
      funext p r β α; dsimp only [M, U, V]; exact Finset.sum_congr rfl fun γ _ => mul_comm _ _
    have h2 := eval4_factored_two_right_bound P dims c (by decide : 0 < 1) hqpos
      (fun p _ γ => if p = γ then 1 else 0) (fun r γ _ => if r = γ then 1 else 0) x₂ hx₂
      (by rwa [hMeq])
    have heq2' : eval4 P (dimsOut dims 1)
        (applyMat4 (fun p r (_ _ : Fin 1) => ∑ γ : Fin (dims 2),
          (if p = γ then (1 : K) else 0) * (if r = γ then 1 else 0)) c) 2 x₂ =
        eval4 P dims c 2 x₂ := by
      rw [hMeq]; exact heq2
    rw [heq2] at h1; rw [heq2'] at h2
    simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero] at h1 h2
    have hzero : P.dist 0 2 * Real.log (dims 2 : ℝ) = 0 ∧ P.dist 2 1 * Real.log (dims 2 : ℝ) = 0 := by
      rcases hdeg with hq1 | hd0
      · simp [hq1]
      · simp [h02, h21, hd0]
    rw [hzero.1, add_zero] at h1
    rw [hzero.2, add_zero] at h2
    nlinarith
  · push Not at hdeg
    have hq2 : 2 ≤ dims 2 := by omega
    have hd_pos : 0 < P.dist 0 1 := lt_of_le_of_ne hd_nonneg (Ne.symm hdeg.2)
    set d := P.dist 0 1
    set A := eval4 P dims c 0 x₂
    set B := eval4 P dims c 1 x₂
    set C := eval4 P dims c 2 x₂
    -- Prove `n * (C - ((1 - t) * A + t * B)) ≤ (d + P.scale) * ln 2` for every `n ≥ 1`.
    have hstep : ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) * (C - ((1 - t) * A + t * B)) ≤ (d + P.scale) * Real.log 2 := by
      intro n hn
      let Q := dims 2 ^ n
      have hQ2 : 2 ≤ Q := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ dims 2 ^ 1 := Nat.pow_le_pow_left hq2 1
          _ ≤ dims 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      let target := (n : ℝ) * (B - A) / d
      have hmove := eval4_move_bound P dims c x₂ hne
      have hlogQ : Real.log (Q : ℝ) = (n : ℝ) * Real.log (dims 2 : ℝ) := by
        dsimp only [Q]; rw [Nat.cast_pow, Real.log_pow]
      have ht_abs : |target| ≤ Real.log (Q : ℝ) := by
        dsimp only [target]
        rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos hd_pos,
          div_le_iff₀ hd_pos, hlogQ]
        nlinarith
      obtain ⟨k, hk, hnear⟩ := exists_binomRho_near hQ2 target (neg_le_of_abs_le ht_abs)
        (le_of_abs_le ht_abs)
      obtain ⟨c₁, c₂, _, hsum, h1, hk0_c2, h2⟩ := clifford_split_step P dims c hn hk hne
      have hsum2 := hsum 2 x₂
      let R := Q.choose k
      let Rpos := Q.choose (k + 1)
      let Rneg := Q.choose (k - 1)
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hk)
      have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hk)
      have hlogR_nonneg : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg hR_ge1
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      set rhs := (n : ℝ) * ((1 - t) * A + t * B) + d * Real.log (R : ℝ) + d * Real.log 2
      have hrhs_nn : 0 ≤ rhs := by
        dsimp only [rhs]
        have hAB : 0 ≤ (1 - t) * A + t * B := by nlinarith
        have h1 : 0 ≤ (n : ℝ) * ((1 - t) * A + t * B) := mul_nonneg (Nat.cast_nonneg n) hAB
        have h2 : 0 ≤ d * Real.log (R : ℝ) := mul_nonneg (le_of_lt hd_pos) hlogR_nonneg
        have h3 : 0 ≤ d * Real.log 2 := mul_nonneg (le_of_lt hd_pos) (le_of_lt hlog2_pos)
        linarith
      have hbr1 : (if (coordTensor K (dimsOut (fun s => dims s ^ n) R) c₁).t ≠ 0 then
          eval4 P (dimsOut (fun s => dims s ^ n) R) c₁ 2 x₂ else -1) ≤ rhs := by
        split_ifs with hne1
        · have hb1 := (h1 x₂ hne1).2.2.2 hx₂
          have hrat := choose_ratio_log_pos hk
          rw [h02, h21] at hb1
          change eval4 P (dimsOut (fun s => dims s ^ n) R) c₁ 2 x₂ ≤
            (n : ℝ) * A + t * d * Real.log (Rpos : ℝ) + (1 - t) * d * Real.log (R : ℝ) at hb1
          have hrho_hi : binomRho Q k ≤ target + Real.log 2 := by
            linarith [(abs_le.mp hnear).2]
          have hd_target : d * target = (n : ℝ) * (B - A) := by
            dsimp only [target]; field_simp [ne_of_gt hd_pos]
          have htd : t * d * target = t * ((n : ℝ) * (B - A)) := by
            rw [mul_assoc, hd_target]
          have ht_d_nn : 0 ≤ t * d := mul_nonneg ht0 (le_of_lt hd_pos)
          have htd_rho : t * d * binomRho Q k ≤ t * d * (target + Real.log 2) :=
            mul_le_mul_of_nonneg_left hrho_hi ht_d_nn
          have htd_log : t * (d * Real.log 2) ≤ d * Real.log 2 := by
            nlinarith [mul_nonneg (le_of_lt hd_pos) (le_of_lt hlog2_pos)]
          have hcalc : (t * d) * Real.log (Rpos : ℝ) + ((1 - t) * d) * Real.log (R : ℝ) =
              d * Real.log (R : ℝ) + t * d * binomRho Q k := by
            have : Real.log (Rpos : ℝ) = Real.log (R : ℝ) + binomRho Q k := by linarith
            rw [this]; ring
          dsimp only [rhs]; linarith
        · linarith
      have hbr2 : (if (coordTensor K (dimsOut (fun s => dims s ^ n) R) c₂).t ≠ 0 then
          eval4 P (dimsOut (fun s => dims s ^ n) R) c₂ 2 x₂ else -1) ≤ rhs := by
        split_ifs with hne2
        · have hk1 : 1 ≤ k := by
            by_contra h; exact hne2 (hk0_c2 (by omega))
          have hb2 := (h2 x₂ hk1 hne2).2.2.2 hx₂
          have hrat := choose_ratio_log_neg hk1 hk
          rw [h02, h21] at hb2
          change eval4 P (dimsOut (fun s => dims s ^ n) R) c₂ 2 x₂ ≤
            (n : ℝ) * B + t * d * Real.log (R : ℝ) + (1 - t) * d * Real.log (Rneg : ℝ) at hb2
          have hrho_lo : target - Real.log 2 ≤ binomRho Q k := by
            linarith [(abs_le.mp hnear).1]
          have hd_target : d * target = (n : ℝ) * (B - A) := by
            dsimp only [target]; field_simp [ne_of_gt hd_pos]
          have h1mt_d_nn : 0 ≤ (1 - t) * d := mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt hd_pos)
          have htd : (1 - t) * d * target = (1 - t) * ((n : ℝ) * (B - A)) := by
            rw [mul_assoc, hd_target]
          have hcalc : (t * d) * Real.log (R : ℝ) + ((1 - t) * d) * Real.log (Rneg : ℝ) ≤
              d * Real.log (R : ℝ) - (1 - t) * d * binomRho Q k := by
            have hmul := mul_le_mul_of_nonneg_left hrat h1mt_d_nn
            linarith
          have h1mt_rho : (1 - t) * d * (target - Real.log 2) ≤ (1 - t) * d * binomRho Q k :=
            mul_le_mul_of_nonneg_left hrho_lo h1mt_d_nn
          have h1mt_log : (1 - t) * (d * Real.log 2) ≤ d * Real.log 2 := by
            nlinarith [mul_nonneg (le_of_lt hd_pos) (le_of_lt hlog2_pos)]
          dsimp only [rhs]; linarith
        · linarith
      have hmax : max _ _ ≤ rhs := max_le hbr1 hbr2
      dsimp only [rhs] at hmax
      linarith
    -- Send `n → ∞`.
    by_contra hlt
    push Not at hlt
    set δ := C - ((1 - t) * A + t * B)
    have hδ : 0 < δ := sub_pos.mpr hlt
    obtain ⟨N, hN⟩ := exists_nat_gt ((d + P.scale) * Real.log 2 / δ)
    let n := max N 1
    have hn1 : 1 ≤ n := le_max_right N 1
    have hstepN := hstep n hn1
    have hn_gt : (d + P.scale) * Real.log 2 / δ < (n : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
    have : (d + P.scale) * Real.log 2 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn_gt
    linarith

/-- Moving leg `3` along segment `[0, 1]` via `swap23` symmetry from `price_move_leg2`. -/
private lemma price_move_leg3 {K : Type} [Field K]
    (P : Price K 4 (by decide)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h03 : P.dist 0 3 = t * P.dist 0 1) (h31 : P.dist 3 1 = (1 - t) * P.dist 0 1)
    (dims : Fin 4 → ℕ) (c : (∀ s : Fin 4, Fin (dims s)) → K) (x₁ : Fin 4) (hx₁ : x₁ ≠ 3)
    (hne : (coordTensor K dims c).t ≠ 0) :
    eval4 P dims c x₁ 3 ≤ (1 - t) * eval4 P dims c x₁ 0 + t * eval4 P dims c x₁ 1 := by
  obtain ⟨P', _, hdist', heval'⟩ := eval4_pullback_price P swap23
  let dimsS : Fin 4 → ℕ := fun s => dims (swap23 s)
  let cS : (∀ s : Fin 4, Fin (dimsS s)) → K :=
    fun idx => c (fun s => finCongr (by dsimp only [dimsS]; rw [swap23_invol s]) (idx (swap23 s)))
  have hcS_ne : (coordTensor K dimsS cS).t ≠ 0 := by
    rw [coordTensor_t_ne_zero_iff] at hne ⊢
    obtain ⟨idx, hidx⟩ := hne
    refine ⟨fun s => idx (swap23 s), ?_⟩
    dsimp only [cS]; convert hidx using 1; congr 1; funext s; fin_cases s <;> rfl
  have h02' : P'.dist 0 2 = t * P'.dist 0 1 := by
    rw [hdist' 0 2, hdist' 0 1]; exact h03
  have h21' : P'.dist 2 1 = (1 - t) * P'.dist 0 1 := by
    rw [hdist' 2 1, hdist' 0 1]; exact h31
  have hx₁' : swap23 x₁ ≠ 2 := by fin_cases x₁ <;> simp [swap23] at hx₁ ⊢
  have hmv := price_move_leg2 P' t ht0 ht1 h02' h21' dimsS cS (swap23 x₁) hx₁' hcS_ne
  have heq : ∀ y : Fin 4, eval4 P' dimsS cS y (swap23 x₁) = eval4 P dims c x₁ (swap23 y) := by
    intro y
    rw [heval' dimsS cS y (swap23 x₁) hcS_ne]
    have hcomp : swap23 ∘ place y (swap23 x₁) = place x₁ (swap23 y) ∘ swap23 := by
      funext s; fin_cases s <;> first | rfl | exact swap23_invol x₁
    rw [hcomp]
    have hi := relabelObj_perm_iso (place x₁ (swap23 y) ∘ swap23) swap23 swap23_invol dims c
    have hff : (place x₁ (swap23 y) ∘ swap23) ∘ swap23 = place x₁ (swap23 y) := by
      funext s; simp [Function.comp_apply, swap23_invol]
    rw [hff] at hi
    exact price_eval_of_iso P hi ((relabelObj_ne_zero_iff _ _ _).mpr hcS_ne)
  rw [heq 2, heq 0, heq 1] at hmv
  exact hmv

/-- Elementary oscillation-halving inequality for `min` and `max`. -/
private lemma abs_min_sub_min_le {u v c δ : ℝ} (h : |c - (u + v) / 2| ≤ δ) :
    |min u c - min v c| ≤ (1 / 2) * |u - v| + δ := by
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  rcases le_total u v with huv | hvu
  · have hmn : min u c ≤ min v c := min_le_min_right c huv
    rw [abs_of_nonpos (sub_nonpos.mpr hmn), abs_of_nonpos (sub_nonpos.mpr huv)]
    rcases le_total u c with huc | hcu
    · rw [min_eq_left huc]; have := min_le_right v c; linarith
    · rw [min_eq_right hcu, min_eq_right (le_trans hcu huv)]; linarith
  · have hmn : min v c ≤ min u c := min_le_min_right c hvu
    rw [abs_of_nonneg (sub_nonneg.mpr hmn), abs_of_nonneg (sub_nonneg.mpr hvu)]
    rcases le_total v c with hvc | hcv
    · rw [min_eq_left hvc]; have := min_le_right u c; linarith
    · rw [min_eq_right hcv, min_eq_right (le_trans hcv hvu)]; linarith

private lemma abs_max_sub_max_le {u v c δ : ℝ} (h : |c - (u + v) / 2| ≤ δ) :
    |max u c - max v c| ≤ (1 / 2) * |u - v| + δ := by
  have h' : |(-c) - ((-u) + (-v)) / 2| ≤ δ := by
    have : -c - (-u + -v) / 2 = -(c - (u + v) / 2) := by ring
    rw [this, abs_neg]; exact h
  have hmn := abs_min_sub_min_le h'
  have h1 : max u c - max v c = -(min (-u) (-c) - min (-v) (-c)) := by
    rw [min_neg_neg, min_neg_neg]; ring
  have h2 : -u - -v = -(u - v) := by ring
  rw [h1, abs_neg]; rw [h2, abs_neg] at hmn; exact hmn

/-- Pure real-arithmetic step combining the recursive bound with oscillation halving. -/
private lemma price_seg_unique_combine_arith
    {val osc' osc d D M n : ℝ} {dp : ℕ}
    (_hd : 0 < d) (hD : 0 ≤ D) (hM : 0 < M) (hn2 : 2 ≤ n)
    (_hlog2 : 0 < Real.log 2)
    (hih : val ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ dp * osc' +
      2 * (1 - (1 / 2 : ℝ) ^ dp) * (d * Real.log 2 / n)) + 2 * D * Real.log 2 / ((n * M) * n))
    (hosc : osc' ≤ (1 / 2 : ℝ) * osc + d * Real.log 2 / n) :
    val ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (dp + 1) * osc +
      2 * (1 - (1 / 2 : ℝ) ^ (dp + 1)) * (d * Real.log 2 / n)) +
      2 * D * Real.log 2 / (M * n) - D * Real.log 2 / (M * n) := by
  have hn_pos : 0 < n := by linarith
  have hD_step : 2 * D * Real.log 2 / ((n * M) * n) ≤ D * Real.log 2 / (M * n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 ≤ D * Real.log 2 * (M * n) := by positivity
    nlinarith
  have hpow_step : (1 / 2 : ℝ) ^ (dp + 1) = (1 / 2 : ℝ) ^ dp * (1 / 2 : ℝ) := pow_succ _ dp
  have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ dp := by positivity
  have hmul : (1 / 2 : ℝ) ^ dp * osc' ≤ (1 / 2 : ℝ) ^ dp * ((1 / 2 : ℝ) * osc + d * Real.log 2 / n) :=
    mul_le_mul_of_nonneg_left hosc hpow_nn
  have hident : (1 / 2 : ℝ) ^ dp * ((1 / 2 : ℝ) * osc + d * Real.log 2 / n) +
      2 * (1 - (1 / 2 : ℝ) ^ dp) * (d * Real.log 2 / n) =
      (1 / 2 : ℝ) ^ (dp + 1) * osc +
      2 * (1 - (1 / 2 : ℝ) ^ (dp + 1)) * (d * Real.log 2 / n) := by
    rw [hpow_step]; ring
  have hsub : 2 * D * Real.log 2 / (M * n) - D * Real.log 2 / (M * n) = D * Real.log 2 / (M * n) := by ring
  linarith

/-- Base case (`depth = 0`) of `price_seg_unique_ind`. -/
private lemma price_seg_unique_base {K : Type} [Field K]
    (P : Price K 4 (by decide)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h02 : P.dist 0 2 = t * P.dist 0 1) (h21 : P.dist 2 1 = (1 - t) * P.dist 0 1)
    (h03 : P.dist 0 3 = t * P.dist 0 1) (h31 : P.dist 3 1 = (1 - t) * P.dist 0 1)
    {n : ℕ} (hn2 : 2 ≤ n)
    (dims : Fin 4 → ℕ) (c : (∀ s : Fin 4, Fin (dims s)) → K) (M : ℕ) (W : ℝ)
    (N : Bool → Bool → ℝ)
    (hM1 : 1 ≤ M) (hne : (coordTensor K dims c).t ≠ 0)
    (h00 : N false false ≤ 0) (h11 : N true true ≤ 0)
    (hbd : ∀ b₁ b₂ : Bool,
      eval4 P dims c (if b₁ then 1 else 0) (if b₂ then 1 else 0) - W ≤ (M : ℝ) * N b₁ b₂) :
    (eval4 P dims c 2 3 - W) / (M : ℝ) ≤
      (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ 0 *
        |(N true false - N false false) - (N true true - N false true)| +
        2 * (1 - (1 / 2 : ℝ) ^ 0) * (P.dist 0 1 * Real.log 2 / (n : ℝ))) +
      2 * P.scale * Real.log 2 / ((M : ℝ) * (n : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 ≤ P.scale := (price_basics.1 K (by decide) P).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hm1 := price_move_leg2 P t ht0 ht1 h02 h21 dims c 3 (by decide) hne
  have hm2a := price_move_leg3 P t ht0 ht1 h03 h31 dims c 0 (by decide) hne
  have hm2b := price_move_leg3 P t ht0 ht1 h03 h31 dims c 1 (by decide) hne
  have h00' := hbd false false
  have h01' := hbd false true
  have h10' := hbd true false
  have h11' := hbd true true
  simp only [Bool.false_eq_true, ↓reduceIte] at h00' h01' h10' h11'
  have hcomb : eval4 P dims c 2 3 - W ≤
      (M : ℝ) * ((1 - t) ^ 2 * N false false +
        t * (1 - t) * (N false true + N true false) + t ^ 2 * N true true) := by
    have hlin : eval4 P dims c 2 3 ≤
        (1 - t) ^ 2 * eval4 P dims c 0 0 +
        t * (1 - t) * (eval4 P dims c 0 1 + eval4 P dims c 1 0) +
        t ^ 2 * eval4 P dims c 1 1 := by
      nlinarith
    nlinarith [sq_nonneg (1 - t), sq_nonneg t, mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have hquad : (1 - t) ^ 2 * N false false +
      t * (1 - t) * (N false true + N true false) + t ^ 2 * N true true ≤
      (1 / 4 : ℝ) * |(N true false - N false false) - (N true true - N false true)| := by
    have hid : (1 - t) ^ 2 * N false false +
        t * (1 - t) * (N false true + N true false) + t ^ 2 * N true true =
        (1 - t) * N false false + t * N true true +
        t * (1 - t) * ((N true false - N false false) - (N true true - N false true)) := by ring
    rw [hid]
    have ht14 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have ht0' : 0 ≤ t * (1 - t) := mul_nonneg ht0 (sub_nonneg.mpr ht1)
    have habs : (N true false - N false false) - (N true true - N false true) ≤
        |(N true false - N false false) - (N true true - N false true)| := le_abs_self _
    nlinarith [abs_nonneg ((N true false - N false false) - (N true true - N false true))]
  have hdiv : (eval4 P dims c 2 3 - W) / (M : ℝ) ≤
      (1 / 4 : ℝ) * |(N true false - N false false) - (N true true - N false true)| := by
    rw [div_le_iff₀ hM_pos]; nlinarith
  have hextra : 0 ≤ 2 * P.scale * Real.log 2 / ((M : ℝ) * (n : ℝ)) := by positivity
  simp only [pow_zero, one_mul, sub_self, mul_zero, zero_mul, add_zero]
  linarith

/-- **Proposition 3.2, Step 2 (tree-splitting induction):**
For fixed `n ≥ 2` and any depth `depth : ℕ`, any nonzero 4-site tensor with `dims 2 = 2^M`
satisfying endpoint bounds `N` satisfies the oscillation-halving bound at `(2, 3)`. -/
private lemma price_seg_unique_ind {K : Type} [Field K]
    (P : Price K 4 (by decide)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h02 : P.dist 0 2 = t * P.dist 0 1) (h21 : P.dist 2 1 = (1 - t) * P.dist 0 1)
    (h03 : P.dist 0 3 = t * P.dist 0 1) (h31 : P.dist 3 1 = (1 - t) * P.dist 0 1)
    (hd_pos : 0 < P.dist 0 1) {n : ℕ} (hn2 : 2 ≤ n) (depth : ℕ) :
    ∀ (dims : Fin 4 → ℕ) (c : (∀ s : Fin 4, Fin (dims s)) → K) (M : ℕ) (W : ℝ)
      (N : Bool → Bool → ℝ),
      1 ≤ M → dims 2 = 2 ^ M → (coordTensor K dims c).t ≠ 0 →
      N false false ≤ 0 → N true true ≤ 0 →
      (∀ b₂ : Bool, |N true b₂ - N false b₂| ≤ P.dist 0 1 * Real.log 2) →
      (∀ b₁ b₂ : Bool,
        eval4 P dims c (if b₁ then 1 else 0) (if b₂ then 1 else 0) - W ≤ (M : ℝ) * N b₁ b₂) →
      (eval4 P dims c 2 3 - W) / (M : ℝ) ≤
        (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ depth *
          |(N true false - N false false) - (N true true - N false true)| +
          2 * (1 - (1 / 2 : ℝ) ^ depth) * (P.dist 0 1 * Real.log 2 / (n : ℝ))) +
        2 * P.scale * Real.log 2 / ((M : ℝ) * (n : ℝ)) := by
  set d := P.dist 0 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 ≤ P.scale := (price_basics.1 K (by decide) P).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  induction depth with
  | zero =>
    intro dims c M W N hM1 _ hne h00 h11 _ hbd
    exact price_seg_unique_base P t ht0 ht1 h02 h21 h03 h31 hn2 dims c M W N hM1 hne h00 h11 hbd
  | succ dp ih =>
    intro dims c M W N hM1 hdims2 hne h00 h11 hΔ hbd
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    let M' : ℕ := n * M
    have hM'1 : 1 ≤ M' := Nat.mul_pos (by omega) hM1
    have hM'_pos : (0 : ℝ) < (M' : ℝ) := by positivity
    have hM'cast : (M' : ℝ) = (n : ℝ) * (M : ℝ) := by dsimp [M']; push_cast; ring
    let Q : ℕ := dims 2 ^ n
    have hQ_eq : Q = 2 ^ M' := by dsimp only [Q, M']; rw [hdims2, ← pow_mul, mul_comm]
    have hQ2 : 2 ≤ Q := by
      rw [hQ_eq]; calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ M' := Nat.pow_le_pow_right (by decide) hM'1
    have hlogQ : Real.log (Q : ℝ) = (M' : ℝ) * Real.log 2 := by
      rw [hQ_eq, Nat.cast_pow, Real.log_pow]; norm_num
    set Δ0 := N true false - N false false
    set Δ1 := N true true - N false true
    set μ := (Δ0 + Δ1) / 2
    have hμ_abs : |μ| ≤ d * Real.log 2 := by
      have h1 := abs_le.mp (hΔ false)
      have h2 := abs_le.mp (hΔ true)
      dsimp only [μ, Δ0, Δ1]
      rw [abs_le]; constructor <;> linarith
    let target := (M' : ℝ) * μ / d
    have ht_abs : |target| ≤ Real.log (Q : ℝ) := by
      dsimp only [target]
      rw [abs_div, abs_mul, abs_of_pos hM'_pos, abs_of_pos hd_pos, div_le_iff₀ hd_pos, hlogQ]
      nlinarith
    obtain ⟨k, hk, hnear⟩ := exists_binomRho_near hQ2 target (neg_le_of_abs_le ht_abs)
      (le_of_abs_le ht_abs)
    let cVal := d * binomRho Q k / (M' : ℝ)
    have hcM' : (M' : ℝ) * cVal = d * binomRho Q k := by
      dsimp only [cVal]; field_simp [ne_of_gt hM'_pos]
    have hcVal_abs : |cVal| ≤ d * Real.log 2 := by
      dsimp only [cVal]
      have hrb := binomRho_bounds hk
      rw [abs_div, abs_mul, abs_of_pos hd_pos, abs_of_pos hM'_pos, div_le_iff₀ hM'_pos]
      have : |binomRho Q k| ≤ Real.log (Q : ℝ) := abs_le.mpr hrb
      nlinarith [hlogQ]
    have hcVal_near : |cVal - μ| ≤ d * Real.log 2 / (n : ℝ) := by
      have h1 : (M' : ℝ) * |cVal - μ| ≤ d * Real.log 2 := by
        have heq : (M' : ℝ) * (cVal - μ) = d * (binomRho Q k - target) := by
          dsimp only [cVal, target]; field_simp [ne_of_gt hM'_pos, ne_of_gt hd_pos]
        rw [← abs_of_pos hM'_pos, ← abs_mul, heq, abs_mul, abs_of_pos hd_pos]
        exact mul_le_mul_of_nonneg_left hnear (le_of_lt hd_pos)
      have hM'ge : (n : ℝ) ≤ (M' : ℝ) := by
        have : n ≤ n * M := Nat.le_mul_of_pos_right n hM1
        exact_mod_cast this
      rw [le_div_iff₀ hn_pos]
      calc |cVal - μ| * (n : ℝ) ≤ |cVal - μ| * (M' : ℝ) :=
            mul_le_mul_of_nonneg_left hM'ge (abs_nonneg _)
        _ = (M' : ℝ) * |cVal - μ| := mul_comm _ _
        _ ≤ d * Real.log 2 := h1
    obtain ⟨c₁, c₂, hor, hsum, h1, hk0_c2, h2⟩ :=
      clifford_split_step P dims c (by omega : 1 ≤ n) hk hne
    let R := Q.choose k
    let dims' := dimsOut (fun s => dims s ^ n) R
    have hdims'2 : dims' 2 = 2 ^ M' := by
      dsimp only [dims', dimsOut]; simp only [show ¬ ((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1) by decide,
        ↓reduceIte]; exact hQ_eq
    set W' := (n : ℝ) * W + d * Real.log (R : ℝ)
    let N1 : Bool → Bool → ℝ := fun b₁ b₂ =>
      if b₁ then min (N true b₂) (N false b₂ + cVal) else N false b₂
    let N2 : Bool → Bool → ℝ := fun b₁ b₂ =>
      if b₁ then N true b₂ else min (N false b₂) (N true b₂ - cVal)
    set targetRHS :=
      (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (dp + 1) * |Δ0 - Δ1| +
        2 * (1 - (1 / 2 : ℝ) ^ (dp + 1)) * (d * Real.log 2 / (n : ℝ))) +
      2 * P.scale * Real.log 2 / ((M : ℝ) * (n : ℝ))
    have hbr1 : (coordTensor K dims' c₁).t ≠ 0 →
        (eval4 P dims' c₁ 2 3 - W') / (M' : ℝ) ≤
          targetRHS - P.scale * Real.log 2 / ((M : ℝ) * (n : ℝ)) := by
      intro hne1
      have hN1_Δ : ∀ b₂ : Bool, |N1 true b₂ - N1 false b₂| ≤ d * Real.log 2 := by
        intro b₂
        have heq : N1 true b₂ - N1 false b₂ = min (N true b₂ - N false b₂) cVal := by
          dsimp only [N1]; simp only [↓reduceIte, Bool.false_eq_true]
          rcases le_total (N true b₂) (N false b₂ + cVal) with h | h
          · rw [min_eq_left h, min_eq_left (by linarith)]
          · rw [min_eq_right h, min_eq_right (by linarith)]; ring
        rw [heq]; have ha := abs_le.mp (hΔ b₂); have hb := abs_le.mp hcVal_abs
        rw [abs_le]; exact ⟨le_min ha.1 hb.1, le_trans (min_le_left _ _) ha.2⟩
      have hN1_bd : ∀ b₁ b₂ : Bool,
          eval4 P dims' c₁ (if b₁ then 1 else 0) (if b₂ then 1 else 0) - W' ≤ (M' : ℝ) * N1 b₁ b₂ := by
        intro b₁ b₂
        have hrat := choose_ratio_log_pos hk
        have hb0 := hbd false b₂; have hb1 := hbd true b₂
        have hc1_bounds := h1 (if b₂ then 1 else 0) hne1
        have hmul0 : (n : ℝ) * (eval4 P dims c 0 (if b₂ then 1 else 0) - W) ≤ (M' : ℝ) * N false b₂ := by
          rw [hM'cast, mul_assoc]; exact mul_le_mul_of_nonneg_left hb0 (le_of_lt hn_pos)
        have hmul1 : (n : ℝ) * (eval4 P dims c 1 (if b₂ then 1 else 0) - W) ≤ (M' : ℝ) * N true b₂ := by
          rw [hM'cast, mul_assoc]; exact mul_le_mul_of_nonneg_left hb1 (le_of_lt hn_pos)
        cases b₁
        · dsimp only [N1]; simp only [Bool.false_eq_true, ↓reduceIte]
          have := hc1_bounds.1; dsimp only [W']; linarith
        · dsimp only [N1]; simp only [↓reduceIte]
          rw [mul_min_of_nonneg _ _ (le_of_lt hM'_pos)]
          refine le_min ?_ ?_
          · have := hc1_bounds.2.1; dsimp only [W']; linarith
          · have := hc1_bounds.2.2.1
            have hlog_eq : d * Real.log ((Q.choose (k + 1) : ℕ) : ℝ) = d * Real.log (R : ℝ) + (M' : ℝ) * cVal := by
              rw [hcM']; have hmul := congrArg (d * ·) hrat; dsimp only [R]; linarith
            dsimp only [W']; linarith
      have hih1 := ih dims' c₁ M' W' N1 hM'1 hdims'2 hne1 h00 (le_trans (min_le_left _ _) h11) hN1_Δ hN1_bd
      have hosc1 : |(N1 true false - N1 false false) - (N1 true true - N1 false true)| ≤
          (1 / 2 : ℝ) * |Δ0 - Δ1| + d * Real.log 2 / (n : ℝ) := by
        have h0 : N1 true false - N1 false false = min Δ0 cVal := by
          dsimp only [N1, Δ0]; simp only [↓reduceIte, Bool.false_eq_true]
          rcases le_total (N true false) (N false false + cVal) with h | h
          · rw [min_eq_left h, min_eq_left (by linarith)]
          · rw [min_eq_right h, min_eq_right (by linarith)]; ring
        have h1' : N1 true true - N1 false true = min Δ1 cVal := by
          dsimp only [N1, Δ1]; simp only [↓reduceIte, Bool.false_eq_true]
          rcases le_total (N true true) (N false true + cVal) with h | h
          · rw [min_eq_left h, min_eq_left (by linarith)]
          · rw [min_eq_right h, min_eq_right (by linarith)]; ring
        rw [h0, h1']; exact abs_min_sub_min_le hcVal_near
      rw [hM'cast] at hih1 ⊢
      exact price_seg_unique_combine_arith hd_pos hD hM_pos (by exact_mod_cast hn2) hlog2 hih1 hosc1
    have hbr2 : (coordTensor K dims' c₂).t ≠ 0 →
        (eval4 P dims' c₂ 2 3 - W') / (M' : ℝ) ≤
          targetRHS - P.scale * Real.log 2 / ((M : ℝ) * (n : ℝ)) := by
      intro hne2
      have hk1 : 1 ≤ k := by by_contra h; exact hne2 (hk0_c2 (by omega))
      have hN2_Δ : ∀ b₂ : Bool, |N2 true b₂ - N2 false b₂| ≤ d * Real.log 2 := by
        intro b₂
        have heq : N2 true b₂ - N2 false b₂ = max (N true b₂ - N false b₂) cVal := by
          dsimp only [N2]; simp only [↓reduceIte, Bool.false_eq_true]
          rcases le_total (N false b₂) (N true b₂ - cVal) with h | h
          · rw [min_eq_left h, max_eq_left (by linarith)]
          · rw [min_eq_right h, max_eq_right (by linarith)]; ring
        rw [heq]; have ha := abs_le.mp (hΔ b₂); have hb := abs_le.mp hcVal_abs
        rw [abs_le]; exact ⟨le_trans ha.1 (le_max_left _ _), max_le ha.2 hb.2⟩
      have hN2_bd : ∀ b₁ b₂ : Bool,
          eval4 P dims' c₂ (if b₁ then 1 else 0) (if b₂ then 1 else 0) - W' ≤ (M' : ℝ) * N2 b₁ b₂ := by
        intro b₁ b₂
        have hrat := choose_ratio_log_neg hk1 hk
        have hb0 := hbd false b₂; have hb1 := hbd true b₂
        have hc2_bounds := h2 (if b₂ then 1 else 0) hk1 hne2
        have hmul0 : (n : ℝ) * (eval4 P dims c 0 (if b₂ then 1 else 0) - W) ≤ (M' : ℝ) * N false b₂ := by
          rw [hM'cast, mul_assoc]; exact mul_le_mul_of_nonneg_left hb0 (le_of_lt hn_pos)
        have hmul1 : (n : ℝ) * (eval4 P dims c 1 (if b₂ then 1 else 0) - W) ≤ (M' : ℝ) * N true b₂ := by
          rw [hM'cast, mul_assoc]; exact mul_le_mul_of_nonneg_left hb1 (le_of_lt hn_pos)
        cases b₁
        · dsimp only [N2]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [mul_min_of_nonneg _ _ (le_of_lt hM'_pos)]
          refine le_min ?_ ?_
          · have := hc2_bounds.2.1; dsimp only [W']; linarith
          · have := hc2_bounds.2.2.1
            have hlog_le : d * Real.log ((Q.choose (k - 1) : ℕ) : ℝ) ≤ d * Real.log (R : ℝ) - (M' : ℝ) * cVal := by
              rw [hcM']; have := mul_le_mul_of_nonneg_left hrat (le_of_lt hd_pos); linarith
            dsimp only [W']; linarith
        · dsimp only [N2]; simp only [↓reduceIte]
          have := hc2_bounds.1; dsimp only [W']; linarith
      have hih2 := ih dims' c₂ M' W' N2 hM'1 hdims'2 hne2 (le_trans (min_le_left _ _) h00) h11 hN2_Δ hN2_bd
      have hosc2 : |(N2 true false - N2 false false) - (N2 true true - N2 false true)| ≤
          (1 / 2 : ℝ) * |Δ0 - Δ1| + d * Real.log 2 / (n : ℝ) := by
        have h0 : N2 true false - N2 false false = max Δ0 cVal := by
          dsimp only [N2, Δ0]; simp only [↓reduceIte, Bool.false_eq_true]
          rcases le_total (N false false) (N true false - cVal) with h | h
          · rw [min_eq_left h, max_eq_left (by linarith)]
          · rw [min_eq_right h, max_eq_right (by linarith)]; ring
        have h1' : N2 true true - N2 false true = max Δ1 cVal := by
          dsimp only [N2, Δ1]; simp only [↓reduceIte, Bool.false_eq_true]
          rcases le_total (N false true) (N true true - cVal) with h | h
          · rw [min_eq_left h, max_eq_left (by linarith)]
          · rw [min_eq_right h, max_eq_right (by linarith)]; ring
        rw [h0, h1']; exact abs_max_sub_max_le hcVal_near
      rw [hM'cast] at hih2 ⊢
      exact price_seg_unique_combine_arith hd_pos hD hM_pos (by exact_mod_cast hn2) hlog2 hih2 hosc2
    -- Combine `hbr1`, `hbr2` with the sum bound `hsum 2 3`!
    have hsum23 := hsum 2 3
    have hM'cast : (M' : ℝ) = (n : ℝ) * (M : ℝ) := by dsimp [M']; push_cast; ring
    have hmax_bd :
        max (if (coordTensor K dims' c₁).t ≠ 0 then eval4 P dims' c₁ 2 3 else -1)
            (if (coordTensor K dims' c₂).t ≠ 0 then eval4 P dims' c₂ 2 3 else -1) ≤
        W' + (M' : ℝ) * (targetRHS - P.scale * Real.log 2 / ((M : ℝ) * (n : ℝ))) := by
      -- Since at least one of `c₁, c₂` is nonzero, the max equals one of the nonzero branches
      -- (and any nonzero branch has `eval4 ≥ 0 > -1`).
      rcases hor with hne1 | hne2
      · have h1nn : 0 ≤ eval4 P dims' c₁ 2 3 :=
          (price_basics.1 K (by decide) P).2.1 _ ((relabelObj_ne_zero_iff _ _ _).mpr hne1)
        have h1b : eval4 P dims' c₁ 2 3 ≤
            W' + (M' : ℝ) * (targetRHS - P.scale * Real.log 2 / ((M : ℝ) * (n : ℝ))) := by
          have := (div_le_iff₀ hM'_pos).mp (hbr1 hne1); linarith
        refine max_le ?_ ?_
        · rw [if_pos hne1]; exact h1b
        · split_ifs with hne2
          · have := (div_le_iff₀ hM'_pos).mp (hbr2 hne2); linarith
          · linarith
      · have h2nn : 0 ≤ eval4 P dims' c₂ 2 3 :=
          (price_basics.1 K (by decide) P).2.1 _ ((relabelObj_ne_zero_iff _ _ _).mpr hne2)
        have h2b : eval4 P dims' c₂ 2 3 ≤
            W' + (M' : ℝ) * (targetRHS - P.scale * Real.log 2 / ((M : ℝ) * (n : ℝ))) := by
          have := (div_le_iff₀ hM'_pos).mp (hbr2 hne2); linarith
        refine max_le ?_ ?_
        · split_ifs with hne1
          · have := (div_le_iff₀ hM'_pos).mp (hbr1 hne1); linarith
          · linarith
        · rw [if_pos hne2]; exact h2b
    have hM'D : (M' : ℝ) * (P.scale * Real.log 2 / ((M : ℝ) * (n : ℝ))) = P.scale * Real.log 2 := by
      rw [hM'cast]; field_simp [ne_of_gt hM_pos, ne_of_gt hn_pos]
    rw [div_le_iff₀ hM_pos]
    have hcomb : (n : ℝ) * (eval4 P dims c 2 3 - W) ≤ (M' : ℝ) * targetRHS := by
      dsimp only [W'] at hmax_bd; linarith
    rw [hM'cast] at hcomb
    nlinarith

/-- **Segment uniqueness in every 4-point price (Proposition 3.2, Step 2):**
If `2` and `3` both lie at parameter `t ∈ [0, 1]` on a geodesic between `0` and `1`, then
`P.dist 2 3 = 0`. -/
private lemma price_seg_unique {K : Type} [Field K]
    (P : Price K 4 (by decide)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h02 : P.dist 0 2 = t * P.dist 0 1) (h21 : P.dist 2 1 = (1 - t) * P.dist 0 1)
    (h03 : P.dist 0 3 = t * P.dist 0 1) (h31 : P.dist 3 1 = (1 - t) * P.dist 0 1) :
    P.dist 2 3 = 0 := by
  have hp := price_basics.2.2.1 K (by decide) P
  have h23_nn : 0 ≤ P.dist 2 3 := hp.2.1 2 3
  have hd_nn : 0 ≤ P.dist 0 1 := hp.2.1 0 1
  by_cases hd0 : P.dist 0 1 = 0
  · have htri := hp.2.2.2.1 2 0 3
    rw [hp.2.2.1 2 0, h02, h03, hd0] at htri
    linarith
  · have hd_pos : 0 < P.dist 0 1 := lt_of_le_of_ne hd_nn (Ne.symm hd0)
    -- Apply `price_seg_unique_ind` to `A = edgeObj K 4 2 3 2` (`M = 1, W = 0`).
    let dims : Fin 4 → ℕ := fun s => if s = 2 ∨ s = 3 then 2 else 1
    let c : (∀ s : Fin 4, Fin (dims s)) → K := fun idx => if (idx 2).1 = (idx 3).1 then 1 else 0
    have hA_eq : edgeObj K 4 2 3 2 = coordTensor K dims c := edgeObj_eq_coord (by decide) 2
    have hAne : (coordTensor K dims c).t ≠ 0 := by
      rw [← hA_eq]; exact edgeObj_t_ne_zero 2 3 (by decide)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have heval_edge : ∀ x₁ x₂ : Fin 4,
        eval4 P dims c x₁ x₂ = P.dist x₁ x₂ * Real.log 2 := by
      intro x₁ x₂
      unfold eval4; rw [← hA_eq, relabelObj_edgeObj_eval (by decide) P (place x₁ x₂) 2 3 (by decide)]
      rfl
    let N0 : Bool → Bool → ℝ := fun b₁ b₂ => if b₁ = b₂ then 0 else P.dist 0 1 * Real.log 2
    have hbound : ∀ (n depth : ℕ), 2 ≤ n →
        P.dist 2 3 * Real.log 2 ≤
          (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ depth * (2 * P.dist 0 1 * Real.log 2) +
            2 * (P.dist 0 1 * Real.log 2 / (n : ℝ))) +
          2 * P.scale * Real.log 2 / (n : ℝ) := by
      intro n depth hn2
      have hind := price_seg_unique_ind P t ht0 ht1 h02 h21 h03 h31 hd_pos hn2 depth
        dims c 1 0 N0 le_rfl (by simp [dims]) hAne
        (by simp [N0]) (by simp [N0])
        (fun b₂ => by cases b₂ <;> simp [N0, abs_of_pos (mul_pos hd_pos hlog2)])
        (fun b₁ b₂ => by
          rw [heval_edge]
          cases b₁ <;> cases b₂ <;> simp [N0, hp.1, hp.2.2.1 1 0])
      rw [heval_edge 2 3] at hind
      have hosc : |(N0 true false - N0 false false) - (N0 true true - N0 false true)| =
          2 * P.dist 0 1 * Real.log 2 := by
        simp only [N0, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [show P.dist 0 1 * Real.log 2 - 0 - (0 - P.dist 0 1 * Real.log 2) =
            2 * P.dist 0 1 * Real.log 2 by ring, abs_of_pos (by positivity)]
      rw [hosc] at hind
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ depth := by positivity
      have hsub1 : 1 - (1 / 2 : ℝ) ^ depth ≤ 1 := by linarith
      have hd_div_nn : 0 ≤ P.dist 0 1 * Real.log 2 / (n : ℝ) := by positivity
      simp only [sub_zero, Nat.cast_one, div_one, one_mul] at hind
      nlinarith
    -- Send `depth → ∞` and `n → ∞` to force `P.dist 2 3 * Real.log 2 ≤ 0`.
    have hle0 : P.dist 2 3 * Real.log 2 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      set ε := P.dist 2 3 * Real.log 2
      have hD : 0 ≤ P.scale := (price_basics.1 K (by decide) P).1
      -- Pick `n ≥ 2` so that `(1/2) * d * ln 2 / n + 2 * D * ln 2 / n < ε / 2`.
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (((1 / 2 : ℝ) * P.dist 0 1 + 2 * P.scale) * Real.log 2 / (ε / 2))
      let n := max N₁ 2
      have hn2 : 2 ≤ n := le_max_right N₁ 2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn_term : (1 / 4 : ℝ) * (2 * (P.dist 0 1 * Real.log 2 / (n : ℝ))) +
          2 * P.scale * Real.log 2 / (n : ℝ) < ε / 2 := by
        have h1 : ((1 / 2 : ℝ) * P.dist 0 1 + 2 * P.scale) * Real.log 2 / (ε / 2) < (n : ℝ) :=
          lt_of_lt_of_le hN₁ (by exact_mod_cast le_max_left N₁ 2)
        have h2 := (div_lt_iff₀ (show 0 < ε / 2 by linarith)).mp h1
        have h3 : (1 / 4 : ℝ) * (2 * (P.dist 0 1 * Real.log 2 / (n : ℝ))) +
            2 * P.scale * Real.log 2 / (n : ℝ) =
            ((1 / 2 : ℝ) * P.dist 0 1 + 2 * P.scale) * Real.log 2 / (n : ℝ) := by ring
        rw [h3, div_lt_iff₀ hn_pos]; linarith
      -- Pick `depth` so that `(1 / 2)^depth * (d * ln 2 / 2) < ε / 2`.
      have htend : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hev := htend.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (P.dist 0 1 * Real.log 2) by positivity))
      obtain ⟨depth, hdepth⟩ := eventually_atTop.mp hev
      have hd_term : (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ depth * (2 * P.dist 0 1 * Real.log 2)) < ε / 2 := by
        have hlt := hdepth depth le_rfl
        have h1 := (lt_div_iff₀ (mul_pos hd_pos hlog2)).mp hlt
        linarith
      have hb := hbound n depth hn2
      linarith
    have h23_le : P.dist 2 3 ≤ 0 := by
      have := mul_nonpos_iff.mp hle0
      rcases this with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · exact h
    exact le_antisymm h23_le h23_nn

/-! ## Section 3: Geodesics in `X` and rescaled ultralimit `UltraPt` -/

private lemma seg_zero {K : Type} [Field K] (X : SpectralSpace K) (a b : X.carrier) :
    X.seg a b 0 = a :=
  (X.seg_unique a b a 0 le_rfl (by norm_num) (by simp) (by simp)).symm

private lemma seg_one {K : Type} [Field K] (X : SpectralSpace K) (a b : X.carrier) :
    X.seg a b 1 = b :=
  (X.seg_unique a b b 1 (by norm_num) le_rfl (by simp) (by simp)).symm

private lemma seg_self {K : Type} [Field K] (X : SpectralSpace K) (a : X.carrier)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    X.seg a a t = a :=
  (X.seg_unique a a a t ht0 ht1 (by simp) (by simp)).symm

private lemma seg_symm {K : Type} [Field K] (X : SpectralSpace K) (a b : X.carrier)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    X.seg a b t = X.seg b a (1 - t) := by
  refine X.seg_unique b a (X.seg a b t) (1 - t) (by linarith) (by linarith) ?_ ?_
  · rw [dist_comm, X.seg_dist_right a b t ht0 ht1, dist_comm]
  · rw [dist_comm, X.seg_dist_left a b t ht0 ht1, dist_comm]; ring

private lemma seg_subseg_left {K : Type} [Field K] (X : SpectralSpace K) (a b : X.carrier)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) (ht0 : 0 < t) :
    X.seg a (X.seg a b t) (s / t) = X.seg a b s := by
  have hst0 : 0 ≤ s / t := div_nonneg hs0 (le_of_lt ht0)
  have hst1 : s / t ≤ 1 := (div_le_one ht0).mpr hst
  have ht0' : 0 ≤ t := le_of_lt ht0
  set u := X.seg a (X.seg a b t) (s / t)
  have hau : dist a u = s * dist a b := by
    rw [X.seg_dist_left a (X.seg a b t) (s / t) hst0 hst1,
      X.seg_dist_left a b t ht0' ht1]
    field_simp [ne_of_gt ht0]
  have hut : dist u (X.seg a b t) = (t - s) * dist a b := by
    rw [X.seg_dist_right a (X.seg a b t) (s / t) hst0 hst1,
      X.seg_dist_left a b t ht0' ht1]
    field_simp [ne_of_gt ht0]
  have hub_le : dist u b ≤ (1 - s) * dist a b := by
    have htri := dist_triangle u (X.seg a b t) b
    rw [hut, X.seg_dist_right a b t ht0' ht1] at htri
    linarith
  have hub_ge : (1 - s) * dist a b ≤ dist u b := by
    have htri := dist_triangle a u b
    rw [hau] at htri
    linarith
  exact X.seg_unique a b u s hs0 (le_trans hst ht1) hau (le_antisymm hub_le hub_ge)

private lemma seg_dist_between {K : Type} [Field K] (X : SpectralSpace K) (a b : X.carrier)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist (X.seg a b s) (X.seg a b t) = |s - t| * dist a b := by
  have hle : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 →
      dist (X.seg a b u) (X.seg a b v) = (v - u) * dist a b := by
    intro u v hu0 huv hv1
    rcases eq_or_lt_of_le (le_trans hu0 huv) with hv0 | hv0
    · have hu : u = 0 := le_antisymm (by linarith) hu0
      subst hu; rw [← hv0]; simp
    · rw [← seg_subseg_left X a b hu0 huv hv1 hv0,
        X.seg_dist_right a (X.seg a b v) (u / v) (div_nonneg hu0 (le_of_lt hv0)) ((div_le_one hv0).mpr huv),
        X.seg_dist_left a b v (le_of_lt hv0) hv1]
      field_simp [ne_of_gt hv0]
  rcases le_total s t with hst | hts
  · rw [hle hs0 hst ht1, abs_of_nonpos (sub_nonpos.mpr hst)]; ring
  · rw [dist_comm, hle ht0 hts hs1, abs_of_nonneg (sub_nonneg.mpr hts)]

private lemma seg_midpoint_rays {K : Type} [Field K] (X : SpectralSpace K) (x y : X.carrier)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let m := X.seg x y (1 / 2)
    dist (X.seg m x s) (X.seg m y t) = (s + t) * dist m x := by
  intro m
  have hm_x : dist m x = (1 / 2) * dist x y := by
    rw [dist_comm, X.seg_dist_left x y (1 / 2) (by norm_num) (by norm_num)]
  have h1 : X.seg m x s = X.seg x y ((1 - s) / 2) := by
    rw [seg_symm X m x hs0 hs1]
    dsimp only [m]
    have hdiv : ((1 - s) / 2) / (1 / 2 : ℝ) = 1 - s := by ring
    conv_lhs => rw [← hdiv]
    exact seg_subseg_left X x y (s := (1 - s) / 2) (t := 1 / 2) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have h2 : X.seg m y t = X.seg x y ((1 + t) / 2) := by
    have hm_symm : m = X.seg y x (1 / 2) := by
      have := seg_symm X x y (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      norm_num at this; exact this
    rw [seg_symm X m y ht0 ht1, hm_symm]
    have hdiv : ((1 - t) / 2) / (1 / 2 : ℝ) = 1 - t := by ring
    conv_lhs => rw [← hdiv]
    rw [seg_subseg_left X y x (s := (1 - t) / 2) (t := 1 / 2) (by linarith) (by linarith) (by norm_num) (by norm_num),
      seg_symm X y x (by linarith) (by linarith)]
    congr 1; ring
  rw [h1, h2, seg_dist_between X x y (by linarith) (by linarith) (by linarith) (by linarith), hm_x]
  have hsub : (1 - s) / 2 - (1 + t) / 2 = -((s + t) / 2) := by ring
  rw [hsub, abs_neg, abs_of_nonneg (by linarith)]
  ring

/-- Nondecreasing quotient `τ ↦ d([m, w]_τ, [m, z]_τ) / τ` on `(0, 1]` under Busemann convexity. -/
private lemma angle_quot_mono {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) {τ s : ℝ} (hτ : 0 < τ) (hτs : τ ≤ s) (hs1 : s ≤ 1) :
    dist (X.seg m w τ) (X.seg m z τ) / τ ≤ dist (X.seg m w s) (X.seg m z s) / s := by
  have hs : 0 < s := lt_of_lt_of_le hτ hτs
  have h1 := seg_subseg_left X m w (le_of_lt hτ) hτs hs1 hs
  have h2 := seg_subseg_left X m z (le_of_lt hτ) hτs hs1 hs
  rw [← h1, ← h2]
  have hb := hBus m (X.seg m w s) m (X.seg m z s) (τ / s)
    (div_nonneg (le_of_lt hτ) (le_of_lt hs)) ((div_le_one hs).mpr hτs)
  simp only [dist_self, mul_zero, zero_add] at hb
  rw [div_le_iff₀ hτ]
  have : dist (X.seg m w s) (X.seg m z s) / s * τ = τ / s * dist (X.seg m w s) (X.seg m z s) := by ring
  linarith

/-- Infimal rescaled distance `c_w = inf_{τ ∈ (0, 1]} d([m, w]_τ, [m, z]_τ) / τ`. -/
private noncomputable def angleSlope {K : Type} [Field K] (X : SpectralSpace K)
    (m w z : X.carrier) : ℝ :=
  sInf { r : ℝ | ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ r = dist (X.seg m w τ) (X.seg m z τ) / τ }

private lemma angleSlope_nonneg {K : Type} [Field K] (X : SpectralSpace K)
    (m w z : X.carrier) : 0 ≤ angleSlope X m w z := by
  apply Real.sInf_nonneg
  rintro r ⟨τ, hτ, _, rfl⟩
  exact div_nonneg dist_nonneg (le_of_lt hτ)

private lemma angleSlope_le_dist {K : Type} [Field K] (X : SpectralSpace K)
    (m w z : X.carrier) : angleSlope X m w z ≤ dist w z := by
  have hbdd : BddBelow { r : ℝ | ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      r = dist (X.seg m w τ) (X.seg m z τ) / τ } :=
    ⟨0, by rintro r ⟨τ, hτ, _, rfl⟩; exact div_nonneg dist_nonneg (le_of_lt hτ)⟩
  have hmem : dist w z ∈ { r : ℝ | ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      r = dist (X.seg m w τ) (X.seg m z τ) / τ } :=
    ⟨1, by norm_num, le_rfl, by rw [seg_one, seg_one, div_one]⟩
  exact csInf_le hbdd hmem

private lemma angleSlope_le_quot {K : Type} [Field K] (X : SpectralSpace K)
    (m w z : X.carrier) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    angleSlope X m w z ≤ dist (X.seg m w τ) (X.seg m z τ) / τ := by
  have hbdd : BddBelow { r : ℝ | ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      r = dist (X.seg m w τ) (X.seg m z τ) / τ } :=
    ⟨0, by rintro r ⟨τ', hτ', _, rfl⟩; exact div_nonneg dist_nonneg (le_of_lt hτ')⟩
  exact csInf_le hbdd ⟨τ, hτ, hτ1, rfl⟩

private lemma angleSlope_tendsto {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) *
      dist (X.seg m w (min (r / ((k + 1 : ℕ) : ℝ)) 1))
           (X.seg m z (min (r / ((k + 1 : ℕ) : ℝ)) 1)))
      atTop (𝓝 (angleSlope X m w z * r)) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [zero_div, min_eq_left (by norm_num : (0 : ℝ) ≤ 1), seg_zero, dist_self, mul_zero]
    exact tendsto_const_nhds
  · rw [Metric.tendsto_atTop]
    intro ε hε
    set S := { q : ℝ | ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ q = dist (X.seg m w τ) (X.seg m z τ) / τ }
    have hSne : S.Nonempty := ⟨dist w z, 1, by norm_num, le_rfl, by rw [seg_one, seg_one, div_one]⟩
    obtain ⟨q₀, ⟨τ₀, hτ₀, hτ₀1, rfl⟩, hq₀⟩ := Real.lt_sInf_add_pos hSne (div_pos hε hr_pos)
    obtain ⟨N, hN⟩ := exists_nat_gt (r / τ₀)
    refine ⟨N, fun k hk => ?_⟩
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk_gt : r / τ₀ < ((k + 1 : ℕ) : ℝ) := by
      have h1 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h2 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have hτ_le : r / ((k + 1 : ℕ) : ℝ) ≤ τ₀ := by
      rw [div_le_iff₀ hk_pos]
      have := (div_lt_iff₀ hτ₀).mp hk_gt
      linarith
    have hτ_le1 : r / ((k + 1 : ℕ) : ℝ) ≤ 1 := le_trans hτ_le hτ₀1
    have hτ_pos : 0 < r / ((k + 1 : ℕ) : ℝ) := div_pos hr_pos hk_pos
    rw [min_eq_left hτ_le1]
    set τ := r / ((k + 1 : ℕ) : ℝ)
    have hval_eq : ((k + 1 : ℕ) : ℝ) * dist (X.seg m w τ) (X.seg m z τ) =
        r * (dist (X.seg m w τ) (X.seg m z τ) / τ) := by
      dsimp only [τ]; field_simp [ne_of_gt hk_pos, ne_of_gt hr_pos]
    rw [Real.dist_eq, hval_eq]
    have hlo : angleSlope X m w z ≤ dist (X.seg m w τ) (X.seg m z τ) / τ :=
      angleSlope_le_quot X m w z hτ_pos hτ_le1
    have hhi : dist (X.seg m w τ) (X.seg m z τ) / τ < angleSlope X m w z + ε / r :=
      lt_of_le_of_lt (angle_quot_mono X hBus m w z hτ_pos hτ_le hτ₀1) hq₀
    have hsub_nn : 0 ≤ r * (dist (X.seg m w τ) (X.seg m z τ) / τ) - angleSlope X m w z * r := by
      nlinarith
    rw [abs_of_nonneg hsub_nn]
    have hmul : r * (dist (X.seg m w τ) (X.seg m z τ) / τ) < r * (angleSlope X m w z + ε / r) :=
      mul_lt_mul_of_pos_left hhi hr_pos
    have hre : r * (angleSlope X m w z + ε / r) = angleSlope X m w z * r + ε := by
      field_simp [ne_of_gt hr_pos]
    linarith

/-- Nonprincipal ultrafilter on `ℕ` extending `atTop`. -/
private noncomputable def natUltra : Ultrafilter ℕ := Ultrafilter.of atTop

private lemma natUltra_le_atTop : (natUltra : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop

/-- A point in the rescaled ultralimit `X_∞` at basepoint `m`: a sequence `(p_k)` with
`((k + 1) : ℝ) * dist (p_k) m` uniformly bounded. -/
private structure UltraPt {K : Type} [Field K] (X : SpectralSpace K) (m : X.carrier) where
  seq : ℕ → X.carrier
  bdd : ∃ M : ℝ, ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * dist (seq k) m ≤ M

/-- Rescaled ultralimit distance on `UltraPt X m`. -/
private noncomputable def uDist {K : Type} [Field K] {X : SpectralSpace K} {m : X.carrier}
    (p q : UltraPt X m) : ℝ :=
  limUnder (natUltra : Filter ℕ) (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * dist (p.seq k) (q.seq k))

private lemma uDist_bdd {K : Type} [Field K] {X : SpectralSpace K} {m : X.carrier}
    (p q : UltraPt X m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * dist (p.seq k) (q.seq k) ∈ Set.Icc 0 B := by
  obtain ⟨Mp, hMp⟩ := p.bdd
  obtain ⟨Mq, hMq⟩ := q.bdd
  refine ⟨max Mp 0 + max Mq 0, by positivity, fun k => ⟨by positivity, ?_⟩⟩
  have htri := dist_triangle (p.seq k) m (q.seq k)
  rw [dist_comm m (q.seq k)] at htri
  have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
  have h1 := hMp k
  have h2 := hMq k
  nlinarith [le_max_left Mp 0, le_max_left Mq 0]

private lemma uDist_tendsto {K : Type} [Field K] {X : SpectralSpace K} {m : X.carrier}
    (p q : UltraPt X m) :
    Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * dist (p.seq k) (q.seq k))
      (natUltra : Filter ℕ) (𝓝 (uDist p q)) := by
  obtain ⟨B, _, hB⟩ := uDist_bdd p q
  let f : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ) * dist (p.seq k) (q.seq k)
  have hmem : Set.Icc (0 : ℝ) B ∈ Filter.map f (natUltra : Filter ℕ) := by
    rw [Filter.mem_map]
    exact Filter.univ_mem' (fun k => hB k)
  obtain ⟨L, _, hL⟩ := isCompact_Icc.ultrafilter_le_nhds (natUltra.map f)
    (by rw [Filter.le_principal_iff]; exact hmem)
  exact tendsto_nhds_limUnder ⟨L, hL⟩

private lemma uDist_eq_of_tendsto_atTop {K : Type} [Field K] {X : SpectralSpace K} {m : X.carrier}
    {p q : UltraPt X m} {L : ℝ}
    (h : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * dist (p.seq k) (q.seq k)) atTop (𝓝 L)) :
    uDist p q = L :=
  tendsto_nhds_unique (uDist_tendsto p q) (h.mono_left natUltra_le_atTop)

private lemma uDist_nonneg {K : Type} [Field K] {X : SpectralSpace K} {m : X.carrier}
    (p q : UltraPt X m) : 0 ≤ uDist p q :=
  ge_of_tendsto (uDist_tendsto p q) (Filter.Eventually.of_forall fun _ => by positivity)

private lemma uDist_self {K : Type} [Field K] {X : SpectralSpace K} {m : X.carrier}
    (p : UltraPt X m) : uDist p p = 0 :=
  uDist_eq_of_tendsto_atTop (by simp only [dist_self, mul_zero]; exact tendsto_const_nhds)

private lemma uDist_comm {K : Type} [Field K] {X : SpectralSpace K} {m : X.carrier}
    (p q : UltraPt X m) : uDist p q = uDist q p := by
  have h1 := uDist_tendsto p q
  have h2 := uDist_tendsto q p
  simp_rw [dist_comm (q.seq _) (p.seq _)] at h2
  exact tendsto_nhds_unique h1 h2

private lemma uDist_triangle {K : Type} [Field K] {X : SpectralSpace K} {m : X.carrier}
    (p q r : UltraPt X m) : uDist p r ≤ uDist p q + uDist q r := by
  have hpr := uDist_tendsto p r
  have hpq := uDist_tendsto p q
  have hqr := uDist_tendsto q r
  exact le_of_tendsto_of_tendsto hpr (hpq.add hqr)
    (Filter.Eventually.of_forall fun k => by
      have htri := dist_triangle (p.seq k) (q.seq k) (r.seq k)
      have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      nlinarith)

/-- Pointwise geodesic segment in `UltraPt X m`. -/
private def uSeg {K : Type} [Field K] {X : SpectralSpace K} {m : X.carrier}
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (p q : UltraPt X m) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : UltraPt X m where
  seq k := X.seg (p.seq k) (q.seq k) t
  bdd := by
    obtain ⟨Mp, hMp⟩ := p.bdd
    obtain ⟨Mq, hMq⟩ := q.bdd
    refine ⟨max Mp 0 + max Mq 0, fun k => ?_⟩
    have hb := hBus (p.seq k) (q.seq k) m m t ht0 ht1
    rw [seg_self X m ht0 ht1] at hb
    have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    have h1 := hMp k; have h2 := hMq k
    have h3 : (1 - t) * (((k + 1 : ℕ) : ℝ) * dist (p.seq k) m) ≤ max Mp 0 := by
      have := le_max_left Mp 0; have := le_max_right Mp 0; nlinarith
    have h4 : t * (((k + 1 : ℕ) : ℝ) * dist (q.seq k) m) ≤ max Mq 0 := by
      have := le_max_left Mq 0; have := le_max_right Mq 0; nlinarith
    nlinarith

private lemma uSeg_dist_left {K : Type} [Field K] {X : SpectralSpace K} {m : X.carrier}
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (p q : UltraPt X m) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    uDist p (uSeg hBus p q t ht0 ht1) = t * uDist p q := by
  have h1 := uDist_tendsto p (uSeg hBus p q t ht0 ht1)
  have h2 := (uDist_tendsto p q).const_mul t
  have heq : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * dist (p.seq k) ((uSeg hBus p q t ht0 ht1).seq k)) =
      fun k : ℕ => t * (((k + 1 : ℕ) : ℝ) * dist (p.seq k) (q.seq k)) := by
    funext k; dsimp only [uSeg]; rw [X.seg_dist_left _ _ t ht0 ht1]; ring
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma uSeg_dist_right {K : Type} [Field K] {X : SpectralSpace K} {m : X.carrier}
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (p q : UltraPt X m) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    uDist (uSeg hBus p q t ht0 ht1) q = (1 - t) * uDist p q := by
  have h1 := uDist_tendsto (uSeg hBus p q t ht0 ht1) q
  have h2 := (uDist_tendsto p q).const_mul (1 - t)
  have heq : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * dist ((uSeg hBus p q t ht0 ht1).seq k) (q.seq k)) =
      fun k : ℕ => (1 - t) * (((k + 1 : ℕ) : ℝ) * dist (p.seq k) (q.seq k)) := by
    funext k; dsimp only [uSeg]; rw [X.seg_dist_right _ _ t ht0 ht1]; ring
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma uBus {K : Type} [Field K] {X : SpectralSpace K} {m : X.carrier}
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (p q p' q' : UltraPt X m) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    uDist (uSeg hBus p q t ht0 ht1) (uSeg hBus p' q' t ht0 ht1) ≤
      (1 - t) * uDist p p' + t * uDist q q' := by
  have hL := uDist_tendsto (uSeg hBus p q t ht0 ht1) (uSeg hBus p' q' t ht0 ht1)
  have hR := ((uDist_tendsto p p').const_mul (1 - t)).add ((uDist_tendsto q q').const_mul t)
  exact le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun k => by
    dsimp only [uSeg]
    have hb := hBus (p.seq k) (q.seq k) (p'.seq k) (q'.seq k) t ht0 ht1
    have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    nlinarith)

/-- **Ultralimit prices on any finite tuple in `UltraPt X m`:**
Using `price_scale_le_sum_dist` + ultrafilter compactness (`price_basics` part (5)). -/
private lemma uPrice_exists {K : Type} [Field K] {X : SpectralSpace K} {m : X.carrier}
    {d : ℕ} (hd : 1 < d) (pts : Fin d → UltraPt X m) :
    ∃ P : Price K d hd, ∀ i j : Fin d, P.dist i j = uDist (pts i) (pts j) := by
  let Pseq : ℕ → Price K d hd := fun k =>
    (X.price hd (fun i => (pts i).seq k)).rescale ((k + 1 : ℕ) : ℝ) (by positivity)
  have hbdd_i : ∀ i : Fin d, ∃ B : ℝ, 0 ≤ B ∧
      ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * dist ((pts ⟨0, by omega⟩).seq k) ((pts i).seq k) ≤ B := by
    intro i
    obtain ⟨B, hB0, hB⟩ := uDist_bdd (pts ⟨0, by omega⟩) (pts i)
    exact ⟨B, hB0, fun k => (hB k).2⟩
  choose B hB0 hB using hbdd_i
  have hM0 : 0 ≤ ∑ i : Fin d, B i := Finset.sum_nonneg fun i _ => hB0 i
  have hscale : ∀ k : ℕ, (Pseq k).scale ≤ ∑ i : Fin d, B i := by
    intro k
    dsimp only [Pseq]
    rw [(price_basics.2.2.2.2.2.2.2.1 K hd _ _ _ MME.TensorObj.oneObj).1]
    have hps := price_scale_le_sum_dist hd (X.price hd (fun i => (pts i).seq k))
    have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    calc ((k + 1 : ℕ) : ℝ) * (X.price hd (fun i => (pts i).seq k)).scale
        ≤ ((k + 1 : ℕ) : ℝ) * ∑ i : Fin d, (X.price hd (fun i => (pts i).seq k)).dist ⟨0, by omega⟩ i :=
          mul_le_mul_of_nonneg_left hps hk
      _ = ∑ i : Fin d, ((k + 1 : ℕ) : ℝ) * dist ((pts ⟨0, by omega⟩).seq k) ((pts i).seq k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [X.price_edge]
      _ ≤ ∑ i : Fin d, B i := Finset.sum_le_sum fun i _ => hB i k
  obtain ⟨P_lim, _, _, heval⟩ :=
    price_basics.2.2.2.2.2.2.2.2 K hd natUltra Pseq (∑ i : Fin d, B i) hM0 hscale
  refine ⟨P_lim, fun i j => ?_⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := heval (edgeObj K d i j 2) (edgeObj_t_ne_zero i j (by decide))
  have h1' : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * dist ((pts i).seq k) ((pts j).seq k) * Real.log 2)
      (natUltra : Filter ℕ) (𝓝 (P_lim.dist i j * Real.log 2)) := by
    have heq : (fun k : ℕ => (Pseq k).eval (edgeObj K d i j 2)) =
        fun k : ℕ => ((k + 1 : ℕ) : ℝ) * dist ((pts i).seq k) ((pts j).seq k) * Real.log 2 := by
      funext k; dsimp only [Pseq]
      rw [(price_basics.2.2.2.2.2.2.2.1 K hd _ _ _ _).2,
        (price_basics.2.2.1 K hd _).2.2.2.2.2 i j 2 (by decide), X.price_edge]
      rw [Nat.cast_ofNat, ← mul_assoc]
    rw [heq, (price_basics.2.2.1 K hd P_lim).2.2.2.2.2 i j 2 (by decide)] at h1
    exact h1
  have h2 := (uDist_tendsto (pts i) (pts j)).mul_const (Real.log 2)
  exact mul_right_cancel₀ (ne_of_gt hlog2) (tendsto_nhds_unique h1' h2)

/-- **Segment uniqueness in `UltraPt X m` (from `price_seg_unique`):** -/
private lemma uSeg_unique {K : Type} [Field K] {X : SpectralSpace K} {m : X.carrier}
    (a b p q : UltraPt X m) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hap : uDist a p = t * uDist a b) (hpb : uDist p b = (1 - t) * uDist a b)
    (haq : uDist a q = t * uDist a b) (hqb : uDist q b = (1 - t) * uDist a b) :
    uDist p q = 0 := by
  obtain ⟨P, hP⟩ := uPrice_exists (by decide : 1 < 4) ![a, b, p, q]
  have h01 : P.dist 0 1 = uDist a b := hP 0 1
  have h02 : P.dist 0 2 = t * P.dist 0 1 := by rw [hP 0 2, h01]; exact hap
  have h21 : P.dist 2 1 = (1 - t) * P.dist 0 1 := by rw [hP 2 1, h01]; exact hpb
  have h03 : P.dist 0 3 = t * P.dist 0 1 := by rw [hP 0 3, h01]; exact haq
  have h31 : P.dist 3 1 = (1 - t) * P.dist 0 1 := by rw [hP 3 1, h01]; exact hqb
  have h23 := price_seg_unique P t ht0 ht1 h02 h21 h03 h31
  rw [hP 2 3] at h23; exact h23

/-- Rays from `m` in direction `q` at speed `dist m q` inside `UltraPt X m`. -/
private noncomputable def uRay {K : Type} [Field K] (X : SpectralSpace K) (m q : X.carrier) (r : ℝ) :
    UltraPt X m where
  seq k := X.seg m q (min (max r 0 / ((k + 1 : ℕ) : ℝ)) 1)
  bdd := by
    refine ⟨max r 0 * dist m q, fun k => ?_⟩
    have h0 : 0 ≤ min (max r 0 / ((k + 1 : ℕ) : ℝ)) 1 := le_min (by positivity) (by norm_num)
    have h1 : min (max r 0 / ((k + 1 : ℕ) : ℝ)) 1 ≤ 1 := min_le_right _ _
    rw [dist_comm, X.seg_dist_left m q _ h0 h1]
    have hle : min (max r 0 / ((k + 1 : ℕ) : ℝ)) 1 ≤ max r 0 / ((k + 1 : ℕ) : ℝ) := min_le_left _ _
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    calc ((k + 1 : ℕ) : ℝ) * (min (max r 0 / ((k + 1 : ℕ) : ℝ)) 1 * dist m q)
        ≤ ((k + 1 : ℕ) : ℝ) * (max r 0 / ((k + 1 : ℕ) : ℝ) * dist m q) := by
          gcongr
      _ = max r 0 * dist m q := by field_simp [ne_of_gt hk_pos]

private lemma uDist_uRay_same {K : Type} [Field K] (X : SpectralSpace K) (m q : X.carrier)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    uDist (uRay X m q r₁) (uRay X m q r₂) = |r₁ - r₂| * dist m q := by
  apply uDist_eq_of_tendsto_atTop
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max r₁ r₂)
  filter_upwards [Filter.eventually_ge_atTop N] with k hk
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk_gt : (N : ℝ) < ((k + 1 : ℕ) : ℝ) := by
    have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have hle1 : r₁ / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hk_pos]; linarith [le_max_left r₁ r₂, hN]
  have hle2 : r₂ / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hk_pos]; linarith [le_max_right r₁ r₂, hN]
  dsimp only [uRay]
  rw [max_eq_left hr₁, max_eq_left hr₂, min_eq_left hle1, min_eq_left hle2,
    seg_dist_between X m q (div_nonneg hr₁ (le_of_lt hk_pos)) hle1
      (div_nonneg hr₂ (le_of_lt hk_pos)) hle2]
  rw [← sub_div, abs_div, abs_of_pos hk_pos]
  field_simp [ne_of_gt hk_pos]

private lemma uDist_uRay_opp {K : Type} [Field K] (X : SpectralSpace K) (x y : X.carrier)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    let m := X.seg x y (1 / 2)
    uDist (uRay X m x r₁) (uRay X m y r₂) = (r₁ + r₂) * dist m x := by
  intro m
  apply uDist_eq_of_tendsto_atTop
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max r₁ r₂)
  filter_upwards [Filter.eventually_ge_atTop N] with k hk
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk_gt : (N : ℝ) < ((k + 1 : ℕ) : ℝ) := by
    have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have hle1 : r₁ / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hk_pos]; linarith [le_max_left r₁ r₂, hN]
  have hle2 : r₂ / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hk_pos]; linarith [le_max_right r₁ r₂, hN]
  dsimp only [uRay]
  rw [max_eq_left hr₁, max_eq_left hr₂, min_eq_left hle1, min_eq_left hle2,
    seg_midpoint_rays X x y (div_nonneg hr₁ (le_of_lt hk_pos)) hle1
      (div_nonneg hr₂ (le_of_lt hk_pos)) hle2]
  dsimp only [m]; field_simp [ne_of_gt hk_pos]

private lemma uDist_uRay_angle {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) {r : ℝ} (hr : 0 ≤ r) :
    uDist (uRay X m w r) (uRay X m z r) = angleSlope X m w z * r := by
  apply uDist_eq_of_tendsto_atTop
  simpa [uRay, max_eq_left hr] using angleSlope_tendsto X hBus m w z hr

private lemma uSeg_uRay_same {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m q : X.carrier) {r₁ r₂ s : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    uDist (uSeg hBus (uRay X m q r₁) (uRay X m q r₂) s hs0 hs1)
          (uRay X m q ((1 - s) * r₁ + s * r₂)) = 0 := by
  have hr_mid : 0 ≤ (1 - s) * r₁ + s * r₂ := by nlinarith
  refine uSeg_unique (uRay X m q r₁) (uRay X m q r₂)
    (uSeg hBus (uRay X m q r₁) (uRay X m q r₂) s hs0 hs1)
    (uRay X m q ((1 - s) * r₁ + s * r₂)) s hs0 hs1
    (uSeg_dist_left hBus _ _ s hs0 hs1)
    (uSeg_dist_right hBus _ _ s hs0 hs1) ?_ ?_
  · rw [uDist_uRay_same X m q hr₁ hr_mid, uDist_uRay_same X m q hr₁ hr₂]
    have hsub : r₁ - ((1 - s) * r₁ + s * r₂) = s * (r₁ - r₂) := by ring
    rw [hsub, abs_mul, abs_of_nonneg hs0]; ring
  · rw [uDist_uRay_same X m q hr_mid hr₂, uDist_uRay_same X m q hr₁ hr₂]
    have hsub : (1 - s) * r₁ + s * r₂ - r₂ = (1 - s) * (r₁ - r₂) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1)]; ring

/-! ## Section 4: Sector seminorm `ν_w` on `ℝ × ℝ` -/

/-- Sector point `P(p) = [σ_w(|p|), σ_z(|p|)]_{p₂ / |p|}` for `p ∈ ℝ_{≥0}^2`
(extended by clamping negative coordinates to `0`). -/
private noncomputable def sectorPt {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) (p : ℝ × ℝ) : UltraPt X m :=
  let p₁ := max p.1 0
  let p₂ := max p.2 0
  let r := p₁ + p₂
  if hr : r = 0 then uRay X m w 0
  else
    have hr_pos : 0 < r := lt_of_le_of_ne (add_nonneg (le_max_right _ _) (le_max_right _ _)) (Ne.symm hr)
    uSeg hBus (uRay X m w r) (uRay X m z r) (p₂ / r)
      (div_nonneg (le_max_right _ _) (le_of_lt hr_pos))
      ((div_le_one hr_pos).mpr (by dsimp only [r]; linarith [le_max_right p.1 0]))

private lemma uDist_sectorPt_axis1 {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) {p : ℝ × ℝ} (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) :
    uDist (uRay X m w (p.1 + p.2)) (sectorPt X hBus m w z p) = angleSlope X m w z * p.2 := by
  simp only [sectorPt, max_eq_left hp1, max_eq_left hp2]
  split_ifs with hr
  · have h2 : p.2 = 0 := by linarith
    rw [hr, h2, uDist_self, mul_zero]
  · have hr_pos : 0 < p.1 + p.2 := lt_of_le_of_ne (by linarith) (Ne.symm hr)
    rw [uSeg_dist_left, uDist_uRay_angle X hBus m w z (by linarith)]
    field_simp [ne_of_gt hr_pos]

private lemma uDist_sectorPt_axis2 {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) {p : ℝ × ℝ} (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) :
    uDist (sectorPt X hBus m w z p) (uRay X m z (p.1 + p.2)) = angleSlope X m w z * p.1 := by
  simp only [sectorPt, max_eq_left hp1, max_eq_left hp2]
  split_ifs with hr
  · have h1 : p.1 = 0 := by linarith
    rw [hr, h1, uDist_uRay_angle X hBus m w z le_rfl, mul_zero]
  · have hr_pos : 0 < p.1 + p.2 := lt_of_le_of_ne (by linarith) (Ne.symm hr)
    rw [uSeg_dist_right, uDist_uRay_angle X hBus m w z (by linarith)]
    field_simp [ne_of_gt hr_pos]; ring

private lemma sectorPt_axis1_zero {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) {r : ℝ} (hr : 0 ≤ r) :
    uDist (sectorPt X hBus m w z (r, 0)) (uRay X m w r) = 0 := by
  rw [uDist_comm]
  have h := uDist_sectorPt_axis1 X hBus m w z (p := (r, 0)) hr le_rfl
  simpa using h

private lemma sectorPt_axis2_zero {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) {r : ℝ} (hr : 0 ≤ r) :
    uDist (sectorPt X hBus m w z (0, r)) (uRay X m z r) = 0 := by
  have h := uDist_sectorPt_axis2 X hBus m w z (p := (0, r)) le_rfl hr
  simpa using h

/-- **Affine compatibility of `sectorPt`:** `[P(p), P(q)]_s = P((1 - s) p + s q)` in `X_∞`. -/
private lemma sectorPt_uSeg {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) {p q : ℝ × ℝ} {s : ℝ}
    (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) (hq1 : 0 ≤ q.1) (hq2 : 0 ≤ q.2)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let u : ℝ × ℝ := ((1 - s) * p.1 + s * q.1, (1 - s) * p.2 + s * q.2)
    uDist (uSeg hBus (sectorPt X hBus m w z p) (sectorPt X hBus m w z q) s hs0 hs1)
          (sectorPt X hBus m w z u) = 0 := by
  intro u
  set W := uSeg hBus (sectorPt X hBus m w z p) (sectorPt X hBus m w z q) s hs0 hs1
  set c := angleSlope X m w z
  have hu1 : 0 ≤ u.1 := by dsimp only [u]; nlinarith
  have hu2 : 0 ≤ u.2 := by dsimp only [u]; nlinarith
  have hru_eq : u.1 + u.2 = (1 - s) * (p.1 + p.2) + s * (q.1 + q.2) := by dsimp only [u]; ring
  have hW_le1 : uDist (uRay X m w (u.1 + u.2)) W ≤ c * u.2 := by
    have htri := uDist_triangle (uRay X m w (u.1 + u.2))
      (uSeg hBus (uRay X m w (p.1 + p.2)) (uRay X m w (q.1 + q.2)) s hs0 hs1) W
    have h0 : uDist (uRay X m w (u.1 + u.2))
        (uSeg hBus (uRay X m w (p.1 + p.2)) (uRay X m w (q.1 + q.2)) s hs0 hs1) = 0 := by
      rw [uDist_comm, hru_eq]
      exact uSeg_uRay_same X hBus m w (by linarith) (by linarith) hs0 hs1
    have hb := uBus hBus (uRay X m w (p.1 + p.2)) (uRay X m w (q.1 + q.2))
      (sectorPt X hBus m w z p) (sectorPt X hBus m w z q) s hs0 hs1
    rw [uDist_sectorPt_axis1 X hBus m w z hp1 hp2, uDist_sectorPt_axis1 X hBus m w z hq1 hq2] at hb
    dsimp only [u, c] at *
    linarith
  have hW_le2 : uDist W (uRay X m z (u.1 + u.2)) ≤ c * u.1 := by
    have htri := uDist_triangle W
      (uSeg hBus (uRay X m z (p.1 + p.2)) (uRay X m z (q.1 + q.2)) s hs0 hs1)
      (uRay X m z (u.1 + u.2))
    have h0 : uDist (uSeg hBus (uRay X m z (p.1 + p.2)) (uRay X m z (q.1 + q.2)) s hs0 hs1)
        (uRay X m z (u.1 + u.2)) = 0 := by
      rw [hru_eq]
      exact uSeg_uRay_same X hBus m z (by linarith) (by linarith) hs0 hs1
    have hb := uBus hBus (sectorPt X hBus m w z p) (sectorPt X hBus m w z q)
      (uRay X m z (p.1 + p.2)) (uRay X m z (q.1 + q.2)) s hs0 hs1
    rw [uDist_sectorPt_axis2 X hBus m w z hp1 hp2, uDist_sectorPt_axis2 X hBus m w z hq1 hq2] at hb
    dsimp only [u, c] at *
    linarith
  have hsum_ge : c * (u.1 + u.2) ≤ uDist (uRay X m w (u.1 + u.2)) W + uDist W (uRay X m z (u.1 + u.2)) := by
    have htri := uDist_triangle (uRay X m w (u.1 + u.2)) W (uRay X m z (u.1 + u.2))
    rw [uDist_uRay_angle X hBus m w z (by linarith)] at htri
    exact htri
  have hW_eq1 : uDist (uRay X m w (u.1 + u.2)) W = c * u.2 := by linarith
  have hW_eq2 : uDist W (uRay X m z (u.1 + u.2)) = c * u.1 := by linarith
  by_cases hru0 : u.1 + u.2 = 0
  · have hu10 : u.1 = 0 := by linarith
    have hu20 : u.2 = 0 := by linarith
    have hPu : uDist (uRay X m w (u.1 + u.2)) (sectorPt X hBus m w z u) = 0 := by
      rw [uDist_sectorPt_axis1 X hBus m w z hu1 hu2, hu20, mul_zero]
    have htri := uDist_triangle W (uRay X m w (u.1 + u.2)) (sectorPt X hBus m w z u)
    rw [uDist_comm W (uRay X m w (u.1 + u.2)), hW_eq1, hPu, hu20, mul_zero, zero_add] at htri
    exact le_antisymm htri (uDist_nonneg _ _)
  · have hru_pos : 0 < u.1 + u.2 := lt_of_le_of_ne (by linarith) (Ne.symm hru0)
    set t := u.2 / (u.1 + u.2)
    have ht0 : 0 ≤ t := div_nonneg hu2 (le_of_lt hru_pos)
    have ht1 : t ≤ 1 := (div_le_one hru_pos).mpr (by linarith)
    have h1mt : 1 - t = u.1 / (u.1 + u.2) := by
      dsimp only [t]; field_simp [ne_of_gt hru_pos]; ring
    have hbase : uDist (uRay X m w (u.1 + u.2)) (uRay X m z (u.1 + u.2)) = c * (u.1 + u.2) :=
      uDist_uRay_angle X hBus m w z (le_of_lt hru_pos)
    refine uSeg_unique (uRay X m w (u.1 + u.2)) (uRay X m z (u.1 + u.2))
      W (sectorPt X hBus m w z u) t ht0 ht1 ?_ ?_ ?_ ?_
    · rw [hW_eq1, hbase]; dsimp only [t]; field_simp [ne_of_gt hru_pos]
    · rw [hW_eq2, hbase, h1mt]; field_simp [ne_of_gt hru_pos]
    · rw [uDist_sectorPt_axis1 X hBus m w z hu1 hu2, hbase]
      dsimp only [t, c]; field_simp [ne_of_gt hru_pos]
    · rw [uDist_sectorPt_axis2 X hBus m w z hu1 hu2, hbase, h1mt]
      dsimp only [c]; field_simp [ne_of_gt hru_pos]

private lemma sectorPt_dist_convex {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) {p q p' q' : ℝ × ℝ} {s : ℝ}
    (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) (hq1 : 0 ≤ q.1) (hq2 : 0 ≤ q.2)
    (hp'1 : 0 ≤ p'.1) (hp'2 : 0 ≤ p'.2) (hq'1 : 0 ≤ q'.1) (hq'2 : 0 ≤ q'.2)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    uDist (sectorPt X hBus m w z ((1 - s) * p.1 + s * q.1, (1 - s) * p.2 + s * q.2))
          (sectorPt X hBus m w z ((1 - s) * p'.1 + s * q'.1, (1 - s) * p'.2 + s * q'.2)) ≤
      (1 - s) * uDist (sectorPt X hBus m w z p) (sectorPt X hBus m w z p') +
      s * uDist (sectorPt X hBus m w z q) (sectorPt X hBus m w z q') := by
  set W1 := uSeg hBus (sectorPt X hBus m w z p) (sectorPt X hBus m w z q) s hs0 hs1
  set W2 := uSeg hBus (sectorPt X hBus m w z p') (sectorPt X hBus m w z q') s hs0 hs1
  have h1 := sectorPt_uSeg X hBus m w z hp1 hp2 hq1 hq2 hs0 hs1
  have h2 := sectorPt_uSeg X hBus m w z hp'1 hp'2 hq'1 hq'2 hs0 hs1
  have hb := uBus hBus (sectorPt X hBus m w z p) (sectorPt X hBus m w z q)
    (sectorPt X hBus m w z p') (sectorPt X hBus m w z q') s hs0 hs1
  have ht1 := uDist_triangle
    (sectorPt X hBus m w z ((1 - s) * p.1 + s * q.1, (1 - s) * p.2 + s * q.2)) W1
    (sectorPt X hBus m w z ((1 - s) * p'.1 + s * q'.1, (1 - s) * p'.2 + s * q'.2))
  have ht2 := uDist_triangle W1 W2
    (sectorPt X hBus m w z ((1 - s) * p'.1 + s * q'.1, (1 - s) * p'.2 + s * q'.2))
  rw [uDist_comm _ W1] at ht1
  linarith

private lemma sectorPt_dist_line {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) {p q : ℝ × ℝ} {s : ℝ}
    (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) (hq1 : 0 ≤ q.1) (hq2 : 0 ≤ q.2)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    uDist (sectorPt X hBus m w z p)
          (sectorPt X hBus m w z ((1 - s) * p.1 + s * q.1, (1 - s) * p.2 + s * q.2)) =
      s * uDist (sectorPt X hBus m w z p) (sectorPt X hBus m w z q) := by
  set W := uSeg hBus (sectorPt X hBus m w z p) (sectorPt X hBus m w z q) s hs0 hs1
  have h0 := sectorPt_uSeg X hBus m w z hp1 hp2 hq1 hq2 hs0 hs1
  have hl := uSeg_dist_left hBus (sectorPt X hBus m w z p) (sectorPt X hBus m w z q) s hs0 hs1
  have hle : uDist (sectorPt X hBus m w z p)
      (sectorPt X hBus m w z ((1 - s) * p.1 + s * q.1, (1 - s) * p.2 + s * q.2)) ≤
      s * uDist (sectorPt X hBus m w z p) (sectorPt X hBus m w z q) := by
    have := uDist_triangle (sectorPt X hBus m w z p) W
      (sectorPt X hBus m w z ((1 - s) * p.1 + s * q.1, (1 - s) * p.2 + s * q.2))
    linarith
  have hge : s * uDist (sectorPt X hBus m w z p) (sectorPt X hBus m w z q) ≤
      uDist (sectorPt X hBus m w z p)
        (sectorPt X hBus m w z ((1 - s) * p.1 + s * q.1, (1 - s) * p.2 + s * q.2)) := by
    have := uDist_triangle (sectorPt X hBus m w z p)
      (sectorPt X hBus m w z ((1 - s) * p.1 + s * q.1, (1 - s) * p.2 + s * q.2)) W
    rw [uDist_comm (sectorPt X hBus m w z ((1 - s) * p.1 + s * q.1, (1 - s) * p.2 + s * q.2)) W] at this
    linarith
  exact le_antisymm hle hge

/-- Local translation inequality on `ℝ_{>0}^2`: for `p, q ∈ ℝ_{>0}^2`, there exists `δ > 0`
such that for all `v` with `|v.1|, |v.2| ≤ δ`, `d(P(q), P(q + v)) ≤ d(P(p), P(p + v))`. -/
private lemma sectorPt_trans_le_local {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) {p q : ℝ × ℝ}
    (hp1 : 0 < p.1) (hp2 : 0 < p.2) (hq1 : 0 < q.1) (hq2 : 0 < q.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℝ × ℝ, |v.1| ≤ δ → |v.2| ≤ δ →
      uDist (sectorPt X hBus m w z q) (sectorPt X hBus m w z (q.1 + v.1, q.2 + v.2)) ≤
        uDist (sectorPt X hBus m w z p) (sectorPt X hBus m w z (p.1 + v.1, p.2 + v.2)) := by
  -- Choose `t = 1 - s ∈ (0, 1)` small enough so `q - t * p ∈ ℝ_{>0}^2`.
  set t := min (1 / 2 : ℝ) (min (q.1 / (2 * p.1)) (q.2 / (2 * p.2)))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht1 : t < 1 := by linarith
  set s := 1 - t
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 := by linarith
  set ζ : ℝ × ℝ := ((q.1 - t * p.1) / s, (q.2 - t * p.2) / s)
  have ht_p1 : t * p.1 ≤ q.1 / 2 := by
    have hle : t ≤ q.1 / (2 * p.1) := le_trans (min_le_right _ _) (min_le_left _ _)
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * p.1)).mp hle
    linarith
  have ht_p2 : t * p.2 ≤ q.2 / 2 := by
    have hle : t ≤ q.2 / (2 * p.2) := le_trans (min_le_right _ _) (min_le_right _ _)
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * p.2)).mp hle
    linarith
  have hζ1 : 0 < ζ.1 := div_pos (by linarith) hs0
  have hζ2 : 0 < ζ.2 := div_pos (by linarith) hs0
  -- Choose `δ > 0` small enough so `p + (1/t) v ∈ ℝ_{>0}^2` and `q + v ∈ ℝ_{>0}^2`.
  set δ := min (min (t * p.1 / 2) (t * p.2 / 2)) (min (q.1 / 2) (q.2 / 2))
  refine ⟨δ, by positivity, fun v hv1 hv2 => ?_⟩
  have hv1_tp : |v.1| ≤ t * p.1 / 2 := le_trans hv1 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hv2_tp : |v.2| ≤ t * p.2 / 2 := le_trans hv2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hv1_q : |v.1| ≤ q.1 / 2 := le_trans hv1 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hv2_q : |v.2| ≤ q.2 / 2 := le_trans hv2 (le_trans (min_le_right _ _) (min_le_right _ _))
  set p' : ℝ × ℝ := (p.1 + v.1 / t, p.2 + v.2 / t)
  have hp'1 : 0 ≤ p'.1 := by
    have h1 := (abs_le.mp hv1_tp).1
    have h2 : -(p.1 / 2) ≤ v.1 / t := (le_div_iff₀ ht_pos).mpr (by linarith)
    dsimp only [p']; linarith
  have hp'2 : 0 ≤ p'.2 := by
    have h1 := (abs_le.mp hv2_tp).1
    have h2 : -(p.2 / 2) ≤ v.2 / t := (le_div_iff₀ ht_pos).mpr (by linarith)
    dsimp only [p']; linarith
  have hs0' : 1 - t ≠ 0 := by linarith
  have hq_eq : ((1 - s) * p.1 + s * ζ.1, (1 - s) * p.2 + s * ζ.2) = q := by
    ext <;> dsimp only [ζ, s] <;> field_simp [hs0'] <;> ring
  have hqv_eq : ((1 - s) * p'.1 + s * ζ.1, (1 - s) * p'.2 + s * ζ.2) = (q.1 + v.1, q.2 + v.2) := by
    ext <;> dsimp only [p', ζ, s] <;> field_simp [hs0', ne_of_gt ht_pos] <;> ring
  have hconv := sectorPt_dist_convex X hBus m w z (le_of_lt hp1) (le_of_lt hp2)
    (le_of_lt hζ1) (le_of_lt hζ2) hp'1 hp'2 (le_of_lt hζ1) (le_of_lt hζ2) (le_of_lt hs0) hs1
  rw [hq_eq, hqv_eq, uDist_self, mul_zero, add_zero] at hconv
  have hpv_eq : ((1 - t) * p.1 + t * p'.1, (1 - t) * p.2 + t * p'.2) = (p.1 + v.1, p.2 + v.2) := by
    ext <;> dsimp only [p'] <;> field_simp [ne_of_gt ht_pos] <;> ring
  have hline := sectorPt_dist_line X hBus m w z (le_of_lt hp1) (le_of_lt hp2) hp'1 hp'2
    (le_of_lt ht_pos) (le_of_lt ht1)
  rw [hpv_eq] at hline
  have h1ms : 1 - s = t := by dsimp only [s]; ring
  rw [h1ms] at hconv
  linarith

/-- Global translation invariance on `ℝ_{>0}^2`: for `p, q, p + v, q + v ∈ ℝ_{>0}^2`,
`d(P(p), P(p + v)) = d(P(q), P(q + v))`. -/
private lemma sectorPt_trans_eq {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) {p q v : ℝ × ℝ}
    (hp1 : 0 < p.1) (hp2 : 0 < p.2) (hq1 : 0 < q.1) (hq2 : 0 < q.2)
    (hpv1 : 0 ≤ p.1 + v.1) (hpv2 : 0 ≤ p.2 + v.2)
    (hqv1 : 0 ≤ q.1 + v.1) (hqv2 : 0 ≤ q.2 + v.2) :
    uDist (sectorPt X hBus m w z p) (sectorPt X hBus m w z (p.1 + v.1, p.2 + v.2)) =
      uDist (sectorPt X hBus m w z q) (sectorPt X hBus m w z (q.1 + v.1, q.2 + v.2)) := by
  obtain ⟨δ₁, hδ₁, hle₁⟩ := sectorPt_trans_le_local X hBus m w z hp1 hp2 hq1 hq2
  obtain ⟨δ₂, hδ₂, hle₂⟩ := sectorPt_trans_le_local X hBus m w z hq1 hq2 hp1 hp2
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set r := min (1 : ℝ) (δ / (|v.1| + |v.2| + 1))
  have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrv1 : |r * v.1| ≤ δ := by
    rw [abs_mul, abs_of_pos hr_pos]
    have hle : r ≤ δ / (|v.1| + |v.2| + 1) := min_le_right _ _
    have hden : 0 < |v.1| + |v.2| + 1 := by positivity
    have := (le_div_iff₀ hden).mp hle
    nlinarith [abs_nonneg v.1, abs_nonneg v.2]
  have hrv2 : |r * v.2| ≤ δ := by
    rw [abs_mul, abs_of_pos hr_pos]
    have hle : r ≤ δ / (|v.1| + |v.2| + 1) := min_le_right _ _
    have hden : 0 < |v.1| + |v.2| + 1 := by positivity
    have := (le_div_iff₀ hden).mp hle
    nlinarith [abs_nonneg v.1, abs_nonneg v.2]
  have hsmall_eq :
      uDist (sectorPt X hBus m w z p) (sectorPt X hBus m w z (p.1 + r * v.1, p.2 + r * v.2)) =
      uDist (sectorPt X hBus m w z q) (sectorPt X hBus m w z (q.1 + r * v.1, q.2 + r * v.2)) :=
    le_antisymm
      (hle₂ (r * v.1, r * v.2) (le_trans hrv1 (min_le_right _ _)) (le_trans hrv2 (min_le_right _ _)))
      (hle₁ (r * v.1, r * v.2) (le_trans hrv1 (min_le_left _ _)) (le_trans hrv2 (min_le_left _ _)))
  have hlp := sectorPt_dist_line X hBus m w z (p := p) (q := (p.1 + v.1, p.2 + v.2))
    (le_of_lt hp1) (le_of_lt hp2) hpv1 hpv2 (le_of_lt hr_pos) hr1
  have hlq := sectorPt_dist_line X hBus m w z (p := q) (q := (q.1 + v.1, q.2 + v.2))
    (le_of_lt hq1) (le_of_lt hq2) hqv1 hqv2 (le_of_lt hr_pos) hr1
  have hp_id : ((1 - r) * p.1 + r * (p.1 + v.1), (1 - r) * p.2 + r * (p.2 + v.2)) =
      (p.1 + r * v.1, p.2 + r * v.2) := by ext <;> ring
  have hq_id : ((1 - r) * q.1 + r * (q.1 + v.1), (1 - r) * q.2 + r * (q.2 + v.2)) =
      (q.1 + r * v.1, q.2 + r * v.2) := by ext <;> ring
  rw [hp_id] at hlp; rw [hq_id] at hlq
  rw [hlp, hlq] at hsmall_eq
  exact mul_left_cancel₀ (ne_of_gt hr_pos) hsmall_eq

/-- Sector seminorm `ν_w : ℝ × ℝ → ℝ` extracted from the ultralimit sector `sectorPt`. -/
private noncomputable def sectorNorm {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) (v : ℝ × ℝ) : ℝ :=
  let R := |v.1| + |v.2| + 1
  R * uDist (sectorPt X hBus m w z (1, 1))
            (sectorPt X hBus m w z (1 + v.1 / R, 1 + v.2 / R))

private lemma sectorNorm_eq_scale {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) {p v : ℝ × ℝ} {R : ℝ}
    (hp1 : 0 < p.1) (hp2 : 0 < p.2) (hR : 0 < R)
    (hpv1 : 0 ≤ p.1 + v.1 / R) (hpv2 : 0 ≤ p.2 + v.2 / R) :
    sectorNorm X hBus m w z v =
      R * uDist (sectorPt X hBus m w z p)
                (sectorPt X hBus m w z (p.1 + v.1 / R, p.2 + v.2 / R)) := by
  dsimp only [sectorNorm]
  set R0 := |v.1| + |v.2| + 1
  have hR0 : 0 < R0 := by positivity
  set M := max R0 R
  have hM : 0 < M := lt_of_lt_of_le hR0 (le_max_left _ _)
  have h1v1 : 0 ≤ (1 : ℝ) + v.1 / R0 := by
    have hle : |v.1| ≤ R0 := by dsimp only [R0]; linarith [abs_nonneg v.2]
    have := (abs_le.mp hle).1
    have : -1 ≤ v.1 / R0 := (le_div_iff₀ hR0).mpr (by linarith)
    linarith
  have h1v2 : 0 ≤ (1 : ℝ) + v.2 / R0 := by
    have hle : |v.2| ≤ R0 := by dsimp only [R0]; linarith [abs_nonneg v.1]
    have := (abs_le.mp hle).1
    have : -1 ≤ v.2 / R0 := (le_div_iff₀ hR0).mpr (by linarith)
    linarith
  have hl0 := sectorPt_dist_line X hBus m w z (p := (1, 1)) (q := (1 + v.1 / R0, 1 + v.2 / R0))
    (by norm_num) (by norm_num) h1v1 h1v2
    (div_nonneg (le_of_lt hR0) (le_of_lt hM)) ((div_le_one hM).mpr (le_max_left _ _))
  have hl1 := sectorPt_dist_line X hBus m w z (p := p) (q := (p.1 + v.1 / R, p.2 + v.2 / R))
    (le_of_lt hp1) (le_of_lt hp2) hpv1 hpv2
    (div_nonneg (le_of_lt hR) (le_of_lt hM)) ((div_le_one hM).mpr (le_max_right _ _))
  have hid0 : ((1 - R0 / M) * 1 + (R0 / M) * (1 + v.1 / R0),
               (1 - R0 / M) * 1 + (R0 / M) * (1 + v.2 / R0)) = (1 + v.1 / M, 1 + v.2 / M) := by
    ext <;> field_simp [ne_of_gt hR0, ne_of_gt hM] <;> ring
  have hid1 : ((1 - R / M) * p.1 + (R / M) * (p.1 + v.1 / R),
               (1 - R / M) * p.2 + (R / M) * (p.2 + v.2 / R)) = (p.1 + v.1 / M, p.2 + v.2 / M) := by
    ext <;> field_simp [ne_of_gt hR, ne_of_gt hM] <;> ring
  rw [hid0] at hl0; rw [hid1] at hl1
  have h1M1 : 0 ≤ (1 : ℝ) + v.1 / M := by
    have hle : R0 / M ≤ 1 := (div_le_one hM).mpr (le_max_left _ _)
    have h0 : 0 ≤ R0 / M := div_nonneg (le_of_lt hR0) (le_of_lt hM)
    have : 1 + v.1 / M = (1 - R0 / M) * 1 + (R0 / M) * (1 + v.1 / R0) := by
      field_simp [ne_of_gt hR0, ne_of_gt hM]; ring
    rw [this]; nlinarith
  have h1M2 : 0 ≤ (1 : ℝ) + v.2 / M := by
    have hle : R0 / M ≤ 1 := (div_le_one hM).mpr (le_max_left _ _)
    have h0 : 0 ≤ R0 / M := div_nonneg (le_of_lt hR0) (le_of_lt hM)
    have : 1 + v.2 / M = (1 - R0 / M) * 1 + (R0 / M) * (1 + v.2 / R0) := by
      field_simp [ne_of_gt hR0, ne_of_gt hM]; ring
    rw [this]; nlinarith
  have hpM1 : 0 ≤ p.1 + v.1 / M := by
    have hle : R / M ≤ 1 := (div_le_one hM).mpr (le_max_right _ _)
    have h0 : 0 ≤ R / M := div_nonneg (le_of_lt hR) (le_of_lt hM)
    have : p.1 + v.1 / M = (1 - R / M) * p.1 + (R / M) * (p.1 + v.1 / R) := by
      field_simp [ne_of_gt hR, ne_of_gt hM]; ring
    rw [this]; nlinarith
  have hpM2 : 0 ≤ p.2 + v.2 / M := by
    have hle : R / M ≤ 1 := (div_le_one hM).mpr (le_max_right _ _)
    have h0 : 0 ≤ R / M := div_nonneg (le_of_lt hR) (le_of_lt hM)
    have : p.2 + v.2 / M = (1 - R / M) * p.2 + (R / M) * (p.2 + v.2 / R) := by
      field_simp [ne_of_gt hR, ne_of_gt hM]; ring
    rw [this]; nlinarith
  have htr := sectorPt_trans_eq X hBus m w z (p := (1, 1)) (q := p) (v := (v.1 / M, v.2 / M))
    (by norm_num) (by norm_num) hp1 hp2 h1M1 h1M2 hpM1 hpM2
  rw [hl0, hl1] at htr
  have hmul := congrArg (M * ·) htr
  have hL : M * (R0 / M * uDist (sectorPt X hBus m w z (1, 1))
      (sectorPt X hBus m w z (1 + v.1 / R0, 1 + v.2 / R0))) =
      R0 * uDist (sectorPt X hBus m w z (1, 1))
      (sectorPt X hBus m w z (1 + v.1 / R0, 1 + v.2 / R0)) := by field_simp [ne_of_gt hM]
  have hR' : M * (R / M * uDist (sectorPt X hBus m w z p)
      (sectorPt X hBus m w z (p.1 + v.1 / R, p.2 + v.2 / R))) =
      R * uDist (sectorPt X hBus m w z p)
      (sectorPt X hBus m w z (p.1 + v.1 / R, p.2 + v.2 / R)) := by field_simp [ne_of_gt hM]
  linarith

private lemma sectorNorm_nonneg {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) (v : ℝ × ℝ) : 0 ≤ sectorNorm X hBus m w z v := by
  dsimp only [sectorNorm]
  exact mul_nonneg (by positivity) (uDist_nonneg _ _)

private lemma sectorNorm_zero {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) : sectorNorm X hBus m w z (0, 0) = 0 := by
  simp [sectorNorm, uDist_self]

private lemma sectorNorm_eq_uDist_pos {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) {p q : ℝ × ℝ}
    (hp1 : 0 < p.1) (hp2 : 0 < p.2) (hq1 : 0 ≤ q.1) (hq2 : 0 ≤ q.2) :
    uDist (sectorPt X hBus m w z p) (sectorPt X hBus m w z q) =
      sectorNorm X hBus m w z (q.1 - p.1, q.2 - p.2) := by
  have h := sectorNorm_eq_scale X hBus m w z (p := p) (v := (q.1 - p.1, q.2 - p.2)) (R := 1)
    hp1 hp2 (by norm_num) (by linarith) (by linarith)
  simpa using h.symm

private lemma sectorNorm_neg {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) (v : ℝ × ℝ) :
    sectorNorm X hBus m w z (-v.1, -v.2) = sectorNorm X hBus m w z v := by
  set R := |v.1| + |v.2| + 2
  have hR : 0 < R := by positivity
  have hp1 : 0 < (1 : ℝ) + v.1 / R := by
    have : -1 < v.1 / R := (lt_div_iff₀ hR).mpr (by
      have := (abs_le.mp (le_rfl : |v.1| ≤ |v.1|)).1; dsimp only [R]; linarith [abs_nonneg v.2])
    linarith
  have hp2 : 0 < (1 : ℝ) + v.2 / R := by
    have : -1 < v.2 / R := (lt_div_iff₀ hR).mpr (by
      have := (abs_le.mp (le_rfl : |v.2| ≤ |v.2|)).1; dsimp only [R]; linarith [abs_nonneg v.1])
    linarith
  have h1 := sectorNorm_eq_scale X hBus m w z (p := (1, 1)) (v := v) (R := R)
    (by norm_num) (by norm_num) hR (le_of_lt hp1) (le_of_lt hp2)
  have h2 := sectorNorm_eq_scale X hBus m w z (p := (1 + v.1 / R, 1 + v.2 / R))
    (v := (-v.1, -v.2)) (R := R) hp1 hp2 hR
    (by dsimp only; rw [show 1 + v.1 / R + -v.1 / R = 1 by ring]; norm_num)
    (by dsimp only; rw [show 1 + v.2 / R + -v.2 / R = 1 by ring]; norm_num)
  have heq : (1 + v.1 / R + -v.1 / R, 1 + v.2 / R + -v.2 / R) = (1, 1) := by ext <;> ring
  rw [heq, uDist_comm] at h2
  linarith

private lemma sectorNorm_smul {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) (a : ℝ) (v : ℝ × ℝ) :
    sectorNorm X hBus m w z (a * v.1, a * v.2) = |a| * sectorNorm X hBus m w z v := by
  have hpos : ∀ {c : ℝ}, 0 < c →
      sectorNorm X hBus m w z (c * v.1, c * v.2) = c * sectorNorm X hBus m w z v := by
    intro c hc
    set R := |v.1| + |v.2| + 1
    have hR : 0 < R := by positivity
    have h1v1 : 0 ≤ (1 : ℝ) + v.1 / R := by
      have := (abs_le.mp (show |v.1| ≤ R by dsimp only [R]; linarith [abs_nonneg v.2])).1
      have : -1 ≤ v.1 / R := (le_div_iff₀ hR).mpr (by linarith)
      linarith
    have h1v2 : 0 ≤ (1 : ℝ) + v.2 / R := by
      have := (abs_le.mp (show |v.2| ≤ R by dsimp only [R]; linarith [abs_nonneg v.1])).1
      have : -1 ≤ v.2 / R := (le_div_iff₀ hR).mpr (by linarith)
      linarith
    have h1 := sectorNorm_eq_scale X hBus m w z (p := (1, 1)) (v := (c * v.1, c * v.2)) (R := c * R)
      (by norm_num) (by norm_num) (mul_pos hc hR)
      (by have : c * v.1 / (c * R) = v.1 / R := mul_div_mul_left v.1 R (ne_of_gt hc); linarith)
      (by have : c * v.2 / (c * R) = v.2 / R := mul_div_mul_left v.2 R (ne_of_gt hc); linarith)
    have h2 := sectorNorm_eq_scale X hBus m w z (p := (1, 1)) (v := v) (R := R)
      (by norm_num) (by norm_num) hR h1v1 h1v2
    rw [mul_div_mul_left v.1 R (ne_of_gt hc), mul_div_mul_left v.2 R (ne_of_gt hc)] at h1
    rw [h1, h2]; ring
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hneg := sectorNorm_neg X hBus m w z (-a * v.1, -a * v.2)
    have heq : (-(-a * v.1), -(-a * v.2)) = (a * v.1, a * v.2) := by ext <;> ring
    rw [heq] at hneg
    rw [hneg, hpos (neg_pos.mpr ha), abs_of_neg ha]
  · simp [sectorNorm_zero]
  · rw [hpos ha, abs_of_pos ha]

private lemma sectorNorm_add {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) (u v : ℝ × ℝ) :
    sectorNorm X hBus m w z (u.1 + v.1, u.2 + v.2) ≤
      sectorNorm X hBus m w z u + sectorNorm X hBus m w z v := by
  set R := |u.1| + |u.2| + |v.1| + |v.2| + 2
  have hR : 0 < R := by positivity
  have hu1 : 0 < (1 : ℝ) + u.1 / R := by
    have : -1 < u.1 / R := (lt_div_iff₀ hR).mpr (by
      have := (abs_le.mp (le_rfl : |u.1| ≤ |u.1|)).1
      dsimp only [R]; linarith [abs_nonneg u.2, abs_nonneg v.1, abs_nonneg v.2])
    linarith
  have hu2 : 0 < (1 : ℝ) + u.2 / R := by
    have : -1 < u.2 / R := (lt_div_iff₀ hR).mpr (by
      have := (abs_le.mp (le_rfl : |u.2| ≤ |u.2|)).1
      dsimp only [R]; linarith [abs_nonneg u.1, abs_nonneg v.1, abs_nonneg v.2])
    linarith
  have huv1 : 0 ≤ (1 : ℝ) + (u.1 + v.1) / R := by
    have : -1 ≤ (u.1 + v.1) / R := (le_div_iff₀ hR).mpr (by
      have := (abs_le.mp (le_rfl : |u.1| ≤ |u.1|)).1
      have := (abs_le.mp (le_rfl : |v.1| ≤ |v.1|)).1
      dsimp only [R]; linarith [abs_nonneg u.2, abs_nonneg v.2])
    linarith
  have huv2 : 0 ≤ (1 : ℝ) + (u.2 + v.2) / R := by
    have : -1 ≤ (u.2 + v.2) / R := (le_div_iff₀ hR).mpr (by
      have := (abs_le.mp (le_rfl : |u.2| ≤ |u.2|)).1
      have := (abs_le.mp (le_rfl : |v.2| ≤ |v.2|)).1
      dsimp only [R]; linarith [abs_nonneg u.1, abs_nonneg v.1])
    linarith
  have h1 := sectorNorm_eq_scale X hBus m w z (p := (1, 1)) (v := (u.1 + v.1, u.2 + v.2)) (R := R)
    (by norm_num) (by norm_num) hR huv1 huv2
  have h2 := sectorNorm_eq_scale X hBus m w z (p := (1, 1)) (v := u) (R := R)
    (by norm_num) (by norm_num) hR (le_of_lt hu1) (le_of_lt hu2)
  have h3 := sectorNorm_eq_scale X hBus m w z (p := (1 + u.1 / R, 1 + u.2 / R)) (v := v) (R := R)
    hu1 hu2 hR
    (by dsimp only; rw [show 1 + u.1 / R + v.1 / R = 1 + (u.1 + v.1) / R by ring]; exact huv1)
    (by dsimp only; rw [show 1 + u.2 / R + v.2 / R = 1 + (u.2 + v.2) / R by ring]; exact huv2)
  have heq : (1 + u.1 / R + v.1 / R, 1 + u.2 / R + v.2 / R) =
      (1 + (u.1 + v.1) / R, 1 + (u.2 + v.2) / R) := by ext <;> ring
  rw [heq] at h3
  have htri := uDist_triangle
    (sectorPt X hBus m w z (1, 1))
    (sectorPt X hBus m w z (1 + u.1 / R, 1 + u.2 / R))
    (sectorPt X hBus m w z (1 + (u.1 + v.1) / R, 1 + (u.2 + v.2) / R))
  rw [h1, h2, h3]
  nlinarith

/-- Extension of `uDist (sectorPt p) (sectorPt q) = sectorNorm (q - p)` to all of `ℝ_{≥0}^2`
(including the boundary axes!). -/
private lemma sectorNorm_eq_uDist_nonneg {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) {p q : ℝ × ℝ}
    (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) (hq1 : 0 ≤ q.1) (hq2 : 0 ≤ q.2) :
    uDist (sectorPt X hBus m w z p) (sectorPt X hBus m w z q) =
      sectorNorm X hBus m w z (q.1 - p.1, q.2 - p.2) := by
  set Cp := uDist (sectorPt X hBus m w z p) (sectorPt X hBus m w z (p.1 + 1, p.2 + 1))
  set Cq := uDist (sectorPt X hBus m w z q) (sectorPt X hBus m w z (q.1 + 1, q.2 + 1))
  have hCp : 0 ≤ Cp := uDist_nonneg _ _
  have hCq : 0 ≤ Cq := uDist_nonneg _ _
  have hclose : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      |uDist (sectorPt X hBus m w z p) (sectorPt X hBus m w z q) -
        sectorNorm X hBus m w z (q.1 - p.1, q.2 - p.2)| ≤ ε * (Cp + Cq) := by
    intro ε hε hε1
    set pε : ℝ × ℝ := (p.1 + ε, p.2 + ε)
    set qε : ℝ × ℝ := (q.1 + ε, q.2 + ε)
    have hdp : uDist (sectorPt X hBus m w z p) (sectorPt X hBus m w z pε) = ε * Cp := by
      have h := sectorPt_dist_line X hBus m w z (p := p) (q := (p.1 + 1, p.2 + 1)) hp1 hp2
        (by dsimp only; linarith) (by dsimp only; linarith) (le_of_lt hε) hε1
      have hid : ((1 - ε) * p.1 + ε * (p.1 + 1), (1 - ε) * p.2 + ε * (p.2 + 1)) = pε := by
        ext <;> dsimp only [pε] <;> ring
      rw [hid] at h; exact h
    have hdq : uDist (sectorPt X hBus m w z q) (sectorPt X hBus m w z qε) = ε * Cq := by
      have h := sectorPt_dist_line X hBus m w z (p := q) (q := (q.1 + 1, q.2 + 1)) hq1 hq2
        (by dsimp only; linarith) (by dsimp only; linarith) (le_of_lt hε) hε1
      have hid : ((1 - ε) * q.1 + ε * (q.1 + 1), (1 - ε) * q.2 + ε * (q.2 + 1)) = qε := by
        ext <;> dsimp only [qε] <;> ring
      rw [hid] at h; exact h
    have hpos := sectorNorm_eq_uDist_pos X hBus m w z (p := pε) (q := qε)
      (by dsimp only [pε]; linarith) (by dsimp only [pε]; linarith)
      (by dsimp only [qε]; linarith) (by dsimp only [qε]; linarith)
    have hdiff : (qε.1 - pε.1, qε.2 - pε.2) = (q.1 - p.1, q.2 - p.2) := by
      ext <;> dsimp only [pε, qε] <;> ring
    rw [hdiff] at hpos
    have ht1 := uDist_triangle (sectorPt X hBus m w z p) (sectorPt X hBus m w z pε)
      (sectorPt X hBus m w z q)
    have ht2 := uDist_triangle (sectorPt X hBus m w z pε) (sectorPt X hBus m w z qε)
      (sectorPt X hBus m w z q)
    have ht3 := uDist_triangle (sectorPt X hBus m w z pε) (sectorPt X hBus m w z p)
      (sectorPt X hBus m w z qε)
    have ht4 := uDist_triangle (sectorPt X hBus m w z p) (sectorPt X hBus m w z q)
      (sectorPt X hBus m w z qε)
    rw [uDist_comm (sectorPt X hBus m w z qε) (sectorPt X hBus m w z q)] at ht2
    rw [uDist_comm (sectorPt X hBus m w z pε) (sectorPt X hBus m w z p)] at ht3
    rw [abs_le]; constructor <;> linarith
  by_contra hne
  have hpos : 0 < |uDist (sectorPt X hBus m w z p) (sectorPt X hBus m w z q) -
      sectorNorm X hBus m w z (q.1 - p.1, q.2 - p.2)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set ε := min (1 : ℝ) (|uDist (sectorPt X hBus m w z p) (sectorPt X hBus m w z q) -
      sectorNorm X hBus m w z (q.1 - p.1, q.2 - p.2)| / (2 * (Cp + Cq + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hpos (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hcl := hclose ε hε hε1
  have hle : ε ≤ |uDist (sectorPt X hBus m w z p) (sectorPt X hBus m w z q) -
      sectorNorm X hBus m w z (q.1 - p.1, q.2 - p.2)| / (2 * (Cp + Cq + 1)) := min_le_right _ _
  have hmul : ε * (2 * (Cp + Cq + 1)) ≤ |uDist (sectorPt X hBus m w z p) (sectorPt X hBus m w z q) -
      sectorNorm X hBus m w z (q.1 - p.1, q.2 - p.2)| :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Cp + Cq + 1))).mp hle
  nlinarith

/-- Values of `sectorNorm` on the basis vectors `(1, 0)` and `(0, 1)` and on `(1, -1)`. -/
private lemma sectorNorm_e1 {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) :
    sectorNorm X hBus m w z (1, 0) = dist m w := by
  have h := sectorNorm_eq_uDist_nonneg X hBus m w z (p := (0, 0)) (q := (1, 0))
    le_rfl le_rfl (by norm_num) le_rfl
  simp only [sub_zero] at h
  rw [← h]
  have h0 := sectorPt_axis1_zero X hBus m w z le_rfl
  have h1 := sectorPt_axis1_zero X hBus m w z (by norm_num : (0 : ℝ) ≤ 1)
  have hd := uDist_uRay_same X m w le_rfl (by norm_num : (0 : ℝ) ≤ 1)
  simp only [zero_sub, abs_neg, abs_one, one_mul] at hd
  have t1 := uDist_triangle (sectorPt X hBus m w z (0, 0)) (uRay X m w 0)
    (sectorPt X hBus m w z (1, 0))
  have t2 := uDist_triangle (uRay X m w 0) (uRay X m w 1) (sectorPt X hBus m w z (1, 0))
  have t3 := uDist_triangle (uRay X m w 0) (sectorPt X hBus m w z (0, 0)) (uRay X m w 1)
  have t4 := uDist_triangle (sectorPt X hBus m w z (0, 0)) (sectorPt X hBus m w z (1, 0)) (uRay X m w 1)
  rw [uDist_comm (uRay X m w 1) (sectorPt X hBus m w z (1, 0))] at t2
  rw [uDist_comm (uRay X m w 0) (sectorPt X hBus m w z (0, 0))] at t3
  linarith

private lemma sectorNorm_e2 {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) :
    sectorNorm X hBus m w z (0, 1) = dist m z := by
  have h := sectorNorm_eq_uDist_nonneg X hBus m w z (p := (0, 0)) (q := (0, 1))
    le_rfl le_rfl le_rfl (by norm_num)
  simp only [sub_zero] at h
  rw [← h]
  have h0 := sectorPt_axis2_zero X hBus m w z le_rfl
  have h1 := sectorPt_axis2_zero X hBus m w z (by norm_num : (0 : ℝ) ≤ 1)
  have hd := uDist_uRay_same X m z le_rfl (by norm_num : (0 : ℝ) ≤ 1)
  simp only [zero_sub, abs_neg, abs_one, one_mul] at hd
  have t1 := uDist_triangle (sectorPt X hBus m w z (0, 0)) (uRay X m z 0)
    (sectorPt X hBus m w z (0, 1))
  have t2 := uDist_triangle (uRay X m z 0) (uRay X m z 1) (sectorPt X hBus m w z (0, 1))
  have t3 := uDist_triangle (uRay X m z 0) (sectorPt X hBus m w z (0, 0)) (uRay X m z 1)
  have t4 := uDist_triangle (sectorPt X hBus m w z (0, 0)) (sectorPt X hBus m w z (0, 1)) (uRay X m z 1)
  rw [uDist_comm (uRay X m z 1) (sectorPt X hBus m w z (0, 1))] at t2
  rw [uDist_comm (uRay X m z 0) (sectorPt X hBus m w z (0, 0))] at t3
  linarith

private lemma sectorNorm_ray_dist {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    uDist (uRay X m w r₁) (uRay X m z r₂) = sectorNorm X hBus m w z (r₁, -r₂) := by
  have h := sectorNorm_eq_uDist_nonneg X hBus m w z (p := (0, r₂)) (q := (r₁, 0))
    le_rfl hr₂ hr₁ le_rfl
  have hdiff : (r₁ - 0, 0 - r₂) = (r₁, -r₂) := by ext <;> ring
  rw [hdiff, uDist_comm] at h
  rw [← h]
  have ha1 := sectorPt_axis1_zero X hBus m w z hr₁
  have ha2 := sectorPt_axis2_zero X hBus m w z hr₂
  have t1 := uDist_triangle (uRay X m w r₁) (sectorPt X hBus m w z (r₁, 0)) (uRay X m z r₂)
  have t2 := uDist_triangle (sectorPt X hBus m w z (r₁, 0)) (sectorPt X hBus m w z (0, r₂)) (uRay X m z r₂)
  have t3 := uDist_triangle (sectorPt X hBus m w z (r₁, 0)) (uRay X m w r₁) (sectorPt X hBus m w z (0, r₂))
  have t4 := uDist_triangle (uRay X m w r₁) (uRay X m z r₂) (sectorPt X hBus m w z (0, r₂))
  rw [uDist_comm (uRay X m w r₁) (sectorPt X hBus m w z (r₁, 0))] at t1
  rw [uDist_comm (uRay X m z r₂) (sectorPt X hBus m w z (0, r₂))] at t4
  linarith

/-! ## Section 5: 2D normed planes obeying wire crossing are Euclidean -/

/-- Standard Euclidean dot product on `ℝ × ℝ`. -/
private def dot2 (a b : ℝ × ℝ) : ℝ := a.1 * b.1 + a.2 * b.2

/-- A genuine norm on `ℝ × ℝ`. -/
private structure PlaneNorm where
  ν : ℝ × ℝ → ℝ
  nonneg : ∀ v, 0 ≤ ν v
  zero : ν (0, 0) = 0
  neg : ∀ v, ν (-v.1, -v.2) = ν v
  smul : ∀ (a : ℝ) (v : ℝ × ℝ), ν (a * v.1, a * v.2) = |a| * ν v
  add : ∀ u v, ν (u.1 + v.1, u.2 + v.2) ≤ ν u + ν v
  pos : ∀ v, v ≠ (0, 0) → 0 < ν v

private lemma PlaneNorm.sub_le (N : PlaneNorm) (u v : ℝ × ℝ) :
    |N.ν u - N.ν v| ≤ N.ν (u.1 - v.1, u.2 - v.2) := by
  have h1 := N.add v (u.1 - v.1, u.2 - v.2)
  have h1' : (v.1 + (u.1 - v.1), v.2 + (u.2 - v.2)) = u := by ext <;> ring
  rw [h1'] at h1
  have h2 := N.add u (v.1 - u.1, v.2 - u.2)
  have h2' : (u.1 + (v.1 - u.1), u.2 + (v.2 - u.2)) = v := by ext <;> ring
  rw [h2'] at h2
  have hneg := N.neg (u.1 - v.1, u.2 - v.2)
  have hneg' : (-(u.1 - v.1), -(u.2 - v.2)) = (v.1 - u.1, v.2 - u.2) := by ext <;> ring
  rw [hneg'] at hneg
  rw [abs_le]; constructor <;> linarith

private lemma PlaneNorm.le_mul_linf (N : PlaneNorm) (v : ℝ × ℝ) :
    N.ν v ≤ (N.ν (1, 0) + N.ν (0, 1)) * max |v.1| |v.2| := by
  have hsplit : v = (v.1 * 1 + v.2 * 0, v.1 * 0 + v.2 * 1) := by ext <;> ring
  have h1 := N.add (v.1 * 1, v.1 * 0) (v.2 * 0, v.2 * 1)
  rw [← hsplit, N.smul v.1 (1, 0), N.smul v.2 (0, 1)] at h1
  have hle1 : |v.1| * N.ν (1, 0) ≤ max |v.1| |v.2| * N.ν (1, 0) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (N.nonneg _)
  have hle2 : |v.2| * N.ν (0, 1) ≤ max |v.1| |v.2| * N.ν (0, 1) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (N.nonneg _)
  linarith

private lemma PlaneNorm.continuous (N : PlaneNorm) : Continuous N.ν := by
  rw [Metric.continuous_iff]
  intro u ε hε
  set M := N.ν (1, 0) + N.ν (0, 1) + 1
  have hM : 0 < M := by linarith [N.nonneg (1, 0), N.nonneg (0, 1)]
  refine ⟨ε / M, div_pos hε hM, fun v hv => ?_⟩
  rw [Real.dist_eq]
  have hsub := N.sub_le v u
  have hle := N.le_mul_linf (v.1 - u.1, v.2 - u.2)
  have hdist : max |v.1 - u.1| |v.2 - u.2| = dist v u := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rw [hdist] at hle
  have h1 : (N.ν (1, 0) + N.ν (0, 1)) * dist v u < M * (ε / M) := by
    have hnn : 0 ≤ N.ν (1, 0) + N.ν (0, 1) := add_nonneg (N.nonneg _) (N.nonneg _)
    have hlt1 : (N.ν (1, 0) + N.ν (0, 1)) * dist v u ≤ M * dist v u :=
      mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) dist_nonneg
    have hlt2 : M * dist v u < M * (ε / M) := mul_lt_mul_of_pos_left hv hM
    linarith
  have h2 : M * (ε / M) = ε := by field_simp [ne_of_gt hM]
  linarith

private lemma PlaneNorm.exists_pos_lower_bound (N : PlaneNorm) :
    ∃ m : ℝ, 0 < m ∧ ∀ v : ℝ × ℝ, m * max |v.1| |v.2| ≤ N.ν v := by
  let S : Set (ℝ × ℝ) := { v | max |v.1| |v.2| = 1 }
  have hS_sub : S ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    intro v hv
    have h1 : |v.1| ≤ 1 := by rw [← hv]; exact le_max_left _ _
    have h2 : |v.2| ≤ 1 := by rw [← hv]; exact le_max_right _ _
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have hS_closed : IsClosed S := by
    have hcont : Continuous (fun v : ℝ × ℝ => max |v.1| |v.2|) :=
      (continuous_abs.comp continuous_fst).max (continuous_abs.comp continuous_snd)
    exact isClosed_eq hcont continuous_const
  have hS_compact : IsCompact S := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hS_ne : S.Nonempty := ⟨(1, 0), by simp [S]⟩
  obtain ⟨v₀, hv₀, hmin⟩ := hS_compact.exists_isMinOn hS_ne N.continuous.continuousOn
  have hv₀_ne : v₀ ≠ (0, 0) := by
    intro h0; simp [S, h0] at hv₀
  refine ⟨N.ν v₀, N.pos v₀ hv₀_ne, fun v => ?_⟩
  by_cases hv : v = (0, 0)
  · simp [hv, N.zero]
  · set r := max |v.1| |v.2|
    have hr : 0 < r := by
      by_contra hle; push Not at hle
      have h1 : |v.1| ≤ 0 := le_trans (le_max_left _ _) hle
      have h2 : |v.2| ≤ 0 := le_trans (le_max_right _ _) hle
      exact hv (Prod.ext (abs_nonpos_iff.mp h1) (abs_nonpos_iff.mp h2))
    let w : ℝ × ℝ := (v.1 / r, v.2 / r)
    have hwS : w ∈ S := by
      change max |v.1 / r| |v.2 / r| = 1
      rw [abs_div, abs_div, abs_of_pos hr]
      rcases le_total |v.1| |v.2| with h | h
      · rw [max_eq_right (div_le_div_of_nonneg_right h (le_of_lt hr)),
          show r = |v.2| from max_eq_right h, div_self (by have : r = |v.2| := max_eq_right h; linarith)]
      · rw [max_eq_left (div_le_div_of_nonneg_right h (le_of_lt hr)),
          show r = |v.1| from max_eq_left h, div_self (by have : r = |v.1| := max_eq_left h; linarith)]
    have hmw : N.ν v₀ ≤ N.ν w := hmin hwS
    have hscale : N.ν v = N.ν w * r := by
      have heq : v = (r * w.1, r * w.2) := by
        ext <;> dsimp only [w] <;> field_simp [ne_of_gt hr]
      conv_lhs => rw [heq]
      rw [N.smul, abs_of_pos hr, mul_comm]
    rw [hscale]
    exact mul_le_mul_of_nonneg_right hmw (le_of_lt hr)

private lemma PlaneNorm.unitSphere_compact (N : PlaneNorm) :
    IsCompact { v : ℝ × ℝ | N.ν v = 1 } := by
  obtain ⟨m, hm, hlb⟩ := N.exists_pos_lower_bound
  have hsub : { v : ℝ × ℝ | N.ν v = 1 } ⊆ Set.Icc (-1 / m) (1 / m) ×ˢ Set.Icc (-1 / m) (1 / m) := by
    intro v hv
    have h1 : m * max |v.1| |v.2| ≤ 1 := by rw [← hv]; exact hlb v
    have hmax : max |v.1| |v.2| ≤ 1 / m := (le_div_iff₀' hm).mpr h1
    have ha1 := abs_le.mp (le_trans (le_max_left _ _) hmax)
    have ha2 := abs_le.mp (le_trans (le_max_right _ _) hmax)
    have hneg : -(1 / m) = -1 / m := by ring
    rw [hneg] at ha1 ha2
    exact ⟨ha1, ha2⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_eq N.continuous continuous_const) hsub

private lemma PlaneNorm.unitSphere_nonempty (N : PlaneNorm) :
    ({ v : ℝ × ℝ | N.ν v = 1 }).Nonempty := by
  have hpos : 0 < N.ν (1, 0) := N.pos (1, 0) (fun h => by have := congrArg Prod.fst h; norm_num at this)
  refine ⟨(1 / N.ν (1, 0), 0), ?_⟩
  change N.ν (1 / N.ν (1, 0), 0) = 1
  have h := N.smul (1 / N.ν (1, 0)) (1, 0)
  simp only [mul_one, mul_zero, abs_of_pos (div_pos one_pos hpos)] at h
  rw [h]; field_simp [ne_of_gt hpos]

/-- Dual norm `ν_*(f) = sup { dot2 f v | ν v = 1 }`. -/
private noncomputable def PlaneNorm.dual (N : PlaneNorm) (f : ℝ × ℝ) : ℝ :=
  sSup ((fun v => dot2 f v) '' { v : ℝ × ℝ | N.ν v = 1 })

private lemma PlaneNorm.dual_attained (N : PlaneNorm) (f : ℝ × ℝ) :
    ∃ v : ℝ × ℝ, N.ν v = 1 ∧ dot2 f v = N.dual f := by
  have hcont : Continuous (fun v : ℝ × ℝ => dot2 f v) :=
    (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)
  obtain ⟨v₀, hv₀, hmax⟩ := N.unitSphere_compact.exists_isMaxOn N.unitSphere_nonempty hcont.continuousOn
  refine ⟨v₀, hv₀, ?_⟩
  have hbdd : BddAbove ((fun v => dot2 f v) '' { v : ℝ × ℝ | N.ν v = 1 }) :=
    ⟨dot2 f v₀, by rintro _ ⟨w, hw, rfl⟩; exact hmax hw⟩
  have hne : ((fun v => dot2 f v) '' { v : ℝ × ℝ | N.ν v = 1 }).Nonempty :=
    ⟨dot2 f v₀, v₀, hv₀, rfl⟩
  exact le_antisymm (le_csSup hbdd ⟨v₀, hv₀, rfl⟩)
    (csSup_le hne (by rintro _ ⟨w, hw, rfl⟩; exact hmax hw))

private lemma PlaneNorm.dot2_le_dual (N : PlaneNorm) (f v : ℝ × ℝ) :
    dot2 f v ≤ N.dual f * N.ν v := by
  by_cases hv : v = (0, 0)
  · simp [hv, dot2, N.zero]
  · have hpos : 0 < N.ν v := N.pos v hv
    let u : ℝ × ℝ := (v.1 / N.ν v, v.2 / N.ν v)
    have hu : N.ν u = 1 := by
      have h := N.smul (1 / N.ν v) v
      have heq : (1 / N.ν v * v.1, 1 / N.ν v * v.2) = u := by ext <;> dsimp only [u] <;> ring
      rw [heq, abs_of_pos (div_pos one_pos hpos)] at h
      rw [h]; field_simp [ne_of_gt hpos]
    obtain ⟨v₀, hv₀, hv₀eq⟩ := N.dual_attained f
    have hbdd : BddAbove ((fun w => dot2 f w) '' { w : ℝ × ℝ | N.ν w = 1 }) := by
      refine ⟨N.dual f, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      have hne_im := N.unitSphere_compact.image
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd) :
          Continuous (fun w : ℝ × ℝ => dot2 f w))
      exact le_csSup hne_im.bddAbove ⟨w, hw, rfl⟩
    have hle : dot2 f u ≤ N.dual f := le_csSup hbdd ⟨u, hu, rfl⟩
    have hdot : dot2 f v = dot2 f u * N.ν v := by
      dsimp only [dot2, u]; field_simp [ne_of_gt hpos]
    rw [hdot]
    exact mul_le_mul_of_nonneg_right hle (le_of_lt hpos)

private lemma PlaneNorm.dual_le_of_forall (N : PlaneNorm) (f : ℝ × ℝ) {C : ℝ}
    (h : ∀ v : ℝ × ℝ, N.ν v = 1 → dot2 f v ≤ C) : N.dual f ≤ C := by
  obtain ⟨v, hv, hveq⟩ := N.dual_attained f
  rw [← hveq]; exact h v hv

private noncomputable def PlaneNorm.toDualNorm (N : PlaneNorm) : PlaneNorm where
  ν := N.dual
  nonneg f := by
    obtain ⟨v, hv, _⟩ := N.dual_attained f
    have h1 := N.dot2_le_dual f v
    have h2 := N.dot2_le_dual f (-v.1, -v.2)
    rw [N.neg, hv, mul_one] at h2
    rw [hv, mul_one] at h1
    have hsum : dot2 f v + dot2 f (-v.1, -v.2) = 0 := by dsimp [dot2]; ring
    linarith
  zero := by
    obtain ⟨v, _, hveq⟩ := N.dual_attained (0, 0)
    rw [← hveq]; simp [dot2]
  neg f := by
    apply le_antisymm
    · refine N.dual_le_of_forall (-f.1, -f.2) fun v hv => ?_
      have h := N.dot2_le_dual f (-v.1, -v.2)
      rw [N.neg, hv, mul_one] at h
      have heq : dot2 (-f.1, -f.2) v = dot2 f (-v.1, -v.2) := by dsimp [dot2]; ring
      linarith
    · refine N.dual_le_of_forall f fun v hv => ?_
      have h := N.dot2_le_dual (-f.1, -f.2) (-v.1, -v.2)
      rw [N.neg, hv, mul_one] at h
      have heq : dot2 f v = dot2 (-f.1, -f.2) (-v.1, -v.2) := by dsimp [dot2]; ring
      linarith
  smul a f := by
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · have hpos_a : 0 < -a := neg_pos.mpr ha
      have heq : (a * f.1, a * f.2) = (-((-a) * f.1), -((-a) * f.2)) := by ext <;> ring
      have hneg_dual : N.dual (-((-a) * f.1), -((-a) * f.2)) = N.dual ((-a) * f.1, (-a) * f.2) := by
        apply le_antisymm
        · refine N.dual_le_of_forall _ fun v hv => ?_
          have h := N.dot2_le_dual ((-a) * f.1, (-a) * f.2) (-v.1, -v.2)
          rw [N.neg, hv, mul_one] at h
          have : dot2 (-((-a) * f.1), -((-a) * f.2)) v = dot2 ((-a) * f.1, (-a) * f.2) (-v.1, -v.2) := by
            dsimp [dot2]; ring
          linarith
        · refine N.dual_le_of_forall _ fun v hv => ?_
          have h := N.dot2_le_dual (-((-a) * f.1), -((-a) * f.2)) (-v.1, -v.2)
          rw [N.neg, hv, mul_one] at h
          have : dot2 ((-a) * f.1, (-a) * f.2) v = dot2 (-((-a) * f.1), -((-a) * f.2)) (-v.1, -v.2) := by
            dsimp [dot2]; ring
          linarith
      rw [heq, hneg_dual, abs_of_neg ha]
      apply le_antisymm
      · refine N.dual_le_of_forall _ fun v hv => ?_
        have h := N.dot2_le_dual f v
        rw [hv, mul_one] at h
        have : dot2 ((-a) * f.1, (-a) * f.2) v = (-a) * dot2 f v := by dsimp [dot2]; ring
        rw [this]; exact mul_le_mul_of_nonneg_left h (le_of_lt hpos_a)
      · obtain ⟨v, hv, hveq⟩ := N.dual_attained f
        have h := N.dot2_le_dual ((-a) * f.1, (-a) * f.2) v
        rw [hv, mul_one] at h
        have hdot : dot2 ((-a) * f.1, (-a) * f.2) v = (-a) * dot2 f v := by dsimp [dot2]; ring
        rw [hdot, hveq] at h; exact h
    · simp only [zero_mul, abs_zero]
      obtain ⟨v, _, hveq⟩ := N.dual_attained (0, 0)
      rw [← hveq]; simp [dot2]
    · rw [abs_of_pos ha]
      apply le_antisymm
      · refine N.dual_le_of_forall _ fun v hv => ?_
        have h := N.dot2_le_dual f v
        rw [hv, mul_one] at h
        have : dot2 (a * f.1, a * f.2) v = a * dot2 f v := by dsimp [dot2]; ring
        rw [this]; exact mul_le_mul_of_nonneg_left h (le_of_lt ha)
      · obtain ⟨v, hv, hveq⟩ := N.dual_attained f
        have h := N.dot2_le_dual (a * f.1, a * f.2) v
        rw [hv, mul_one] at h
        have hdot : dot2 (a * f.1, a * f.2) v = a * dot2 f v := by dsimp [dot2]; ring
        rw [hdot, hveq] at h; exact h
  add f g := by
    refine N.dual_le_of_forall _ fun v hv => ?_
    have hf := N.dot2_le_dual f v
    have hg := N.dot2_le_dual g v
    rw [hv, mul_one] at hf hg
    have : dot2 (f.1 + g.1, f.2 + g.2) v = dot2 f v + dot2 g v := by dsimp [dot2]; ring
    linarith
  pos f hf := by
    have hfn : 0 < N.ν f := N.pos f hf
    have h := N.dot2_le_dual f f
    have hdot : 0 < dot2 f f := by
      dsimp only [dot2]
      by_contra hle; push Not at hle
      have h1 : f.1 = 0 := by nlinarith [sq_nonneg f.1, sq_nonneg f.2]
      have h2 : f.2 = 0 := by nlinarith [sq_nonneg f.1, sq_nonneg f.2]
      exact hf (Prod.ext h1 h2)
    by_contra hle; push Not at hle
    nlinarith

/-! ### 5B. Elementary 1D convex calculus & smooth support functionals -/

/-- Monotonicity of difference quotients for any convex `φ : ℝ → ℝ`. -/
private lemma convex_slope_mono {φ : ℝ → ℝ}
    (hconv : ∀ x y t : ℝ, 0 ≤ t → t ≤ 1 → φ ((1 - t) * x + t * y) ≤ (1 - t) * φ x + t * φ y)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (φ b - φ a) / (b - a) ≤ (φ c - φ a) / (c - a) ∧
    (φ c - φ a) / (c - a) ≤ (φ c - φ b) / (c - b) := by
  have hac : 0 < c - a := by linarith
  have hab' : 0 < b - a := by linarith
  have hbc' : 0 < c - b := by linarith
  set t := (b - a) / (c - a)
  have ht0 : 0 ≤ t := div_nonneg (le_of_lt hab') (le_of_lt hac)
  have ht1 : t ≤ 1 := (div_le_one hac).mpr (by linarith)
  have hmid : (1 - t) * a + t * c = b := by dsimp only [t]; field_simp [ne_of_gt hac]; ring
  have hc := hconv a c t ht0 ht1
  rw [hmid] at hc
  have h1mt : 1 - t = (c - b) / (c - a) := by dsimp only [t]; field_simp [ne_of_gt hac]; ring
  constructor
  · rw [div_le_div_iff₀ hab' hac]
    have hc' : (c - a) * φ b ≤ (c - b) * φ a + (b - a) * φ c := by
      have hmul := mul_le_mul_of_nonneg_left hc (le_of_lt hac)
      have hR : (c - a) * ((1 - t) * φ a + t * φ c) = (c - b) * φ a + (b - a) * φ c := by
        rw [h1mt]; dsimp only [t]; field_simp [ne_of_gt hac]
      linarith
    nlinarith
  · rw [div_le_div_iff₀ hac hbc']
    have hc' : (c - a) * φ b ≤ (c - b) * φ a + (b - a) * φ c := by
      have hmul := mul_le_mul_of_nonneg_left hc (le_of_lt hac)
      have hR : (c - a) * ((1 - t) * φ a + t * φ c) = (c - b) * φ a + (b - a) * φ c := by
        rw [h1mt]; dsimp only [t]; field_simp [ne_of_gt hac]
      linarith
    nlinarith

/-- Right and left derivatives of a convex function `φ : ℝ → ℝ`. -/
private noncomputable def qR (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ h : ℝ, 0 < h ∧ r = (φ (s + h) - φ s) / h }

private noncomputable def qL (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ h : ℝ, 0 < h ∧ r = (φ s - φ (s - h)) / h }

private lemma convex_qL_le_qR {φ : ℝ → ℝ}
    (hconv : ∀ x y t : ℝ, 0 ≤ t → t ≤ 1 → φ ((1 - t) * x + t * y) ≤ (1 - t) * φ x + t * φ y)
    (s : ℝ) :
    (∀ h > 0, (φ s - φ (s - h)) / h ≤ qL φ s) ∧
    (∀ h > 0, qR φ s ≤ (φ (s + h) - φ s) / h) ∧
    qL φ s ≤ qR φ s := by
  have hlr : ∀ h₁ > 0, ∀ h₂ > 0, (φ s - φ (s - h₁)) / h₁ ≤ (φ (s + h₂) - φ s) / h₂ := by
    intro h₁ hh₁ h₂ hh₂
    have hm := convex_slope_mono hconv (a := s - h₁) (b := s) (c := s + h₂) (by linarith) (by linarith)
    have h1 : s - (s - h₁) = h₁ := by ring
    have h2 : s + h₂ - s = h₂ := by ring
    rw [h1] at hm; rw [h2] at hm
    exact le_trans hm.1 hm.2
  have hbddL : BddAbove { r : ℝ | ∃ h : ℝ, 0 < h ∧ r = (φ s - φ (s - h)) / h } :=
    ⟨(φ (s + 1) - φ s) / 1, by rintro r ⟨h, hh, rfl⟩; exact hlr h hh 1 one_pos⟩
  have hbddR : BddBelow { r : ℝ | ∃ h : ℝ, 0 < h ∧ r = (φ (s + h) - φ s) / h } :=
    ⟨(φ s - φ (s - 1)) / 1, by rintro r ⟨h, hh, rfl⟩; exact hlr 1 one_pos h hh⟩
  refine ⟨fun h hh => le_csSup hbddL ⟨h, hh, rfl⟩,
          fun h hh => csInf_le hbddR ⟨h, hh, rfl⟩, ?_⟩
  refine csSup_le ⟨(φ s - φ (s - 1)) / 1, 1, one_pos, rfl⟩ ?_
  rintro r ⟨h₁, hh₁, rfl⟩
  exact le_csInf ⟨(φ (s + 1) - φ s) / 1, 1, one_pos, rfl⟩ (by rintro q ⟨h₂, hh₂, rfl⟩; exact hlr h₁ hh₁ h₂ hh₂)

private lemma convex_qR_le_qL_of_lt {φ : ℝ → ℝ}
    (hconv : ∀ x y t : ℝ, 0 ≤ t → t ≤ 1 → φ ((1 - t) * x + t * y) ≤ (1 - t) * φ x + t * φ y)
    {s₁ s₂ : ℝ} (hs : s₁ < s₂) :
    qR φ s₁ ≤ (φ s₂ - φ s₁) / (s₂ - s₁) ∧ (φ s₂ - φ s₁) / (s₂ - s₁) ≤ qL φ s₂ := by
  have h1 := (convex_qL_le_qR hconv s₁).2.1 (s₂ - s₁) (by linarith)
  have h2 := (convex_qL_le_qR hconv s₂).1 (s₂ - s₁) (by linarith)
  rw [show s₁ + (s₂ - s₁) = s₂ by ring] at h1
  rw [show s₂ - (s₂ - s₁) = s₁ by ring] at h2
  exact ⟨h1, h2⟩

private lemma convex_support_ge {φ : ℝ → ℝ}
    (hconv : ∀ x y t : ℝ, 0 ≤ t → t ≤ 1 → φ ((1 - t) * x + t * y) ≤ (1 - t) * φ x + t * φ y)
    (s y m : ℝ) (hmL : qL φ s ≤ m) (hmR : m ≤ qR φ s) :
    φ s + m * (y - s) ≤ φ y := by
  rcases lt_trichotomy y s with hys | rfl | hsy
  · have h := (convex_qL_le_qR hconv s).1 (s - y) (by linarith)
    rw [show s - (s - y) = y by ring] at h
    have hle : (φ s - φ y) / (s - y) ≤ m := le_trans h hmL
    have := (div_le_iff₀ (show 0 < s - y by linarith)).mp hle
    linarith
  · linarith
  · have h := (convex_qL_le_qR hconv s).2.1 (y - s) (by linarith)
    rw [show s + (y - s) = y by ring] at h
    have hle : m ≤ (φ y - φ s) / (y - s) := le_trans hmR h
    have := (le_div_iff₀ (show 0 < y - s by linarith)).mp hle
    linarith

private lemma convex_tendsto_of_diff {φ : ℝ → ℝ}
    (hconv : ∀ x y t : ℝ, 0 ≤ t → t ≤ 1 → φ ((1 - t) * x + t * y) ≤ (1 - t) * φ x + t * φ y)
    {s m : ℝ} (hL : qL φ s = m) (hR : qR φ s = m) :
    Tendsto (fun h : ℝ => (φ (s + h) - φ s) / h) (𝓝[≠] 0) (𝓝 m) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- Right side: find `δ₁ > 0` with `(φ (s + δ₁) - φ s) / δ₁ < m + ε`.
  have hRne : ({ r : ℝ | ∃ h : ℝ, 0 < h ∧ r = (φ (s + h) - φ s) / h }).Nonempty :=
    ⟨(φ (s + 1) - φ s) / 1, 1, one_pos, rfl⟩
  obtain ⟨r₁, ⟨δ₁, hδ₁, rfl⟩, hr₁⟩ := Real.lt_sInf_add_pos hRne hε
  change (φ (s + δ₁) - φ s) / δ₁ < qR φ s + ε at hr₁
  rw [hR] at hr₁
  -- Left side: find `δ₂ > 0` with `m - ε < (φ s - φ (s - δ₂)) / δ₂`.
  have hLne : ({ r : ℝ | ∃ h : ℝ, 0 < h ∧ r = (φ s - φ (s - h)) / h }).Nonempty :=
    ⟨(φ s - φ (s - 1)) / 1, 1, one_pos, rfl⟩
  have hLbdd : BddAbove { r : ℝ | ∃ h : ℝ, 0 < h ∧ r = (φ s - φ (s - h)) / h } :=
    ⟨(φ (s + 1) - φ s) / 1, by
      rintro r ⟨h, hh, rfl⟩
      have := (convex_qL_le_qR hconv s)
      exact le_trans (this.1 h hh) (le_trans this.2.2 (this.2.1 1 one_pos))⟩
  have hLlt : m - ε < qL φ s := by linarith
  obtain ⟨r₂, ⟨δ₂, hδ₂, rfl⟩, hr₂⟩ := (lt_csSup_iff hLbdd hLne).mp hLlt
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hne hdist => ?_⟩
  rw [Real.dist_eq, sub_zero] at hdist
  rw [Real.dist_eq]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hh_pos : 0 < -h := neg_pos.mpr hneg
    have hh_lt : -h < δ₂ := by
      have := lt_of_lt_of_le hdist (min_le_right _ _)
      rw [abs_of_neg hneg] at this; exact this
    have hhi : (φ (s + h) - φ s) / h ≤ m := by
      have heq : (φ (s + h) - φ s) / h = (φ s - φ (s - (-h))) / (-h) := by
        have h1 : s - (-h) = s + h := by ring
        rw [h1]; field_simp [ne_of_lt hneg]; ring
      rw [heq, ← hL]; exact (convex_qL_le_qR hconv s).1 (-h) hh_pos
    have hlo : (φ s - φ (s - δ₂)) / δ₂ ≤ (φ (s + h) - φ s) / h := by
      have hm := (convex_slope_mono hconv (a := s - δ₂) (b := s + h) (c := s)
        (by linarith) (by linarith)).2
      have h1 : s - (s - δ₂) = δ₂ := by ring
      have h2 : (φ s - φ (s + h)) / (s - (s + h)) = (φ (s + h) - φ s) / h := by
        have h3 : s - (s + h) = -h := by ring
        rw [h3]; field_simp [ne_of_lt hneg]; ring
      rw [h1, h2] at hm; exact hm
    rw [abs_lt]; constructor <;> linarith
  · have hh_lt : h < δ₁ := by
      have := lt_of_lt_of_le hdist (min_le_left _ _)
      rw [abs_of_pos hpos] at this; exact this
    have hlo : m ≤ (φ (s + h) - φ s) / h := by
      rw [← hR]; exact (convex_qL_le_qR hconv s).2.1 h hpos
    have hhi : (φ (s + h) - φ s) / h ≤ (φ (s + δ₁) - φ s) / δ₁ := by
      have hm := (convex_slope_mono hconv (a := s) (b := s + h) (c := s + δ₁)
        (by linarith) (by linarith)).1
      rw [show s + h - s = h by ring, show s + δ₁ - s = δ₁ by ring] at hm
      exact hm
    rw [abs_lt]; constructor <;> linarith

/-- Every nonempty open interval `(a, b)` contains a point where `qL φ s = qR φ s`. -/
private lemma convex_exists_diff_in_Ioo {φ : ℝ → ℝ}
    (hconv : ∀ x y t : ℝ, 0 ≤ t → t ≤ 1 → φ ((1 - t) * x + t * y) ≤ (1 - t) * φ x + t * φ y)
    {a b : ℝ} (hab : a < b) :
    ∃ s ∈ Set.Ioo a b, qL φ s = qR φ s := by
  by_contra hnone
  push Not at hnone
  have hlt : ∀ s : Set.Ioo a b, qL φ s.1 < qR φ s.1 := fun s =>
    lt_of_le_of_ne (convex_qL_le_qR hconv s.1).2.2 (hnone s.1 s.2)
  have hrat : ∀ s : Set.Ioo a b, ∃ q : ℚ, qL φ s.1 < (q : ℝ) ∧ (q : ℝ) < qR φ s.1 :=
    fun s => exists_rat_btwn (hlt s)
  choose r hrL hrR using hrat
  have hinj : Function.Injective r := by
    intro s₁ s₂ heq
    apply Subtype.ext
    rcases lt_trichotomy s₁.1 s₂.1 with h | h | h
    · exfalso
      have hm := convex_qR_le_qL_of_lt hconv h
      have h1 := hrR s₁
      have h2 := hrL s₂
      rw [heq] at h1
      linarith
    · exact h
    · exfalso
      have hm := convex_qR_le_qL_of_lt hconv h
      have h1 := hrR s₂
      have h2 := hrL s₁
      rw [heq] at h2
      linarith
  -- Cantor nested intervals: no sequence `f : ℕ → ℝ` covers `Set.Ioo a b`.
  obtain ⟨e, he_surj⟩ := exists_surjective_nat ℚ
  let f : ℕ → ℝ := fun n =>
    if h : ∃ s : Set.Ioo a b, r s = e n then (h.choose).1 else a
  let step : ℕ → ℝ × ℝ → ℝ × ℝ := fun n p =>
    let m1 := (2 * p.1 + p.2) / 3
    let m2 := (p.1 + 2 * p.2) / 3
    if f n ≤ m1 then (m2, p.2) else (p.1, m1)
  let seq : ℕ → ℝ × ℝ := fun n =>
    Nat.rec ((2 * a + b) / 3, (a + 2 * b) / 3) step n
  have hlt_seq : ∀ n, (seq n).1 < (seq n).2 := by
    intro n; induction n with
    | zero => show ((2 * a + b) / 3 : ℝ) < (a + 2 * b) / 3; linarith
    | succ k ih =>
      show (step k (seq k)).1 < (step k (seq k)).2
      dsimp only [step]; split_ifs <;> linarith
  have hmono : ∀ n, (seq n).1 ≤ (seq (n + 1)).1 ∧ (seq (n + 1)).2 ≤ (seq n).2 := by
    intro n
    have hlt' := hlt_seq n
    show (seq n).1 ≤ (step n (seq n)).1 ∧ (step n (seq n)).2 ≤ (seq n).2
    dsimp only [step]; split_ifs <;> constructor <;> linarith
  have hmono_l : Monotone (fun n => (seq n).1) :=
    monotone_nat_of_le_succ fun n => (hmono n).1
  have hanti_r : Antitone (fun n => (seq n).2) :=
    antitone_nat_of_succ_le fun n => (hmono n).2
  have hle_cross : ∀ k m, (seq k).1 ≤ (seq m).2 := fun k m => by
    have hk := hmono_l (le_max_left k m)
    have hm := hanti_r (le_max_right k m)
    have hlt' := hlt_seq (max k m)
    linarith
  let s₀ : ℝ := sSup (Set.range (fun n => (seq n).1))
  have hbdd : BddAbove (Set.range (fun n => (seq n).1)) :=
    ⟨(seq 0).2, by rintro _ ⟨k, rfl⟩; exact hle_cross k 0⟩
  have hs₀_in : ∀ n, (seq n).1 ≤ s₀ ∧ s₀ ≤ (seq n).2 := fun n =>
    ⟨le_csSup hbdd ⟨n, rfl⟩, csSup_le ⟨(seq 0).1, 0, rfl⟩ (by rintro _ ⟨k, rfl⟩; exact hle_cross k n)⟩
  have hs₀_mem : s₀ ∈ Set.Ioo a b := by
    have h0 := hs₀_in 0
    change (2 * a + b) / 3 ≤ s₀ ∧ s₀ ≤ (a + 2 * b) / 3 at h0
    exact ⟨by linarith, by linarith⟩
  obtain ⟨n, hn⟩ := he_surj (r ⟨s₀, hs₀_mem⟩)
  have hex : ∃ s : Set.Ioo a b, r s = e n := ⟨⟨s₀, hs₀_mem⟩, hn.symm⟩
  have hfn : f n = s₀ := by
    dsimp only [f]; rw [dif_pos hex]
    exact congrArg Subtype.val (hinj (hex.choose_spec.trans hn))
  have hstep_out : f n < (seq (n + 1)).1 ∨ (seq (n + 1)).2 < f n := by
    have hlt' := hlt_seq n
    change f n < (step n (seq n)).1 ∨ (step n (seq n)).2 < f n
    dsimp only [step]; split_ifs with hle
    · left; linarith
    · right; push Not at hle; linarith
  have hnext := hs₀_in (n + 1)
  rw [hfn] at hstep_out
  rcases hstep_out with h | h <;> linarith

/-- Smooth support functional of `N`: a dual unit vector `f` uniquely supporting `S_ν` at `u`
with directional derivative `dot2 f v` in every direction `v`. -/
private def IsSmoothDual (N : PlaneNorm) (f : ℝ × ℝ) : Prop :=
  ∃ u : ℝ × ℝ, N.ν u = 1 ∧ N.dual f = 1 ∧ dot2 f u = 1 ∧
    ∀ v : ℝ × ℝ, Tendsto (fun t : ℝ => (N.ν (u.1 + t * v.1, u.2 + t * v.2) - 1) / t)
      (𝓝[≠] 0) (𝓝 (dot2 f v))

/-- A 1D differentiable point along a line `u₀ + s w` (`det(u₀, w) ≠ 0`) yields a smooth support
functional `f` with `dot2 f (u₀ + s w) = φ s` and `dot2 f w = qR φ s`. -/
private lemma isSmoothDual_of_1d_diff (N : PlaneNorm) (u₀ w : ℝ × ℝ)
    (hdet : u₀.1 * w.2 - u₀.2 * w.1 ≠ 0) (s : ℝ)
    (hdiff : qL (fun r => N.ν (u₀.1 + r * w.1, u₀.2 + r * w.2)) s =
             qR (fun r => N.ν (u₀.1 + r * w.1, u₀.2 + r * w.2)) s) :
    let φ := fun r : ℝ => N.ν (u₀.1 + r * w.1, u₀.2 + r * w.2)
    ∃ f : ℝ × ℝ, IsSmoothDual N f ∧
      dot2 f (u₀.1 + s * w.1, u₀.2 + s * w.2) = φ s ∧
      dot2 f w = qR φ s := by
  intro φ
  have hconv : ∀ x y t : ℝ, 0 ≤ t → t ≤ 1 → φ ((1 - t) * x + t * y) ≤ (1 - t) * φ x + t * φ y := by
    intro x y t ht0 ht1
    dsimp only [φ]
    have heq : (u₀.1 + ((1 - t) * x + t * y) * w.1, u₀.2 + ((1 - t) * x + t * y) * w.2) =
        ((1 - t) * (u₀.1 + x * w.1) + t * (u₀.1 + y * w.1),
         (1 - t) * (u₀.2 + x * w.2) + t * (u₀.2 + y * w.2)) := by ext <;> ring
    rw [heq]
    have h1 := N.add ((1 - t) * (u₀.1 + x * w.1), (1 - t) * (u₀.2 + x * w.2))
      (t * (u₀.1 + y * w.1), t * (u₀.2 + y * w.2))
    rw [N.smul (1 - t) (u₀.1 + x * w.1, u₀.2 + x * w.2),
        N.smul t (u₀.1 + y * w.1, u₀.2 + y * w.2),
        abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0] at h1
    exact h1
  set p : ℝ × ℝ := (u₀.1 + s * w.1, u₀.2 + s * w.2)
  set Dp := p.1 * w.2 - p.2 * w.1
  have hdet_p : Dp = u₀.1 * w.2 - u₀.2 * w.1 := by dsimp only [Dp, p]; ring
  have hdet_p_ne : Dp ≠ 0 := by rw [hdet_p]; exact hdet
  have hp_ne : p ≠ (0, 0) := by
    intro h0; apply hdet_p_ne; dsimp only [Dp]; rw [h0]; simp
  have hφ_pos : 0 < φ s := N.pos p hp_ne
  set m := qR φ s
  let u : ℝ × ℝ := (p.1 / φ s, p.2 / φ s)
  have hu_norm : N.ν u = 1 := by
    have h := N.smul (1 / φ s) p
    have heq : (1 / φ s * p.1, 1 / φ s * p.2) = u := by ext <;> dsimp only [u] <;> ring
    rw [heq, abs_of_pos (div_pos one_pos hφ_pos)] at h
    rw [h]; change 1 / φ s * φ s = 1; field_simp [ne_of_gt hφ_pos]
  let f : ℝ × ℝ := ((φ s * w.2 - m * p.2) / Dp, (m * p.1 - φ s * w.1) / Dp)
  have hfp : dot2 f p = φ s := by
    dsimp only [dot2, f]; field_simp [hdet_p_ne]; dsimp only [Dp]; ring
  have hfu : dot2 f u = 1 := by
    have : dot2 f u = dot2 f p / φ s := by dsimp only [dot2, u]; ring
    rw [this, hfp, div_self (ne_of_gt hφ_pos)]
  have hfw : dot2 f w = m := by
    dsimp only [dot2, f]; field_simp [hdet_p_ne]; dsimp only [Dp]; ring
  -- Basis decomposition of any `v` as `a • u + b • w`.
  have hdecomp : ∀ v : ℝ × ℝ, ∃ a b : ℝ,
      v = (a * u.1 + b * w.1, a * u.2 + b * w.2) ∧ dot2 f v = a + b * m := by
    intro v
    set D := u.1 * w.2 - u.2 * w.1
    have hD_ne : D ≠ 0 := by
      have : D = Dp / φ s := by dsimp only [D, Dp, u]; ring
      rw [this]; exact div_ne_zero hdet_p_ne (ne_of_gt hφ_pos)
    refine ⟨(v.1 * w.2 - v.2 * w.1) / D, (u.1 * v.2 - u.2 * v.1) / D, ?_, ?_⟩
    · ext <;> (field_simp [hD_ne]; dsimp only [D]; ring)
    · have hv : v = (((v.1 * w.2 - v.2 * w.1) / D) * u.1 + ((u.1 * v.2 - u.2 * v.1) / D) * w.1,
                     ((v.1 * w.2 - v.2 * w.1) / D) * u.2 + ((u.1 * v.2 - u.2 * v.1) / D) * w.2) := by
        ext <;> (field_simp [hD_ne]; dsimp only [D]; ring)
      conv_lhs => rw [hv]
      have hlin : ∀ a b : ℝ, dot2 f (a * u.1 + b * w.1, a * u.2 + b * w.2) = a * dot2 f u + b * dot2 f w := by
        intro a b; dsimp only [dot2]; ring
      rw [hlin, hfu, hfw, mul_one]
  -- Support bound `dot2 f v ≤ N.ν v` for every `v`, giving `N.dual f = 1`.
  have hf_le : ∀ v : ℝ × ℝ, dot2 f v ≤ N.ν v := by
    intro v
    obtain ⟨a, b, hv_eq, hv_dot⟩ := hdecomp v
    set lam := |a| + 1
    have hlam : 0 < lam := by positivity
    have hpos_la : 0 < lam + a := by
      have := (abs_le.mp (le_rfl : |a| ≤ |a|)).1; dsimp only [lam]; linarith
    have hscale_eq : (lam * u.1 + v.1, lam * u.2 + v.2) =
        (((lam + a) / φ s) * (u₀.1 + (s + b * φ s / (lam + a)) * w.1),
         ((lam + a) / φ s) * (u₀.2 + (s + b * φ s / (lam + a)) * w.2)) := by
      have hv1 : v.1 = a * u.1 + b * w.1 := congrArg Prod.fst hv_eq
      have hv2 : v.2 = a * u.2 + b * w.2 := congrArg Prod.snd hv_eq
      ext
      · rw [hv1]; dsimp only [u, p]; field_simp [ne_of_gt hφ_pos, ne_of_gt hpos_la]; ring
      · rw [hv2]; dsimp only [u, p]; field_simp [ne_of_gt hφ_pos, ne_of_gt hpos_la]; ring
    have hge : lam + dot2 f v ≤ N.ν (lam * u.1 + v.1, lam * u.2 + v.2) := by
      rw [hscale_eq,
        N.smul ((lam + a) / φ s) (u₀.1 + (s + b * φ s / (lam + a)) * w.1,
          u₀.2 + (s + b * φ s / (lam + a)) * w.2),
        abs_of_pos (div_pos hpos_la hφ_pos)]
      have hsup := convex_support_ge hconv s (s + b * φ s / (lam + a)) m (le_of_eq hdiff) le_rfl
      have hmul := mul_le_mul_of_nonneg_left hsup (le_of_lt (div_pos hpos_la hφ_pos))
      have hL : (lam + a) / φ s * (φ s + m * (s + b * φ s / (lam + a) - s)) = lam + a + b * m := by
        field_simp [ne_of_gt hφ_pos, ne_of_gt hpos_la]; ring
      linarith
    have hle : N.ν (lam * u.1 + v.1, lam * u.2 + v.2) ≤ lam + N.ν v := by
      have hadd := N.add (lam * u.1, lam * u.2) v
      rw [N.smul lam u, abs_of_pos hlam, hu_norm, mul_one] at hadd
      exact hadd
    linarith
  have hf_dual : N.dual f = 1 := by
    apply le_antisymm
    · exact N.dual_le_of_forall f fun v hv => by have := hf_le v; linarith
    · have := N.dot2_le_dual f u; rw [hfu, hu_norm, mul_one] at this; exact this
  -- Directional derivative in every direction `v`.
  refine ⟨f, ⟨u, hu_norm, hf_dual, hfu, fun v => ?_⟩, hfp, hfw⟩
  obtain ⟨a, b, hv_eq, hv_dot⟩ := hdecomp v
  have hv1 : v.1 = a * u.1 + b * w.1 := congrArg Prod.fst hv_eq
  have hv2 : v.2 = a * u.2 + b * w.2 := congrArg Prod.snd hv_eq
  rw [hv_dot]
  have hφ_cont : Continuous φ :=
    N.continuous.comp ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const)))
  by_cases hb : b = 0
  · subst hb
    simp only [zero_mul, add_zero] at hv1 hv2 ⊢
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / (2 * (|a| + 1)) by positivity)),
      self_mem_nhdsWithin] with t ht hne
    rw [Real.dist_eq, sub_zero] at ht
    have hta : 0 < 1 + t * a := by
      have h1 : |t| * |a| < 1 / 2 := by
        have hle : |a| ≤ |a| + 1 := by linarith
        calc |t| * |a| ≤ |t| * (|a| + 1) := mul_le_mul_of_nonneg_left hle (abs_nonneg t)
          _ < (1 / (2 * (|a| + 1))) * (|a| + 1) := mul_lt_mul_of_pos_right ht (by positivity)
          _ = 1 / 2 := by field_simp [show (|a| + 1 : ℝ) ≠ 0 by positivity]
      have h2 := (abs_le.mp (le_of_lt (show |t * a| < 1 / 2 by rwa [abs_mul]))).1
      linarith
    have heq : (u.1 + t * v.1, u.2 + t * v.2) = ((1 + t * a) * u.1, (1 + t * a) * u.2) := by
      ext <;> [rw [hv1]; rw [hv2]] <;> ring
    rw [heq, N.smul (1 + t * a) u, abs_of_pos hta, hu_norm, mul_one]
    have hne' : t ≠ 0 := hne
    field_simp [hne']; ring
  · have hφ_diff := convex_tendsto_of_diff hconv hdiff rfl
    let hfun : ℝ → ℝ := fun t => t * b * φ s / (1 + t * a)
    have hh_tendsto : Tendsto hfun (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hc : ContinuousAt hfun 0 := by
          dsimp only [hfun]
          exact (((continuous_id.mul continuous_const).mul continuous_const).continuousAt).div
            ((continuous_const.add (continuous_id.mul continuous_const)).continuousAt)
            (by norm_num)
        have h0 : hfun 0 = 0 := by simp [hfun]
        have hc' := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
        rwa [h0] at hc'
      · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / (2 * (|a| + 1)) by positivity)),
          self_mem_nhdsWithin] with t ht hne
        rw [Real.dist_eq, sub_zero] at ht
        have hta : 0 < 1 + t * a := by
          have h1 : |t| * |a| < 1 / 2 := by
            calc |t| * |a| ≤ |t| * (|a| + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
              _ < (1 / (2 * (|a| + 1))) * (|a| + 1) := mul_lt_mul_of_pos_right ht (by positivity)
              _ = 1 / 2 := by field_simp [show (|a| + 1 : ℝ) ≠ 0 by positivity]
          have h2 := (abs_le.mp (le_of_lt (show |t * a| < 1 / 2 by rwa [abs_mul]))).1
          linarith
        exact div_ne_zero (mul_ne_zero (mul_ne_zero hne hb) (ne_of_gt hφ_pos)) (ne_of_gt hta)
    have hterm2 : Tendsto (fun t : ℝ => b * ((φ (s + hfun t) - φ s) / hfun t)) (𝓝[≠] 0) (𝓝 (b * m)) :=
      (hφ_diff.comp hh_tendsto).const_mul b
    refine (tendsto_const_nhds.add hterm2).congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / (2 * (|a| + 1)) by positivity)),
      self_mem_nhdsWithin] with t ht hne
    rw [Real.dist_eq, sub_zero] at ht
    have hta : 0 < 1 + t * a := by
      have h1 : |t| * |a| < 1 / 2 := by
        calc |t| * |a| ≤ |t| * (|a| + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
          _ < (1 / (2 * (|a| + 1))) * (|a| + 1) := mul_lt_mul_of_pos_right ht (by positivity)
          _ = 1 / 2 := by field_simp [show (|a| + 1 : ℝ) ≠ 0 by positivity]
      have h2 := (abs_le.mp (le_of_lt (show |t * a| < 1 / 2 by rwa [abs_mul]))).1
      linarith
    have heq : (u.1 + t * v.1, u.2 + t * v.2) =
        (((1 + t * a) / φ s) * (u₀.1 + (s + hfun t) * w.1),
         ((1 + t * a) / φ s) * (u₀.2 + (s + hfun t) * w.2)) := by
      ext <;> [rw [hv1]; rw [hv2]] <;> dsimp only [u, p, hfun] <;>
        field_simp [ne_of_gt hφ_pos, ne_of_gt hta] <;> ring
    rw [heq, N.smul ((1 + t * a) / φ s) (u₀.1 + (s + hfun t) * w.1, u₀.2 + (s + hfun t) * w.2),
      abs_of_pos (div_pos hta hφ_pos)]
    change a + b * ((φ (s + hfun t) - φ s) / hfun t) =
      ((1 + t * a) / φ s * φ (s + hfun t) - 1) / t
    dsimp only [hfun]
    have hne' : t ≠ 0 := hne
    field_simp [hne', hb, ne_of_gt hφ_pos, ne_of_gt hta]; ring

/-- Right and left limits of smooth support functionals along a transversal line `u₀ + s w`. -/
private lemma exists_smooth_limits_along_line (N : PlaneNorm) (u₀ w : ℝ × ℝ)
    (hu₀ : N.ν u₀ = 1) (hdet : u₀.1 * w.2 - u₀.2 * w.1 ≠ 0) :
    let φ := fun r : ℝ => N.ν (u₀.1 + r * w.1, u₀.2 + r * w.2)
    ∃ fL fR : ℝ × ℝ,
      fL ∈ closure { f : ℝ × ℝ | IsSmoothDual N f } ∧
      fR ∈ closure { f : ℝ × ℝ | IsSmoothDual N f } ∧
      N.dual fL = 1 ∧ N.dual fR = 1 ∧
      dot2 fL u₀ = 1 ∧ dot2 fR u₀ = 1 ∧
      dot2 fL w ≤ qL φ 0 ∧ qR φ 0 ≤ dot2 fR w := by
  intro φ
  have hconv : ∀ x y t : ℝ, 0 ≤ t → t ≤ 1 → φ ((1 - t) * x + t * y) ≤ (1 - t) * φ x + t * φ y := by
    intro x y t ht0 ht1
    dsimp only [φ]
    have heq : (u₀.1 + ((1 - t) * x + t * y) * w.1, u₀.2 + ((1 - t) * x + t * y) * w.2) =
        ((1 - t) * (u₀.1 + x * w.1) + t * (u₀.1 + y * w.1),
         (1 - t) * (u₀.2 + x * w.2) + t * (u₀.2 + y * w.2)) := by ext <;> ring
    rw [heq]
    have h1 := N.add ((1 - t) * (u₀.1 + x * w.1), (1 - t) * (u₀.2 + x * w.2))
      (t * (u₀.1 + y * w.1), t * (u₀.2 + y * w.2))
    rw [N.smul (1 - t) (u₀.1 + x * w.1, u₀.2 + x * w.2),
        N.smul t (u₀.1 + y * w.1, u₀.2 + y * w.2),
        abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0] at h1
    exact h1
  have hφ_cont : Continuous φ :=
    N.continuous.comp ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const)))
  have hφ0 : φ 0 = 1 := by simp [φ, hu₀]
  have hS_comp : IsCompact { f : ℝ × ℝ | N.dual f = 1 } := N.toDualNorm.unitSphere_compact
  -- Right sequence `s_k ∈ (0, 1/(k+1))`.
  have hR_seq : ∀ k : ℕ, ∃ s : ℝ, s ∈ Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)) ∧ qL φ s = qR φ s :=
    fun k => convex_exists_diff_in_Ioo hconv (by positivity)
  choose sR hsR_mem hsR_diff using hR_seq
  have hfR_seq : ∀ k : ℕ, ∃ f : ℝ × ℝ, IsSmoothDual N f ∧
      dot2 f (u₀.1 + sR k * w.1, u₀.2 + sR k * w.2) = φ (sR k) ∧
      dot2 f w = qR φ (sR k) :=
    fun k => isSmoothDual_of_1d_diff N u₀ w hdet (sR k) (hsR_diff k)
  choose fR hfR_sm hfR_p hfR_w using hfR_seq
  have hfR_S : ∀ k : ℕ, fR k ∈ { f : ℝ × ℝ | N.dual f = 1 } := fun k => (hfR_sm k).choose_spec.2.1
  have hR_mem : { f : ℝ × ℝ | N.dual f = 1 } ∈ Filter.map fR (natUltra : Filter ℕ) := by
    rw [Filter.mem_map]; exact Filter.univ_mem' hfR_S
  obtain ⟨fR_lim, hfR_lim_S, hfR_tend⟩ := hS_comp.ultrafilter_le_nhds (natUltra.map fR)
    (by rw [Filter.le_principal_iff]; exact hR_mem)
  have hfR_cl : fR_lim ∈ closure { f : ℝ × ℝ | IsSmoothDual N f } := by
    rw [mem_closure_iff_clusterPt]
    have hle : (natUltra.map fR : Filter (ℝ × ℝ)) ≤ 𝓟 { f : ℝ × ℝ | IsSmoothDual N f } := by
      rw [Filter.le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact Filter.univ_mem' hfR_sm
    exact neBot_of_le (le_inf hfR_tend hle)
  have hsR_zero : Tendsto sR (natUltra : Filter ℕ) (𝓝 0) := by
    refine (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun k => le_of_lt (hsR_mem k).1) (fun k => le_of_lt (hsR_mem k).2)).mono_left natUltra_le_atTop
  have hfR_u0 : dot2 fR_lim u₀ = 1 := by
    have hdot_cont : Continuous (fun f : ℝ × ℝ => dot2 f u₀) :=
      (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
    have hdotw_cont : Continuous (fun f : ℝ × ℝ => dot2 f w) :=
      (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
    have hL : Tendsto (fun k => dot2 (fR k) u₀ + sR k * dot2 (fR k) w) (natUltra : Filter ℕ)
        (𝓝 (dot2 fR_lim u₀ + 0 * dot2 fR_lim w)) :=
      ((hdot_cont.tendsto fR_lim).comp hfR_tend).add (hsR_zero.mul ((hdotw_cont.tendsto fR_lim).comp hfR_tend))
    have hR' : Tendsto (fun k => φ (sR k)) (natUltra : Filter ℕ) (𝓝 1) := by
      rw [← hφ0]; exact (hφ_cont.tendsto 0).comp hsR_zero
    have heq : (fun k => dot2 (fR k) u₀ + sR k * dot2 (fR k) w) = fun k => φ (sR k) := by
      funext k; rw [← hfR_p k]; dsimp only [dot2]; ring
    rw [heq] at hL
    have := tendsto_nhds_unique hL hR'
    linarith
  have hfR_wlim : qR φ 0 ≤ dot2 fR_lim w := by
    have hdotw_cont : Continuous (fun f : ℝ × ℝ => dot2 f w) :=
      (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
    refine ge_of_tendsto ((hdotw_cont.tendsto fR_lim).comp hfR_tend) (Filter.Eventually.of_forall fun k => ?_)
    change qR φ 0 ≤ dot2 (fR k) w; rw [hfR_w k]
    have hm := convex_qR_le_qL_of_lt hconv (hsR_mem k).1
    exact le_trans hm.1 (le_trans hm.2 (convex_qL_le_qR hconv (sR k)).2.2)
  -- Left sequence `s_k ∈ (-1/(k+1), 0)`.
  have hL_seq : ∀ k : ℕ, ∃ s : ℝ, s ∈ Set.Ioo (-(1 / ((k : ℝ) + 1))) 0 ∧ qL φ s = qR φ s := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact convex_exists_diff_in_Ioo hconv (by linarith)
  choose sL hsL_mem hsL_diff using hL_seq
  have hfL_seq : ∀ k : ℕ, ∃ f : ℝ × ℝ, IsSmoothDual N f ∧
      dot2 f (u₀.1 + sL k * w.1, u₀.2 + sL k * w.2) = φ (sL k) ∧
      dot2 f w = qR φ (sL k) :=
    fun k => isSmoothDual_of_1d_diff N u₀ w hdet (sL k) (hsL_diff k)
  choose fL hfL_sm hfL_p hfL_w using hfL_seq
  have hfL_S : ∀ k : ℕ, fL k ∈ { f : ℝ × ℝ | N.dual f = 1 } := fun k => (hfL_sm k).choose_spec.2.1
  have hL_mem : { f : ℝ × ℝ | N.dual f = 1 } ∈ Filter.map fL (natUltra : Filter ℕ) := by
    rw [Filter.mem_map]; exact Filter.univ_mem' hfL_S
  obtain ⟨fL_lim, hfL_lim_S, hfL_tend⟩ := hS_comp.ultrafilter_le_nhds (natUltra.map fL)
    (by rw [Filter.le_principal_iff]; exact hL_mem)
  have hfL_cl : fL_lim ∈ closure { f : ℝ × ℝ | IsSmoothDual N f } := by
    rw [mem_closure_iff_clusterPt]
    have hle : (natUltra.map fL : Filter (ℝ × ℝ)) ≤ 𝓟 { f : ℝ × ℝ | IsSmoothDual N f } := by
      rw [Filter.le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact Filter.univ_mem' hfL_sm
    exact neBot_of_le (le_inf hfL_tend hle)
  have hsL_zero : Tendsto sL (natUltra : Filter ℕ) (𝓝 0) := by
    have hneg : Tendsto (fun k : ℕ => -(1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      simpa using h
    refine (tendsto_of_tendsto_of_tendsto_of_le_of_le hneg tendsto_const_nhds
      (fun k => le_of_lt (hsL_mem k).1) (fun k => le_of_lt (hsL_mem k).2)).mono_left natUltra_le_atTop
  have hfL_u0 : dot2 fL_lim u₀ = 1 := by
    have hdot_cont : Continuous (fun f : ℝ × ℝ => dot2 f u₀) :=
      (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
    have hdotw_cont : Continuous (fun f : ℝ × ℝ => dot2 f w) :=
      (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
    have hL : Tendsto (fun k => dot2 (fL k) u₀ + sL k * dot2 (fL k) w) (natUltra : Filter ℕ)
        (𝓝 (dot2 fL_lim u₀ + 0 * dot2 fL_lim w)) :=
      ((hdot_cont.tendsto fL_lim).comp hfL_tend).add (hsL_zero.mul ((hdotw_cont.tendsto fL_lim).comp hfL_tend))
    have hR' : Tendsto (fun k => φ (sL k)) (natUltra : Filter ℕ) (𝓝 1) := by
      rw [← hφ0]; exact (hφ_cont.tendsto 0).comp hsL_zero
    have heq : (fun k => dot2 (fL k) u₀ + sL k * dot2 (fL k) w) = fun k => φ (sL k) := by
      funext k; rw [← hfL_p k]; dsimp only [dot2]; ring
    rw [heq] at hL
    have := tendsto_nhds_unique hL hR'
    linarith
  have hfL_wlim : dot2 fL_lim w ≤ qL φ 0 := by
    have hdotw_cont : Continuous (fun f : ℝ × ℝ => dot2 f w) :=
      (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
    refine le_of_tendsto ((hdotw_cont.tendsto fL_lim).comp hfL_tend) (Filter.Eventually.of_forall fun k => ?_)
    change dot2 (fL k) w ≤ qL φ 0; rw [hfL_w k]
    have hm := convex_qR_le_qL_of_lt hconv (hsL_mem k).2
    exact le_trans hm.1 hm.2
  exact ⟨fL_lim, fR_lim, hfL_cl, hfR_cl, hfL_lim_S, hfR_lim_S, hfL_u0, hfR_u0, hfL_wlim, hfR_wlim⟩

/-- Every dual unit vector is a 2-point convex combination of `closure (IsSmoothDual N)`. -/
private lemma dual_unit_convex_comb_closure_smooth (N : PlaneNorm) {f₀ : ℝ × ℝ} (hf₀ : N.dual f₀ = 1) :
    ∃ (fL fR : ℝ × ℝ) (θ : ℝ),
      fL ∈ closure { f : ℝ × ℝ | IsSmoothDual N f } ∧
      fR ∈ closure { f : ℝ × ℝ | IsSmoothDual N f } ∧
      0 ≤ θ ∧ θ ≤ 1 ∧
      f₀ = ((1 - θ) * fL.1 + θ * fR.1, (1 - θ) * fL.2 + θ * fR.2) := by
  obtain ⟨u₀, hu₀, hfu₀⟩ := N.dual_attained f₀
  rw [hf₀] at hfu₀
  let w : ℝ × ℝ := (-f₀.2, f₀.1)
  have hfw0 : dot2 f₀ w = 0 := by dsimp only [dot2, w]; ring
  have hdet : u₀.1 * w.2 - u₀.2 * w.1 = 1 := by
    dsimp only [w]; rw [← hfu₀]; dsimp only [dot2]; ring
  have hdet_ne : u₀.1 * w.2 - u₀.2 * w.1 ≠ 0 := by rw [hdet]; norm_num
  obtain ⟨fL, fR, hfL_cl, hfR_cl, _, _, hfL_u, hfR_u, hfL_w, hfR_w⟩ :=
    exists_smooth_limits_along_line N u₀ w hu₀ hdet_ne
  let φ := fun r : ℝ => N.ν (u₀.1 + r * w.1, u₀.2 + r * w.2)
  have hφ_ge : ∀ r : ℝ, 1 ≤ φ r := fun r => by
    have h := N.dot2_le_dual f₀ (u₀.1 + r * w.1, u₀.2 + r * w.2)
    rw [hf₀, one_mul] at h
    have hd : dot2 f₀ (u₀.1 + r * w.1, u₀.2 + r * w.2) = 1 := by
      have : dot2 f₀ (u₀.1 + r * w.1, u₀.2 + r * w.2) = dot2 f₀ u₀ + r * dot2 f₀ w := by
        dsimp only [dot2]; ring
      rw [this, hfu₀, hfw0, mul_zero, add_zero]
    linarith
  have hφ0 : φ 0 = 1 := by simp [φ, hu₀]
  have hqR0 : 0 ≤ qR φ 0 := by
    refine le_csInf ⟨(φ (0 + 1) - φ 0) / 1, 1, one_pos, rfl⟩ ?_
    rintro r ⟨h, hh, rfl⟩
    exact div_nonneg (by linarith [hφ_ge (0 + h)]) (le_of_lt hh)
  have hqL0 : qL φ 0 ≤ 0 := by
    refine csSup_le ⟨(φ 0 - φ (0 - 1)) / 1, 1, one_pos, rfl⟩ ?_
    rintro r ⟨h, hh, rfl⟩
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hφ_ge (0 - h)]) (le_of_lt hh)
  set L := dot2 fL w
  set R := dot2 fR w
  have hL0 : L ≤ 0 := le_trans hfL_w hqL0
  have hR0 : 0 ≤ R := le_trans hqR0 hfR_w
  -- Uniqueness of linear functional given values on `(u₀, w)` since `det = 1`.
  have huniq : ∀ g : ℝ × ℝ, dot2 g u₀ = 1 → dot2 g w = 0 → f₀ = g := by
    intro g hgu hgw
    have h1 : (f₀.1 - g.1) * u₀.1 + (f₀.2 - g.2) * u₀.2 = 0 := by
      dsimp only [dot2] at hfu₀ hgu; linarith
    have h2 : (f₀.1 - g.1) * w.1 + (f₀.2 - g.2) * w.2 = 0 := by
      dsimp only [dot2] at hfw0 hgw; linarith
    ext
    · have : (f₀.1 - g.1) * (u₀.1 * w.2 - u₀.2 * w.1) = 0 := by
        calc (f₀.1 - g.1) * (u₀.1 * w.2 - u₀.2 * w.1)
            = w.2 * ((f₀.1 - g.1) * u₀.1 + (f₀.2 - g.2) * u₀.2) -
              u₀.2 * ((f₀.1 - g.1) * w.1 + (f₀.2 - g.2) * w.2) := by ring
          _ = 0 := by rw [h1, h2]; ring
      rw [hdet, mul_one] at this; linarith
    · have : (f₀.2 - g.2) * (u₀.1 * w.2 - u₀.2 * w.1) = 0 := by
        calc (f₀.2 - g.2) * (u₀.1 * w.2 - u₀.2 * w.1)
            = u₀.1 * ((f₀.1 - g.1) * w.1 + (f₀.2 - g.2) * w.2) -
              w.1 * ((f₀.1 - g.1) * u₀.1 + (f₀.2 - g.2) * u₀.2) := by ring
          _ = 0 := by rw [h1, h2]; ring
      rw [hdet, mul_one] at this; linarith
  by_cases hRL : R - L = 0
  · have hR_eq : R = 0 := by linarith
    refine ⟨fL, fR, 1, hfL_cl, hfR_cl, by norm_num, le_rfl, ?_⟩
    have hf0_eq : f₀ = fR := huniq fR hfR_u hR_eq
    rw [hf0_eq]; ext <;> ring
  · have hRL_pos : 0 < R - L := lt_of_le_of_ne (by linarith) (Ne.symm hRL)
    set θ := (-L) / (R - L)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hRL_pos)
    have hθ1 : θ ≤ 1 := (div_le_one hRL_pos).mpr (by linarith)
    let g : ℝ × ℝ := ((1 - θ) * fL.1 + θ * fR.1, (1 - θ) * fL.2 + θ * fR.2)
    have hgu : dot2 g u₀ = 1 := by
      have : dot2 g u₀ = (1 - θ) * dot2 fL u₀ + θ * dot2 fR u₀ := by dsimp only [dot2, g]; ring
      rw [this, hfL_u, hfR_u]; ring
    have hgw : dot2 g w = 0 := by
      have : dot2 g w = (1 - θ) * L + θ * R := by dsimp only [dot2, g, L, R]; ring
      rw [this]; dsimp only [θ]; field_simp [ne_of_gt hRL_pos]; ring
    exact ⟨fL, fR, θ, hfL_cl, hfR_cl, hθ0, hθ1, huniq g hgu hgw⟩

/-- Biduality for every unit vector `u₀` of `N`: there exists `f` with `N.dual f = 1` and `dot2 f u₀ = 1`. -/
private lemma planeNorm_bidual (N : PlaneNorm) {u₀ : ℝ × ℝ} (hu₀ : N.ν u₀ = 1) :
    ∃ f : ℝ × ℝ, N.dual f = 1 ∧ dot2 f u₀ = 1 := by
  have hu_ne : u₀ ≠ (0, 0) := by intro h0; rw [h0, N.zero] at hu₀; norm_num at hu₀
  let w : ℝ × ℝ := (-u₀.2, u₀.1)
  have hdet_pos : 0 < u₀.1 * w.2 - u₀.2 * w.1 := by
    dsimp only [w]
    by_contra hle; push Not at hle
    have h1 : u₀.1 = 0 := by nlinarith [sq_nonneg u₀.1, sq_nonneg u₀.2]
    have h2 : u₀.2 = 0 := by nlinarith [sq_nonneg u₀.1, sq_nonneg u₀.2]
    exact hu_ne (Prod.ext h1 h2)
  obtain ⟨_, fR, _, _, _, hfR_d, _, hfR_u, _, _⟩ :=
    exists_smooth_limits_along_line N u₀ w hu₀ (ne_of_gt hdet_pos)
  exact ⟨fR, hfR_d, hfR_u⟩

/-! ### 5C. Wire-crossing parallelogram inequality on `IsSmoothDual` -/

/-- Exact value of the 4-site wire-crossing identity `T_id` on `Fin 8` under a price `P`. -/
private lemma wire_id_eval {K : Type} [Field K] (P : Price K 8 (by decide))
    {qX qY : ℕ} (hqX : 0 < qX) (hqY : 0 < qY) :
    let dims : Fin 8 → ℕ := fun s => if s = 0 ∨ s = 1 then qX else if s = 2 ∨ s = 3 then qY else 1
    let Tid := coordTensor K dims (fun idx =>
      if (idx 0).1 = (idx 1).1 ∧ (idx 2).1 = (idx 3).1 then (1 : K) else 0)
    Tid.t ≠ 0 ∧ P.eval Tid = P.dist 0 1 * Real.log (qX : ℝ) + P.dist 2 3 * Real.log (qY : ℝ) := by
  intro dims Tid
  have hne : Tid.t ≠ 0 := by
    rw [coordTensor_t_ne_zero_iff]
    refine ⟨fun s => ⟨0, by dsimp only [dims]; split_ifs <;> omega⟩, ?_⟩
    simp
  refine ⟨hne, ?_⟩
  let E1 := edgeObj K 8 0 1 qX
  let E2 := edgeObj K 8 2 3 qY
  have hE1 : E1.t ≠ 0 := edgeObj_t_ne_zero 0 1 hqX
  have hE2 : E2.t ≠ 0 := edgeObj_t_ne_zero 2 3 hqY
  let d1 : Fin 8 → ℕ := fun s => if s = 0 ∨ s = 1 then qX else 1
  let d2 : Fin 8 → ℕ := fun s => if s = 2 ∨ s = 3 then qY else 1
  have hd_eq : ∀ s : Fin 8, d1 s * d2 s = dims s := by
    intro s; fin_cases s <;> simp [d1, d2, dims]
  have hiso : MME.TensorObj.Isomorphic (MME.TensorObj.kron E1 E2) Tid := by
    have h1 : E1 = coordTensor K d1 (fun idx => if (idx 0).1 = (idx 1).1 then 1 else 0) :=
      edgeObj_eq_coord (by decide) qX
    have h2 : E2 = coordTensor K d2 (fun idx => if (idx 2).1 = (idx 3).1 then 1 else 0) :=
      edgeObj_eq_coord (by decide) qY
    rw [h1, h2]
    refine MME.TensorObj.Isomorphic.trans (coordTensor_kron_iso _ _) ?_
    have he := coordTensor_iso_of_equiv (fun s => finCongr (hd_eq s))
      (fun idx : ∀ s : Fin 8, Fin (d1 s * d2 s) =>
        (if ((finProdFinEquiv.symm (idx 0)).1).1 = ((finProdFinEquiv.symm (idx 1)).1).1 then (1 : K) else 0) *
        (if ((finProdFinEquiv.symm (idx 2)).2).1 = ((finProdFinEquiv.symm (idx 3)).2).1 then (1 : K) else 0))
    convert he using 2
    funext idx
    have h0 : ((finProdFinEquiv.symm ((finCongr (hd_eq 0)).symm (idx 0))).1).1 = (idx 0).1 := by
      simp [d1, d2, finProdFinEquiv]
    have h1' : ((finProdFinEquiv.symm ((finCongr (hd_eq 1)).symm (idx 1))).1).1 = (idx 1).1 := by
      simp [d1, d2, finProdFinEquiv]
    have h2' : ((finProdFinEquiv.symm ((finCongr (hd_eq 2)).symm (idx 2))).2).1 = (idx 2).1 := by
      have hlt : (idx 2).1 < d2 2 := by have := (idx 2).2; simp only [dims, d2] at this ⊢; exact this
      simp [finProdFinEquiv, Fin.modNat, Nat.mod_eq_of_lt hlt]
    have h3' : ((finProdFinEquiv.symm ((finCongr (hd_eq 3)).symm (idx 3))).2).1 = (idx 3).1 := by
      have hlt : (idx 3).1 < d2 3 := by have := (idx 3).2; simp only [dims, d2] at this ⊢; exact this
      simp [finProdFinEquiv, Fin.modNat, Nat.mod_eq_of_lt hlt]
    rw [h0, h1', h2', h3']
    by_cases ha : (idx 0).1 = (idx 1).1 <;> by_cases hb : (idx 2).1 = (idx 3).1 <;> simp [ha, hb]
  rw [← price_eval_of_iso P hiso ((iso_ne_zero_iff hiso).mpr hne),
    (price_basics.1 K (by decide) P).2.2.2.1 E1 E2 hE1 hE2,
    (price_basics.2.2.1 K (by decide) P).2.2.2.2.2 0 1 qX hqX,
    (price_basics.2.2.1 K (by decide) P).2.2.2.2.2 2 3 qY hqY]

/-- **Wire-crossing routing contradiction on an 8-site price `P`:**
No 8-site price with symmetric crossing distances can simultaneously beat `t + u` on both
the `+` and `-` wire-crossing channels by `ε₀ * Δ / 2 > 0`. -/
private lemma wire_crossing_price_contradiction {K : Type} [Field K]
    (P : Price K 8 (by decide))
    {t u δ ε₀ ρ Δ dX_p dY_p dX_m dY_m : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hδ_abs : |δ| < t ^ 2 + u ^ 2)
    (hε₀_pos : 0 < ε₀) (hρ : 0 < ρ) (hΔ : 0 < Δ)
    (hdX_p_nn : 0 ≤ dX_p) (hdY_p_nn : 0 ≤ dY_p) (hdX_m_nn : 0 ≤ dX_m) (hdY_m_nn : 0 ≤ dY_m)
    (hd01 : P.dist 0 1 = 2 * ρ) (hd23 : P.dist 2 3 = 2 * ρ)
    (hd04 : P.dist 0 4 = ρ * dX_p) (hd51 : P.dist 5 1 = ρ * dX_p)
    (hd24 : P.dist 2 4 = ρ * dY_p) (hd53 : P.dist 5 3 = ρ * dY_p)
    (hd45 : P.dist 4 5 = 2 * ρ * ε₀)
    (hd06 : P.dist 0 6 = ρ * dX_m) (hd71 : P.dist 7 1 = ρ * dX_m)
    (hd36 : P.dist 3 6 = ρ * dY_m) (hd72 : P.dist 7 2 = ρ * dY_m)
    (hd67 : P.dist 6 7 = 2 * ρ * ε₀)
    (hrout_p : t * dX_p + u * dY_p + ε₀ * Real.sqrt (t ^ 2 + u ^ 2 + δ) ≤ t + u - ε₀ * Δ / 2)
    (hrout_m : t * dX_m + u * dY_m + ε₀ * Real.sqrt (t ^ 2 + u ^ 2 - δ) ≤ t + u - ε₀ * Δ / 2) :
    False := by
  set S := t ^ 2 + u ^ 2
  set η := min (min (t / 2) (u / 2)) (ε₀ * Δ / (4 * (2 + ε₀)))
  have hη : 0 < η := by positivity
  obtain ⟨N₀, hwc⟩ := wire_crossing t u δ η ht hu hδ_abs hη
  have ht_η : 0 < t - η := by
    have : η ≤ t / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hu_η : 0 < u - η := by
    have : η ≤ u / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hmargin : ε₀ * Δ / 4 ≤ ε₀ * Δ / 2 - (2 + ε₀) * η := by
    have h1 : η ≤ ε₀ * Δ / (4 * (2 + ε₀)) := min_le_right _ _
    have h2 : (2 + ε₀) * η ≤ ε₀ * Δ / 4 := by
      have := (le_div_iff₀ (show (0 : ℝ) < 4 * (2 + ε₀) by positivity)).mp h1
      linarith
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD_nn : 0 ≤ P.scale := (price_basics.1 K (by decide) P).1
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (max (Real.log 2 / (t - η)) (Real.log 2 / (u - η)))
    (((4 * ρ + P.scale) * Real.log 2) / (2 * ρ * (ε₀ * Δ / 4))))
  let n := max N₀ (N₁ + 1)
  have hn_N0 : N₀ ≤ n := le_max_left _ _
  have hn_gt : (N₁ : ℝ) < (n : ℝ) := by
    have h1 : N₁ < N₁ + 1 := Nat.lt_succ_self N₁
    have h2 : N₁ + 1 ≤ n := le_max_right _ _
    exact_mod_cast lt_of_lt_of_le h1 h2
  obtain ⟨qX, qY, Rpos, Rneg, hqX_pos, hqY_pos, hRp_pos, hRn_pos, hqX_lo, hqY_lo, hRp_hi, hRn_hi,
    A, B, C, D, hAB_CD⟩ := hwc n hn_N0
  let qX' : ℕ := Nat.floor (Real.exp ((n : ℝ) * (t - η)))
  let qY' : ℕ := Nat.floor (Real.exp ((n : ℝ) * (u - η)))
  have hexpX_ge2 : (2 : ℝ) ≤ Real.exp ((n : ℝ) * (t - η)) := by
    have h1 : Real.log 2 / (t - η) < (n : ℝ) :=
      lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN₁) hn_gt
    have h2 : Real.log 2 < (n : ℝ) * (t - η) := (div_lt_iff₀ ht_η).mp h1
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact le_of_lt (Real.exp_lt_exp.mpr h2)
  have hexpY_ge2 : (2 : ℝ) ≤ Real.exp ((n : ℝ) * (u - η)) := by
    have h1 : Real.log 2 / (u - η) < (n : ℝ) :=
      lt_trans (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN₁) hn_gt
    have h2 : Real.log 2 < (n : ℝ) * (u - η) := (div_lt_iff₀ hu_η).mp h1
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact le_of_lt (Real.exp_lt_exp.mpr h2)
  have hqX'_le_qX : qX' ≤ qX := by
    refine Nat.floor_le_of_le ?_
    have hqX_r : (0 : ℝ) < (qX : ℝ) := by exact_mod_cast hqX_pos
    rw [← Real.exp_log hqX_r]
    exact Real.exp_le_exp.mpr hqX_lo
  have hqY'_le_qY : qY' ≤ qY := by
    refine Nat.floor_le_of_le ?_
    have hqY_r : (0 : ℝ) < (qY : ℝ) := by exact_mod_cast hqY_pos
    rw [← Real.exp_log hqY_r]
    exact Real.exp_le_exp.mpr hqY_lo
  have hqX'_pos : 0 < qX' := Nat.floor_pos.mpr (by linarith)
  have hqY'_pos : 0 < qY' := Nat.floor_pos.mpr (by linarith)
  have hlogX'_hi : Real.log (qX' : ℝ) ≤ (n : ℝ) * t := by
    have h1 : (qX' : ℝ) ≤ Real.exp ((n : ℝ) * (t - η)) := Nat.floor_le (by positivity)
    have h2 : Real.log (qX' : ℝ) ≤ (n : ℝ) * (t - η) := by
      have := Real.log_le_log (by exact_mod_cast hqX'_pos) h1
      rwa [Real.log_exp] at this
    exact le_trans h2 (mul_le_mul_of_nonneg_left (by linarith only [hη]) (Nat.cast_nonneg n))
  have hlogY'_hi : Real.log (qY' : ℝ) ≤ (n : ℝ) * u := by
    have h1 : (qY' : ℝ) ≤ Real.exp ((n : ℝ) * (u - η)) := Nat.floor_le (by positivity)
    have h2 : Real.log (qY' : ℝ) ≤ (n : ℝ) * (u - η) := by
      have := Real.log_le_log (by exact_mod_cast hqY'_pos) h1
      rwa [Real.log_exp] at this
    exact le_trans h2 (mul_le_mul_of_nonneg_left (by linarith only [hη]) (Nat.cast_nonneg n))
  have hlogX'_lo : (n : ℝ) * (t - η) - Real.log 2 ≤ Real.log (qX' : ℝ) := by
    have h1 : Real.exp ((n : ℝ) * (t - η)) / 2 ≤ (qX' : ℝ) := by
      have hlt := Nat.lt_floor_add_one (Real.exp ((n : ℝ) * (t - η)))
      linarith only [hexpX_ge2, hlt]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by norm_num), Real.log_exp] at h2
    exact h2
  have hlogY'_lo : (n : ℝ) * (u - η) - Real.log 2 ≤ Real.log (qY' : ℝ) := by
    have h1 : Real.exp ((n : ℝ) * (u - η)) / 2 ≤ (qY' : ℝ) := by
      have hlt := Nat.lt_floor_add_one (Real.exp ((n : ℝ) * (u - η)))
      linarith only [hexpY_ge2, hlt]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by norm_num), Real.log_exp] at h2
    exact h2
  let A' : Fin Rpos → Fin qX' → Fin qY' → K := fun r x y =>
    (A r (Fin.castLE hqX'_le_qX x) (Fin.castLE hqY'_le_qY y) : K)
  let B' : Fin Rpos → Fin qX' → Fin qY' → K := fun r x y =>
    (B r (Fin.castLE hqX'_le_qX x) (Fin.castLE hqY'_le_qY y) : K)
  let C' : Fin Rneg → Fin qX' → Fin qY' → K := fun r x y =>
    (C r (Fin.castLE hqX'_le_qX x) (Fin.castLE hqY'_le_qY y) : K)
  let D' : Fin Rneg → Fin qX' → Fin qY' → K := fun r x y =>
    (D r (Fin.castLE hqX'_le_qX x) (Fin.castLE hqY'_le_qY y) : K)
  let dims : Fin 8 → ℕ := fun s => if s = 0 ∨ s = 1 then qX' else if s = 2 ∨ s = 3 then qY' else 1
  let dimsM : Fin 8 → ℕ := fun s => if s = 0 ∨ s = 1 then qX' else if s = 3 ∨ s = 2 then qY' else 1
  have hdimsM : dimsM = dims := by funext s; fin_cases s <;> rfl
  have h2not : ¬ ((2 : Fin 8) = 0 ∨ (2 : Fin 8) = 1) := by decide
  have h3not : ¬ ((3 : Fin 8) = 0 ∨ (3 : Fin 8) = 1) := by decide
  let cId : (∀ s : Fin 8, Fin (dims s)) → K := fun idx =>
    if (idx 0).1 = (idx 1).1 ∧ (idx 2).1 = (idx 3).1 then 1 else 0
  let cP : (∀ s : Fin 8, Fin (dims s)) → K := fun idx =>
    ∑ r : Fin Rpos,
      A' r ⟨(idx 0).1, by have := (idx 0).2; simp only [dims, true_or, ↓reduceIte] at this; exact this⟩
           ⟨(idx 2).1, by have := (idx 2).2; simp only [dims, h2not, true_or, ↓reduceIte] at this; exact this⟩ *
      B' r ⟨(idx 1).1, by have := (idx 1).2; simp only [dims, or_true, ↓reduceIte] at this; exact this⟩
           ⟨(idx 3).1, by have := (idx 3).2; simp only [dims, h3not, or_true, ↓reduceIte] at this; exact this⟩
  let cM : (∀ s : Fin 8, Fin (dims s)) → K := fun idx =>
    ∑ r : Fin Rneg,
      C' r ⟨(idx 0).1, by have := (idx 0).2; simp only [dims, true_or, ↓reduceIte] at this; exact this⟩
           ⟨(idx 3).1, by have := (idx 3).2; simp only [dims, h3not, or_true, ↓reduceIte] at this; exact this⟩ *
      D' r ⟨(idx 1).1, by have := (idx 1).2; simp only [dims, or_true, ↓reduceIte] at this; exact this⟩
           ⟨(idx 2).1, by have := (idx 2).2; simp only [dims, h2not, true_or, ↓reduceIte] at this; exact this⟩
  have hsum_c : ∀ idx, cP idx + cM idx = cId idx := by
    intro idx
    let x1 : Fin qX' := ⟨(idx 0).1, by have := (idx 0).2; simp only [dims, true_or, ↓reduceIte] at this; exact this⟩
    let x2 : Fin qX' := ⟨(idx 1).1, by have := (idx 1).2; simp only [dims, or_true, ↓reduceIte] at this; exact this⟩
    let y1 : Fin qY' := ⟨(idx 2).1, by have := (idx 2).2; simp only [dims, h2not, true_or, ↓reduceIte] at this; exact this⟩
    let y2 : Fin qY' := ⟨(idx 3).1, by have := (idx 3).2; simp only [dims, h3not, or_true, ↓reduceIte] at this; exact this⟩
    have hZ := hAB_CD (Fin.castLE hqX'_le_qX x1) (Fin.castLE hqX'_le_qX x2)
      (Fin.castLE hqY'_le_qY y1) (Fin.castLE hqY'_le_qY y2)
    have hK := congrArg (Int.cast : ℤ → K) hZ
    simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero] at hK
    have hiff : (Fin.castLE hqX'_le_qX x1 = Fin.castLE hqX'_le_qX x2 ∧
        Fin.castLE hqY'_le_qY y1 = Fin.castLE hqY'_le_qY y2) ↔
        ((idx 0).1 = (idx 1).1 ∧ (idx 2).1 = (idx 3).1) := by
      simp [Fin.ext_iff, x1, x2, y1, y2]
    rw [if_congr hiff rfl rfl] at hK
    exact hK
  let tP : PiTensorProduct K (finSpace K dims) := (coordTensor K dims cP).t
  let tM : PiTensorProduct K (finSpace K dims) := (coordTensor K dims cM).t
  let tId : PiTensorProduct K (finSpace K dims) := (coordTensor K dims cId).t
  have ht_sum : tP + tM = tId := by
    apply coordTensor_ext_t; intro idx
    rw [map_add, map_add]
    dsimp only [tP, tM, tId]
    rw [tprod_basis_coord, tprod_basis_coord, tprod_basis_coord, hsum_c]
  obtain ⟨hId_ne, hId_eval⟩ := wire_id_eval P hqX'_pos hqY'_pos
  set Bbound := 2 * ρ * (n : ℝ) * (t + u - ε₀ * Δ / 2 + ε₀ * η)
  have hP_bd : tP ≠ 0 → P.eval (mkFinObj K dims tP) ≤ Bbound := by
    intro hne
    have hrb := rank_routing_bound P 0 1 2 3 4 5
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      hqX'_pos hqY'_pos hRp_pos A' B' hne
    rw [hd04, hd51, hd24, hd53, hd45] at hrb
    have h1 : (ρ * dX_p + ρ * dX_p) * Real.log (qX' : ℝ) ≤ 2 * ρ * dX_p * ((n : ℝ) * t) := by
      have hnn : 0 ≤ 2 * ρ * dX_p := mul_nonneg (by positivity) hdX_p_nn
      have hm := mul_le_mul_of_nonneg_left hlogX'_hi hnn
      linarith only [hm]
    have h2 : (ρ * dY_p + ρ * dY_p) * Real.log (qY' : ℝ) ≤ 2 * ρ * dY_p * ((n : ℝ) * u) := by
      have hnn : 0 ≤ 2 * ρ * dY_p := mul_nonneg (by positivity) hdY_p_nn
      have hm := mul_le_mul_of_nonneg_left hlogY'_hi hnn
      linarith only [hm]
    have h3 : 2 * ρ * ε₀ * Real.log (Rpos : ℝ) ≤ 2 * ρ * ε₀ * ((n : ℝ) * (Real.sqrt (S + δ) + η)) :=
      mul_le_mul_of_nonneg_left hRp_hi (by positivity)
    have h4 : 2 * ρ * (n : ℝ) * (t * dX_p + u * dY_p + ε₀ * Real.sqrt (S + δ)) ≤
        2 * ρ * (n : ℝ) * (t + u - ε₀ * Δ / 2) :=
      mul_le_mul_of_nonneg_left hrout_p (by positivity)
    have hsum : (ρ * dX_p + ρ * dX_p) * Real.log (qX' : ℝ) +
        (ρ * dY_p + ρ * dY_p) * Real.log (qY' : ℝ) + 2 * ρ * ε₀ * Real.log (Rpos : ℝ) ≤ Bbound := by
      have hring : 2 * ρ * dX_p * ((n : ℝ) * t) + 2 * ρ * dY_p * ((n : ℝ) * u) +
          2 * ρ * ε₀ * ((n : ℝ) * (Real.sqrt (S + δ) + η)) =
          2 * ρ * (n : ℝ) * (t * dX_p + u * dY_p + ε₀ * Real.sqrt (S + δ)) +
          2 * ρ * (n : ℝ) * (ε₀ * η) := by ring
      have hringB : Bbound = 2 * ρ * (n : ℝ) * (t + u - ε₀ * Δ / 2) + 2 * ρ * (n : ℝ) * (ε₀ * η) := by
        dsimp only [Bbound]; ring
      linarith only [h1, h2, h3, h4, hring, hringB]
    exact le_trans hrb hsum
  have hM_bd : tM ≠ 0 → P.eval (mkFinObj K dims tM) ≤ Bbound := by
    intro hne
    have hrb := rank_routing_bound P 0 1 3 2 6 7
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      hqX'_pos hqY'_pos hRn_pos C' D'
    have hisoM : MME.TensorObj.Isomorphic (coordTensor K dims cM)
        (coordTensor K dimsM (fun idx =>
          ∑ r : Fin Rneg,
            C' r ⟨(idx 0).1, by have := (idx 0).2; simp only [dimsM, true_or, ↓reduceIte] at this; exact this⟩
                 ⟨(idx 3).1, by have := (idx 3).2; simp only [dimsM, h3not, true_or, ↓reduceIte] at this; exact this⟩ *
            D' r ⟨(idx 1).1, by have := (idx 1).2; simp only [dimsM, or_true, ↓reduceIte] at this; exact this⟩
                 ⟨(idx 2).1, by have := (idx 2).2; simp only [dimsM, h2not, or_true, ↓reduceIte] at this; exact this⟩)) := by
      have he := coordTensor_iso_of_equiv (fun s => finCongr (congrFun hdimsM.symm s)) cM
      convert he using 2
      rfl
    have hrb' := hrb ((iso_ne_zero_iff hisoM).mp hne)
    rw [← price_eval_of_iso P hisoM hne] at hrb'
    rw [hd06, hd71, hd36, hd72, hd67] at hrb'
    have h1 : (ρ * dX_m + ρ * dX_m) * Real.log (qX' : ℝ) ≤ 2 * ρ * dX_m * ((n : ℝ) * t) := by
      have hnn : 0 ≤ 2 * ρ * dX_m := mul_nonneg (by positivity) hdX_m_nn
      have hm := mul_le_mul_of_nonneg_left hlogX'_hi hnn
      linarith only [hm]
    have h2 : (ρ * dY_m + ρ * dY_m) * Real.log (qY' : ℝ) ≤ 2 * ρ * dY_m * ((n : ℝ) * u) := by
      have hnn : 0 ≤ 2 * ρ * dY_m := mul_nonneg (by positivity) hdY_m_nn
      have hm := mul_le_mul_of_nonneg_left hlogY'_hi hnn
      linarith only [hm]
    have h3 : 2 * ρ * ε₀ * Real.log (Rneg : ℝ) ≤ 2 * ρ * ε₀ * ((n : ℝ) * (Real.sqrt (S - δ) + η)) :=
      mul_le_mul_of_nonneg_left hRn_hi (by positivity)
    have h4 : 2 * ρ * (n : ℝ) * (t * dX_m + u * dY_m + ε₀ * Real.sqrt (S - δ)) ≤
        2 * ρ * (n : ℝ) * (t + u - ε₀ * Δ / 2) :=
      mul_le_mul_of_nonneg_left hrout_m (by positivity)
    have hsum : (ρ * dX_m + ρ * dX_m) * Real.log (qX' : ℝ) +
        (ρ * dY_m + ρ * dY_m) * Real.log (qY' : ℝ) + 2 * ρ * ε₀ * Real.log (Rneg : ℝ) ≤ Bbound := by
      have hring : 2 * ρ * dX_m * ((n : ℝ) * t) + 2 * ρ * dY_m * ((n : ℝ) * u) +
          2 * ρ * ε₀ * ((n : ℝ) * (Real.sqrt (S - δ) + η)) =
          2 * ρ * (n : ℝ) * (t * dX_m + u * dY_m + ε₀ * Real.sqrt (S - δ)) +
          2 * ρ * (n : ℝ) * (ε₀ * η) := by ring
      have hringB : Bbound = 2 * ρ * (n : ℝ) * (t + u - ε₀ * Δ / 2) + 2 * ρ * (n : ℝ) * (ε₀ * η) := by
        dsimp only [Bbound]; ring
      linarith only [h1, h2, h3, h4, hring, hringB]
    exact le_trans hrb' hsum
  have hsb := price_sum_two P dims tP tM Bbound (by rw [ht_sum]; exact hId_ne) hP_bd hM_bd
  rw [ht_sum] at hsb
  change P.eval (coordTensor K dims cId) ≤ Bbound + P.scale * Real.log 2 at hsb
  rw [hId_eval, hd01, hd23] at hsb
  have hlo : 2 * ρ * ((n : ℝ) * (t + u - 2 * η) - 2 * Real.log 2) ≤
      2 * ρ * Real.log (qX' : ℝ) + 2 * ρ * Real.log (qY' : ℝ) := by
    have hsum_lo : (n : ℝ) * (t + u - 2 * η) - 2 * Real.log 2 ≤
        Real.log (qX' : ℝ) + Real.log (qY' : ℝ) := by linarith only [hlogX'_lo, hlogY'_lo]
    have hm := mul_le_mul_of_nonneg_left hsum_lo (show 0 ≤ 2 * ρ by positivity)
    linarith only [hm]
  have hfinal_le : 2 * ρ * (n : ℝ) * (ε₀ * Δ / 4) ≤ (4 * ρ + P.scale) * Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_left hmargin (show 0 ≤ 2 * ρ * (n : ℝ) by positivity)
    dsimp only [Bbound] at hsb
    linarith only [hsb, hlo, hmul]
  have hfinal_gt : (4 * ρ + P.scale) * Real.log 2 < 2 * ρ * (n : ℝ) * (ε₀ * Δ / 4) := by
    have h1 : ((4 * ρ + P.scale) * Real.log 2) / (2 * ρ * (ε₀ * Δ / 4)) < (n : ℝ) :=
      lt_trans (lt_of_le_of_lt (le_max_right _ _) hN₁) hn_gt
    have h2 := (div_lt_iff₀ (show (0 : ℝ) < 2 * ρ * (ε₀ * Δ / 4) by positivity)).mp h1
    linarith only [h2]
  linarith only [hfinal_le, hfinal_gt]

/-- Helper placing 8 positive sites around `(1, 1)` for the wire-crossing configuration and
recording all 12 pairwise distances. -/
private lemma wire_crossing_8pts_setup {K : Type} [Field K] (N : PlaneNorm)
    (hPrice8 : ∀ pts : Fin 8 → ℝ × ℝ, (∀ i, 0 < (pts i).1 ∧ 0 < (pts i).2) →
      ∃ P : Price K 8 (by decide), ∀ i j : Fin 8,
        P.dist i j = N.ν ((pts j).1 - (pts i).1, (pts j).2 - (pts i).2))
    {u₁ u₂ vp vm : ℝ × ℝ} {ε₀ : ℝ}
    (hu₁ : N.ν u₁ = 1) (hu₂ : N.ν u₂ = 1) (hvp : N.ν vp = 1) (hvm : N.ν vm = 1)
    (hε₀_pos : 0 < ε₀) (hε₀1 : ε₀ < 1) :
    ∃ (ρ : ℝ) (P : Price K 8 (by decide)), 0 < ρ ∧
      P.dist 0 1 = 2 * ρ ∧ P.dist 2 3 = 2 * ρ ∧
      P.dist 0 4 = ρ * N.ν (u₁.1 - ε₀ * vp.1, u₁.2 - ε₀ * vp.2) ∧
      P.dist 5 1 = ρ * N.ν (u₁.1 - ε₀ * vp.1, u₁.2 - ε₀ * vp.2) ∧
      P.dist 2 4 = ρ * N.ν (u₂.1 - ε₀ * vp.1, u₂.2 - ε₀ * vp.2) ∧
      P.dist 5 3 = ρ * N.ν (u₂.1 - ε₀ * vp.1, u₂.2 - ε₀ * vp.2) ∧
      P.dist 4 5 = 2 * ρ * ε₀ ∧
      P.dist 0 6 = ρ * N.ν (u₁.1 - ε₀ * vm.1, u₁.2 - ε₀ * vm.2) ∧
      P.dist 7 1 = ρ * N.ν (u₁.1 - ε₀ * vm.1, u₁.2 - ε₀ * vm.2) ∧
      P.dist 3 6 = ρ * N.ν (u₂.1 + ε₀ * vm.1, u₂.2 + ε₀ * vm.2) ∧
      P.dist 7 2 = ρ * N.ν (u₂.1 + ε₀ * vm.1, u₂.2 + ε₀ * vm.2) ∧
      P.dist 6 7 = 2 * ρ * ε₀ := by
  set Bmax := |u₁.1| + |u₁.2| + |u₂.1| + |u₂.2| + |vp.1| + |vp.2| + |vm.1| + |vm.2| + 1
  have hBmax : 0 < Bmax := by positivity
  set ρ := 1 / (2 * Bmax)
  have hρ : 0 < ρ := by positivity
  let pts : Fin 8 → ℝ × ℝ := fun i =>
    match i.1 with
    | 0 => (1 + ρ * u₁.1, 1 + ρ * u₁.2)
    | 1 => (1 - ρ * u₁.1, 1 - ρ * u₁.2)
    | 2 => (1 + ρ * u₂.1, 1 + ρ * u₂.2)
    | 3 => (1 - ρ * u₂.1, 1 - ρ * u₂.2)
    | 4 => (1 + ρ * ε₀ * vp.1, 1 + ρ * ε₀ * vp.2)
    | 5 => (1 - ρ * ε₀ * vp.1, 1 - ρ * ε₀ * vp.2)
    | 6 => (1 + ρ * ε₀ * vm.1, 1 + ρ * ε₀ * vm.2)
    | _ => (1 - ρ * ε₀ * vm.1, 1 - ρ * ε₀ * vm.2)
  have hpts_pos : ∀ i : Fin 8, 0 < (pts i).1 ∧ 0 < (pts i).2 := by
    have hbound : ∀ x : ℝ, |x| ≤ Bmax → 0 < 1 + ρ * x ∧ 0 < 1 - ρ * x := by
      intro x hx
      have habs : |ρ * x| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hρ]
        have hmul := mul_le_mul_of_nonneg_left hx (le_of_lt hρ)
        have hEq : ρ * Bmax = 1 / 2 := by dsimp only [ρ]; field_simp [ne_of_gt hBmax]
        linarith only [hmul, hEq]
      have h1 := abs_le.mp habs
      exact ⟨by linarith only [h1.1], by linarith only [h1.2]⟩
    have hbe : ∀ x : ℝ, |x| ≤ Bmax → |ε₀ * x| ≤ Bmax := fun x hx => by
      rw [abs_mul, abs_of_pos hε₀_pos]
      have hm := mul_le_mul_of_nonneg_right (le_of_lt hε₀1) (abs_nonneg x)
      linarith only [hm, hx]
    have ha1 : 0 ≤ |u₁.1| := abs_nonneg _; have ha2 : 0 ≤ |u₁.2| := abs_nonneg _
    have hb1 : 0 ≤ |u₂.1| := abs_nonneg _; have hb2 : 0 ≤ |u₂.2| := abs_nonneg _
    have hc1 : 0 ≤ |vp.1| := abs_nonneg _; have hc2 : 0 ≤ |vp.2| := abs_nonneg _
    have hd1 : 0 ≤ |vm.1| := abs_nonneg _; have hd2 : 0 ≤ |vm.2| := abs_nonneg _
    have hle_u11 : |u₁.1| ≤ Bmax := by dsimp only [Bmax]; linarith only [ha2, hb1, hb2, hc1, hc2, hd1, hd2]
    have hle_u12 : |u₁.2| ≤ Bmax := by dsimp only [Bmax]; linarith only [ha1, hb1, hb2, hc1, hc2, hd1, hd2]
    have hle_u21 : |u₂.1| ≤ Bmax := by dsimp only [Bmax]; linarith only [ha1, ha2, hb2, hc1, hc2, hd1, hd2]
    have hle_u22 : |u₂.2| ≤ Bmax := by dsimp only [Bmax]; linarith only [ha1, ha2, hb1, hc1, hc2, hd1, hd2]
    have hle_vp1 : |vp.1| ≤ Bmax := by dsimp only [Bmax]; linarith only [ha1, ha2, hb1, hb2, hc2, hd1, hd2]
    have hle_vp2 : |vp.2| ≤ Bmax := by dsimp only [Bmax]; linarith only [ha1, ha2, hb1, hb2, hc1, hd1, hd2]
    have hle_vm1 : |vm.1| ≤ Bmax := by dsimp only [Bmax]; linarith only [ha1, ha2, hb1, hb2, hc1, hc2, hd2]
    have hle_vm2 : |vm.2| ≤ Bmax := by dsimp only [Bmax]; linarith only [ha1, ha2, hb1, hb2, hc1, hc2, hd1]
    intro i; fin_cases i
    · exact ⟨(hbound _ hle_u11).1, (hbound _ hle_u12).1⟩
    · exact ⟨(hbound _ hle_u11).2, (hbound _ hle_u12).2⟩
    · exact ⟨(hbound _ hle_u21).1, (hbound _ hle_u22).1⟩
    · exact ⟨(hbound _ hle_u21).2, (hbound _ hle_u22).2⟩
    · change 0 < 1 + ρ * ε₀ * vp.1 ∧ 0 < 1 + ρ * ε₀ * vp.2
      rw [mul_assoc, mul_assoc]
      exact ⟨(hbound _ (hbe _ hle_vp1)).1, (hbound _ (hbe _ hle_vp2)).1⟩
    · change 0 < 1 - ρ * ε₀ * vp.1 ∧ 0 < 1 - ρ * ε₀ * vp.2
      rw [mul_assoc, mul_assoc]
      exact ⟨(hbound _ (hbe _ hle_vp1)).2, (hbound _ (hbe _ hle_vp2)).2⟩
    · change 0 < 1 + ρ * ε₀ * vm.1 ∧ 0 < 1 + ρ * ε₀ * vm.2
      rw [mul_assoc, mul_assoc]
      exact ⟨(hbound _ (hbe _ hle_vm1)).1, (hbound _ (hbe _ hle_vm2)).1⟩
    · change 0 < 1 - ρ * ε₀ * vm.1 ∧ 0 < 1 - ρ * ε₀ * vm.2
      rw [mul_assoc, mul_assoc]
      exact ⟨(hbound _ (hbe _ hle_vm1)).2, (hbound _ (hbe _ hle_vm2)).2⟩
  obtain ⟨P, hP⟩ := hPrice8 pts hpts_pos
  have hp0 : pts 0 = (1 + ρ * u₁.1, 1 + ρ * u₁.2) := rfl
  have hp1 : pts 1 = (1 - ρ * u₁.1, 1 - ρ * u₁.2) := rfl
  have hp2 : pts 2 = (1 + ρ * u₂.1, 1 + ρ * u₂.2) := rfl
  have hp3 : pts 3 = (1 - ρ * u₂.1, 1 - ρ * u₂.2) := rfl
  have hp4 : pts 4 = (1 + ρ * ε₀ * vp.1, 1 + ρ * ε₀ * vp.2) := rfl
  have hp5 : pts 5 = (1 - ρ * ε₀ * vp.1, 1 - ρ * ε₀ * vp.2) := rfl
  have hp6 : pts 6 = (1 + ρ * ε₀ * vm.1, 1 + ρ * ε₀ * vm.2) := rfl
  have hp7 : pts 7 = (1 - ρ * ε₀ * vm.1, 1 - ρ * ε₀ * vm.2) := rfl
  have hneg2 : |-2 * ρ| = 2 * ρ := by rw [abs_of_neg (by linarith only [hρ])]; ring
  have hneg2e : |-2 * ρ * ε₀| = 2 * ρ * ε₀ := by
    have hpos : 0 < 2 * ρ * ε₀ := mul_pos (mul_pos (by norm_num) hρ) hε₀_pos
    rw [abs_of_neg (by linarith only [hpos])]; ring
  refine ⟨ρ, P, hρ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP 0 1, hp0, hp1]
    have heq : (1 - ρ * u₁.1 - (1 + ρ * u₁.1), 1 - ρ * u₁.2 - (1 + ρ * u₁.2)) =
        ((-2 * ρ) * u₁.1, (-2 * ρ) * u₁.2) := by ext <;> ring
    rw [heq, N.smul (-2 * ρ) u₁, hneg2, hu₁, mul_one]
  · rw [hP 2 3, hp2, hp3]
    have heq : (1 - ρ * u₂.1 - (1 + ρ * u₂.1), 1 - ρ * u₂.2 - (1 + ρ * u₂.2)) =
        ((-2 * ρ) * u₂.1, (-2 * ρ) * u₂.2) := by ext <;> ring
    rw [heq, N.smul (-2 * ρ) u₂, hneg2, hu₂, mul_one]
  · rw [hP 0 4, hp0, hp4]
    have heq : (1 + ρ * ε₀ * vp.1 - (1 + ρ * u₁.1), 1 + ρ * ε₀ * vp.2 - (1 + ρ * u₁.2)) =
        ((-ρ) * (u₁.1 - ε₀ * vp.1), (-ρ) * (u₁.2 - ε₀ * vp.2)) := by ext <;> ring
    rw [heq, N.smul (-ρ) (u₁.1 - ε₀ * vp.1, u₁.2 - ε₀ * vp.2), abs_neg, abs_of_pos hρ]
  · rw [hP 5 1, hp5, hp1]
    have heq : (1 - ρ * u₁.1 - (1 - ρ * ε₀ * vp.1), 1 - ρ * u₁.2 - (1 - ρ * ε₀ * vp.2)) =
        ((-ρ) * (u₁.1 - ε₀ * vp.1), (-ρ) * (u₁.2 - ε₀ * vp.2)) := by ext <;> ring
    rw [heq, N.smul (-ρ) (u₁.1 - ε₀ * vp.1, u₁.2 - ε₀ * vp.2), abs_neg, abs_of_pos hρ]
  · rw [hP 2 4, hp2, hp4]
    have heq : (1 + ρ * ε₀ * vp.1 - (1 + ρ * u₂.1), 1 + ρ * ε₀ * vp.2 - (1 + ρ * u₂.2)) =
        ((-ρ) * (u₂.1 - ε₀ * vp.1), (-ρ) * (u₂.2 - ε₀ * vp.2)) := by ext <;> ring
    rw [heq, N.smul (-ρ) (u₂.1 - ε₀ * vp.1, u₂.2 - ε₀ * vp.2), abs_neg, abs_of_pos hρ]
  · rw [hP 5 3, hp5, hp3]
    have heq : (1 - ρ * u₂.1 - (1 - ρ * ε₀ * vp.1), 1 - ρ * u₂.2 - (1 - ρ * ε₀ * vp.2)) =
        ((-ρ) * (u₂.1 - ε₀ * vp.1), (-ρ) * (u₂.2 - ε₀ * vp.2)) := by ext <;> ring
    rw [heq, N.smul (-ρ) (u₂.1 - ε₀ * vp.1, u₂.2 - ε₀ * vp.2), abs_neg, abs_of_pos hρ]
  · rw [hP 4 5, hp4, hp5]
    have heq : (1 - ρ * ε₀ * vp.1 - (1 + ρ * ε₀ * vp.1), 1 - ρ * ε₀ * vp.2 - (1 + ρ * ε₀ * vp.2)) =
        ((-2 * ρ * ε₀) * vp.1, (-2 * ρ * ε₀) * vp.2) := by ext <;> ring
    rw [heq, N.smul (-2 * ρ * ε₀) vp, hneg2e, hvp, mul_one]
  · rw [hP 0 6, hp0, hp6]
    have heq : (1 + ρ * ε₀ * vm.1 - (1 + ρ * u₁.1), 1 + ρ * ε₀ * vm.2 - (1 + ρ * u₁.2)) =
        ((-ρ) * (u₁.1 - ε₀ * vm.1), (-ρ) * (u₁.2 - ε₀ * vm.2)) := by ext <;> ring
    rw [heq, N.smul (-ρ) (u₁.1 - ε₀ * vm.1, u₁.2 - ε₀ * vm.2), abs_neg, abs_of_pos hρ]
  · rw [hP 7 1, hp7, hp1]
    have heq : (1 - ρ * u₁.1 - (1 - ρ * ε₀ * vm.1), 1 - ρ * u₁.2 - (1 - ρ * ε₀ * vm.2)) =
        ((-ρ) * (u₁.1 - ε₀ * vm.1), (-ρ) * (u₁.2 - ε₀ * vm.2)) := by ext <;> ring
    rw [heq, N.smul (-ρ) (u₁.1 - ε₀ * vm.1, u₁.2 - ε₀ * vm.2), abs_neg, abs_of_pos hρ]
  · rw [hP 3 6, hp3, hp6]
    have heq : (1 + ρ * ε₀ * vm.1 - (1 - ρ * u₂.1), 1 + ρ * ε₀ * vm.2 - (1 - ρ * u₂.2)) =
        (ρ * (u₂.1 + ε₀ * vm.1), ρ * (u₂.2 + ε₀ * vm.2)) := by ext <;> ring
    rw [heq, N.smul ρ (u₂.1 + ε₀ * vm.1, u₂.2 + ε₀ * vm.2), abs_of_pos hρ]
  · rw [hP 7 2, hp7, hp2]
    have heq : (1 + ρ * u₂.1 - (1 - ρ * ε₀ * vm.1), 1 + ρ * u₂.2 - (1 - ρ * ε₀ * vm.2)) =
        (ρ * (u₂.1 + ε₀ * vm.1), ρ * (u₂.2 + ε₀ * vm.2)) := by ext <;> ring
    rw [heq, N.smul ρ (u₂.1 + ε₀ * vm.1, u₂.2 + ε₀ * vm.2), abs_of_pos hρ]
  · rw [hP 6 7, hp6, hp7]
    have heq : (1 - ρ * ε₀ * vm.1 - (1 + ρ * ε₀ * vm.1), 1 - ρ * ε₀ * vm.2 - (1 + ρ * ε₀ * vm.2)) =
        ((-2 * ρ * ε₀) * vm.1, (-2 * ρ * ε₀) * vm.2) := by ext <;> ring
    rw [heq, N.smul (-2 * ρ * ε₀) vm, hneg2e, hvm, mul_one]

/-- **Wire-crossing parallelogram inequality on `IsSmoothDual N`:**
For smooth unit dual vectors `f, g` and `t, u > 0`,
`N.dual (t f + u g)^2 + N.dual (t f - u g)^2 ≤ 2 (t^2 + u^2)`. -/
private lemma dual_para_le_smooth {K : Type} [Field K] (N : PlaneNorm)
    (hPrice8 : ∀ pts : Fin 8 → ℝ × ℝ, (∀ i, 0 < (pts i).1 ∧ 0 < (pts i).2) →
      ∃ P : Price K 8 (by decide), ∀ i j : Fin 8,
        P.dist i j = N.ν ((pts j).1 - (pts i).1, (pts j).2 - (pts i).2))
    {f g : ℝ × ℝ} (hf : IsSmoothDual N f) (hg : IsSmoothDual N g)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    N.dual (t * f.1 + u * g.1, t * f.2 + u * g.2) ^ 2 +
    N.dual (t * f.1 - u * g.1, t * f.2 - u * g.2) ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by
  obtain ⟨u₁, hu₁, hfd, _, hfsmooth⟩ := hf
  obtain ⟨u₂, hu₂, hgd, _, hgsmooth⟩ := hg
  set S := t ^ 2 + u ^ 2
  have hS : 0 < S := by positivity
  set fp : ℝ × ℝ := (t * f.1 + u * g.1, t * f.2 + u * g.2)
  set fm : ℝ × ℝ := (t * f.1 - u * g.1, t * f.2 - u * g.2)
  set Ap := N.dual fp
  set Am := N.dual fm
  have hAp_nn : 0 ≤ Ap := N.toDualNorm.nonneg fp
  have hAm_nn : 0 ≤ Am := N.toDualNorm.nonneg fm
  have hAp_le : Ap ≤ t + u := by
    have h1 := N.toDualNorm.add (t * f.1, t * f.2) (u * g.1, u * g.2)
    have h2 := N.toDualNorm.smul t f
    have h3 := N.toDualNorm.smul u g
    change Ap ≤ N.dual (t * f.1, t * f.2) + N.dual (u * g.1, u * g.2) at h1
    change N.dual (t * f.1, t * f.2) = |t| * N.dual f at h2
    change N.dual (u * g.1, u * g.2) = |u| * N.dual g at h3
    rw [h2, h3, abs_of_pos ht, abs_of_pos hu, hfd, hgd] at h1
    linarith
  have hAm_le : Am ≤ t + u := by
    have h1 := N.toDualNorm.add (t * f.1, t * f.2) ((-u) * g.1, (-u) * g.2)
    have hfm_eq : (t * f.1 + (-u) * g.1, t * f.2 + (-u) * g.2) = fm := by ext <;> dsimp only [fm] <;> ring
    rw [hfm_eq] at h1
    have h2 := N.toDualNorm.smul t f
    have h3 := N.toDualNorm.smul (-u) g
    change Am ≤ N.dual (t * f.1, t * f.2) + N.dual ((-u) * g.1, (-u) * g.2) at h1
    change N.dual (t * f.1, t * f.2) = |t| * N.dual f at h2
    change N.dual ((-u) * g.1, (-u) * g.2) = |-u| * N.dual g at h3
    rw [h2, h3, abs_of_pos ht, abs_neg, abs_of_pos hu, hfd, hgd] at h1
    linarith
  have hAp_sq_le : Ap ^ 2 ≤ 2 * S := by nlinarith [sq_nonneg (t - u)]
  have hAm_sq_le : Am ^ 2 ≤ 2 * S := by nlinarith [sq_nonneg (t - u)]
  by_contra hgt
  push Not at hgt
  have hAp_pos : 0 < Ap ^ 2 := by linarith
  have hAm_pos : 0 < Am ^ 2 := by linarith
  set lo := max (-S) (S - Am ^ 2)
  set hi := min S (Ap ^ 2 - S)
  have hlo_lt_hi : lo < hi := by
    dsimp only [lo, hi]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  set δ := (lo + hi) / 2
  have hδ_abs : |δ| < S := by
    rw [abs_lt]
    have h1 : -S ≤ lo := le_max_left _ _
    have h2 : hi ≤ S := min_le_left _ _
    dsimp only [δ]; constructor <;> linarith
  have hSp_lt : S + δ < Ap ^ 2 := by
    have h2 : hi ≤ Ap ^ 2 - S := min_le_right _ _
    dsimp only [δ]; linarith
  have hSm_lt : S - δ < Am ^ 2 := by
    have h1 : S - Am ^ 2 ≤ lo := le_max_right _ _
    dsimp only [δ]; linarith
  have hSp_pos : 0 < S + δ := by have := (abs_lt.mp hδ_abs).1; linarith
  have hSm_pos : 0 < S - δ := by have := (abs_lt.mp hδ_abs).2; linarith
  have hsqrt_p : Real.sqrt (S + δ) < Ap := by
    rw [← Real.sqrt_sq hAp_nn]; exact Real.sqrt_lt_sqrt (le_of_lt hSp_pos) hSp_lt
  have hsqrt_m : Real.sqrt (S - δ) < Am := by
    rw [← Real.sqrt_sq hAm_nn]; exact Real.sqrt_lt_sqrt (le_of_lt hSm_pos) hSm_lt
  set Δ := min (Ap - Real.sqrt (S + δ)) (Am - Real.sqrt (S - δ))
  have hΔ : 0 < Δ := lt_min (by linarith) (by linarith)
  obtain ⟨vp, hvp, hvp_eq⟩ := N.dual_attained fp
  obtain ⟨vm, hvm, hvm_eq⟩ := N.dual_attained fm
  have ht_vp : Tendsto (fun ε : ℝ =>
      t * ((N.ν (u₁.1 + (-ε) * vp.1, u₁.2 + (-ε) * vp.2) - 1) / (-ε)) +
      u * ((N.ν (u₂.1 + (-ε) * vp.1, u₂.2 + (-ε) * vp.2) - 1) / (-ε)))
      (𝓝[>] 0) (𝓝 Ap) := by
    have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(continuous_neg.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact neg_ne_zero.mpr (ne_of_gt hε)
    have h1 := ((hfsmooth vp).comp hneg).const_mul t
    have h2 := ((hgsmooth vp).comp hneg).const_mul u
    have hsum : t * dot2 f vp + u * dot2 g vp = Ap := by
      dsimp only [Ap]; rw [← hvp_eq]; dsimp only [dot2, fp]; ring
    rw [← hsum]; exact h1.add h2
  have ht_vm : Tendsto (fun ε : ℝ =>
      t * ((N.ν (u₁.1 + (-ε) * vm.1, u₁.2 + (-ε) * vm.2) - 1) / (-ε)) -
      u * ((N.ν (u₂.1 + ε * vm.1, u₂.2 + ε * vm.2) - 1) / ε))
      (𝓝[>] 0) (𝓝 Am) := by
    have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(continuous_neg.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact neg_ne_zero.mpr (ne_of_gt hε)
    have hpos_m : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ne_of_gt hε
    have h1 := ((hfsmooth vm).comp hneg).const_mul t
    have h2 := ((hgsmooth vm).comp hpos_m).const_mul u
    have hsub : t * dot2 f vm - u * dot2 g vm = Am := by
      dsimp only [Am]; rw [← hvm_eq]; dsimp only [dot2, fm]; ring
    rw [← hsub]; exact h1.sub h2
  have hev_p := ht_vp.eventually (lt_mem_nhds (show Ap - Δ / 2 < Ap by linarith))
  have hev_m := ht_vm.eventually (lt_mem_nhds (show Am - Δ / 2 < Am by linarith))
  have hev_lt1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)
  obtain ⟨ε₀, hsave_p, hsave_m, hε₀1, hε₀_pos⟩ := (hev_p.and (hev_m.and (hev_lt1.and self_mem_nhdsWithin))).exists
  have hrout_p : t * N.ν (u₁.1 - ε₀ * vp.1, u₁.2 - ε₀ * vp.2) +
      u * N.ν (u₂.1 - ε₀ * vp.1, u₂.2 - ε₀ * vp.2) + ε₀ * Real.sqrt (S + δ) ≤
      t + u - ε₀ * Δ / 2 := by
    have hsub1 : (u₁.1 + (-ε₀) * vp.1, u₁.2 + (-ε₀) * vp.2) = (u₁.1 - ε₀ * vp.1, u₁.2 - ε₀ * vp.2) := by
      ext <;> ring
    have hsub2 : (u₂.1 + (-ε₀) * vp.1, u₂.2 + (-ε₀) * vp.2) = (u₂.1 - ε₀ * vp.1, u₂.2 - ε₀ * vp.2) := by
      ext <;> ring
    rw [hsub1, hsub2] at hsave_p
    have hmul := mul_lt_mul_of_pos_left hsave_p hε₀_pos
    have hR : ε₀ * (t * ((N.ν (u₁.1 - ε₀ * vp.1, u₁.2 - ε₀ * vp.2) - 1) / (-ε₀)) +
        u * ((N.ν (u₂.1 - ε₀ * vp.1, u₂.2 - ε₀ * vp.2) - 1) / (-ε₀))) =
        t * (1 - N.ν (u₁.1 - ε₀ * vp.1, u₁.2 - ε₀ * vp.2)) +
        u * (1 - N.ν (u₂.1 - ε₀ * vp.1, u₂.2 - ε₀ * vp.2)) := by
      field_simp [ne_of_gt hε₀_pos]; ring
    have hΔp : Δ ≤ Ap - Real.sqrt (S + δ) := min_le_left _ _
    have hm2 := mul_le_mul_of_nonneg_left hΔp (le_of_lt hε₀_pos)
    linarith only [hmul, hR, hm2]
  have hrout_m : t * N.ν (u₁.1 - ε₀ * vm.1, u₁.2 - ε₀ * vm.2) +
      u * N.ν (u₂.1 + ε₀ * vm.1, u₂.2 + ε₀ * vm.2) + ε₀ * Real.sqrt (S - δ) ≤
      t + u - ε₀ * Δ / 2 := by
    have hsub1 : (u₁.1 + (-ε₀) * vm.1, u₁.2 + (-ε₀) * vm.2) = (u₁.1 - ε₀ * vm.1, u₁.2 - ε₀ * vm.2) := by
      ext <;> ring
    rw [hsub1] at hsave_m
    have hmul := mul_lt_mul_of_pos_left hsave_m hε₀_pos
    have hR : ε₀ * (t * ((N.ν (u₁.1 - ε₀ * vm.1, u₁.2 - ε₀ * vm.2) - 1) / (-ε₀)) -
        u * ((N.ν (u₂.1 + ε₀ * vm.1, u₂.2 + ε₀ * vm.2) - 1) / ε₀)) =
        t * (1 - N.ν (u₁.1 - ε₀ * vm.1, u₁.2 - ε₀ * vm.2)) +
        u * (1 - N.ν (u₂.1 + ε₀ * vm.1, u₂.2 + ε₀ * vm.2)) := by
      field_simp [ne_of_gt hε₀_pos]; ring
    have hΔm : Δ ≤ Am - Real.sqrt (S - δ) := min_le_right _ _
    have hm2 := mul_le_mul_of_nonneg_left hΔm (le_of_lt hε₀_pos)
    linarith only [hmul, hR, hm2]
  obtain ⟨ρ, P, hρ, hd01, hd23, hd04, hd51, hd24, hd53, hd45, hd06, hd71, hd36, hd72, hd67⟩ :=
    wire_crossing_8pts_setup N hPrice8 hu₁ hu₂ hvp hvm hε₀_pos hε₀1
  exact wire_crossing_price_contradiction P ht hu hδ_abs hε₀_pos hρ hΔ
    (N.nonneg _) (N.nonneg _) (N.nonneg _) (N.nonneg _)
    hd01 hd23 hd04 hd51 hd24 hd53 hd45 hd06 hd71 hd36 hd72 hd67 hrout_p hrout_m

/-! ### 5D. Extension to full parallelogram law, polarization, and Euclidean primal form -/

private lemma dual_sq_convex_slot (N : PlaneNorm) (x₁ x₂ y : ℝ × ℝ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    N.dual (((1 - θ) * x₁.1 + θ * x₂.1) + y.1, ((1 - θ) * x₁.2 + θ * x₂.2) + y.2) ^ 2 +
    N.dual (((1 - θ) * x₁.1 + θ * x₂.1) - y.1, ((1 - θ) * x₁.2 + θ * x₂.2) - y.2) ^ 2 ≤
      (1 - θ) * (N.dual (x₁.1 + y.1, x₁.2 + y.2) ^ 2 + N.dual (x₁.1 - y.1, x₁.2 - y.2) ^ 2) +
      θ * (N.dual (x₂.1 + y.1, x₂.2 + y.2) ^ 2 + N.dual (x₂.1 - y.1, x₂.2 - y.2) ^ 2) := by
  have hsq_conv : ∀ r₁ r₂ : ℝ, ((1 - θ) * r₁ + θ * r₂) ^ 2 ≤ (1 - θ) * r₁ ^ 2 + θ * r₂ ^ 2 := fun r₁ r₂ => by
    have : (1 - θ) * r₁ ^ 2 + θ * r₂ ^ 2 - ((1 - θ) * r₁ + θ * r₂) ^ 2 = θ * (1 - θ) * (r₁ - r₂) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg hθ0 (sub_nonneg.mpr hθ1)) (sq_nonneg (r₁ - r₂))]
  have h1 : ∀ u₁ u₂ : ℝ × ℝ,
      N.dual ((1 - θ) * u₁.1 + θ * u₂.1, (1 - θ) * u₁.2 + θ * u₂.2) ^ 2 ≤
        (1 - θ) * N.dual u₁ ^ 2 + θ * N.dual u₂ ^ 2 := by
    intro u₁ u₂
    have hadd := N.toDualNorm.add ((1 - θ) * u₁.1, (1 - θ) * u₁.2) (θ * u₂.1, θ * u₂.2)
    have hs1 := N.toDualNorm.smul (1 - θ) u₁
    have hs2 := N.toDualNorm.smul θ u₂
    change N.dual _ ≤ N.dual _ + N.dual _ at hadd
    change N.dual _ = |1 - θ| * N.dual u₁ at hs1
    change N.dual _ = |θ| * N.dual u₂ at hs2
    rw [hs1, hs2, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0] at hadd
    have hnnL : 0 ≤ N.dual ((1 - θ) * u₁.1 + θ * u₂.1, (1 - θ) * u₁.2 + θ * u₂.2) := N.toDualNorm.nonneg _
    have hnnR : 0 ≤ (1 - θ) * N.dual u₁ + θ * N.dual u₂ :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) (N.toDualNorm.nonneg _))
        (mul_nonneg hθ0 (N.toDualNorm.nonneg _))
    exact le_trans (sq_le_sq' (by linarith) hadd) (hsq_conv _ _)
  have hp_eq : (((1 - θ) * x₁.1 + θ * x₂.1) + y.1, ((1 - θ) * x₁.2 + θ * x₂.2) + y.2) =
      ((1 - θ) * (x₁.1 + y.1) + θ * (x₂.1 + y.1), (1 - θ) * (x₁.2 + y.2) + θ * (x₂.2 + y.2)) := by
    ext <;> ring
  have hm_eq : (((1 - θ) * x₁.1 + θ * x₂.1) - y.1, ((1 - θ) * x₁.2 + θ * x₂.2) - y.2) =
      ((1 - θ) * (x₁.1 - y.1) + θ * (x₂.1 - y.1), (1 - θ) * (x₁.2 - y.2) + θ * (x₂.2 - y.2)) := by
    ext <;> ring
  rw [hp_eq, hm_eq]
  have hp := h1 (x₁.1 + y.1, x₁.2 + y.2) (x₂.1 + y.1, x₂.2 + y.2)
  have hm := h1 (x₁.1 - y.1, x₁.2 - y.2) (x₂.1 - y.1, x₂.2 - y.2)
  linarith

private lemma closure_para_le (dual : ℝ × ℝ → ℝ) (hcont : Continuous dual) (S : Set (ℝ × ℝ))
    (hS : ∀ f ∈ S, ∀ g ∈ S, ∀ t u : ℝ, 0 < t → 0 < u →
      dual (t * f.1 + u * g.1, t * f.2 + u * g.2) ^ 2 +
      dual (t * f.1 - u * g.1, t * f.2 - u * g.2) ^ 2 ≤ 2 * (t ^ 2 + u ^ 2))
    {f g : ℝ × ℝ} (hf : f ∈ closure S) (hg : g ∈ closure S) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    dual (t * f.1 + u * g.1, t * f.2 + u * g.2) ^ 2 +
    dual (t * f.1 - u * g.1, t * f.2 - u * g.2) ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by
  have hfg : (f, g) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hf, hg⟩
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p =>
    dual (t * p.1.1 + u * p.2.1, t * p.1.2 + u * p.2.2) ^ 2 +
    dual (t * p.1.1 - u * p.2.1, t * p.1.2 - u * p.2.2) ^ 2
  have hF_cont : Continuous F := by
    dsimp only [F]
    have h1 : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (t * p.1.1 + u * p.2.1, t * p.1.2 + u * p.2.2)) :=
      ((continuous_const.mul (continuous_fst.comp continuous_fst)).add
        (continuous_const.mul (continuous_fst.comp continuous_snd))).prodMk
      ((continuous_const.mul (continuous_snd.comp continuous_fst)).add
        (continuous_const.mul (continuous_snd.comp continuous_snd)))
    have h2 : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (t * p.1.1 - u * p.2.1, t * p.1.2 - u * p.2.2)) :=
      ((continuous_const.mul (continuous_fst.comp continuous_fst)).sub
        (continuous_const.mul (continuous_fst.comp continuous_snd))).prodMk
      ((continuous_const.mul (continuous_snd.comp continuous_fst)).sub
        (continuous_const.mul (continuous_snd.comp continuous_snd)))
    exact ((hcont.comp h1).pow 2).add ((hcont.comp h2).pow 2)
  have hclosed : IsClosed { p : (ℝ × ℝ) × (ℝ × ℝ) | F p ≤ 2 * (t ^ 2 + u ^ 2) } :=
    isClosed_le hF_cont continuous_const
  have hsub : S ×ˢ S ⊆ { p : (ℝ × ℝ) × (ℝ × ℝ) | F p ≤ 2 * (t ^ 2 + u ^ 2) } := fun p hp =>
    hS p.1 hp.1 p.2 hp.2 t u ht hu
  exact closure_minimal hsub hclosed hfg

private lemma dual_para_le_all {K : Type} [Field K] (N : PlaneNorm)
    (hPrice8 : ∀ pts : Fin 8 → ℝ × ℝ, (∀ i, 0 < (pts i).1 ∧ 0 < (pts i).2) →
      ∃ P : Price K 8 (by decide), ∀ i j : Fin 8,
        P.dist i j = N.ν ((pts j).1 - (pts i).1, (pts j).2 - (pts i).2))
    (a b : ℝ × ℝ) :
    N.dual (a.1 + b.1, a.2 + b.2) ^ 2 + N.dual (a.1 - b.1, a.2 - b.2) ^ 2 ≤
      2 * N.dual a ^ 2 + 2 * N.dual b ^ 2 := by
  have hcl_pos : ∀ f ∈ closure { x | IsSmoothDual N x }, ∀ g ∈ closure { x | IsSmoothDual N x },
      ∀ t u : ℝ, 0 < t → 0 < u →
        N.dual (t * f.1 + u * g.1, t * f.2 + u * g.2) ^ 2 +
        N.dual (t * f.1 - u * g.1, t * f.2 - u * g.2) ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) :=
    fun _ hf _ hg _ _ ht hu =>
      closure_para_le N.dual N.toDualNorm.continuous { x | IsSmoothDual N x }
        (fun _ hf' _ hg' _ _ ht' hu' => dual_para_le_smooth N hPrice8 hf' hg' ht' hu')
        hf hg ht hu
  have hzero : N.dual (0, 0) = 0 := N.toDualNorm.zero
  by_cases ha : a = (0, 0)
  · subst ha
    have hneg : N.dual (-b.1, -b.2) = N.dual b := N.toDualNorm.neg b
    simp only [zero_add, zero_sub, hzero, hneg, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
    linarith
  · by_cases hb : b = (0, 0)
    · subst hb
      simp only [add_zero, sub_zero, hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
      linarith
    · set t := N.dual a
      set u := N.dual b
      have ht : 0 < t := N.toDualNorm.pos a ha
      have hu : 0 < u := N.toDualNorm.pos b hb
      let f : ℝ × ℝ := (a.1 / t, a.2 / t)
      let g : ℝ × ℝ := (b.1 / u, b.2 / u)
      have hf1 : N.dual f = 1 := by
        have h := N.toDualNorm.smul (1 / t) a
        change N.dual (1 / t * a.1, 1 / t * a.2) = |1 / t| * t at h
        have heq : (1 / t * a.1, 1 / t * a.2) = f := by ext <;> dsimp only [f] <;> ring
        rw [heq, abs_of_pos (div_pos one_pos ht)] at h; rw [h]; field_simp [ne_of_gt ht]
      have hg1 : N.dual g = 1 := by
        have h := N.toDualNorm.smul (1 / u) b
        change N.dual (1 / u * b.1, 1 / u * b.2) = |1 / u| * u at h
        have heq : (1 / u * b.1, 1 / u * b.2) = g := by ext <;> dsimp only [g] <;> ring
        rw [heq, abs_of_pos (div_pos one_pos hu)] at h; rw [h]; field_simp [ne_of_gt hu]
      obtain ⟨fL, fR, θ₁, hfL, hfR, hθ₁0, hθ₁1, hf_eq⟩ := dual_unit_convex_comb_closure_smooth N hf1
      obtain ⟨gL, gR, θ₂, hgL, hgR, hθ₂0, hθ₂1, hg_eq⟩ := dual_unit_convex_comb_closure_smooth N hg1
      have ha_eq : a = ((1 - θ₁) * (t * fL.1) + θ₁ * (t * fR.1), (1 - θ₁) * (t * fL.2) + θ₁ * (t * fR.2)) := by
        have h1 : a.1 = t * f.1 := by dsimp only [f]; field_simp [ne_of_gt ht]
        have h2 : a.2 = t * f.2 := by dsimp only [f]; field_simp [ne_of_gt ht]
        rw [hf_eq] at h1 h2; ext <;> [rw [h1]; rw [h2]] <;> ring
      have hb_eq : b = ((1 - θ₂) * (u * gL.1) + θ₂ * (u * gR.1), (1 - θ₂) * (u * gL.2) + θ₂ * (u * gR.2)) := by
        have h1 : b.1 = u * g.1 := by dsimp only [g]; field_simp [ne_of_gt hu]
        have h2 : b.2 = u * g.2 := by dsimp only [g]; field_simp [ne_of_gt hu]
        rw [hg_eq] at h1 h2; ext <;> [rw [h1]; rw [h2]] <;> ring
      have hsymm : ∀ x y : ℝ × ℝ,
          N.dual (x.1 + y.1, x.2 + y.2) ^ 2 + N.dual (x.1 - y.1, x.2 - y.2) ^ 2 =
          N.dual (y.1 + x.1, y.2 + x.2) ^ 2 + N.dual (y.1 - x.1, y.2 - x.2) ^ 2 := by
        intro x y
        have h1 : (x.1 + y.1, x.2 + y.2) = (y.1 + x.1, y.2 + x.2) := by ext <;> ring
        have h2 := N.toDualNorm.neg (x.1 - y.1, x.2 - y.2)
        change N.dual (-(x.1 - y.1), -(x.2 - y.2)) = N.dual (x.1 - y.1, x.2 - y.2) at h2
        have h3 : (-(x.1 - y.1), -(x.2 - y.2)) = (y.1 - x.1, y.2 - x.2) := by ext <;> ring
        rw [h3] at h2; rw [h1, h2]
      have h_fL : N.dual (t * fL.1 + b.1, t * fL.2 + b.2) ^ 2 +
          N.dual (t * fL.1 - b.1, t * fL.2 - b.2) ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by
        rw [hsymm (t * fL.1, t * fL.2) b, hb_eq]
        have hc := dual_sq_convex_slot N (u * gL.1, u * gL.2) (u * gR.1, u * gR.2) (t * fL.1, t * fL.2) hθ₂0 hθ₂1
        rw [hsymm (u * gL.1, u * gL.2) (t * fL.1, t * fL.2),
            hsymm (u * gR.1, u * gR.2) (t * fL.1, t * fL.2)] at hc
        have h1 := hcl_pos fL hfL gL hgL t u ht hu
        have h2 := hcl_pos fL hfL gR hgR t u ht hu
        nlinarith
      have h_fR : N.dual (t * fR.1 + b.1, t * fR.2 + b.2) ^ 2 +
          N.dual (t * fR.1 - b.1, t * fR.2 - b.2) ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by
        rw [hsymm (t * fR.1, t * fR.2) b, hb_eq]
        have hc := dual_sq_convex_slot N (u * gL.1, u * gL.2) (u * gR.1, u * gR.2) (t * fR.1, t * fR.2) hθ₂0 hθ₂1
        rw [hsymm (u * gL.1, u * gL.2) (t * fR.1, t * fR.2),
            hsymm (u * gR.1, u * gR.2) (t * fR.1, t * fR.2)] at hc
        have h1 := hcl_pos fR hfR gL hgL t u ht hu
        have h2 := hcl_pos fR hfR gR hgR t u ht hu
        nlinarith
      rw [ha_eq]
      have hc := dual_sq_convex_slot N (t * fL.1, t * fL.2) (t * fR.1, t * fR.2) b hθ₁0 hθ₁1
      nlinarith

/-- **2D normed planes obeying `wire_crossing` are Euclidean:**
`N.ν (x, y)^2 = A x^2 + 2 B x y + C y^2`. -/
private lemma planeNorm_euclidean {K : Type} [Field K] (N : PlaneNorm)
    (hPrice8 : ∀ pts : Fin 8 → ℝ × ℝ, (∀ i, 0 < (pts i).1 ∧ 0 < (pts i).2) →
      ∃ P : Price K 8 (by decide), ∀ i j : Fin 8,
        P.dist i j = N.ν ((pts j).1 - (pts i).1, (pts j).2 - (pts i).2)) :
    ∃ A B C : ℝ, ∀ v : ℝ × ℝ, N.ν v ^ 2 = A * v.1 ^ 2 + 2 * B * v.1 * v.2 + C * v.2 ^ 2 := by
  let Q : ℝ × ℝ → ℝ := fun a => N.dual a ^ 2
  have hpara : ∀ a b : ℝ × ℝ, Q (a.1 + b.1, a.2 + b.2) + Q (a.1 - b.1, a.2 - b.2) = 2 * Q a + 2 * Q b := by
    intro a b
    have h1 := dual_para_le_all N hPrice8 a b
    have h2 := dual_para_le_all N hPrice8 (a.1 + b.1, a.2 + b.2) (a.1 - b.1, a.2 - b.2)
    have hsum : (a.1 + b.1 + (a.1 - b.1), a.2 + b.2 + (a.2 - b.2)) = (2 * a.1, 2 * a.2) := by ext <;> ring
    have hdiff : (a.1 + b.1 - (a.1 - b.1), a.2 + b.2 - (a.2 - b.2)) = (2 * b.1, 2 * b.2) := by ext <;> ring
    rw [hsum, hdiff] at h2
    have h2a := N.toDualNorm.smul 2 a; change N.dual (2 * a.1, 2 * a.2) = |2| * N.dual a at h2a
    have h2b := N.toDualNorm.smul 2 b; change N.dual (2 * b.1, 2 * b.2) = |2| * N.dual b at h2b
    rw [h2a, h2b, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    dsimp only [Q]; linarith
  -- Polarization `Φ(a, b) = (Q(a + b) - Q(a - b)) / 4`.
  let Φ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a b => (Q (a.1 + b.1, a.2 + b.2) - Q (a.1 - b.1, a.2 - b.2)) / 4
  have hQ_add : ∀ a b, Q (a.1 + b.1, a.2 + b.2) = Q a + Q b + 2 * Φ a b := by
    intro a b; dsimp only [Φ]; linarith [hpara a b]
  have hΦ_zero : ∀ b, Φ (0, 0) b = 0 := by
    intro b; dsimp only [Φ, Q]
    have hneg := N.toDualNorm.neg b; change N.dual (-b.1, -b.2) = N.dual b at hneg
    simp [hneg]
  have hΦ_add : ∀ a₁ a₂ b : ℝ × ℝ, Φ (a₁.1 + a₂.1, a₁.2 + a₂.2) b = Φ a₁ b + Φ a₂ b := by
    have hmid : ∀ u₁ u₂ b : ℝ × ℝ, Φ (u₁.1 + u₂.1, u₁.2 + u₂.2) b + Φ (u₁.1 - u₂.1, u₁.2 - u₂.2) b = 2 * Φ u₁ b := by
      intro u₁ u₂ b
      have hp1 := hpara (u₁.1 + b.1, u₁.2 + b.2) u₂
      have hp2 := hpara (u₁.1 - b.1, u₁.2 - b.2) u₂
      have e1 : (u₁.1 + b.1 + u₂.1, u₁.2 + b.2 + u₂.2) = (u₁.1 + u₂.1 + b.1, u₁.2 + u₂.2 + b.2) := by ext <;> ring
      have e2 : (u₁.1 + b.1 - u₂.1, u₁.2 + b.2 - u₂.2) = (u₁.1 - u₂.1 + b.1, u₁.2 - u₂.2 + b.2) := by ext <;> ring
      have e3 : (u₁.1 - b.1 + u₂.1, u₁.2 - b.2 + u₂.2) = (u₁.1 + u₂.1 - b.1, u₁.2 + u₂.2 - b.2) := by ext <;> ring
      have e4 : (u₁.1 - b.1 - u₂.1, u₁.2 - b.2 - u₂.2) = (u₁.1 - u₂.1 - b.1, u₁.2 - u₂.2 - b.2) := by ext <;> ring
      rw [e1, e2] at hp1; rw [e3, e4] at hp2
      dsimp only [Φ]; linarith
    have hdouble : ∀ u b : ℝ × ℝ, Φ (2 * u.1, 2 * u.2) b = 2 * Φ u b := by
      intro u b
      have h := hmid u u b
      have e1 : (u.1 + u.1, u.2 + u.2) = (2 * u.1, 2 * u.2) := by ext <;> ring
      have e2 : (u.1 - u.1, u.2 - u.2) = (0, 0) := by ext <;> ring
      rw [e1, e2, hΦ_zero b, add_zero] at h; exact h
    intro a₁ a₂ b
    have h := hmid ((a₁.1 + a₂.1) / 2, (a₁.2 + a₂.2) / 2) ((a₁.1 - a₂.1) / 2, (a₁.2 - a₂.2) / 2) b
    have e1 : ((a₁.1 + a₂.1) / 2 + (a₁.1 - a₂.1) / 2, (a₁.2 + a₂.2) / 2 + (a₁.2 - a₂.2) / 2) = a₁ := by
      ext <;> ring
    have e2 : ((a₁.1 + a₂.1) / 2 - (a₁.1 - a₂.1) / 2, (a₁.2 + a₂.2) / 2 - (a₁.2 - a₂.2) / 2) = a₂ := by
      ext <;> ring
    have hd := hdouble ((a₁.1 + a₂.1) / 2, (a₁.2 + a₂.2) / 2) b
    have e3 : (2 * ((a₁.1 + a₂.1) / 2), 2 * ((a₁.2 + a₂.2) / 2)) = (a₁.1 + a₂.1, a₁.2 + a₂.2) := by
      ext <;> ring
    rw [e1, e2] at h; rw [e3] at hd; linarith
  have hΦ_symm : ∀ a b, Φ a b = Φ b a := by
    intro a b; dsimp only [Φ, Q]
    have e1 : (a.1 + b.1, a.2 + b.2) = (b.1 + a.1, b.2 + a.2) := by ext <;> ring
    have hneg := N.toDualNorm.neg (a.1 - b.1, a.2 - b.2)
    change N.dual (-(a.1 - b.1), -(a.2 - b.2)) = N.dual (a.1 - b.1, a.2 - b.2) at hneg
    have e2 : (-(a.1 - b.1), -(a.2 - b.2)) = (b.1 - a.1, b.2 - a.2) := by ext <;> ring
    rw [e2] at hneg; rw [e1, hneg]
  have hΦ_smul : ∀ (r : ℝ) (a b : ℝ × ℝ), Φ (r * a.1, r * a.2) b = r * Φ a b := by
    intro r a b
    let g : ℝ → ℝ := fun t => Φ (t * a.1, t * a.2) b
    have hg_add : ∀ x y : ℝ, g (x + y) = g x + g y := fun x y => by
      dsimp only [g]
      have : ((x + y) * a.1, (x + y) * a.2) = (x * a.1 + y * a.1, x * a.2 + y * a.2) := by ext <;> ring
      rw [this]; exact hΦ_add (x * a.1, x * a.2) (y * a.1, y * a.2) b
    have hg_nat : ∀ n : ℕ, g n = (n : ℝ) * g 1 := by
      intro n; induction n with
      | zero => simp [g, hΦ_zero]
      | succ k ih => rw [Nat.cast_succ, hg_add, ih]; ring
    have hg_neg : ∀ x : ℝ, g (-x) = -g x := fun x => by
      have h := hg_add x (-x)
      rw [add_neg_cancel] at h
      have h0 : g 0 = 0 := by simp [g, hΦ_zero]
      linarith
    have hg_int : ∀ z : ℤ, g z = (z : ℝ) * g 1 := by
      intro z; cases z with
      | ofNat n => simpa using hg_nat n
      | negSucc n =>
        rw [Int.cast_negSucc, hg_neg, hg_nat]
        ring
    have hg_rat : ∀ q : ℚ, g q = (q : ℝ) * g 1 := by
      intro q
      have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
      have hmul : (q.den : ℝ) * g q = g ((q.den : ℕ) * (q : ℝ)) := by
        have hq_nat : ∀ n : ℕ, g ((n : ℝ) * (q : ℝ)) = (n : ℝ) * g q := by
          intro n; induction n with
          | zero => simp [g, hΦ_zero]
          | succ k ih =>
            rw [Nat.cast_succ, add_mul, one_mul, hg_add, ih]; ring
        exact (hq_nat q.den).symm
      have hnum : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
        rw [Rat.cast_def]; field_simp [ne_of_gt hden_pos]
      rw [hnum, hg_int] at hmul
      have hqdef : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
      conv_rhs => rw [hqdef]
      field_simp [ne_of_gt hden_pos]; linarith
    have hg_cont : Continuous g := by
      have hQ_cont : Continuous Q := N.toDualNorm.continuous.pow 2
      dsimp only [g, Φ]
      have h1 : Continuous (fun t : ℝ => (t * a.1 + b.1, t * a.2 + b.2)) :=
        ((continuous_id.mul continuous_const).add continuous_const).prodMk
        ((continuous_id.mul continuous_const).add continuous_const)
      have h2 : Continuous (fun t : ℝ => (t * a.1 - b.1, t * a.2 - b.2)) :=
        ((continuous_id.mul continuous_const).sub continuous_const).prodMk
        ((continuous_id.mul continuous_const).sub continuous_const)
      exact ((hQ_cont.comp h1).sub (hQ_cont.comp h2)).div_const 4
    have heq_fun : g = fun t => t * g 1 :=
      Rat.denseRange_cast.equalizer hg_cont (continuous_id.mul continuous_const) (funext hg_rat)
    have hr := congrFun heq_fun r
    simpa [g] using hr
  -- Exact quadratic formula for the dual norm `Q (f₁, f₂) = Ad f₁^2 + 2 Bd f₁ f₂ + Cd f₂^2`.
  set Ad := Q (1, 0)
  set Cd := Q (0, 1)
  set Bd := Φ (1, 0) (0, 1)
  have hQ_quad : ∀ f : ℝ × ℝ, Q f = Ad * f.1 ^ 2 + 2 * Bd * f.1 * f.2 + Cd * f.2 ^ 2 := by
    intro f
    have hf_split : f = (f.1 * 1 + f.2 * 0, f.1 * 0 + f.2 * 1) := by ext <;> ring
    conv_lhs => rw [hf_split]
    rw [hQ_add (f.1 * 1, f.1 * 0) (f.2 * 0, f.2 * 1)]
    have h1 : Q (f.1 * 1, f.1 * 0) = f.1 ^ 2 * Ad := by
      dsimp only [Q, Ad]
      have h := N.toDualNorm.smul f.1 (1, 0); change N.dual (f.1 * 1, f.1 * 0) = |f.1| * N.dual (1, 0) at h
      rw [h, mul_pow, sq_abs]
    have h2 : Q (f.2 * 0, f.2 * 1) = f.2 ^ 2 * Cd := by
      dsimp only [Q, Cd]
      have h := N.toDualNorm.smul f.2 (0, 1); change N.dual (f.2 * 0, f.2 * 1) = |f.2| * N.dual (0, 1) at h
      rw [h, mul_pow, sq_abs]
    have h3 : Φ (f.1 * 1, f.1 * 0) (f.2 * 0, f.2 * 1) = f.1 * f.2 * Bd := by
      rw [hΦ_smul f.1 (1, 0), hΦ_symm, hΦ_smul f.2 (0, 1), hΦ_symm]; ring
    rw [h1, h2, h3]; ring
  have hAd_pos : 0 < Ad := sq_pos_of_pos (N.toDualNorm.pos (1, 0)
    (fun h => by have := congrArg Prod.fst h; norm_num at this))
  set D := Ad * Cd - Bd ^ 2
  have hD_pos : 0 < D := by
    have hpos : 0 < Q (-Bd, Ad) := sq_pos_of_pos (N.toDualNorm.pos (-Bd, Ad) (fun h => by
      have h2 := congrArg Prod.snd h; dsimp at h2; linarith))
    rw [hQ_quad (-Bd, Ad)] at hpos
    have hid : Ad * (-Bd) ^ 2 + 2 * Bd * (-Bd) * Ad + Cd * Ad ^ 2 = Ad * D := by dsimp only [D]; ring
    rw [hid] at hpos
    exact pos_of_mul_pos_right hpos (le_of_lt hAd_pos)
  -- Invert the quadratic form via biduality to get `N.ν v ^ 2 = (Cd v₁^2 - 2 Bd v₁ v₂ + Ad v₂^2) / D`.
  refine ⟨Cd / D, -Bd / D, Ad / D, fun v => ?_⟩
  have htarget : Cd / D * v.1 ^ 2 + 2 * (-Bd / D) * v.1 * v.2 + Ad / D * v.2 ^ 2 =
      (Cd * v.1 ^ 2 - 2 * Bd * v.1 * v.2 + Ad * v.2 ^ 2) / D := by ring
  rw [htarget]
  by_cases hv : v = (0, 0)
  · simp [hv, N.zero]
  · have hν_pos : 0 < N.ν v := N.pos v hv
    let u : ℝ × ℝ := (v.1 / N.ν v, v.2 / N.ν v)
    have hu : N.ν u = 1 := by
      have h := N.smul (1 / N.ν v) v
      have heq : (1 / N.ν v * v.1, 1 / N.ν v * v.2) = u := by ext <;> dsimp only [u] <;> ring
      rw [heq, abs_of_pos (div_pos one_pos hν_pos)] at h
      rw [h]; field_simp [ne_of_gt hν_pos]
    obtain ⟨f, hf_dual, hf_u⟩ := planeNorm_bidual N hu
    have hf_v : dot2 f v = N.ν v := by
      have : dot2 f v = dot2 f u * N.ν v := by dsimp only [dot2, u]; field_simp [ne_of_gt hν_pos]
      rw [this, hf_u, one_mul]
    have hQf : Ad * f.1 ^ 2 + 2 * Bd * f.1 * f.2 + Cd * f.2 ^ 2 = 1 := by
      rw [← hQ_quad f]; dsimp only [Q]; rw [hf_dual, one_pow]
    have hle : N.ν v ^ 2 ≤ (Cd * v.1 ^ 2 - 2 * Bd * v.1 * v.2 + Ad * v.2 ^ 2) / D := by
      rw [le_div_iff₀ hD_pos, ← hf_v]
      have hcs : (Ad * f.1 ^ 2 + 2 * Bd * f.1 * f.2 + Cd * f.2 ^ 2) *
          (Cd * v.1 ^ 2 - 2 * Bd * v.1 * v.2 + Ad * v.2 ^ 2) - D * dot2 f v ^ 2 =
          ((Ad * f.1 + Bd * f.2) * v.2 - (Bd * f.1 + Cd * f.2) * v.1) ^ 2 := by
        dsimp only [D, dot2]; ring
      rw [hQf, one_mul] at hcs
      nlinarith [sq_nonneg ((Ad * f.1 + Bd * f.2) * v.2 - (Bd * f.1 + Cd * f.2) * v.1)]
    have hge : (Cd * v.1 ^ 2 - 2 * Bd * v.1 * v.2 + Ad * v.2 ^ 2) / D ≤ N.ν v ^ 2 := by
      set R := Cd * v.1 ^ 2 - 2 * Bd * v.1 * v.2 + Ad * v.2 ^ 2
      have hR_pos : 0 < R := by
        have hAR : Ad * R = (Ad * v.2 - Bd * v.1) ^ 2 + D * v.1 ^ 2 := by dsimp only [R, D]; ring
        have hpos : 0 < Ad * R := by
          rw [hAR]
          by_cases hv1 : v.1 = 0
          · have hv2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext hv1 h2)
            rw [hv1]; simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, add_zero]
            exact sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hAd_pos) hv2)
          · have h1 : 0 < D * v.1 ^ 2 := mul_pos hD_pos (sq_pos_of_ne_zero hv1)
            linarith [sq_nonneg (Ad * v.2 - Bd * v.1)]
        exact pos_of_mul_pos_right hpos (le_of_lt hAd_pos)
      let f₀ : ℝ × ℝ := (Cd * v.1 - Bd * v.2, -Bd * v.1 + Ad * v.2)
      have hdot0 : dot2 f₀ v = R := by dsimp only [dot2, f₀, R]; ring
      have hQ0 : Q f₀ = D * R := by
        rw [hQ_quad f₀]; dsimp only [f₀, D, R]; ring
      have hbd := N.dot2_le_dual f₀ v
      rw [hdot0] at hbd
      have hsq : R ^ 2 ≤ (N.dual f₀ * N.ν v) ^ 2 :=
        sq_le_sq' (by linarith [mul_nonneg (N.toDualNorm.nonneg f₀) (le_of_lt hν_pos)]) hbd
      rw [mul_pow] at hsq
      change R ^ 2 ≤ Q f₀ * N.ν v ^ 2 at hsq
      rw [hQ0] at hsq
      rw [div_le_iff₀ hD_pos]
      nlinarith
    exact le_antisymm hle hge

/-- **Quadratic form for any 2D seminorm obeying `hPrice8` (including degenerate seminorms):** -/
private lemma seminorm_quadratic {K : Type} [Field K] (ν : ℝ × ℝ → ℝ)
    (hnn : ∀ v, 0 ≤ ν v) (hzero : ν (0, 0) = 0)
    (hneg : ∀ v, ν (-v.1, -v.2) = ν v)
    (hsmul : ∀ (a : ℝ) (v : ℝ × ℝ), ν (a * v.1, a * v.2) = |a| * ν v)
    (hadd : ∀ u v, ν (u.1 + v.1, u.2 + v.2) ≤ ν u + ν v)
    (hPrice8 : ∀ pts : Fin 8 → ℝ × ℝ, (∀ i, 0 < (pts i).1 ∧ 0 < (pts i).2) →
      ∃ P : Price K 8 (by decide), ∀ i j : Fin 8,
        P.dist i j = ν ((pts j).1 - (pts i).1, (pts j).2 - (pts i).2)) :
    ∃ β : ℝ, ∀ x y : ℝ, ν (x, -y) ^ 2 = ν (1, 0) ^ 2 * x ^ 2 + ν (0, 1) ^ 2 * y ^ 2 - 2 * β * x * y := by
  by_cases hdeg : ∃ v : ℝ × ℝ, v ≠ (0, 0) ∧ ν v = 0
  · obtain ⟨v, hv_ne, hv0⟩ := hdeg
    have hshift : ∀ a : ℝ, ∀ u : ℝ × ℝ, ν (u.1 + a * v.1, u.2 + a * v.2) = ν u := by
      intro a u
      have h1 := hadd u (a * v.1, a * v.2)
      rw [hsmul, hv0, mul_zero, add_zero] at h1
      have h2 := hadd (u.1 + a * v.1, u.2 + a * v.2) ((-a) * v.1, (-a) * v.2)
      rw [hsmul, hv0, mul_zero, add_zero] at h2
      have heq : (u.1 + a * v.1 + (-a) * v.1, u.2 + a * v.2 + (-a) * v.2) = u := by ext <;> ring
      rw [heq] at h2
      exact le_antisymm h1 h2
    by_cases hv1 : v.1 ≠ 0
    · refine ⟨-(v.2 / v.1) * ν (0, 1) ^ 2, fun x y => ?_⟩
      have hval : ∀ a b : ℝ, ν (a, b) = |b - (v.2 / v.1) * a| * ν (0, 1) := by
        intro a b
        have hs := hshift (-a / v.1) (a, b)
        have heq : (a + (-a / v.1) * v.1, b + (-a / v.1) * v.2) =
            ((b - (v.2 / v.1) * a) * 0, (b - (v.2 / v.1) * a) * 1) := by
          ext <;> field_simp [hv1] <;> ring
        rw [heq, hsmul (b - v.2 / v.1 * a) (0, 1)] at hs
        exact hs.symm
      have he1 := hval 1 0
      have hxy := hval x (-y)
      rw [hxy, he1]
      simp only [mul_pow, sq_abs, mul_one, zero_sub, neg_sq]
      ring
    · push Not at hv1
      have hv2 : v.2 ≠ 0 := fun h2 => hv_ne (Prod.ext hv1 h2)
      refine ⟨0, fun x y => ?_⟩
      have hval : ∀ a b : ℝ, ν (a, b) = |a| * ν (1, 0) := by
        intro a b
        have hs := hshift (-b / v.2) (a, b)
        have heq : (a + (-b / v.2) * v.1, b + (-b / v.2) * v.2) = (a * 1, a * 0) := by
          rw [hv1]; ext <;> field_simp [hv2] <;> ring
        rw [heq, hsmul a (1, 0)] at hs
        exact hs.symm
      have he2 := hval 0 1
      have hxy := hval x (-y)
      rw [hxy, he2]
      simp only [abs_zero, zero_mul, mul_pow, sq_abs]
      ring
  · push Not at hdeg
    let N : PlaneNorm :=
      { ν := ν
        nonneg := hnn
        zero := hzero
        neg := hneg
        smul := hsmul
        add := hadd
        pos := fun v hv => lt_of_le_of_ne (hnn v) (Ne.symm (hdeg v hv)) }
    obtain ⟨A, B, C, hquad⟩ := planeNorm_euclidean N hPrice8
    have hA : A = ν (1, 0) ^ 2 := by
      have := hquad (1, 0); simp [N] at this; exact this.symm
    have hC : C = ν (0, 1) ^ 2 := by
      have := hquad (0, 1); simp [N] at this; exact this.symm
    refine ⟨B, fun x y => ?_⟩
    have h := hquad (x, -y)
    change ν (x, -y) ^ 2 = A * x ^ 2 + 2 * B * x * (-y) + C * (-y) ^ 2 at h
    rw [h, hA, hC]; ring

/-! ## Section 6: Assembly of Theorem 3.5 (Squared-midpoint inequality) -/

private lemma sector_quadratic {K : Type} [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (m w z : X.carrier) :
    ∃ β : ℝ, ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ →
      uDist (uRay X m w r₁) (uRay X m z r₂) ^ 2 =
        dist m w ^ 2 * r₁ ^ 2 + dist m z ^ 2 * r₂ ^ 2 - 2 * β * r₁ * r₂ := by
  have hPrice8 : ∀ pts : Fin 8 → ℝ × ℝ, (∀ i, 0 < (pts i).1 ∧ 0 < (pts i).2) →
      ∃ P : Price K 8 (by decide), ∀ i j : Fin 8,
        P.dist i j = sectorNorm X hBus m w z ((pts j).1 - (pts i).1, (pts j).2 - (pts i).2) := by
    intro pts hpos
    obtain ⟨P, hP⟩ := uPrice_exists (by decide : 1 < 8) (fun i => sectorPt X hBus m w z (pts i))
    refine ⟨P, fun i j => ?_⟩
    rw [hP i j]
    exact sectorNorm_eq_uDist_pos X hBus m w z (hpos i).1 (hpos i).2
      (le_of_lt (hpos j).1) (le_of_lt (hpos j).2)
  obtain ⟨β, hβ⟩ := seminorm_quadratic (sectorNorm X hBus m w z)
    (sectorNorm_nonneg X hBus m w z)
    (sectorNorm_zero X hBus m w z)
    (sectorNorm_neg X hBus m w z)
    (sectorNorm_smul X hBus m w z)
    (sectorNorm_add X hBus m w z)
    hPrice8
  refine ⟨β, fun r₁ r₂ hr₁ hr₂ => ?_⟩
  rw [sectorNorm_ray_dist X hBus m w z hr₁ hr₂, hβ r₁ r₂,
    sectorNorm_e1 X hBus m w z, sectorNorm_e2 X hBus m w z]

private lemma spectral_space_squared_midpoint_proof (K : Type) [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (x y z : X.carrier) :
    dist z (X.seg x y (1 / 2)) ^ 2 ≤
      (1 / 2) * dist z x ^ 2 + (1 / 2) * dist z y ^ 2 - (1 / 4) * dist x y ^ 2 := by
  set m := X.seg x y (1 / 2)
  set α := dist m x
  set γ := dist m z
  have hα_eq : α = (1 / 2) * dist x y := by
    dsimp only [α, m]
    rw [dist_comm, X.seg_dist_left x y (1 / 2) (by norm_num) (by norm_num)]
  have hmy_eq : dist m y = α := by
    dsimp only [m]
    rw [X.seg_dist_right x y (1 / 2) (by norm_num) (by norm_num), hα_eq]
    ring
  have hα_nn : 0 ≤ α := dist_nonneg
  by_cases hα0 : α = 0
  · have hxy0 : dist x y = 0 := by linarith
    have hxy : x = y := dist_eq_zero.mp hxy0
    have hm_eq : m = x := by
      dsimp only [m]; rw [← hxy]; exact seg_self X x (by norm_num) (by norm_num)
    rw [hm_eq, ← hxy, dist_self]; linarith
  · have hα_pos : 0 < α := lt_of_le_of_ne hα_nn (Ne.symm hα0)
    obtain ⟨βx, hβx⟩ := sector_quadratic X hBus m x z
    obtain ⟨βy, hβy⟩ := sector_quadratic X hBus m y z
    -- Asymptotic comparison along opposite rays `uRay m x λ` and `uRay m y λ` forces `βx + βy ≤ 0`.
    have hβ_sum : βx + βy ≤ 0 := by
      have hray_ub : ∀ (w : X.carrier) (β : ℝ), dist m w = α →
          (∀ r₁ r₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ →
            uDist (uRay X m w r₁) (uRay X m z r₂) ^ 2 =
              dist m w ^ 2 * r₁ ^ 2 + dist m z ^ 2 * r₂ ^ 2 - 2 * β * r₁ * r₂) →
          ∀ lam : ℝ, 0 < lam → |β| / α ^ 2 < lam →
            uDist (uRay X m w lam) (uRay X m z 1) ≤ α * lam - β / α + γ ^ 2 / (2 * α * lam) := by
        intro w β hmw hq lam hlam hbig
        have hsq := hq lam 1 (le_of_lt hlam) (by norm_num)
        rw [hmw] at hsq
        set R := α * lam - β / α + γ ^ 2 / (2 * α * lam)
        have hR_nn : 0 ≤ R := by
          have h1 : |β| < lam * α ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hα_pos)).mp hbig
          have h2 : β ≤ |β| := le_abs_self β
          have h3 : β / α < α * lam := by
            rw [div_lt_iff₀ hα_pos]; nlinarith
          have h4 : 0 ≤ γ ^ 2 / (2 * α * lam) := by positivity
          dsimp only [R]; linarith
        have hR_sq : uDist (uRay X m w lam) (uRay X m z 1) ^ 2 ≤ R ^ 2 := by
          rw [hsq]
          have hid : R ^ 2 - (α ^ 2 * lam ^ 2 + γ ^ 2 * 1 ^ 2 - 2 * β * lam * 1) =
              (-β / α + γ ^ 2 / (2 * α * lam)) ^ 2 := by
            dsimp only [R, γ]; field_simp [ne_of_gt hα_pos, ne_of_gt hlam]; ring
          have hnn : 0 ≤ (-β / α + γ ^ 2 / (2 * α * lam)) ^ 2 := sq_nonneg _
          dsimp only [γ] at hid ⊢; linarith
        have hd_nn : 0 ≤ uDist (uRay X m w lam) (uRay X m z 1) := uDist_nonneg _ _
        by_contra hlt; push Not at hlt; nlinarith
      by_contra hpos
      push Not at hpos
      set lam := max (max (|βx| / α ^ 2) (|βy| / α ^ 2)) (γ ^ 2 / (βx + βy)) + 1
      have hlam_pos : 0 < lam := by
        have h1 : 0 ≤ |βx| / α ^ 2 := by positivity
        have h2 : |βx| / α ^ 2 ≤ max (max (|βx| / α ^ 2) (|βy| / α ^ 2)) (γ ^ 2 / (βx + βy)) :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        dsimp only [lam]; linarith
      have hbig_x : |βx| / α ^ 2 < lam := by
        have := le_trans (le_max_left (|βx| / α ^ 2) (|βy| / α ^ 2))
          (le_max_left _ (γ ^ 2 / (βx + βy)))
        dsimp only [lam]; linarith
      have hbig_y : |βy| / α ^ 2 < lam := by
        have := le_trans (le_max_right (|βx| / α ^ 2) (|βy| / α ^ 2))
          (le_max_left _ (γ ^ 2 / (βx + βy)))
        dsimp only [lam]; linarith
      have hbig_g : γ ^ 2 / (βx + βy) < lam := by
        have := le_max_right (max (|βx| / α ^ 2) (|βy| / α ^ 2)) (γ ^ 2 / (βx + βy))
        dsimp only [lam]; linarith
      have hux := hray_ub x βx rfl hβx lam hlam_pos hbig_x
      have huy := hray_ub y βy hmy_eq hβy lam hlam_pos hbig_y
      have hopp := uDist_uRay_opp X x y (le_of_lt hlam_pos) (le_of_lt hlam_pos)
      dsimp only at hopp
      have htri := uDist_triangle (uRay X m x lam) (uRay X m z 1) (uRay X m y lam)
      rw [uDist_comm (uRay X m z 1) (uRay X m y lam)] at htri
      have hle_lam : (βx + βy) / α ≤ γ ^ 2 / (α * lam) := by
        have hcomb : (lam + lam) * α ≤
            (α * lam - βx / α + γ ^ 2 / (2 * α * lam)) +
            (α * lam - βy / α + γ ^ 2 / (2 * α * lam)) := by
          dsimp only [α, m] at hopp ⊢; linarith
        have hrew : (α * lam - βx / α + γ ^ 2 / (2 * α * lam)) +
            (α * lam - βy / α + γ ^ 2 / (2 * α * lam)) =
            (lam + lam) * α - (βx + βy) / α + γ ^ 2 / (α * lam) := by
          field_simp [ne_of_gt hα_pos, ne_of_gt hlam_pos]; ring
        linarith
      have hmul_a : βx + βy ≤ γ ^ 2 / lam := by
        have h1 := mul_le_mul_of_nonneg_left hle_lam (le_of_lt hα_pos)
        have hL : α * ((βx + βy) / α) = βx + βy := by field_simp [ne_of_gt hα_pos]
        have hR : α * (γ ^ 2 / (α * lam)) = γ ^ 2 / lam := by
          field_simp [ne_of_gt hα_pos, ne_of_gt hlam_pos]
        linarith
      have hmul_l : (βx + βy) * lam ≤ γ ^ 2 := (le_div_iff₀ hlam_pos).mp hmul_a
      have hgt_l : γ ^ 2 < (βx + βy) * lam := by
        have := (div_lt_iff₀ hpos).mp hbig_g
        linarith
      linarith
    -- Evaluate both sector quadratic forms at `r₁ = r₂ = 1` and bound by `dist z x`, `dist z y`.
    have hcx_sq : uDist (uRay X m x 1) (uRay X m z 1) ^ 2 ≤ dist z x ^ 2 := by
      rw [uDist_uRay_angle X hBus m x z (by norm_num), mul_one]
      have h1 : angleSlope X m x z ≤ dist z x := by rw [dist_comm]; exact angleSlope_le_dist X m x z
      have h0 : 0 ≤ angleSlope X m x z := angleSlope_nonneg X m x z
      nlinarith
    have hcy_sq : uDist (uRay X m y 1) (uRay X m z 1) ^ 2 ≤ dist z y ^ 2 := by
      rw [uDist_uRay_angle X hBus m y z (by norm_num), mul_one]
      have h1 : angleSlope X m y z ≤ dist z y := by rw [dist_comm]; exact angleSlope_le_dist X m y z
      have h0 : 0 ≤ angleSlope X m y z := angleSlope_nonneg X m y z
      nlinarith
    have hqx := hβx 1 1 (by norm_num) (by norm_num)
    have hqy := hβy 1 1 (by norm_num) (by norm_num)
    rw [hmy_eq] at hqy
    simp only [one_pow, mul_one] at hqx hqy
    have hzm : dist z m = γ := by dsimp only [γ]; exact dist_comm z m
    have hxy_sq : (1 / 4 : ℝ) * dist x y ^ 2 = α ^ 2 := by
      have : dist x y = 2 * α := by linarith
      rw [this]; ring
    rw [hzm, hxy_sq]
    change uDist (uRay X m x 1) (uRay X m z 1) ^ 2 = α ^ 2 + γ ^ 2 - 2 * βx at hqx
    change uDist (uRay X m y 1) (uRay X m z 1) ^ 2 = α ^ 2 + γ ^ 2 - 2 * βy at hqy
    linarith

end SimpleOmega94.SquaredMidpoint

theorem solution (K : Type) [Field K] (X : SimpleOmega94.SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (x y z : X.carrier) :
    dist z (X.seg x y (1 / 2)) ^ 2 ≤
      (1 / 2) * dist z x ^ 2 + (1 / 2) * dist z y ^ 2 - (1 / 4) * dist x y ^ 2 :=
  SimpleOmega94.SquaredMidpoint.spectral_space_squared_midpoint_proof K X hBus x y z
