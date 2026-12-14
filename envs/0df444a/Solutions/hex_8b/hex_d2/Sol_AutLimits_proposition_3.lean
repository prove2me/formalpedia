-- Prove2me | solution 1 for AutLimits.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:03:41.705241+00:00
-- url     : https://prove2.me/submissions/650cfe89-f301-4984-9d3a-f1dfc0554a3b

import Mathlib
import Definitions.hex_56.hex_3f.Def_AutLimits_Symplectic
import Definitions.hex_ed.hex_26.Def_AutLimits_Polynomials

set_option autoImplicit false

open Matrix Pointwise Polynomial

open AutLimits

namespace P2M_8bd2eccf

open Module.Basis in
theorem charpoly_eq_mul_restrict_mapQ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (W : Submodule (ZMod 2) V) (e : V →ₗ[ZMod 2] V)
    (he : W ≤ W.comap e) :
    e.charpoly = (e.restrict he).charpoly * (W.mapQ W e he).charpoly := by
  let m := Module.Free.ChooseBasisIndex (ZMod 2) W
  let bW : Module.Basis m (ZMod 2) W := Module.Free.chooseBasis (ZMod 2) W
  let n := Module.Free.ChooseBasisIndex (ZMod 2) (V ⧸ W)
  let bQ : Module.Basis n (ZMod 2) (V ⧸ W) := Module.Free.chooseBasis (ZMod 2) (V ⧸ W)
  let b := sumQuot bW bQ
  let A : Matrix m m (ZMod 2) := LinearMap.toMatrix bW bW (e.restrict he)
  let B : Matrix m n (ZMod 2) := Matrix.of fun i l ↦
    ((sumQuot bW bQ).repr (e ((sumQuot bW bQ) (Sum.inr l)))) (Sum.inl i)
  let D : Matrix n n (ZMod 2) := LinearMap.toMatrix bQ bQ (W.mapQ W e he)
  suffices LinearMap.toMatrix b b e = Matrix.fromBlocks A B 0 D by
    rw [← LinearMap.charpoly_toMatrix e b, this, ← LinearMap.charpoly_toMatrix _ bW,
      ← LinearMap.charpoly_toMatrix _ bQ, Matrix.charpoly_fromBlocks_zero₂₁]
  ext u v
  cases u with
  | inl i =>
    cases v with
    | inl k =>
      simp only [b, sumQuot_inl, Matrix.fromBlocks_apply₁₁, A, LinearMap.toMatrix_apply]
      apply sumQuot_repr_inl_of_mem
    | inr l => simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
  | inr j =>
    cases v with
    | inl k =>
      suffices W.mkQ (e (bW k)) = 0 by simp [LinearMap.toMatrix_apply, b, this]
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact he (Submodule.coe_mem (bW k))
    | inr l =>
      simp only [LinearMap.toMatrix_apply, sumQuot_repr_inr,
        Matrix.fromBlocks_apply₂₂, b, D]
      rw [← sumQuot_inr bW bQ l, W.mapQ_apply]
      simp

lemma charpoly_eq_one_of_finrank_zero {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [FiniteDimensional (ZMod 2) U] (h : Module.finrank (ZMod 2) U = 0) (f : U →ₗ[ZMod 2] U) :
    f.charpoly = 1 := by
  apply Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic f)
  rw [LinearMap.charpoly_natDegree, h]

theorem part1 : ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
      (T : V →ₗ[ZMod 2] V) (r : ℕ) (F : Fin (r + 1) → Submodule (ZMod 2) V)
      (hF0 : F 0 = ⊥) (hFr : F (Fin.last r) = ⊤) (hmono : Monotone F)
      (hinv : ∀ i, ∀ v ∈ F i, T v ∈ F i)
      (Tq : ∀ i : Fin r, (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype) →ₗ[ZMod 2]
        (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype))
      (hTq : ∀ (i : Fin r) (v : F i.succ),
        Tq i (Submodule.Quotient.mk v) = Submodule.Quotient.mk ⟨T v, hinv i.succ v v.2⟩),
      T.charpoly = ∏ i, (Tq i).charpoly := by
  intro V _ _ _ T r F hF0 hFr hmono hinv Tq hTq
  let g : ℕ → (ZMod 2)[X] := fun i => if h : i < r then (Tq ⟨i, h⟩).charpoly else 1
  have hg : ∏ i, (Tq i).charpoly = ∏ i ∈ Finset.range r, g i := by
    rw [← Fin.prod_univ_eq_prod_range (fun i => g i) r]
    apply Finset.prod_congr rfl
    intro i _
    simp [g]
  have key : ∀ j : ℕ, ∀ hj : j < r + 1,
      (T.restrict (hinv ⟨j, hj⟩)).charpoly = ∏ i ∈ Finset.range j, g i := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [Finset.prod_range_zero]
      apply charpoly_eq_one_of_finrank_zero
      have : F ⟨0, hj⟩ = ⊥ := hF0
      rw [this]
      exact finrank_bot (ZMod 2) V
    | succ j ih =>
      intro hj
      have hjr : j < r := by omega
      let i0 : Fin r := ⟨j, hjr⟩
      have hs : i0.succ = ⟨j + 1, hj⟩ := rfl
      have hc : i0.castSucc = ⟨j, by omega⟩ := rfl
      rw [Finset.prod_range_succ, ← ih (by omega)]
      have hgj : g j = (Tq i0).charpoly := by simp [g, hjr, i0]
      rw [hgj]
      -- apply the two-step lemma inside `F i0.succ`
      let e := T.restrict (hinv i0.succ)
      let W' := (F i0.castSucc).comap (F i0.succ).subtype
      have he : W' ≤ W'.comap e := by
        intro x hx
        simp only [W', Submodule.mem_comap, Submodule.subtype_apply] at hx ⊢
        exact hinv i0.castSucc x hx
      have h1 := charpoly_eq_mul_restrict_mapQ W' e he
      have h2 : W'.mapQ W' e he = Tq i0 := by
        apply Submodule.linearMap_qext
        ext v
        simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
          Submodule.mapQ_apply]
        rw [hTq]
        rfl
      have hle : F i0.castSucc ≤ F i0.succ := hmono (Fin.castSucc_le_succ i0)
      have h3 : (e.restrict he).charpoly = (T.restrict (hinv i0.castSucc)).charpoly := by
        rw [← LinearEquiv.charpoly_conj (Submodule.comapSubtypeEquivOfLe hle) (e.restrict he)]
        congr 1
      change e.charpoly = _
      rw [h1, h2, h3]
  have hlast := key r (by omega)
  rw [hg, ← hlast]
  have htop : F ⟨r, by omega⟩ = ⊤ := hFr
  rw [← LinearEquiv.charpoly_conj (LinearEquiv.ofTop _ htop) (T.restrict (hinv ⟨r, by omega⟩))]
  congr 1

open scoped Finset in
lemma charpoly_cyc (n : ℕ) (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : ∀ i j, M i j = if (i : ℕ) = ((j : ℕ) + 1) % n then 1 else 0) :
    M.charpoly = X ^ n - 1 := by
  have hfm : (X ^ n - C 1 : (ZMod 2)[X]).Monic := monic_X_pow_sub_C 1 (by omega)
  have hf0 : (X ^ n - C 1 : (ZMod 2)[X]) ≠ 0 := hfm.ne_zero
  let pb := AdjoinRoot.powerBasis hf0
  have hdim : pb.dim = n := by
    simp only [pb, AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_sub_C
  have h1 := charpoly_leftMulMatrix pb
  rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic hfm] at h1
  have hroot : (AdjoinRoot.root (X ^ n - C 1 : (ZMod 2)[X])) ^ n = 1 := by
    have := AdjoinRoot.mk_self (f := (X ^ n - C 1 : (ZMod 2)[X]))
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_one, sub_eq_zero] at this
    exact this
  have hM' : M = Matrix.reindex (finCongr hdim) (finCongr hdim)
      (Algebra.leftMulMatrix pb.basis pb.gen) := by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Algebra.leftMulMatrix_eq_repr_mul, hM]
    have hb : ∀ k : Fin pb.dim, pb.basis k = pb.gen ^ (k : ℕ) := fun k => by
      rw [PowerBasis.coe_basis]
    rw [hb, ← pow_succ']
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
    by_cases hj : (j : ℕ) + 1 < n
    · have : pb.gen ^ ((j : ℕ) + 1) = pb.basis ⟨(j : ℕ) + 1, by omega⟩ := by rw [hb]
      rw [this, pb.basis.repr_self, Finsupp.single_apply, Nat.mod_eq_of_lt hj]
      simp only [Fin.ext_iff, Fin.val_cast]
      by_cases hij : (i : ℕ) = (j : ℕ) + 1
      · rw [if_pos hij.symm, if_pos hij]
      · rw [if_neg (Ne.symm hij), if_neg hij]
    · have hjn : (j : ℕ) + 1 = n := by omega
      have : pb.gen ^ ((j : ℕ) + 1) = pb.basis ⟨0, by omega⟩ := by
        rw [hb, hjn]
        simp only [pb, AdjoinRoot.powerBasis_gen, pow_zero]
        exact hroot
      rw [this, pb.basis.repr_self, Finsupp.single_apply, hjn, Nat.mod_self]
      simp only [Fin.ext_iff, Fin.val_cast]
      by_cases hij : (i : ℕ) = 0
      · rw [if_pos hij.symm, if_pos hij]
      · rw [if_neg (Ne.symm hij), if_neg hij]
  rw [hM', Matrix.charpoly_reindex, h1, map_one]

open scoped Finset in
lemma permMatrix_apply' {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (i j : α) :
    σ.permMatrix (ZMod 2) i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

open scoped Finset in
lemma charpoly_perm_block {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (p : α → Prop) [DecidablePred p] (hp : ∀ x, p (σ x) ↔ p x) :
    (σ.permMatrix (ZMod 2)).charpoly =
      ((σ.subtypePerm hp).permMatrix (ZMod 2)).charpoly *
      ((σ.subtypePerm (p := fun x => ¬ p x) (fun x => (hp x).not)).permMatrix (ZMod 2)).charpoly := by
  rw [← Matrix.charpoly_fromBlocks_zero₁₂ _ (0 : Matrix {x // ¬ p x} {x // p x} (ZMod 2)),
    ← Matrix.charpoly_reindex (Equiv.sumCompl p).symm]
  congr 1
  ext i j
  rcases i with a | a <;> rcases j with b | b
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.sumCompl_apply_inl, Matrix.fromBlocks_apply₁₁, permMatrix_apply',
      Equiv.Perm.subtypePerm_apply, Subtype.ext_iff]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, Matrix.fromBlocks_apply₁₂,
      permMatrix_apply', Matrix.zero_apply]
    rw [if_neg]
    intro h
    exact b.2 (h ▸ (hp a).mpr a.2)
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, Matrix.fromBlocks_apply₂₁,
      permMatrix_apply', Matrix.zero_apply]
    rw [if_neg]
    intro h
    exact a.2 ((hp a).mp (h ▸ b.2))
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.sumCompl_apply_inr, Matrix.fromBlocks_apply₂₂, permMatrix_apply',
      Equiv.Perm.subtypePerm_apply, Subtype.ext_iff]

open scoped Finset in
lemma charpoly_subtypePerm_one {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (p : α → Prop) [DecidablePred p] (hp : ∀ x, p (σ x) ↔ p x) (hfix : ∀ x, p x → σ x = x) :
    ((σ.subtypePerm hp).permMatrix (ZMod 2)).charpoly = (X - 1) ^ Fintype.card {x // p x} := by
  have h1 : σ.subtypePerm hp = 1 := by
    ext x
    simp [hfix x.1 x.2]
  rw [h1, Matrix.permMatrix_one, Matrix.charpoly_one]

open scoped Finset in
lemma charpoly_cycle_full {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (hσ : σ.IsCycle) (p : α → Prop) [DecidablePred p] (hp : ∀ x, p (σ x) ↔ p x)
    (hps : ∀ x, p x ↔ x ∈ σ.support) :
    ((σ.subtypePerm hp).permMatrix (ZMod 2)).charpoly = X ^ (#σ.support) - 1 := by
  obtain ⟨x0, hx0, -⟩ := id hσ
  set ℓ := #σ.support with hℓ
  have hord : orderOf σ = ℓ := hσ.orderOf
  have hx0s : x0 ∈ σ.support := Equiv.Perm.mem_support.mpr hx0
  have hℓpos : 1 ≤ ℓ := Finset.card_pos.mpr ⟨x0, hx0s⟩
  have hinj : ∀ a b : ℕ, a < ℓ → b < ℓ → (σ ^ a) x0 = (σ ^ b) x0 → a = b := by
    intro a b ha hb h
    have h1 : σ ^ a = σ ^ b := hσ.pow_eq_pow_iff.mpr ⟨x0, hx0, h⟩
    have h2 := pow_eq_pow_iff_modEq.mp h1
    rw [hord] at h2
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  let g : Fin ℓ → {x // p x} := fun i =>
    ⟨(σ ^ (i : ℕ)) x0, (hps _).mpr (Equiv.Perm.pow_apply_mem_support.mpr hx0s)⟩
  have hginj : Function.Injective g := by
    intro i j h
    have h' : (σ ^ (i : ℕ)) x0 = (σ ^ (j : ℕ)) x0 := congrArg Subtype.val h
    exact Fin.ext (hinj i j i.2 j.2 h')
  have hbij : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hginj, ?_⟩
    rw [Fintype.card_fin, Fintype.card_congr (Equiv.subtypeEquivRight hps), Fintype.card_coe]
  let e : Fin ℓ ≃ {x // p x} := Equiv.ofBijective g hbij
  rw [← Matrix.charpoly_reindex e.symm, ← Matrix.charpoly_transpose]
  apply charpoly_cyc ℓ hℓpos
  intro i j
  rw [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    permMatrix_apply']
  have key : (σ.subtypePerm hp) (e j) = e i ↔
      (i : ℕ) = ((j : ℕ) + 1) % ℓ := by
    simp only [e, Equiv.ofBijective_apply, g, Equiv.Perm.subtypePerm_apply, Subtype.ext_iff]
    have h1 : σ ((σ ^ (j : ℕ)) x0) = (σ ^ (((j : ℕ) + 1) % ℓ)) x0 := by
      have h2 := pow_mod_orderOf σ ((j : ℕ) + 1)
      rw [hord] at h2
      rw [h2, pow_succ', Equiv.Perm.mul_apply]
    rw [h1]
    constructor
    · intro h
      exact (hinj _ _ (Nat.mod_lt _ (by omega)) i.2 h).symm
    · intro h
      rw [h]
  by_cases hc : (i : ℕ) = ((j : ℕ) + 1) % ℓ
  · rw [if_pos (key.mpr hc), if_pos hc]
  · rw [if_neg (fun h => hc (key.mp h)), if_neg hc]

open scoped Finset in
lemma charpoly_cycle {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (hσ : σ.IsCycle) :
    (σ.permMatrix (ZMod 2)).charpoly =
      (X ^ (#σ.support) - 1) * (X - 1) ^ (Fintype.card α - #σ.support) := by
  rw [charpoly_perm_block σ (fun x => x ∈ σ.support) (fun _ => Equiv.Perm.apply_mem_support),
    charpoly_cycle_full σ hσ (fun x => x ∈ σ.support) (fun _ => Equiv.Perm.apply_mem_support)
      (fun _ => Iff.rfl), charpoly_subtypePerm_one σ (fun x => x ∉ σ.support) _
      (fun x hx => Equiv.Perm.notMem_support.mp hx)]
  congr 2
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

open scoped Finset in
lemma charpoly_mul_disjoint {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α)
    (hd : σ.Disjoint τ) :
    ((σ * τ).permMatrix (ZMod 2)).charpoly * (X - 1) ^ Fintype.card α =
      (σ.permMatrix (ZMod 2)).charpoly * (τ.permMatrix (ZMod 2)).charpoly := by
  have hτfix : ∀ x, x ∈ σ.support → τ x = x := fun x hx =>
    (hd x).resolve_left (Equiv.Perm.mem_support.mp hx)
  have hσfix : ∀ x, x ∉ σ.support → σ x = x := fun x hx => Equiv.Perm.notMem_support.mp hx
  have hpσ : ∀ x, σ x ∈ σ.support ↔ x ∈ σ.support := fun _ => Equiv.Perm.apply_mem_support
  have hpτ : ∀ x, τ x ∈ σ.support ↔ x ∈ σ.support := by
    intro x
    by_cases hx : x ∈ σ.support
    · rw [hτfix x hx]
    · constructor
      · intro h
        exfalso
        apply hx
        have h2 : τ (τ x) = τ x := hτfix _ h
        have h3 : τ x = x := τ.injective h2
        rwa [h3] at h
      · intro h; exact absurd h hx
  have hpστ : ∀ x, (σ * τ) x ∈ σ.support ↔ x ∈ σ.support := fun x => by
    rw [Equiv.Perm.mul_apply, hpσ, hpτ]
  rw [charpoly_perm_block (σ * τ) (fun x => x ∈ σ.support) hpστ,
    charpoly_perm_block σ (fun x => x ∈ σ.support) hpσ,
    charpoly_perm_block τ (fun x => x ∈ σ.support) hpτ,
    charpoly_subtypePerm_one σ (fun x => x ∉ σ.support) _ (fun x hx => hσfix x hx),
    charpoly_subtypePerm_one τ (fun x => x ∈ σ.support) _ (fun x hx => hτfix x hx)]
  have e1 : (σ * τ).subtypePerm (p := fun x => x ∈ σ.support) hpστ =
      σ.subtypePerm (p := fun x => x ∈ σ.support) hpσ := by
    ext x
    simp [hτfix x.1 x.2]
  have e2 : (σ * τ).subtypePerm (p := fun x => x ∉ σ.support) (fun x => (hpστ x).not) =
      τ.subtypePerm (p := fun x => x ∉ σ.support) (fun x => (hpτ x).not) := by
    ext x
    simp only [Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply]
    exact hσfix _ ((hpτ x.1).not.mpr x.2)
  rw [e1, e2]
  simp only [Fintype.card_subtype_compl, Fintype.card_coe]
  have hpow : ((X : (ZMod 2)[X]) - 1) ^ (Fintype.card α - #σ.support) * (X - 1) ^ #σ.support =
      (X - 1) ^ Fintype.card α := by
    rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_univ _)]
  rw [← hpow]
  ring

open scoped Finset in
lemma charpoly_perm_eq {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    (σ.permMatrix (ZMod 2)).charpoly =
      (σ.cycleType.map fun ℓ => (X : (ZMod 2)[X]) ^ ℓ - 1).prod *
        (X - 1) ^ (Fintype.card α - #σ.support) := by
  induction σ using Equiv.Perm.cycle_induction_on with
  | base_one => simp [Matrix.permMatrix_one, Matrix.charpoly_one]
  | base_cycles σ hσ =>
    rw [charpoly_cycle σ hσ, hσ.cycleType]
    simp
  | induction_disjoint σ τ hd _ hσ hτ =>
    have hX : ((X : (ZMod 2)[X]) - 1) ^ Fintype.card α ≠ 0 :=
      pow_ne_zero _ (X_sub_C_ne_zero 1)
    apply mul_right_cancel₀ hX
    rw [charpoly_mul_disjoint σ τ hd, hσ, hτ, hd.cycleType_mul, hd.card_support_mul,
      Multiset.map_add, Multiset.prod_add]
    have hle : #σ.support + #τ.support ≤ Fintype.card α := by
      rw [← hd.card_support_mul]; exact Finset.card_le_univ _
    have hsum : (Fintype.card α - #σ.support) + (Fintype.card α - #τ.support) =
        (Fintype.card α - (#σ.support + #τ.support)) + Fintype.card α := by omega
    have hpow : ((X : (ZMod 2)[X]) - 1) ^ (Fintype.card α - #σ.support) *
        (X - 1) ^ (Fintype.card α - #τ.support) =
        (X - 1) ^ (Fintype.card α - (#σ.support + #τ.support)) * (X - 1) ^ Fintype.card α := by
      rw [← pow_add, ← pow_add, hsum]
    linear_combination ((σ.cycleType.map fun ℓ => (X : (ZMod 2)[X]) ^ ℓ - 1).prod *
      (τ.cycleType.map fun ℓ => (X : (ZMod 2)[X]) ^ ℓ - 1).prod) * hpow

theorem part2 : ∀ (m : ℕ) (π : Equiv.Perm (Fin m)),
      (π.permMatrix (ZMod 2)).charpoly = (π.partition.parts.map fun ℓ => X ^ ℓ - 1).prod := by
  intro m π
  rw [charpoly_perm_eq π, Equiv.Perm.parts_partition, Multiset.map_add, Multiset.prod_add,
    Multiset.map_replicate, Multiset.prod_replicate, pow_one]

lemma dvd_X_pow_sub_one_iff (f : (ZMod 2)[X]) (hf : Irreducible f) (ho : Odd (polyOrder f))
    (n : ℕ) : f ∣ X ^ n - 1 ↔ polyOrder f ∣ n := by
  have := Fact.mk hf
  have hmk : ∀ k : ℕ, f ∣ X ^ k - 1 ↔ (AdjoinRoot.root f) ^ k = 1 := by
    intro k
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero]
  have hne : {r : ℕ | 1 ≤ r ∧ f ∣ X ^ r - 1}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 : polyOrder f = 0 := by unfold polyOrder; rw [h, Nat.sInf_empty]
    rw [h0] at ho
    exact (by decide : ¬ Odd 0) ho
  have hmem := Nat.sInf_mem hne
  have hpos : 0 < polyOrder f := hmem.1
  have hord : orderOf (AdjoinRoot.root f) = polyOrder f := by
    rw [orderOf_eq_iff hpos]
    refine ⟨(hmk _).mp hmem.2, fun m hm hm0 h => ?_⟩
    have hm' : m ∈ {r : ℕ | 1 ≤ r ∧ f ∣ X ^ r - 1} := ⟨hm0, (hmk m).mpr h⟩
    exact Nat.notMem_of_lt_sInf hm hm'
  rw [hmk, ← hord, orderOf_dvd_iff_pow_eq_one]

lemma emult_X_pow_odd (f : (ZMod 2)[X]) (hf : Irreducible f) (ho : Odd (polyOrder f)) (s : ℕ)
    (hs : Odd s) : emultiplicity f (X ^ s - 1) = if polyOrder f ∣ s then 1 else 0 := by
  have hsq : Squarefree (X ^ s - 1 : (ZMod 2)[X]) := by
    have h1 : ((s : ℕ) : ZMod 2) ≠ 0 := by
      rw [ZMod.natCast_eq_one_iff_odd.mpr hs]; exact one_ne_zero
    have := Polynomial.separable_X_pow_sub_C (1 : ZMod 2) h1 one_ne_zero
    rw [map_one] at this
    exact this.squarefree
  split_ifs with h
  · rw [← dvd_X_pow_sub_one_iff f hf ho] at h
    have : emultiplicity f (X ^ s - 1) = ((1 : ℕ) : ℕ∞) := by
      rw [emultiplicity_eq_coe]
      refine ⟨by rwa [pow_one], ?_⟩
      intro h2
      rw [show (1 + 1 : ℕ) = 2 from rfl, pow_two] at h2
      exact hf.not_isUnit (hsq f h2)
    simpa using this
  · rw [← dvd_X_pow_sub_one_iff f hf ho] at h
    exact emultiplicity_eq_zero.mpr h

lemma emult_X_pow (f : (ZMod 2)[X]) (hf : Irreducible f) (ho : Odd (polyOrder f)) (a s : ℕ)
    (hs : Odd s) :
    emultiplicity f (X ^ (2 ^ a * s) - 1) =
      ((2 ^ a : ℕ) : ℕ∞) * (if polyOrder f ∣ s then 1 else 0) := by
  have h1 : (X ^ (2 ^ a * s) - 1 : (ZMod 2)[X]) = (X ^ s - 1) ^ (2 ^ a) := by
    rw [sub_pow_char_pow, ← pow_mul, one_pow, mul_comm]
  rw [h1, emultiplicity_pow hf.prime, emult_X_pow_odd f hf ho s hs]

lemma emult_prod_eq (f f' : (ZMod 2)[X]) (hf : Prime f) (hf' : Prime f')
    (key : ∀ r : ℕ, 1 ≤ r → emultiplicity f (X ^ r - 1) = emultiplicity f' (X ^ r - 1))
    (s : Multiset ℕ) (hs : ∀ ℓ ∈ s, 1 ≤ ℓ) :
    emultiplicity f (s.map fun ℓ => (X ^ ℓ - 1 : (ZMod 2)[X])).prod =
      emultiplicity f' (s.map fun ℓ => (X ^ ℓ - 1 : (ZMod 2)[X])).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, emultiplicity_of_one_right hf.not_isUnit,
      emultiplicity_of_one_right hf'.not_isUnit]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, emultiplicity_mul hf, emultiplicity_mul hf',
      key a (hs a (Multiset.mem_cons_self a s)),
      ih (fun ℓ hℓ => hs ℓ (Multiset.mem_cons_of_mem hℓ))]

theorem part3 : ∀ f f' : (ZMod 2)[X], Irreducible f → Irreducible f' → polyOrder f = polyOrder f' →
      Odd (polyOrder f) →
      (∀ r : ℕ, 1 ≤ r → nu f (X ^ r - 1) = nu f' (X ^ r - 1)) ∧
      ∀ (m : ℕ) (π : Equiv.Perm (Fin m)),
        nu f (π.permMatrix (ZMod 2)).charpoly = nu f' (π.permMatrix (ZMod 2)).charpoly := by
  intro f f' hf hf' he ho
  have ho' : Odd (polyOrder f') := he ▸ ho
  have key : ∀ r : ℕ, 1 ≤ r → emultiplicity f (X ^ r - 1) = emultiplicity f' (X ^ r - 1) := by
    intro r hr
    obtain ⟨a, s, hs, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := r) (by omega)
    rw [emult_X_pow f hf ho a s hs, emult_X_pow f' hf' ho' a s hs, he]
  refine ⟨fun r hr => by unfold nu multiplicity; rw [key r hr], ?_⟩
  intro m π
  rw [part2 m π]
  unfold nu multiplicity
  rw [emult_prod_eq f f' hf.prime hf'.prime key π.partition.parts
    (fun ℓ hℓ => π.partition.parts_pos hℓ)]

lemma zmod2_eq_one_of_ne_zero (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

lemma reverse_reverse_of_coeff {R : Type*} [Semiring R] (g : R[X]) (h : g.coeff 0 ≠ 0) :
    g.reverse.reverse = g := by
  have h1 : g.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr h)
  have h2 : g.reverse.natDegree = g.natDegree := by
    rw [reverse_natDegree, h1, Nat.sub_zero]
  calc g.reverse.reverse = reflect g.reverse.natDegree g.reverse := rfl
    _ = reflect g.natDegree (reflect g.natDegree g) := by rw [h2]; rfl
    _ = g := reflect_reflect

lemma reverse_pow' {R : Type*} [Semiring R] [NoZeroDivisors R] (f : R[X]) (n : ℕ) :
    (f ^ n).reverse = f.reverse ^ n := by
  induction n with
  | zero => simpa using reverse_C (1 : R)
  | succ n ih => rw [pow_succ, reverse_mul_of_domain, ih, pow_succ]

lemma nu_reverse (f g : (ZMod 2)[X]) (hf : f.coeff 0 ≠ 0) (hg : g.coeff 0 ≠ 0) :
    nu f g.reverse = nu f.reverse g := by
  have he : emultiplicity f g.reverse = emultiplicity f.reverse g := by
    rw [emultiplicity_eq_emultiplicity_iff]
    intro n
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨h.reverse, ?_⟩
      have := congrArg reverse hh
      rw [reverse_reverse_of_coeff g hg, reverse_mul_of_domain, reverse_pow'] at this
      exact this
    · rintro ⟨h, hh⟩
      refine ⟨h.reverse, ?_⟩
      rw [hh, reverse_mul_of_domain, reverse_pow', reverse_reverse_of_coeff f hf]
  unfold nu multiplicity
  rw [he]

lemma neg_mat_zmod2 {n : Type*} (A : Matrix n n (ZMod 2)) : -A = A := by
  ext i j
  simp only [Matrix.neg_apply]
  exact CharTwo.neg_eq _

lemma charpoly_coeff_zero_ne {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n (ZMod 2)) (hB : IsUnit B.det) : B.charpoly.coeff 0 ≠ 0 := by
  intro h
  have := Matrix.det_eq_sign_charpoly_coeff B
  rw [h, mul_zero] at this
  rw [this] at hB
  exact not_isUnit_zero hB

lemma charpoly_inv_eq_reverse {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n (ZMod 2)) (hB : IsUnit B) : B⁻¹.charpoly = B.charpoly.reverse := by
  rw [Matrix.charpoly_inv B hB, reverse_charpoly]
  have hdet : B.det = 1 := by
    apply zmod2_eq_one_of_ne_zero
    intro h0
    have := (Matrix.isUnit_iff_isUnit_det B).mp hB
    rw [h0] at this
    exact not_isUnit_zero this
  rw [hdet, Ring.inverse_one, map_one, mul_one, CharTwo.neg_eq, one_pow, one_mul]

theorem part4 : ∀ (m : ℕ) (A : GLk m),
      ((A⁻¹ : GLk m) : Matrix (Fin m) (Fin m) (ZMod 2)).charpoly =
          (((A⁻¹ : GLk m) : Matrix (Fin m) (Fin m) (ZMod 2))ᵀ).charpoly ∧
        (((A⁻¹ : GLk m) : Matrix (Fin m) (Fin m) (ZMod 2))ᵀ).charpoly =
          recip (A : Matrix (Fin m) (Fin m) (ZMod 2)).charpoly ∧
        ∀ f : (ZMod 2)[X], Irreducible f → f.coeff 0 ≠ 0 →
          nu f (((A⁻¹ : GLk m) : Matrix (Fin m) (Fin m) (ZMod 2))ᵀ).charpoly =
            nu (recip f) (A : Matrix (Fin m) (Fin m) (ZMod 2)).charpoly := by
  intro m A
  have hinv : ((A⁻¹ : GLk m) : Matrix (Fin m) (Fin m) (ZMod 2)) =
      (A : Matrix (Fin m) (Fin m) (ZMod 2))⁻¹ := Matrix.coe_units_inv A
  have hU : IsUnit (A : Matrix (Fin m) (Fin m) (ZMod 2)) := A.isUnit
  have key := charpoly_inv_eq_reverse _ hU
  refine ⟨(charpoly_transpose _).symm, ?_, ?_⟩
  · rw [charpoly_transpose, hinv, key]; rfl
  · intro f _ hf0
    rw [charpoly_transpose, hinv, key]
    exact nu_reverse f _ hf0
      (charpoly_coeff_zero_ne _ ((Matrix.isUnit_iff_isUnit_det _).mp hU))

lemma charpoly_dualMap {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [FiniteDimensional (ZMod 2) U]
    (f : U →ₗ[ZMod 2] U) : f.dualMap.charpoly = f.charpoly := by
  let b := Module.finBasis (ZMod 2) U
  rw [← LinearMap.charpoly_toMatrix f.dualMap b.dualBasis, LinearMap.dualMap_def,
    LinearMap.toMatrix_transpose, charpoly_transpose, LinearMap.charpoly_toMatrix]

lemma charpoly_symm_eq_reverse {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [FiniteDimensional (ZMod 2) U] (e : U ≃ₗ[ZMod 2] U) :
    (e.symm : U →ₗ[ZMod 2] U).charpoly = (e : U →ₗ[ZMod 2] U).charpoly.reverse := by
  let b := Module.finBasis (ZMod 2) U
  rw [← LinearMap.charpoly_toMatrix (e.symm : U →ₗ[ZMod 2] U) b,
    ← LinearMap.charpoly_toMatrix (e : U →ₗ[ZMod 2] U) b]
  have h1 : LinearMap.toMatrix b b (e : U →ₗ[ZMod 2] U) *
      LinearMap.toMatrix b b (e.symm : U →ₗ[ZMod 2] U) = 1 := by
    have hid : (e : U →ₗ[ZMod 2] U) ∘ₗ (e.symm : U →ₗ[ZMod 2] U) = LinearMap.id := by
      ext x; simp
    rw [← LinearMap.toMatrix_comp, hid, LinearMap.toMatrix_id]
  have hU : IsUnit (LinearMap.toMatrix b b (e : U →ₗ[ZMod 2] U)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse h1)
  have h2 : LinearMap.toMatrix b b (e.symm : U →ₗ[ZMod 2] U) =
      (LinearMap.toMatrix b b (e : U →ₗ[ZMod 2] U))⁻¹ :=
    (Matrix.inv_eq_right_inv h1).symm
  rw [h2, charpoly_inv_eq_reverse _ hU]

theorem part5 : ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
      (T : V →ₗ[ZMod 2] V) (β : LinearMap.BilinForm (ZMod 2) V), β.IsSymm → β.Nondegenerate →
      (∀ v w, β (T v) (T w) = β v w) → ∀ W : Submodule (ZMod 2) V, (∀ w ∈ W, T w ∈ W) →
      (∀ u ∈ β.orthogonal W, T u ∈ β.orthogonal W) ∧
      (∀ v : V, (∀ u ∈ β.orthogonal W, β v u = 0) → v ∈ W) ∧
      (∀ u ∈ β.orthogonal W, (∀ v : V, β v u = 0) → u = 0) ∧
      ∀ (TQ : (V ⧸ W) →ₗ[ZMod 2] (V ⧸ W)) (TW : β.orthogonal W →ₗ[ZMod 2] β.orthogonal W),
        (∀ v, TQ (Submodule.Quotient.mk v) = Submodule.Quotient.mk (T v)) →
        (∀ u, (TW u : V) = T u) →
        TQ.charpoly = recip TW.charpoly := by
  intro V _ _ _ T β hsymm hnd hT W hW
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply hnd.1 v
    intro w
    rw [← hT v w, hv, LinearMap.map_zero₂]
  have hWsurj : ∀ w ∈ W, ∃ w' ∈ W, T w' = w := by
    have hinj : Function.Injective (T.restrict (p := W) (q := W) (fun x hx => hW x hx)) := by
      intro a b hab
      apply Subtype.ext
      apply hTinj
      have := congrArg Subtype.val hab
      simpa [LinearMap.restrict_apply] using this
    have hsurj := LinearMap.injective_iff_surjective.mp hinj
    intro w hw
    obtain ⟨w', hw'⟩ := hsurj ⟨w, hw⟩
    refine ⟨w', w'.2, ?_⟩
    have := congrArg Subtype.val hw'
    simpa [LinearMap.restrict_apply] using this
  have hA : ∀ u ∈ β.orthogonal W, T u ∈ β.orthogonal W := by
    intro u hu
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hu ⊢
    intro w hw
    obtain ⟨w', hw', rfl⟩ := hWsurj w hw
    rw [hT]; exact hu w' hw'
  have hB : ∀ v : V, (∀ u ∈ β.orthogonal W, β v u = 0) → v ∈ W := by
    intro v hv
    rw [← LinearMap.BilinForm.orthogonal_orthogonal hnd hsymm.isRefl W,
      LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    rw [hsymm.eq]; exact hv u hu
  have hC : ∀ u ∈ β.orthogonal W, (∀ v : V, β v u = 0) → u = 0 :=
    fun u _ h => hnd.2 u h
  refine ⟨hA, hB, hC, ?_⟩
  intro TQ TW hTQ hTW
  -- the pairing map
  let ψ : V →ₗ[ZMod 2] Module.Dual (ZMod 2) (β.orthogonal W) :=
    (β.orthogonal W).subtype.dualMap ∘ₗ β
  have hψ : ∀ v (u : β.orthogonal W), ψ v u = β v u := fun v u => rfl
  have hle : W ≤ LinearMap.ker ψ := by
    intro w hw
    rw [LinearMap.mem_ker]
    ext u
    rw [hψ]
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp u.2) w hw
  let Φ := W.liftQ ψ hle
  have hΦ : ∀ v (u : β.orthogonal W), Φ (Submodule.Quotient.mk v) u = β v u := fun v u => rfl
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot]
    apply Submodule.ker_liftQ_eq_bot
    intro v hv
    rw [LinearMap.mem_ker] at hv
    apply hB v
    intro u hu
    have := LinearMap.congr_fun hv ⟨u, hu⟩
    rw [hψ] at this
    exact this
  have hdim : Module.finrank (ZMod 2) (V ⧸ W) =
      Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (β.orthogonal W)) := by
    rw [Subspace.dual_finrank_eq, LinearMap.BilinForm.finrank_orthogonal hnd,
      ← Submodule.finrank_quotient_add_finrank W]
    omega
  let eΦ := Φ.linearEquivOfInjective hΦinj hdim
  -- TW is invertible
  have hTWinj : Function.Injective TW := by
    intro a b hab
    apply Subtype.ext
    apply hTinj
    rw [← hTW, ← hTW, hab]
  let eTW := LinearEquiv.ofBijective TW ⟨hTWinj, LinearMap.injective_iff_surjective.mp hTWinj⟩
  have heTW : (eTW : β.orthogonal W →ₗ[ZMod 2] β.orthogonal W) = TW := LinearMap.ext (fun x => rfl)
  have hconj : eΦ.conj TQ = (eTW.symm : β.orthogonal W →ₗ[ZMod 2] β.orthogonal W).dualMap := by
    apply LinearMap.ext
    intro φ
    obtain ⟨x, rfl⟩ := eΦ.surjective φ
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    ext u
    rw [LinearMap.dualMap_apply]
    simp only [eΦ, LinearMap.linearEquivOfInjective_apply]
    rw [hTQ, hΦ]
    change β (T v) u = Φ (Submodule.Quotient.mk v) (eTW.symm u)
    rw [hΦ]
    have hu : (u : V) = T (eTW.symm u : V) := by
      rw [← hTW]
      congr 1
      exact (eTW.apply_symm_apply u).symm
    rw [hu, hT]
  rw [← LinearEquiv.charpoly_conj eΦ TQ, hconj, charpoly_dualMap, charpoly_symm_eq_reverse, heTW]
  rfl

theorem part6 : ∀ (k : ℕ) (M : Sp (Fin k)),
      (toBMat M).charpoly = recip (toBMat M).charpoly ∧
      ∀ f : (ZMod 2)[X], Irreducible f → f.coeff 0 ≠ 0 →
        nu f (toBMat M).charpoly = nu (recip f) (toBMat M).charpoly := by
  intro k M
  have hU : IsUnit (toBMat M) :=
    (Group.isUnit M).map (symplecticGroup (Fin k) (ZMod 2)).subtype
  have h1 := charpoly_inv_eq_reverse _ hU
  have hJ : IsUnit (Matrix.J (Fin k) (ZMod 2)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply Matrix.isUnit_det_of_left_inverse (B := Matrix.J (Fin k) (ZMod 2))
    rw [Matrix.J_squared, neg_mat_zmod2]
  have h2 : (toBMat M)⁻¹.charpoly = (toBMat M).charpoly := by
    rw [← SymplecticGroup.coe_inv', SymplecticGroup.coe_inv, neg_mat_zmod2]
    have := Matrix.charpoly_units_conj hJ.unit (toBMat M)ᵀ
    rw [IsUnit.unit_spec, Matrix.J_inv, neg_mat_zmod2, charpoly_transpose] at this
    exact this
  have hrec : (toBMat M).charpoly = (toBMat M).charpoly.reverse := by rw [← h1, h2]
  refine ⟨hrec, ?_⟩
  intro f _ hf0
  conv_lhs => rw [hrec]
  exact nu_reverse f _ hf0
    (charpoly_coeff_zero_ne _ ((Matrix.isUnit_iff_isUnit_det _).mp hU))

end P2M_8bd2eccf

theorem solution :
    (∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
      (T : V →ₗ[ZMod 2] V) (r : ℕ) (F : Fin (r + 1) → Submodule (ZMod 2) V)
      (hF0 : F 0 = ⊥) (hFr : F (Fin.last r) = ⊤) (hmono : Monotone F)
      (hinv : ∀ i, ∀ v ∈ F i, T v ∈ F i)
      (Tq : ∀ i : Fin r, (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype) →ₗ[ZMod 2]
        (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype))
      (hTq : ∀ (i : Fin r) (v : F i.succ),
        Tq i (Submodule.Quotient.mk v) = Submodule.Quotient.mk ⟨T v, hinv i.succ v v.2⟩),
      T.charpoly = ∏ i, (Tq i).charpoly) ∧
    (∀ (m : ℕ) (π : Equiv.Perm (Fin m)),
      (π.permMatrix (ZMod 2)).charpoly = (π.partition.parts.map fun ℓ => X ^ ℓ - 1).prod) ∧
    (∀ f f' : (ZMod 2)[X], Irreducible f → Irreducible f' → polyOrder f = polyOrder f' →
      Odd (polyOrder f) →
      (∀ r : ℕ, 1 ≤ r → nu f (X ^ r - 1) = nu f' (X ^ r - 1)) ∧
      ∀ (m : ℕ) (π : Equiv.Perm (Fin m)),
        nu f (π.permMatrix (ZMod 2)).charpoly = nu f' (π.permMatrix (ZMod 2)).charpoly) ∧
    (∀ (m : ℕ) (A : GLk m),
      ((A⁻¹ : GLk m) : Matrix (Fin m) (Fin m) (ZMod 2)).charpoly =
          (((A⁻¹ : GLk m) : Matrix (Fin m) (Fin m) (ZMod 2))ᵀ).charpoly ∧
        (((A⁻¹ : GLk m) : Matrix (Fin m) (Fin m) (ZMod 2))ᵀ).charpoly =
          recip (A : Matrix (Fin m) (Fin m) (ZMod 2)).charpoly ∧
        ∀ f : (ZMod 2)[X], Irreducible f → f.coeff 0 ≠ 0 →
          nu f (((A⁻¹ : GLk m) : Matrix (Fin m) (Fin m) (ZMod 2))ᵀ).charpoly =
            nu (recip f) (A : Matrix (Fin m) (Fin m) (ZMod 2)).charpoly) ∧
    (∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
      (T : V →ₗ[ZMod 2] V) (β : LinearMap.BilinForm (ZMod 2) V), β.IsSymm → β.Nondegenerate →
      (∀ v w, β (T v) (T w) = β v w) → ∀ W : Submodule (ZMod 2) V, (∀ w ∈ W, T w ∈ W) →
      (∀ u ∈ β.orthogonal W, T u ∈ β.orthogonal W) ∧
      (∀ v : V, (∀ u ∈ β.orthogonal W, β v u = 0) → v ∈ W) ∧
      (∀ u ∈ β.orthogonal W, (∀ v : V, β v u = 0) → u = 0) ∧
      ∀ (TQ : (V ⧸ W) →ₗ[ZMod 2] (V ⧸ W)) (TW : β.orthogonal W →ₗ[ZMod 2] β.orthogonal W),
        (∀ v, TQ (Submodule.Quotient.mk v) = Submodule.Quotient.mk (T v)) →
        (∀ u, (TW u : V) = T u) →
        TQ.charpoly = recip TW.charpoly) ∧
    (∀ (k : ℕ) (M : Sp (Fin k)),
      (toBMat M).charpoly = recip (toBMat M).charpoly ∧
      ∀ f : (ZMod 2)[X], Irreducible f → f.coeff 0 ≠ 0 →
        nu f (toBMat M).charpoly = nu (recip f) (toBMat M).charpoly) :=
  ⟨P2M_8bd2eccf.part1, P2M_8bd2eccf.part2, P2M_8bd2eccf.part3, P2M_8bd2eccf.part4,
    P2M_8bd2eccf.part5, P2M_8bd2eccf.part6⟩
