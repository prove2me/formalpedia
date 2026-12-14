-- Prove2me | solution 1 for SimpleOmega94.matMulExp_le_ratFunc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:50:16.703989+00:00
-- url     : https://prove2.me/submissions/7b362fdf-8864-4883-b537-ecc252cc3f0c

import Definitions.hex_f6.hex_7f.Def_mme_omega
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

universe u

open PiTensorProduct BigOperators Polynomial

namespace SimpleOmega94.RatFuncDescent

private def mkMMVec {K : Type u} [Field K] {n : ℕ}
    (u v w : Fin n × Fin n → K) : ∀ s : Fin 3, MME.MMSpace K n n n s
  | ⟨0, _⟩ => u
  | ⟨1, _⟩ => v
  | ⟨2, _⟩ => w

private def unMMVec {K : Type u} [Field K] {n : ℕ}
    (v : ∀ s : Fin 3, MME.MMSpace K n n n s) : Fin 3 → Fin n × Fin n → K
  | ⟨0, _⟩ => v 0
  | ⟨1, _⟩ => v 1
  | ⟨2, _⟩ => v 2

/-- Extract coordinate identity from a pure-tensor decomposition of `MMTensor K n n n`. -/
private lemma coord_of_decomp {K : Type u} [Field K] {n r : ℕ}
    (f : Fin r → ∀ s : Fin 3, MME.MMSpace K n n n s)
    (hf : MME.MMTensor K n n n = ∑ q : Fin r, tprod K (f q))
    (p₁ p₂ p₃ : Fin n × Fin n) :
    ∑ q : Fin r, f q 0 p₁ * f q 1 p₂ * f q 2 p₃ =
      if p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1 then 1 else 0 := by
  let proj : ∀ s : Fin 3, MME.MMSpace K n n n s →ₗ[K] K := fun s =>
    match s with
    | ⟨0, _⟩ => LinearMap.proj p₁
    | ⟨1, _⟩ => LinearMap.proj p₂
    | ⟨2, _⟩ => LinearMap.proj p₃
  let φ : PiTensorProduct K (MME.MMSpace K n n n) →ₗ[K] K :=
    (constantBaseRingEquiv (Fin 3) K).toLinearMap ∘ₗ PiTensorProduct.map proj
  have hφ_tprod : ∀ g : ∀ s : Fin 3, MME.MMSpace K n n n s,
      φ (tprod K g) = g 0 p₁ * g 1 p₂ * g 2 p₃ := by
    intro g
    simp [φ, proj, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, Fin.prod_univ_three]
  have hL : φ (∑ q : Fin r, tprod K (f q)) =
      ∑ q : Fin r, f q 0 p₁ * f q 1 p₂ * f q 2 p₃ := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => hφ_tprod (f q)
  have hR : φ (MME.MMTensor K n n n) =
      if p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1 then 1 else 0 := by
    rw [MME.MMTensor, map_sum]
    simp_rw [map_sum, hφ_tprod]
    rcases p₁ with ⟨i1, j1⟩
    rcases p₂ with ⟨j2, k2⟩
    rcases p₃ with ⟨k3, i3⟩
    by_cases hcond : i1 = i3 ∧ j1 = j2 ∧ k2 = k3
    · rcases hcond with ⟨h1, h2, h3⟩
      subst h1; subst h2; subst h3
      rw [if_pos ⟨rfl, rfl, rfl⟩]
      rw [Finset.sum_eq_single i1]
      · rw [Finset.sum_eq_single j1]
        · rw [Finset.sum_eq_single k2]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j _ hj
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
        simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun k _ => ?_
      simp only [Pi.single_apply, Prod.mk.injEq]
      by_cases hi : i1 = i <;> by_cases hj : j1 = j <;> by_cases hk : k2 = k <;>
        by_cases hj2 : j2 = j <;> by_cases hk3 : k3 = k <;> by_cases hi3 : i3 = i <;>
        simp [hi, hj, hk, hj2, hk3, hi3]
      exfalso; apply hcond
      exact ⟨hi.trans hi3.symm, hj.trans hj2.symm, hk.trans hk3.symm⟩
  rw [← hL, ← hf, hR]

/-- Build a pure-tensor decomposition of `MMTensor K n n n` from a coordinate identity. -/
private lemma decomp_of_coord {K : Type u} [Field K] {n r : ℕ}
    (u v w : Fin r → Fin n × Fin n → K)
    (hcoord : ∀ p₁ p₂ p₃ : Fin n × Fin n,
      ∑ q : Fin r, u q p₁ * v q p₂ * w q p₃ =
        if p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1 then 1 else 0) :
    MME.tensorRank (MME.MMTensor K n n n) ≤ r := by
  have hexpand : ∀ (a b c : Fin n × Fin n → K),
      tprod K (mkMMVec a b c) =
      ∑ p₁ : Fin n × Fin n, ∑ p₂ : Fin n × Fin n, ∑ p₃ : Fin n × Fin n,
        (a p₁ * b p₂ * c p₃) •
          tprod K (mkMMVec (Pi.single p₁ 1) (Pi.single p₂ 1) (Pi.single p₃ 1)) := by
    intro a b c
    have ha : a = ∑ p₁ : Fin n × Fin n, a p₁ • (Pi.single p₁ 1 : Fin n × Fin n → K) := by
      ext p; simp [Pi.single_apply]
    have hb : b = ∑ p₂ : Fin n × Fin n, b p₂ • (Pi.single p₂ 1 : Fin n × Fin n → K) := by
      ext p; simp [Pi.single_apply]
    have hc : c = ∑ p₃ : Fin n × Fin n, c p₃ • (Pi.single p₃ 1 : Fin n × Fin n → K) := by
      ext p; simp [Pi.single_apply]
    let f := mkMMVec a b c
    have s0 : tprod K f = ∑ p₁, a p₁ • tprod K (Function.update f 0 (Pi.single p₁ 1)) := by
      have hf0 : f = Function.update f 0 (∑ p₁, a p₁ • (Pi.single p₁ 1 : Fin n × Fin n → K)) := by
        funext s; fin_cases s
        · simpa [f, mkMMVec] using ha
        · simp [f, mkMMVec]
        · simp [f, mkMMVec]
      conv_lhs => rw [hf0]
      rw [MultilinearMap.map_update_sum]
      exact Finset.sum_congr rfl fun p₁ _ => MultilinearMap.map_update_smul _ _ _ _ _
    rw [s0]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    let f₁ := Function.update f 0 (Pi.single p₁ 1)
    have s1 : tprod K f₁ = ∑ p₂, b p₂ • tprod K (Function.update f₁ 1 (Pi.single p₂ 1)) := by
      have hf1 : f₁ = Function.update f₁ 1 (∑ p₂, b p₂ • (Pi.single p₂ 1 : Fin n × Fin n → K)) := by
        funext s; fin_cases s
        · simp [f₁]
        · simpa [f₁, f, mkMMVec] using hb
        · simp [f₁]
      conv_lhs => rw [hf1]
      rw [MultilinearMap.map_update_sum]
      exact Finset.sum_congr rfl fun p₂ _ => MultilinearMap.map_update_smul _ _ _ _ _
    rw [s1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    let f₂ := Function.update f₁ 1 (Pi.single p₂ 1)
    have s2 : tprod K f₂ = ∑ p₃, c p₃ • tprod K (Function.update f₂ 2 (Pi.single p₃ 1)) := by
      have hf2 : f₂ = Function.update f₂ 2 (∑ p₃, c p₃ • (Pi.single p₃ 1 : Fin n × Fin n → K)) := by
        funext s; fin_cases s
        · simp [f₂]
        · simp [f₂]
        · simpa [f₂, f₁, f, mkMMVec] using hc
      conv_lhs => rw [hf2]
      rw [MultilinearMap.map_update_sum]
      exact Finset.sum_congr rfl fun p₃ _ => MultilinearMap.map_update_smul _ _ _ _ _
    rw [s2, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p₃ _ => ?_
    rw [smul_smul, smul_smul]
    congr 1; congr 1
    funext s; fin_cases s <;> simp [f₂, f₁, mkMMVec]
  apply Nat.sInf_le
  refine ⟨fun q => mkMMVec (u q) (v q) (w q), ?_⟩
  have hsum : ∑ q : Fin r, tprod K (mkMMVec (u q) (v q) (w q)) =
      ∑ p₁, ∑ p₂, ∑ p₃, (∑ q : Fin r, u q p₁ * v q p₂ * w q p₃) •
        tprod K (mkMMVec (Pi.single p₁ 1) (Pi.single p₂ 1) (Pi.single p₃ 1)) := by
    rw [Finset.sum_congr rfl fun q _ => hexpand (u q) (v q) (w q)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₃ _ => ?_
    rw [← Finset.sum_smul]
  rw [hsum]
  simp_rw [hcoord]
  symm
  rw [MME.MMTensor, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i]
      · simp only [and_self, ↓reduceIte, one_smul]; rfl
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun i' _ => ?_
      simp [Ne.symm hk']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun p₃ _ => ?_
    simp [Ne.symm hj']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Taking the `k`-th Kronecker power of a coordinate rank-`r` decomposition of `MM(n,n,n)`
yields a coordinate rank-`r^k` decomposition of `MM(n^k, n^k, n^k)`. -/
private lemma coord_kronPow {K : Type u} [Field K] {n r : ℕ}
    (u v w : Fin r → Fin n × Fin n → K)
    (hcoord : ∀ p₁ p₂ p₃ : Fin n × Fin n,
      ∑ q : Fin r, u q p₁ * v q p₂ * w q p₃ =
        if p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1 then 1 else 0)
    (k : ℕ) :
    ∃ u' v' w' : Fin (r ^ k) → Fin (n ^ k) × Fin (n ^ k) → K,
      ∀ p₁ p₂ p₃ : Fin (n ^ k) × Fin (n ^ k),
        ∑ q : Fin (r ^ k), u' q p₁ * v' q p₂ * w' q p₃ =
          if p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1 then 1 else 0 := by
  let en : (Fin k → Fin n) ≃ Fin (n ^ k) := (Fintype.equivFinOfCardEq (by simp))
  let er : (Fin k → Fin r) ≃ Fin (r ^ k) := (Fintype.equivFinOfCardEq (by simp))
  let u' : Fin (r ^ k) → Fin (n ^ k) × Fin (n ^ k) → K := fun q p =>
    ∏ t : Fin k, u (er.symm q t) (en.symm p.1 t, en.symm p.2 t)
  let v' : Fin (r ^ k) → Fin (n ^ k) × Fin (n ^ k) → K := fun q p =>
    ∏ t : Fin k, v (er.symm q t) (en.symm p.1 t, en.symm p.2 t)
  let w' : Fin (r ^ k) → Fin (n ^ k) × Fin (n ^ k) → K := fun q p =>
    ∏ t : Fin k, w (er.symm q t) (en.symm p.1 t, en.symm p.2 t)
  refine ⟨u', v', w', fun p₁ p₂ p₃ => ?_⟩
  rw [← Equiv.sum_comp er]
  have hterm : ∀ Q : Fin k → Fin r,
      u' (er Q) p₁ * v' (er Q) p₂ * w' (er Q) p₃ =
        ∏ t : Fin k, (u (Q t) (en.symm p₁.1 t, en.symm p₁.2 t) *
          v (Q t) (en.symm p₂.1 t, en.symm p₂.2 t) *
          w (Q t) (en.symm p₃.1 t, en.symm p₃.2 t)) := by
    intro Q
    simp only [u', v', w', Equiv.symm_apply_apply, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  have hps : (∑ x : Fin k → Fin r,
      ∏ t : Fin k, (u (x t) (en.symm p₁.1 t, en.symm p₁.2 t) *
        v (x t) (en.symm p₂.1 t, en.symm p₂.2 t) *
        w (x t) (en.symm p₃.1 t, en.symm p₃.2 t))) =
      ∏ t : Fin k, ∑ q : Fin r,
        u q (en.symm p₁.1 t, en.symm p₁.2 t) *
        v q (en.symm p₂.1 t, en.symm p₂.2 t) *
        w q (en.symm p₃.1 t, en.symm p₃.2 t) :=
    (Fintype.prod_sum (fun (t : Fin k) (q : Fin r) =>
      u q (en.symm p₁.1 t, en.symm p₁.2 t) *
      v q (en.symm p₂.1 t, en.symm p₂.2 t) *
      w q (en.symm p₃.1 t, en.symm p₃.2 t))).symm
  rw [hps]
  have hprod : (∏ t : Fin k, ∑ q : Fin r,
        u q (en.symm p₁.1 t, en.symm p₁.2 t) *
        v q (en.symm p₂.1 t, en.symm p₂.2 t) *
        w q (en.symm p₃.1 t, en.symm p₃.2 t)) =
      ∏ t : Fin k, (if en.symm p₁.1 t = en.symm p₃.2 t ∧
          en.symm p₁.2 t = en.symm p₂.1 t ∧ en.symm p₂.2 t = en.symm p₃.1 t then (1 : K) else 0) :=
    Finset.prod_congr rfl fun t _ => hcoord _ _ _
  rw [hprod]
  by_cases hcond : p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1
  · rcases hcond with ⟨h1, h2, h3⟩
    rw [if_pos ⟨h1, h2, h3⟩]
    refine Finset.prod_eq_one fun t _ => ?_
    rw [h1, h2, h3]; simp
  · rw [if_neg hcond]
    have hex : ∃ t : Fin k, ¬ (en.symm p₁.1 t = en.symm p₃.2 t ∧
        en.symm p₁.2 t = en.symm p₂.1 t ∧ en.symm p₂.2 t = en.symm p₃.1 t) := by
      by_contra hall
      push Not at hall
      apply hcond
      refine ⟨en.symm.injective (funext fun t => (hall t).1),
              en.symm.injective (funext fun t => (hall t).2.1),
              en.symm.injective (funext fun t => (hall t).2.2)⟩
    obtain ⟨t₀, ht₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ t₀) (if_neg ht₀)

/-- Restrict scalars from a finite field extension `AdjoinRoot p` (degree `d = p.natDegree ≥ 1`)
down to `F`, multiplying the tensor rank by at most `d^3`. -/
private lemma rank_descent_adjoinRoot {F : Type u} [Field F] {p : Polynomial F}
    (hp : Irreducible p) {m R : ℕ}
    (u v w : Fin R → Fin m × Fin m → AdjoinRoot p)
    (hcoord : ∀ p₁ p₂ p₃ : Fin m × Fin m,
      ∑ q : Fin R, u q p₁ * v q p₂ * w q p₃ =
        if p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1 then 1 else 0) :
    MME.tensorRank (MME.MMTensor F m m m) ≤ p.natDegree ^ 3 * R := by
  have : Fact (Irreducible p) := ⟨hp⟩
  have hp_ne : p ≠ 0 := hp.ne_zero
  set pb := AdjoinRoot.powerBasis hp_ne
  set d : ℕ := p.natDegree
  have hd_pos : 0 < d := Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hp)
  have hpb_dim : pb.dim = d := AdjoinRoot.powerBasis_dim hp_ne
  let b : Module.Basis (Fin d) F (AdjoinRoot p) := pb.basis.reindex (finCongr hpb_dim)
  have hb0 : b ⟨0, hd_pos⟩ = 1 := by
    simp [b, pb]
  let π : AdjoinRoot p →ₗ[F] F := b.coord ⟨0, hd_pos⟩
  have hπ1 : π 1 = 1 := by
    rw [← hb0]; simp [π]
  let idxEquiv : (Fin d × Fin d × Fin d) × Fin R ≃ Fin (d ^ 3 * R) :=
    Fintype.equivFinOfCardEq (by simp [pow_three, mul_assoc])
  let uF : Fin (d ^ 3 * R) → Fin m × Fin m → F := fun idx x =>
    let t := idxEquiv.symm idx
    π (b t.1.1 * b t.1.2.1 * b t.1.2.2) * b.repr (u t.2 x) t.1.1
  let vF : Fin (d ^ 3 * R) → Fin m × Fin m → F := fun idx x =>
    let t := idxEquiv.symm idx
    b.repr (v t.2 x) t.1.2.1
  let wF : Fin (d ^ 3 * R) → Fin m × Fin m → F := fun idx x =>
    let t := idxEquiv.symm idx
    b.repr (w t.2 x) t.1.2.2
  refine decomp_of_coord uF vF wF fun p₁ p₂ p₃ => ?_
  rw [← Equiv.sum_comp idxEquiv]
  simp only [uF, vF, wF, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type_right]
  have hterm : ∀ q : Fin R,
      (∑ t : Fin d × Fin d × Fin d,
        π (b t.1 * b t.2.1 * b t.2.2) * b.repr (u q p₁) t.1 *
          b.repr (v q p₂) t.2.1 * b.repr (w q p₃) t.2.2) =
      π (u q p₁ * v q p₂ * w q p₃) := by
    intro q
    have hu : u q p₁ = ∑ α : Fin d, b.repr (u q p₁) α • b α := (b.sum_repr _).symm
    have hv : v q p₂ = ∑ β : Fin d, b.repr (v q p₂) β • b β := (b.sum_repr _).symm
    have hw : w q p₃ = ∑ γ : Fin d, b.repr (w q p₃) γ • b γ := (b.sum_repr _).symm
    have hprod : u q p₁ * v q p₂ * w q p₃ =
        ∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d,
          (b.repr (u q p₁) α * b.repr (v q p₂) β * b.repr (w q p₃) γ) •
            (b α * b β * b γ) := by
      conv_lhs => rw [hu, hv, hw]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      have h1 : (b.repr (u q p₁) α • b α * ∑ β : Fin d, b.repr (v q p₂) β • b β) =
          ∑ β : Fin d, b.repr (u q p₁) α • b α * (b.repr (v q p₂) β • b β) :=
        Finset.mul_sum ..
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      congr 1; ring
    rw [hprod, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_smul, smul_eq_mul]
    ring
  simp_rw [hterm, ← map_sum, hcoord p₁ p₂ p₃]
  split_ifs
  · exact hπ1
  · exact map_zero π

/-- Specialize a rank-`r` coordinate decomposition over `RatFunc F` to some finite extension
`AdjoinRoot p` with `Irreducible p`. -/
private lemma specialize_ratFunc_to_adjoinRoot {F : Type u} [Field F] {n r : ℕ}
    (f : Fin r → ∀ s : Fin 3, MME.MMSpace (RatFunc F) n n n s)
    (hf : MME.MMTensor (RatFunc F) n n n = ∑ q : Fin r, tprod (RatFunc F) (f q)) :
    ∃ (p : Polynomial F), Irreducible p ∧
      ∃ u v w : Fin r → Fin n × Fin n → AdjoinRoot p,
        ∀ p₁ p₂ p₃ : Fin n × Fin n,
          ∑ q : Fin r, u q p₁ * v q p₂ * w q p₃ =
            if p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1 then 1 else 0 := by
  have hsurj : ∀ (q : Fin r) (s : Fin 3) (x : Fin n × Fin n),
      ∃ (num den : Polynomial F), den ≠ 0 ∧
        unMMVec (f q) s x * algebraMap (Polynomial F) (RatFunc F) den =
          algebraMap (Polynomial F) (RatFunc F) num := by
    intro q s x
    obtain ⟨⟨num, den⟩, hden⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial F)) (unMMVec (f q) s x)
    exact ⟨num, den.1, mem_nonZeroDivisors_iff_ne_zero.mp den.2, hden⟩
  choose num den hden_ne hden_eq using hsurj
  -- Common denominator `D` = product of all finitely many denominators.
  let D : Polynomial F :=
    ∏ q : Fin r, ∏ s : Fin 3, ∏ x : Fin n × Fin n, den q s x
  have hD_ne : D ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun q _ =>
      Finset.prod_ne_zero_iff.mpr fun s _ =>
        Finset.prod_ne_zero_iff.mpr fun x _ => hden_ne q s x
  have hdvd : ∀ (q : Fin r) (s : Fin 3) (x : Fin n × Fin n), den q s x ∣ D := by
    intro q s x
    have h1 : den q s x ∣ ∏ x' : Fin n × Fin n, den q s x' :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
    have h2 : (∏ x' : Fin n × Fin n, den q s x') ∣ ∏ s' : Fin 3, ∏ x' : Fin n × Fin n, den q s' x' :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ s)
    have h3 : (∏ s' : Fin 3, ∏ x' : Fin n × Fin n, den q s' x') ∣ D :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ q)
    exact h1.trans (h2.trans h3)
  choose rem hrem using hdvd
  -- Cleared numerators `a q s x = num q s x * rem q s x`, satisfying `unMMVec (f q) s x * D = a q s x`.
  let a : Fin r → Fin 3 → Fin n × Fin n → Polynomial F := fun q s x => num q s x * rem q s x
  have ha_eq : ∀ q s x,
      unMMVec (f q) s x * algebraMap (Polynomial F) (RatFunc F) D =
        algebraMap (Polynomial F) (RatFunc F) (a q s x) := by
    intro q s x
    rw [hrem q s x, map_mul, ← mul_assoc, hden_eq q s x, ← map_mul]
  -- Pick an irreducible factor `p` of `X * D + 1`, so `p ∤ D`.
  let g : Polynomial F := Polynomial.X * D + 1
  have hg_deg : g.natDegree = D.natDegree + 1 := by
    have hXD : (Polynomial.X * D).natDegree = D.natDegree + 1 := by
      rw [Polynomial.natDegree_X_mul hD_ne]
    have hlt : (1 : Polynomial F).natDegree < (Polynomial.X * D).natDegree := by
      rw [Polynomial.natDegree_one, hXD]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hXD]
  have hg_not_unit : ¬ IsUnit g := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hg_not_unit (by
    intro hg0; rw [hg0, Polynomial.natDegree_zero] at hg_deg; omega)
  have hp_ndvd_D : ¬ p ∣ D := by
    intro hpd
    have h1 : p ∣ Polynomial.X * D := dvd_mul_of_dvd_right hpd Polynomial.X
    have h2 : p ∣ g - Polynomial.X * D := dvd_sub hp_dvd h1
    have h3 : g - Polynomial.X * D = 1 := by simp [g]
    rw [h3] at h2
    exact hp_irr.not_isUnit (isUnit_of_dvd_one h2)
  -- Polynomial coordinate identity in `Polynomial F`.
  have hpoly_id : ∀ p₁ p₂ p₃ : Fin n × Fin n,
      ∑ q : Fin r, a q 0 p₁ * a q 1 p₂ * a q 2 p₃ =
        if p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1 then D ^ 3 else 0 := by
    intro p₁ p₂ p₃
    apply IsFractionRing.injective (Polynomial F) (RatFunc F)
    rw [map_sum]
    have hterm : ∀ q : Fin r,
        algebraMap (Polynomial F) (RatFunc F) (a q 0 p₁ * a q 1 p₂ * a q 2 p₃) =
          (f q 0 p₁ * f q 1 p₂ * f q 2 p₃) *
            (algebraMap (Polynomial F) (RatFunc F) D) ^ 3 := by
      intro q
      have h0 : algebraMap (Polynomial F) (RatFunc F) (a q 0 p₁) =
          f q 0 p₁ * algebraMap (Polynomial F) (RatFunc F) D := (ha_eq q 0 p₁).symm
      have h1 : algebraMap (Polynomial F) (RatFunc F) (a q 1 p₂) =
          f q 1 p₂ * algebraMap (Polynomial F) (RatFunc F) D := (ha_eq q 1 p₂).symm
      have h2 : algebraMap (Polynomial F) (RatFunc F) (a q 2 p₃) =
          f q 2 p₃ * algebraMap (Polynomial F) (RatFunc F) D := (ha_eq q 2 p₃).symm
      rw [map_mul, map_mul, h0, h1, h2]
      ring
    simp_rw [hterm, ← Finset.sum_mul, coord_of_decomp f hf p₁ p₂ p₃]
    split_ifs <;> simp
  have : Fact (Irreducible p) := ⟨hp_irr⟩
  have hD_mk_ne : AdjoinRoot.mk p D ≠ 0 := by
    intro h0
    exact hp_ndvd_D (AdjoinRoot.mk_eq_zero.mp h0)
  refine ⟨p, hp_irr,
    fun q x => AdjoinRoot.mk p (a q 0 x) / AdjoinRoot.mk p D,
    fun q x => AdjoinRoot.mk p (a q 1 x) / AdjoinRoot.mk p D,
    fun q x => AdjoinRoot.mk p (a q 2 x) / AdjoinRoot.mk p D, ?_⟩
  intro p₁ p₂ p₃
  have hsum :
      (∑ q : Fin r,
        (AdjoinRoot.mk p (a q 0 p₁) / AdjoinRoot.mk p D) *
        (AdjoinRoot.mk p (a q 1 p₂) / AdjoinRoot.mk p D) *
        (AdjoinRoot.mk p (a q 2 p₃) / AdjoinRoot.mk p D)) =
      AdjoinRoot.mk p (∑ q : Fin r, a q 0 p₁ * a q 1 p₂ * a q 2 p₃) /
        (AdjoinRoot.mk p D) ^ 3 := by
    rw [map_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← div_eq_mul_inv]
    have hnum : AdjoinRoot.mk p (a q 0 p₁ * a q 1 p₂ * a q 2 p₃) =
        AdjoinRoot.mk p (a q 0 p₁) * AdjoinRoot.mk p (a q 1 p₂) * AdjoinRoot.mk p (a q 2 p₃) := by
      rw [map_mul, map_mul]
    rw [hnum]
    field_simp [hD_mk_ne]
  rw [hsum, hpoly_id p₁ p₂ p₃]
  split_ifs
  · rw [map_pow, div_self (pow_ne_zero 3 hD_mk_ne)]
  · rw [map_zero, zero_div]

private lemma one_le_tensorRank_MMTensor {K : Type u} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ MME.tensorRank (MME.MMTensor K n n n) := by
  by_contra h
  have h0 : MME.tensorRank (MME.MMTensor K n n n) = 0 := by omega
  have hne : { r | ∃ f : Fin r → ∀ s : Fin 3, MME.MMSpace K n n n s,
      MME.MMTensor K n n n = ∑ j, tprod K (f j) }.Nonempty := by
    let e : Fin (n * n * n) ≃ (Fin n × Fin n) × Fin n :=
      finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))
    let G : (Fin n × Fin n) × Fin n → ∀ s : Fin 3, MME.MMSpace K n n n s := fun idx =>
      mkMMVec (Pi.single (idx.1.1, idx.1.2) 1) (Pi.single (idx.1.2, idx.2) 1)
        (Pi.single (idx.2, idx.1.1) 1)
    refine ⟨n * n * n, fun idx => G (e idx), ?_⟩
    rw [Equiv.sum_comp e (fun p => tprod K (G p)), MME.MMTensor,
      ← Finset.sum_product', ← Finset.sum_product', Finset.univ_product_univ,
      Finset.univ_product_univ]
    rfl
  have hmem : ∃ f : Fin (MME.tensorRank (MME.MMTensor K n n n)) → ∀ s : Fin 3, MME.MMSpace K n n n s,
      MME.MMTensor K n n n = ∑ j, tprod K (f j) := Nat.sInf_mem hne
  rw [h0] at hmem
  obtain ⟨f, hf⟩ := hmem
  let z0 : Fin n := ⟨0, hn⟩
  have hc := coord_of_decomp f hf (z0, z0) (z0, z0) (z0, z0)
  simp only [Fin.sum_univ_zero, and_self, ↓reduceIte] at hc
  exact zero_ne_one hc

private lemma matMulExp_le_log_rank_ratFunc {F : Type u} [Field F] {n : ℕ} (hn : 1 < n) :
    MME.matMulExp F ≤
      Real.log (MME.tensorRank (MME.MMTensor (RatFunc F) n n n) : ℝ) / Real.log (n : ℝ) := by
  set r := MME.tensorRank (MME.MMTensor (RatFunc F) n n n)
  have hne : { m | ∃ f : Fin m → ∀ s : Fin 3, MME.MMSpace (RatFunc F) n n n s,
      MME.MMTensor (RatFunc F) n n n = ∑ j, tprod (RatFunc F) (f j) }.Nonempty := by
    let e : Fin (n * n * n) ≃ (Fin n × Fin n) × Fin n :=
      finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))
    let G : (Fin n × Fin n) × Fin n → ∀ s : Fin 3, MME.MMSpace (RatFunc F) n n n s := fun idx =>
      mkMMVec (Pi.single (idx.1.1, idx.1.2) 1) (Pi.single (idx.1.2, idx.2) 1)
        (Pi.single (idx.2, idx.1.1) 1)
    refine ⟨n * n * n, fun idx => G (e idx), ?_⟩
    rw [Equiv.sum_comp e (fun p => tprod (RatFunc F) (G p)), MME.MMTensor,
      ← Finset.sum_product', ← Finset.sum_product', Finset.univ_product_univ,
      Finset.univ_product_univ]
    rfl
  obtain ⟨f, hf⟩ := Nat.sInf_mem hne
  obtain ⟨p, hp_irr, u, v, w, hcoord⟩ := specialize_ratFunc_to_adjoinRoot f hf
  have : Fact (Irreducible p) := ⟨hp_irr⟩
  set d := p.natDegree
  have hd_pos : 1 ≤ d :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hp_irr)
  have hr_ge1 : 1 ≤ r := one_le_tensorRank_MMTensor (K := RatFunc F) (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hbnd : BddBelow (Set.range (fun m : ℕ =>
      if 1 < m then Real.log (MME.tensorRank (MME.MMTensor F m m m) : ℝ) / Real.log (m : ℝ) else 3)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only
    split_ifs with hm
    · exact div_nonneg
        (Real.log_nonneg (by exact_mod_cast one_le_tensorRank_MMTensor (K := F) (by omega)))
        (le_of_lt (Real.log_pos (by exact_mod_cast hm)))
    · norm_num
  -- For every `k ≥ 1`, `MME.matMulExp F ≤ log (d^3) / (k * log n) + log r / log n`.
  have hforall : ∀ k : ℕ, 1 ≤ k →
      MME.matMulExp F ≤ Real.log ((d ^ 3 : ℕ) : ℝ) / ((k : ℝ) * Real.log (n : ℝ)) +
        Real.log (r : ℝ) / Real.log (n : ℝ) := by
    intro k hk
    obtain ⟨uk, vk, wk, hck⟩ := coord_kronPow u v w hcoord k
    have hrank_k : MME.tensorRank (MME.MMTensor F (n ^ k) (n ^ k) (n ^ k)) ≤ d ^ 3 * r ^ k :=
      rank_descent_adjoinRoot hp_irr uk vk wk hck
    have hnk_gt1 : 1 < n ^ k := one_lt_pow₀ hn (by omega)
    have h1 := ciInf_le hbnd (n ^ k)
    have hexp_k : MME.matMulExp F ≤
        Real.log (MME.tensorRank (MME.MMTensor F (n ^ k) (n ^ k) (n ^ k)) : ℝ) /
          Real.log ((n ^ k : ℕ) : ℝ) := by
      simpa [MME.matMulExp, hnk_gt1] using h1
    have hrank_pos : (0 : ℝ) < (MME.tensorRank (MME.MMTensor F (n ^ k) (n ^ k) (n ^ k)) : ℝ) := by
      exact_mod_cast (by
        have := one_le_tensorRank_MMTensor (K := F) (n := n ^ k) (by omega)
        omega : 0 < MME.tensorRank (MME.MMTensor F (n ^ k) (n ^ k) (n ^ k)))
    have hd3_pos : (0 : ℝ) < ((d ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast (pow_pos (by omega : 0 < d) 3)
    have hrk_pos : (0 : ℝ) < ((r ^ k : ℕ) : ℝ) := by
      exact_mod_cast (pow_pos (by omega : 0 < r) k)
    have hlog_num : Real.log (MME.tensorRank (MME.MMTensor F (n ^ k) (n ^ k) (n ^ k)) : ℝ) ≤
        Real.log ((d ^ 3 : ℕ) : ℝ) + (k : ℝ) * Real.log (r : ℝ) := by
      calc Real.log (MME.tensorRank (MME.MMTensor F (n ^ k) (n ^ k) (n ^ k)) : ℝ)
          ≤ Real.log ((d ^ 3 * r ^ k : ℕ) : ℝ) :=
            Real.log_le_log hrank_pos (by exact_mod_cast hrank_k)
        _ = Real.log (((d ^ 3 : ℕ) : ℝ) * ((r ^ k : ℕ) : ℝ)) := by push_cast; rfl
        _ = Real.log ((d ^ 3 : ℕ) : ℝ) + Real.log ((r ^ k : ℕ) : ℝ) :=
            Real.log_mul (ne_of_gt hd3_pos) (ne_of_gt hrk_pos)
        _ = Real.log ((d ^ 3 : ℕ) : ℝ) + (k : ℝ) * Real.log (r : ℝ) := by
            congr 1; rw [Nat.cast_pow, Real.log_pow]
    have hlog_den : Real.log ((n ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (n : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hden_pos : 0 < (k : ℝ) * Real.log (n : ℝ) := mul_pos hk_pos hlogn_pos
    calc MME.matMulExp F
        ≤ Real.log (MME.tensorRank (MME.MMTensor F (n ^ k) (n ^ k) (n ^ k)) : ℝ) /
            ((k : ℝ) * Real.log (n : ℝ)) := by rwa [hlog_den] at hexp_k
      _ ≤ (Real.log ((d ^ 3 : ℕ) : ℝ) + (k : ℝ) * Real.log (r : ℝ)) /
            ((k : ℝ) * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right hlog_num (le_of_lt hden_pos)
      _ = Real.log ((d ^ 3 : ℕ) : ℝ) / ((k : ℝ) * Real.log (n : ℝ)) +
            Real.log (r : ℝ) / Real.log (n : ℝ) := by
          field_simp [ne_of_gt hk_pos, ne_of_gt hlogn_pos]
  by_contra hlt
  push Not at hlt
  set δ : ℝ := MME.matMulExp F - Real.log (r : ℝ) / Real.log (n : ℝ)
  have hδ_pos : 0 < δ := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (Real.log ((d ^ 3 : ℕ) : ℝ) / (δ * Real.log (n : ℝ))))
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
    have : (1 : ℕ) < k := by exact_mod_cast this
    omega
  have hstep := hforall k hk1
  have hk_gt : Real.log ((d ^ 3 : ℕ) : ℝ) / (δ * Real.log (n : ℝ)) < (k : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsmall : Real.log ((d ^ 3 : ℕ) : ℝ) / ((k : ℝ) * Real.log (n : ℝ)) < δ := by
    rw [div_lt_iff₀ (mul_pos hk_pos hlogn_pos)]
    have h1 := (div_lt_iff₀ (mul_pos hδ_pos hlogn_pos)).mp hk_gt
    linarith
  linarith

end SimpleOmega94.RatFuncDescent

theorem solution (F : Type u) [Field F] :
    MME.matMulExp F ≤ MME.matMulExp (RatFunc F) := by
  unfold MME.matMulExp
  apply le_ciInf
  intro n
  split_ifs with hn
  · exact SimpleOmega94.RatFuncDescent.matMulExp_le_log_rank_ratFunc hn
  · -- `MME.matMulExp F ≤ 3` directly from the `n = 0` term of `iInf`
    have hbnd : BddBelow (Set.range (fun m : ℕ =>
        if 1 < m then Real.log (MME.tensorRank (MME.MMTensor F m m m) : ℝ) / Real.log (m : ℝ) else 3)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨m, rfl⟩
      dsimp only
      split_ifs with hm
      · exact div_nonneg
          (Real.log_nonneg (by exact_mod_cast SimpleOmega94.RatFuncDescent.one_le_tensorRank_MMTensor (K := F) (by omega)))
          (le_of_lt (Real.log_pos (by exact_mod_cast hm)))
      · norm_num
    have h0 := ciInf_le hbnd 0
    simpa [MME.matMulExp] using h0
