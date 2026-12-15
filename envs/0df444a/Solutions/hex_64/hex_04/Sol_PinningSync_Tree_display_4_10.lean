-- Prove2me | solution 1 for PinningSync.Tree.display_4_10
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:52:49.909359+00:00
-- url     : https://prove2.me/submissions/0bf46139-ad45-489a-acff-e377ae1e2f89

import Mathlib
import Definitions.hex_ba.hex_89.Def_PinningSync_Tree_Setting

open Matrix Kronecker Filter Topology

open scoped Matrix.Norms.L2Operator MatrixOrder in
theorem prod_psd {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) (h : Commute A B) : (A * B).PosSemidef := by
  have := Commute.mul_nonneg (a := A) (b := B) hA.nonneg hB.nonneg h
  exact this.posSemidef

theorem qt {n : Type*} [Fintype n] (M : Matrix n n ℝ) (v : n → ℝ) :
    v ⬝ᵥ (Mᵀ *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := by
  rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]

theorem keyK {n : ℕ} (K Γ : Matrix (Fin n) (Fin n) ℝ) (hΓ : Γ.PosDef) (hKΓ : K * Γ = Γ * K) (θ : ℝ)
    (hθ : PinningSync.Strong.IsLamMax ((1 / 2 : ℝ) • (K + Kᵀ)) θ) (v : Fin n → ℝ) :
    v ⬝ᵥ ((K * Γ) *ᵥ v) ≤ θ * (v ⬝ᵥ (Γ *ᵥ v)) := by
  have hΓs : Γᵀ = Γ := hΓ.isHermitian.eq
  set Ks : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (K + Kᵀ) with hKs
  set C : Matrix (Fin n) (Fin n) ℝ := θ • (1 : Matrix (Fin n) (Fin n) ℝ) - Ks with hC
  have hKtΓ : Γ * Kᵀ = Kᵀ * Γ := by
    have := congrArg Matrix.transpose hKΓ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hΓs] at this
    exact this
  have hCs : Cᵀ = C := by
    simp [hC, hKs, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add, add_comm]
  have hCpsd : C.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hCs) fun x => ?_
    have h1 := hθ.1 x
    simp only [hC, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, star_trivial, smul_eq_mul] at *
    linarith
  have hcomm : Commute Γ C := by
    show Γ * C = C * Γ
    simp only [hC, hKs, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_add, Matrix.add_mul, hKΓ, hKtΓ]
  have hp := (prod_psd Γ C hΓ.posSemidef hCpsd hcomm).dotProduct_mulVec_nonneg v
  simp only [star_trivial] at hp
  have e1 : v ⬝ᵥ ((Γ * C) *ᵥ v) = θ * (v ⬝ᵥ (Γ *ᵥ v)) - v ⬝ᵥ ((Γ * Ks) *ᵥ v) := by
    simp only [hC, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  have e2 : v ⬝ᵥ ((Γ * Ks) *ᵥ v) = v ⬝ᵥ ((K * Γ) *ᵥ v) := by
    have h3 : v ⬝ᵥ ((Γ * Kᵀ) *ᵥ v) = v ⬝ᵥ ((K * Γ) *ᵥ v) := by
      rw [← qt (Γ * Kᵀ) v, Matrix.transpose_mul, Matrix.transpose_transpose, hΓs]
    simp only [hKs, Matrix.mul_smul, Matrix.mul_add, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
      dotProduct_add, smul_eq_mul, h3, ← hKΓ]
    ring
  linarith

theorem kron_form {N n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin N → Fin n → ℝ) :
    (fun p : Fin N × Fin n => u p.1 p.2) ⬝ᵥ ((M ⊗ₖ Γ) *ᵥ fun p : Fin N × Fin n => u p.1 p.2)
      = ∑ i, ∑ j, M i j * (u i ⬝ᵥ (Γ *ᵥ u j)) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem dvec {N n : ℕ} (e : Fin n → ℝ) (c : ℝ) (G : Fin N → ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ) (y : Fin N → Fin n → ℝ) :
    e ⬝ᵥ (c • ∑ j, G j • (Γ *ᵥ y j)) = c * ∑ j, G j * (e ⬝ᵥ (Γ *ᵥ y j)) := by
  simp [dotProduct, Finset.sum_apply, Finset.mul_sum, Finset.sum_comm (γ := Fin N), mul_left_comm]

theorem solution {N n M : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (K Γ : Matrix (Fin n) (Fin n) ℝ) (hA1 : PinningSync.Strong.Assumption1 f K Γ) (hΓ : Γ.PosDef)
    (hKΓ : K * Γ = Γ * K) (θ : ℝ) (hθ : PinningSync.Strong.IsLamMax ((1 / 2 : ℝ) • (K + Kᵀ)) θ) (c : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : PinningSync.Strong.IsCouplingMatrix G) (d : Fin N → ℝ)
    (blk : Fin N → Fin M) (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (Δ : Fin M → ℝ) (hΔ : ∀ j, 0 < Δ j)
    (s : ℝ → Fin n → ℝ) (x : ℝ → Fin N → Fin n → ℝ)
    (hs : PinningSync.Strong.IsIsolatedSolution f s) (hx : PinningSync.Strong.IsControlledSolution f c G Γ d s x) :
    let e : ℝ → Fin N → Fin n → ℝ := fun t i => x t i - s t
    let w : Fin N → ℝ := fun i => Δ (blk i) * π i
    let V : ℝ → ℝ := fun t => ∑ i, w i * (e t i ⬝ᵥ e t i)
    let Gbar : Matrix (Fin N) (Fin N) ℝ := G - diagonal d
    let A : Matrix (Fin N) (Fin N) ℝ := c • Gbar + θ • (1 : Matrix (Fin N) (Fin N) ℝ)
    let Mq : Matrix (Fin N) (Fin N) ℝ := diagonal w * A + Aᵀ * diagonal w
    ∀ t : ℝ, 0 ≤ t → ∃ v : ℝ, HasDerivWithinAt V v (Set.Ici 0) t ∧
      v ≤ (fun p : Fin N × Fin n => e t p.1 p.2) ⬝ᵥ
        ((Mq ⊗ₖ Γ) *ᵥ fun p : Fin N × Fin n => e t p.1 p.2) := by
  intro e w V Gbar A Mq t ht
  have hrow : ∀ i, ∑ j, G i j = 0 := hG.2
  have hΓs : Γᵀ = Γ := hΓ.isHermitian.eq
  set xd : Fin N → Fin n → ℝ := fun i => f (x t i) t + c • ∑ j, G i j • (Γ *ᵥ x t j)
    - (c * d i) • (Γ *ᵥ (x t i - s t)) with hxd
  have hei : ∀ i, HasDerivWithinAt (fun τ => e τ i) (xd i - f (s t) t) (Set.Ici 0) t :=
    fun i => (hx i t ht).sub (hs t ht)
  have hVi : ∀ i, HasDerivWithinAt (fun τ => e τ i ⬝ᵥ e τ i) (2 * (e t i ⬝ᵥ (xd i - f (s t) t))) (Set.Ici 0) t := by
    intro i
    have h1 : ∀ a ∈ Finset.univ, HasDerivWithinAt (fun τ => e τ i a * e τ i a)
        ((xd i - f (s t) t) a * e t i a + e t i a * (xd i - f (s t) t) a) (Set.Ici 0) t :=
      fun a _ => ((hasDerivWithinAt_pi.mp (hei i)) a).mul ((hasDerivWithinAt_pi.mp (hei i)) a)
    refine (HasDerivWithinAt.fun_sum h1).congr_deriv ?_
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by simp only [Pi.sub_apply]; ring
  have hV : HasDerivWithinAt V (∑ i, w i * (2 * (e t i ⬝ᵥ (xd i - f (s t) t)))) (Set.Ici 0) t := by
    have := HasDerivWithinAt.fun_sum (fun i (_ : i ∈ Finset.univ) => (hVi i).const_mul (w i))
    exact this
  refine ⟨_, hV, ?_⟩
  rw [kron_form]
  set q : Fin N → Fin N → ℝ := fun i j => e t i ⬝ᵥ (Γ *ᵥ e t j) with hq
  have hqsym : ∀ i j, q i j = q j i := by
    intro i j
    simp only [hq]
    rw [dotProduct_mulVec, ← mulVec_transpose, hΓs, dotProduct_comm]
  have hxe : ∀ j, x t j = e t j + s t := fun j => by simp [e]
  have hw : ∀ i, 0 < w i := fun i => by
    simp only [w]; exact mul_pos (hΔ _) (hπ i)
  have hi : ∀ i, e t i ⬝ᵥ (xd i - f (s t) t) ≤ θ * q i i + c * (∑ j, G i j * q i j - d i * q i i) := by
    intro i
    have h1 : e t i ⬝ᵥ (f (x t i) t - f (s t) t) ≤ θ * q i i := by
      have := hA1 t ht (x t i) (s t)
      have h2 := keyK K Γ hΓ hKΓ θ hθ (x t i - s t)
      exact this.trans h2
    have h3 : e t i ⬝ᵥ (c • ∑ j, G i j • (Γ *ᵥ x t j)) = c * ∑ j, G i j * q i j := by
      rw [dvec]
      congr 1
      have : ∀ j, e t i ⬝ᵥ (Γ *ᵥ x t j) = q i j + e t i ⬝ᵥ (Γ *ᵥ s t) := by
        intro j
        rw [hxe j, mulVec_add, dotProduct_add]
      simp_rw [this, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hrow i]
      ring
    have h4 : e t i ⬝ᵥ ((c * d i) • (Γ *ᵥ (x t i - s t))) = c * d i * q i i := by
      rw [dotProduct_smul]; rfl
    have : xd i - f (s t) t = (f (x t i) t - f (s t) t) + c • ∑ j, G i j • (Γ *ᵥ x t j)
        - (c * d i) • (Γ *ᵥ (x t i - s t)) := by
      simp only [hxd]; abel
    rw [this, dotProduct_sub, dotProduct_add, h3, h4]
    nlinarith
  have hMq : ∀ i j, Mq i j = w i * A i j + A j i * w j := by
    intro i j
    simp [Mq, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
  have hA : ∀ i j, A i j = c * (G i j - if i = j then d i else 0) + if i = j then θ else 0 := by
    intro i j
    simp [A, Gbar, Matrix.diagonal_apply, Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
  have hS1 : ∀ i, ∑ j, w i * A i j * q i j = w i * (c * (∑ j, G i j * q i j - d i * q i i) + θ * q i i) := by
    intro i
    have : ∀ j, w i * A i j * q i j = w i * (c * (G i j * q i j) - (if i = j then c * (d i * q i j) else 0)
        + (if i = j then θ * q i j else 0)) := by
      intro j
      rw [hA]
      split_ifs <;> ring
    simp_rw [this]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have hS2 : ∑ i, ∑ j, A j i * w j * q i j = ∑ i, ∑ j, w i * A i j * q i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hqsym j i]; ring
  have hR : ∑ i, ∑ j, Mq i j * q i j = ∑ i, 2 * (w i * (c * (∑ j, G i j * q i j - d i * q i i) + θ * q i i)) := by
    simp_rw [hMq, add_mul, Finset.sum_add_distrib]
    rw [hS2]
    simp_rw [hS1]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hR]
  refine Finset.sum_le_sum fun i _ => ?_
  have := mul_le_mul_of_nonneg_left (hi i) (hw i).le
  nlinarith
