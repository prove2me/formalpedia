-- Prove2me | solution 1 for KDistinctLB.proposition_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T12:50:42.531595+00:00
-- url     : https://prove2.me/submissions/f2460d78-a0db-483d-8b41-0c569e624de5

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel

open Finset

namespace KDistinctLB

variable {n q : ℕ} [NeZero q] {W R : Type*} [Fintype W] [DecidableEq W] [Fintype R]

omit [NeZero q] in
lemma kd_zeta_zero : zeta q 0 = 1 := by
  simp [zeta, SelectiveDPT.rootPow]

lemma kd_zeta_add (a b : ZMod q) : zeta q (a + b) = zeta q a * zeta q b := by
  simp only [zeta, SelectiveDPT.rootPow]
  rw [← Complex.exp_add]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hdecomp : (a.val + b.val : ℕ) = (a + b).val + q * ((a.val + b.val) / q) := by
    rw [ZMod.val_add]; exact (Nat.mod_add_div _ _).symm
  have hc : ((a.val : ℂ) + (b.val : ℂ)) = ((a + b).val : ℂ) + (q : ℂ) * (((a.val + b.val) / q : ℕ) : ℂ) := by
    exact_mod_cast hdecomp
  have : 2 * ↑Real.pi * Complex.I * ↑a.val / ↑q + 2 * ↑Real.pi * Complex.I * ↑b.val / ↑q =
      2 * ↑Real.pi * Complex.I * ↑(a + b).val / ↑q +
        (((a.val + b.val) / q : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    field_simp
    linear_combination hc
  rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma kd_fourier_mul (σ : Inp n q) (i : Fin n) (c : ZMod q) (x : Inp n q) :
    zeta q (c * x i) * (fourier σ) x = (fourier (σ + Pi.single i c)) x := by
  simp only [fourier]
  rw [mul_left_comm, ← kd_zeta_add]
  congr 2
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [NeZero q] in
lemma kd_supp_add (σ : Inp n q) (i : Fin n) (c : ZMod q) :
    (supp (σ + Pi.single i c)).card ≤ (supp σ).card + 1 := by
  have hsub : supp (σ + Pi.single i c) ⊆ insert i (supp σ) := by
    intro j hj
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [Finset.mem_insert]
    by_cases hji : j = i
    · exact Or.inl hji
    · right
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [Pi.single_apply, hji] using hj
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

lemma kd_Xle_mono {s t : ℕ} (h : s ≤ t) : Xle n q s ≤ Xle n q t := by
  apply Submodule.span_mono
  rintro v ⟨σ, hσ, rfl⟩
  exact ⟨σ, le_trans hσ h, rfl⟩

/-- Multiplication by `ω^{c x_i}` maps `X_{≤t}` into `X_{≤t+1}`. -/
lemma kd_oracle_step (t : ℕ) (i : Fin n) (c : ZMod q) (v : EuclideanSpace ℂ (Inp n q))
    (hv : v ∈ Xle n q t) :
    (WithLp.toLp 2 fun x => zeta q (c * x i) * v x : EuclideanSpace ℂ (Inp n q)) ∈
      Xle n q (t + 1) := by
  let L : EuclideanSpace ℂ (Inp n q) →ₗ[ℂ] EuclideanSpace ℂ (Inp n q) :=
    { toFun := fun v => WithLp.toLp 2 fun x => zeta q (c * x i) * v x
      map_add' := fun u w => by ext x; simp [mul_add]
      map_smul' := fun a u => by ext x; simp; ring }
  have hle : Xle n q t ≤ (Xle n q (t + 1)).comap L := by
    apply Submodule.span_le.2
    rintro u ⟨σ, hσ, rfl⟩
    show L (fourier σ) ∈ Xle n q (t + 1)
    have hL : L (fourier σ) = fourier (σ + Pi.single i c) := by
      ext x; exact kd_fourier_mul σ i c x
    rw [hL]
    exact Submodule.subset_span ⟨_, le_trans (kd_supp_add σ i c) (by omega), rfl⟩
  exact hle hv

/-- `I_X ⊗ U` keeps every slice in `H`: the new slice is a linear combination of old slices. -/
lemma kd_onA {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (H : Submodule ℂ (EuclideanSpace ℂ ι)) (U : Matrix α α ℂ) (ψ : EuclideanSpace ℂ (ι × α))
    (hψ : InTensor H ψ) : InTensor H (app (onA U) ψ) := by
  intro a
  have e : (WithLp.toLp 2 fun i => (app (onA U) ψ) (i, a) : EuclideanSpace ℂ ι) =
      ∑ b, U a b • (WithLp.toLp 2 fun i => ψ (i, b) : EuclideanSpace ℂ ι) := by
    ext i
    simp only [app, onA, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    simp [Finset.sum_apply, smul_eq_mul]
  rw [e]
  exact Submodule.sum_mem _ (fun b _ => Submodule.smul_mem _ _ (hψ b))

lemma kd_oracle (t : ℕ) (ψ : EuclideanSpace ℂ (Inp n q × Reg n q W))
    (hψ : InTensor (Xle n q t) ψ) :
    InTensor (Xle n q (t + 1)) (app (combOracleX (n := n) (q := q) (W := W)) ψ) := by
  intro a
  have e : (WithLp.toLp 2 fun x => (app (combOracleX (n := n) (q := q) (W := W)) ψ) (x, a) :
      EuclideanSpace ℂ (Inp n q)) =
      WithLp.toLp 2 fun x => zeta q (a.1.2 * x a.1.1) * (WithLp.toLp 2 fun y => ψ (y, a) :
        EuclideanSpace ℂ (Inp n q)) x := by
    ext x
    simp [app, combOracleX, Matrix.mulVec_diagonal]
  rw [e]
  exact kd_oracle_step t a.1.1 a.1.2 _ (hψ a)

lemma kd_init (A : QueryAlg n q W R) : InTensor (Xle n q 0) A.unifInit := by
  intro a
  have e : (WithLp.toLp 2 fun x => A.unifInit (x, a) : EuclideanSpace ℂ (Inp n q)) =
      A.init a • fourier (0 : Inp n q) := by
    ext x
    simp [QueryAlg.unifInit, fourier, kd_zeta_zero]
    ring
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, ?_, rfl⟩)
  simp [supp]

theorem kd_prop_3_2 (A : QueryAlg n q W R) (t : ℕ) :
    InTensor (Xle n q t) (A.psi t) ∧ InTensor (Xle n q t) (A.psi' t) := by
  have hpsi : ∀ t, InTensor (Xle n q t) (A.psi t) := by
    intro t
    induction t with
    | zero => exact kd_init A
    | succ t ih =>
      exact kd_oracle t _ (kd_onA _ _ _ ih)
  exact ⟨hpsi t, kd_onA _ _ _ (hpsi t)⟩

end KDistinctLB

theorem solution {n q : ℕ} [NeZero q] {W R : Type*} [Fintype W] [DecidableEq W] [Fintype R]
    (A : KDistinctLB.QueryAlg n q W R) (t : ℕ) :
    KDistinctLB.InTensor (KDistinctLB.Xle n q t) (A.psi t) ∧
      KDistinctLB.InTensor (KDistinctLB.Xle n q t) (A.psi' t) :=
  KDistinctLB.kd_prop_3_2 A t
