-- Prove2me | solution 1 for QKPSDP.lemma_4_10_eq50
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T15:31:45.000994+00:00
-- url     : https://prove2.me/submissions/8303be0a-bf2b-4c03-9710-7f2c50aad1ce

import Mathlib
import Definitions.hex_b6.hex_8b.Def_QKPSDP_Assumption1
import Definitions.hex_79.hex_c1.Def_QKPSDP_K
import Definitions.hex_a8.hex_ca.Def_QKPSDP_IsRegular
import Definitions.hex_03.hex_d5.Def_QKPSDP_KKT1

open Matrix

theorem qkpsdp_sylvester {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    A.rank + B.rank ≤ n + (A * B).rank := by
  set f := A.mulVecLin
  set p := LinearMap.range B.mulVecLin
  have hAB : (A * B).rank = Module.finrank ℝ (LinearMap.range (f.domRestrict p)) := by
    rw [Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_domRestrict]
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict p)
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  have hker : Module.finrank ℝ (LinearMap.ker (f.domRestrict p)) ≤
      Module.finrank ℝ (LinearMap.ker f) := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.codRestrict (LinearMap.ker f)
        (p.subtype ∘ₗ (LinearMap.ker (f.domRestrict p)).subtype) ?_) ?_
    · intro x
      rw [LinearMap.mem_ker]
      exact LinearMap.mem_ker.mp x.2
    · intro x y hxy
      apply Subtype.ext; apply Subtype.ext
      simpa using congrArg Subtype.val hxy
  have hB : B.rank = Module.finrank ℝ p := rfl
  have hA : A.rank = Module.finrank ℝ (LinearMap.range f) := rfl
  simp only [Module.finrank_fin_fun] at h2
  omega

theorem solution {n r : ℕ} [NeZero r] (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.IsSymm)
    (a : Fin n → ℝ) (τ : ℝ) (ha : QKPSDP.Assumption1 a τ) (hr : 3 ≤ r)
    (R : Matrix (Fin n) (Fin r) ℝ) (hR : R ∈ QKPSDP.K a τ) (hreg : QKPSDP.IsRegular a τ R)
    (μ : Fin n → ℝ) (lam : ℝ) (h32 : QKPSDP.KKT1 C a τ R μ lam) :
    (-C - diagonal μ - lam • vecMulVec a a).rank + R.rank ≤ n + 1 := by
  have hAR : (-C - diagonal μ - lam • vecMulVec a a) * R =
      vecMulVec ((-(1 / 2) : ℝ) • (μ + (lam * τ) • a)) (QKPSDP.e1 r) := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul]
    ext i j
    have := congrFun (congrFun h32 i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      vecMulVec_apply, Matrix.zero_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this ⊢
    linarith
  have h1 : ((-C - diagonal μ - lam • vecMulVec a a) * R).rank ≤ 1 := by
    rw [hAR]; exact rank_vecMulVec_le _ _
  have := qkpsdp_sylvester (-C - diagonal μ - lam • vecMulVec a a) R
  omega
