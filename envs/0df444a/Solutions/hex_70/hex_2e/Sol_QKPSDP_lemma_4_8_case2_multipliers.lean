-- Prove2me | solution 1 for QKPSDP.lemma_4_8_case2_multipliers
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T16:24:20.560499+00:00
-- url     : https://prove2.me/submissions/dfdb98f5-df75-49b8-a9a3-1d63c0a9e7d8

import Mathlib
import Definitions.hex_b6.hex_8b.Def_QKPSDP_Assumption1
import Definitions.hex_ca.hex_4b.Def_QKPSDP_N
import Definitions.hex_03.hex_d5.Def_QKPSDP_KKT1
import Definitions.hex_33.hex_47.Def_QKPSDP_obj29
import Definitions.hex_c9.hex_58.Def_QKPSDP_con29

open Matrix

theorem qkpsdp_case2_sigma {n r : ℕ} [NeZero r] (a : Fin n → ℝ) (τ : ℝ)
    (ha : QKPSDP.Assumption1 a τ) (v : Fin n → ℝ)
    (hN : vecMulVec v (QKPSDP.e1 r) ∈ QKPSDP.N a τ) :
    QKPSDP.sigmaV v * τ = 2 * (a ⬝ᵥ v) - τ := by
  have hcol : ∀ w : Fin n → ℝ, ∀ i, vecMulVec w (QKPSDP.e1 r) i 0 = w i := by
    intro w i; simp [vecMulVec_apply, QKPSDP.e1]
  obtain ⟨hn, hai, -⟩ := ha
  have hτ : 0 < τ := (hai ⟨0, by omega⟩).1.trans (hai ⟨0, by omega⟩).2
  rcases hN with h0 | ⟨w, -, haw, hw⟩
  · have hv : v = 0 := by
      funext i; have := congrFun (congrFun (Set.mem_singleton_iff.mp h0) i) 0
      rw [hcol] at this; simpa using this
    subst hv; simp [QKPSDP.sigmaV]
  · have hv : v = w := by
      funext i; have := congrFun (congrFun hw i) 0; rwa [hcol, hcol] at this
    subst hv
    have hv0 : v ≠ 0 := by rintro rfl; simp at haw; linarith
    simp [QKPSDP.sigmaV, hv0, haw]; ring

theorem solution {n r : ℕ} [NeZero r] (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.IsSymm) (a : Fin n → ℝ) (τ : ℝ) (ha : QKPSDP.Assumption1 a τ) (v : Fin n → ℝ)
    (hv : ∀ i, v i = 0 ∨ v i = 1) (hN : vecMulVec v (QKPSDP.e1 r) ∈ QKPSDP.N a τ) (α : ℝ)
    (h47 : (QKPSDP.obj29 C v - α • QKPSDP.con29 a τ v).PosSemidef) :
    QKPSDP.KKT1 C a τ (vecMulVec v (QKPSDP.e1 r))
        (-(2 : ℝ) • ((C *ᵥ v) * QKPSDP.dvec v) - (α * QKPSDP.sigmaV v * τ) • (a * QKPSDP.dvec v)) α ∧
      (-(2 : ℝ) • C
          - (2 : ℝ) • diagonal (-(2 : ℝ) • ((C *ᵥ v) * QKPSDP.dvec v) - (α * QKPSDP.sigmaV v * τ) • (a * QKPSDP.dvec v))
          - (2 * α) • vecMulVec a a).PosSemidef := by
  have hs := qkpsdp_case2_sigma a τ ha v hN
  have hd : ∀ i, QKPSDP.dvec v i * QKPSDP.dvec v i = 1 := by
    intro i; rcases hv i with h | h <;> simp [QKPSDP.dvec, h] <;> norm_num
  refine ⟨?_, ?_⟩
  · unfold QKPSDP.KKT1
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, mul_vecMulVec, vecMulVec_apply, Pi.sub_apply, Pi.mul_apply,
      Pi.smul_apply]
    have key : -2 * (C *ᵥ v) i - 2 * ((-2 * ((C *ᵥ v) i * QKPSDP.dvec v i)
        - α * QKPSDP.sigmaV v * τ * (a i * QKPSDP.dvec v i)) * v i)
        + (-2 * ((C *ᵥ v) i * QKPSDP.dvec v i) - α * QKPSDP.sigmaV v * τ * (a i * QKPSDP.dvec v i))
        - 2 * α * (a i * (a ⬝ᵥ v)) + α * τ * a i = 0 := by
      have e : -2 * (C *ᵥ v) i - 2 * ((-2 * ((C *ᵥ v) i * QKPSDP.dvec v i)
        - α * QKPSDP.sigmaV v * τ * (a i * QKPSDP.dvec v i)) * v i)
        + (-2 * ((C *ᵥ v) i * QKPSDP.dvec v i) - α * QKPSDP.sigmaV v * τ * (a i * QKPSDP.dvec v i))
        - 2 * α * (a i * (a ⬝ᵥ v)) + α * τ * a i
        = (2 * (C *ᵥ v) i + α * a i * (QKPSDP.sigmaV v * τ)) * (QKPSDP.dvec v i * QKPSDP.dvec v i)
          - 2 * (C *ᵥ v) i - α * a i * (2 * (a ⬝ᵥ v) - τ) := by
        simp only [QKPSDP.dvec]; ring
      rw [e, hd, hs]; ring
    rw [mulVec_diagonal, vecMulVec_mulVec]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul, op_smul_eq_mul]
    linear_combination (QKPSDP.e1 r j) * key
  · have hM : -(2 : ℝ) • C
          - (2 : ℝ) • diagonal (-(2 : ℝ) • ((C *ᵥ v) * QKPSDP.dvec v) - (α * QKPSDP.sigmaV v * τ) • (a * QKPSDP.dvec v))
          - (2 * α) • vecMulVec a a = (2 : ℝ) • (QKPSDP.obj29 C v - α • QKPSDP.con29 a τ v) := by
      ext i j
      simp only [QKPSDP.obj29, QKPSDP.con29, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply,
        smul_eq_mul]
      split_ifs <;> simp <;> ring
    rw [hM]; exact h47.smul (by norm_num)
