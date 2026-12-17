-- Prove2me | solution 1 for RealQT.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:45:07.433516+00:00
-- url     : https://prove2.me/submissions/b8ed20dc-fdb9-4ab0-a4b4-b91f28d30012

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_60.hex_39.Def_RealQT_rprod
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Theorems.hex_7b.hex_cd.Thm_RealQT_proposition_B_3
import Theorems.hex_a9.hex_f7.Thm_RealQT_proposition_A_7
import Theorems.hex_d0.hex_9f.Thm_RealQT_proposition_A_10

open scoped Kronecker Matrix ComplexOrder

open RealQT

/-- `Γ̄⁽ʲ⁾` as a real-linear map (defined for every index type). -/
private noncomputable def GamL (j : ℕ) (ι : Type) :
    Matrix ι ι ℂ →ₗ[ℝ] Matrix ((Fin j → Fin 2) × ι) ((Fin j → Fin 2) × ι) ℝ where
  toFun := nGamma j
  map_add' A B := by
    ext ⟨x, a⟩ ⟨y, b⟩
    simp only [nGamma, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
      Complex.add_re, Complex.add_im]
    ring
  map_smul' c A := by
    ext ⟨x, a⟩ ⟨y, b⟩
    simp only [nGamma, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.map_apply, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      smul_eq_mul, RingHom.id_apply]
    ring

private lemma GamL_apply (j : ℕ) (ι : Type) (A : Matrix ι ι ℂ) : GamL j ι A = nGamma j A := rfl

private lemma kron_one_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A B : Matrix α α ℝ) (C : Matrix β β ℝ) :
    (A ⊗ₖ (1 : Matrix β β ℝ)) * (B ⊗ₖ C) = (A * B) ⊗ₖ C := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

private lemma mul_kron_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A B : Matrix α α ℝ) (C : Matrix β β ℝ) :
    (B ⊗ₖ C) * (A ⊗ₖ (1 : Matrix β β ℝ)) = (B * A) ⊗ₖ C := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Images of `Γ̄⁽ʲ⁾` commute with `J̄⁽ʲ⁾ ⊗ 1`. -/
private lemma comm_J (j : ℕ) (hj : 1 ≤ j) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    (Jbar j ⊗ₖ (1 : Matrix ι ι ℝ)) * nGamma j A = nGamma j A * (Jbar j ⊗ₖ (1 : Matrix ι ι ℝ)) := by
  obtain ⟨⟨-, -, hJI, hIJ⟩, -⟩ := proposition_B_3 j hj
  unfold nGamma
  rw [Matrix.mul_add, Matrix.add_mul, kron_one_mul, kron_one_mul, mul_kron_one, mul_kron_one,
    ← hJI, ← hIJ]

/-- `R`-products are bilinear in scalar multiples. -/
private lemma rprod_smul {j k : ℕ} {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA]
    [DecidableEq ιB] (a b : ℝ) (X : Matrix ((Fin j → Fin 2) × ιA) ((Fin j → Fin 2) × ιA) ℝ)
    (Y : Matrix ((Fin k → Fin 2) × ιB) ((Fin k → Fin 2) × ιB) ℝ) :
    rprod (a • X) (b • Y) = (a * b) • rprod X Y := by
  have h : kronPL (a • X) (b • Y) = (a * b) • kronPL X Y := by
    ext p q
    simp only [kronPL, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  unfold rprod
  rw [h, Matrix.mul_smul, Matrix.smul_mul]

theorem solution :
    ∃ M E : (j : ℕ) → (ι : Type) → Matrix ι ι ℂ →ₗ[ℝ]
        Matrix ((Fin j → Fin 2) × ι) ((Fin j → Fin 2) × ι) ℝ,
      (∀ (j : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι], 1 ≤ j →
        Function.Injective (M j ι) ∧ Function.Injective (E j ι) ∧
        (∀ ρ : Matrix ι ι ℂ, IsDensity ρ → IsDensity (M j ι ρ) ∧
          (Jbar j ⊗ₖ (1 : Matrix ι ι ℝ)) * M j ι ρ = M j ι ρ * (Jbar j ⊗ₖ (1 : Matrix ι ι ℝ))) ∧
        (∀ F : Matrix ι ι ℂ, IsEffect F → IsEffect (E j ι F) ∧
          (Jbar j ⊗ₖ (1 : Matrix ι ι ℝ)) * E j ι F = E j ι F * (Jbar j ⊗ₖ (1 : Matrix ι ι ℝ))) ∧
        (∀ ρ F : Matrix ι ι ℂ, IsDensity ρ → F.IsHermitian →
          (ρ * F).trace.re = (M j ι ρ * E j ι F).trace)) ∧
      (∀ (j k : ℕ) (ιX ιY : Type) [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY],
        1 ≤ j → 1 ≤ k →
        (∀ (ρ : Matrix ιX ιX ℂ) (σ : Matrix ιY ιY ℂ), IsDensity ρ → IsDensity σ →
          M (j + k) (ιX × ιY) (ρ ⊗ₖ σ) = rnqtStateComp (M j ιX ρ) (M k ιY σ)) ∧
        (∀ (F : Matrix ιX ιX ℂ) (G : Matrix ιY ιY ℂ), IsEffect F → IsEffect G →
          E (j + k) (ιX × ιY) (F ⊗ₖ G) = rnqtEffectComp (E j ιX F) (E k ιY G))) := by
  refine ⟨fun j ι => (1 / 2 : ℝ) • GamL j ι, GamL, ?_, ?_⟩
  · intro j ι _ _ hj
    obtain ⟨hlin, hmul, hstar, hpsd, hone, htr, htr2⟩ := proposition_A_7 j hj (ι := ι)
    -- injectivity of `Γ̄⁽ʲ⁾`: `Γ̄{C} = 0` forces `tr(C†C) = 0`
    have hGinj : Function.Injective (GamL j ι) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro C hC
      rw [GamL_apply] at hC
      have h1 : nGamma j (Cᴴ * C) = 0 := by rw [hmul, hstar, hC]; simp
      have hH : (Cᴴ * C).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self C
      have h2 := htr (Cᴴ * C) hH
      rw [h1, Matrix.trace_zero, zero_div, Complex.ofReal_zero] at h2
      exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h2
    refine ⟨?_, hGinj, ?_, ?_, ?_⟩
    · intro A B h
      apply hGinj
      have h' : (1 / 2 : ℝ) • GamL j ι A = (1 / 2 : ℝ) • GamL j ι B := h
      have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • GamL j ι A) = (2 : ℝ) • ((1 / 2 : ℝ) • GamL j ι B) := by
        rw [h']
      simpa [smul_smul] using h2
    · intro ρ ⟨hρpsd, hρtr⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show ((1 / 2 : ℝ) • nGamma j ρ).PosSemidef
        exact (hpsd ρ hρpsd).smul (by norm_num)
      · show ((1 / 2 : ℝ) • nGamma j ρ).trace = 1
        have h1 := htr ρ hρpsd.isHermitian
        rw [hρtr] at h1
        have h2 : ((nGamma j ρ).trace / 2 : ℝ) = 1 := by exact_mod_cast h1.symm
        rw [Matrix.trace_smul, smul_eq_mul]
        linarith
      · show (Jbar j ⊗ₖ (1 : Matrix ι ι ℝ)) * ((1 / 2 : ℝ) • nGamma j ρ) =
          ((1 / 2 : ℝ) • nGamma j ρ) * (Jbar j ⊗ₖ (1 : Matrix ι ι ℝ))
        rw [Matrix.mul_smul, Matrix.smul_mul, comm_J j hj]
    · intro F ⟨hF0, hF1⟩
      refine ⟨⟨hpsd F hF0, ?_⟩, comm_J j hj F⟩
      -- `1 - Γ̄{F} = (1 - Γ̄{1}) + Γ̄{1 - F}` with `1 - Γ̄{1}` a symmetric idempotent
      have hsplit : (1 : Matrix _ _ ℝ) - GamL j ι F =
          ((1 : Matrix _ _ ℝ) - nGamma j (1 : Matrix ι ι ℂ)) + nGamma j (1 - F) := by
        rw [← GamL_apply, ← GamL_apply, map_sub]
        abel
      rw [hsplit]
      apply Matrix.PosSemidef.add _ (hpsd _ hF1)
      set P : Matrix ((Fin j → Fin 2) × ι) ((Fin j → Fin 2) × ι) ℝ :=
        1 - nGamma j (1 : Matrix ι ι ℂ) with hP
      have hPT : Pᵀ = P := by
        rw [hP, Matrix.transpose_sub, Matrix.transpose_one, ← hstar, Matrix.conjTranspose_one]
      have hPP : P * P = P := by
        have h11 : nGamma j (1 : Matrix ι ι ℂ) * nGamma j (1 : Matrix ι ι ℂ) =
            nGamma j (1 : Matrix ι ι ℂ) := by rw [← hmul, Matrix.mul_one]
        rw [hP, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h11, Matrix.one_mul,
          Matrix.mul_one, Matrix.one_mul]
        abel
      have : P = Pᴴ * P := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, hPT, hPP]
      rw [this]
      exact Matrix.posSemidef_conjTranspose_mul_self P
    · intro ρ F ⟨hρpsd, _⟩ hF
      have hρ : ρ.IsHermitian := hρpsd.isHermitian
      have h1 := htr2 ρ F hρ hF
      rw [hρ.eq, ← hstar, hρ.eq] at h1
      show (ρ * F).trace.re = ((1 / 2 : ℝ) • nGamma j ρ * nGamma j F).trace
      rw [h1, Complex.ofReal_re, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      ring
  · intro j k ιX ιY _ _ _ _ hj hk
    constructor
    · intro ρ σ _ _
      show (1 / 2 : ℝ) • nGamma (j + k) (ρ ⊗ₖ σ) =
        (2 : ℝ) • rprod ((1 / 2 : ℝ) • nGamma j ρ) ((1 / 2 : ℝ) • nGamma k σ)
      rw [proposition_A_10 j k hj hk, rprod_smul, smul_smul]
      norm_num
    · intro F G _ _
      show nGamma (j + k) (F ⊗ₖ G) = rprod (nGamma j F) (nGamma k G)
      exact proposition_A_10 j k hj hk F G
