-- Prove2me | solution 1 for SampMinEnt.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:47:02.132367+00:00
-- url     : https://prove2.me/submissions/35e2945d-854a-4ea7-97ff-ebcd246798bc

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators

open Matrix
open scoped ComplexOrder

namespace SampMinEntB1

open SampMinEnt

set_option linter.unusedSectionVars false

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Embedding `|i⟩ ↦ |i⟩ ⊗ |y⟩`. -/
def emb (y : b) : Matrix (a × b) a ℂ := Matrix.of fun p j => if p.1 = j ∧ p.2 = y then 1 else 0

lemma ptraceRight_eq (M : Matrix (a × b) (a × b) ℂ) :
    ptraceRight M = ∑ y : b, (emb y : Matrix (a × b) a ℂ)ᴴ * M * (emb y : Matrix (a × b) a ℂ) := by
  ext i j
  simp only [ptraceRight, emb, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fintype.sum_prod_type]
  simp [ite_and, apply_ite (starRingEnd ℂ), ite_mul, Finset.sum_ite_eq']

lemma ptraceRight_psd {M : Matrix (a × b) (a × b) ℂ} (hM : M.PosSemidef) :
    (ptraceRight M).PosSemidef := by
  rw [ptraceRight_eq]
  exact Matrix.posSemidef_sum _ fun y _ => hM.conjTranspose_mul_mul_same _

lemma ptraceRight_sub (M N : Matrix (a × b) (a × b) ℂ) :
    ptraceRight (M - N) = ptraceRight M - ptraceRight N := by
  ext i j; simp [ptraceRight, Finset.sum_sub_distrib]

lemma ptraceRight_smul (c : ℂ) (M : Matrix (a × b) (a × b) ℂ) :
    ptraceRight (c • M) = c • ptraceRight M := by
  ext i j; simp [ptraceRight, Finset.mul_sum]

lemma ptraceRight_sum {ι : Type} (s : Finset ι) (M : ι → Matrix (a × b) (a × b) ℂ) :
    ptraceRight (∑ k ∈ s, M k) = ∑ k ∈ s, ptraceRight (M k) := by
  ext i j; simp only [ptraceRight, Matrix.of_apply, Matrix.sum_apply]; rw [Finset.sum_comm]

end SampMinEntB1

open SampMinEnt SampMinEntB1 in
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {m : ℕ}
    (Q : Fin m → Matrix (a × b) (a × b) ℂ) (hQ : ∀ α, (Q α).IsHermitian)
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : ρ.PosSemidef) (σ : Matrix a a ℂ)
    (h : ∀ α, LoewnerLE (ptraceRight (Q α * ρ * Q α)) σ) :
    LoewnerLE (ptraceRight ((∑ α, Q α) * ρ * (∑ α, Q α))) (((m : ℂ) ^ 2) • σ) ∧
      ((∑ α, Q α) * ρ = ρ → LoewnerLE (ptraceRight ρ) (((m : ℂ) ^ 2) • σ)) := by
  set S := ∑ α, Q α with hS
  -- Σ_{α,β} (Q_α - Q_β) ρ (Q_α - Q_β) = 2 (m Σ_α Q_α ρ Q_α - S ρ S)
  have hid : ∑ α, ∑ β, (Q α - Q β) * ρ * (Q α - Q β) =
      (2 : ℂ) • ((m : ℂ) • ∑ α, Q α * ρ * Q α - S * ρ * S) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, hS, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun x y => Q y * ρ * Q y)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Matrix.mul_assoc]
    rw [Finset.sum_comm (f := fun x y => Q y * (ρ * Q x))]
    simp only [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℂ, smul_sub, two_smul]
    abel
  have hD : ((m : ℂ) • ∑ α, Q α * ρ * Q α - S * ρ * S).PosSemidef := by
    have h2 : (∑ α, ∑ β, (Q α - Q β) * ρ * (Q α - Q β)).PosSemidef := by
      refine Matrix.posSemidef_sum _ fun α _ => Matrix.posSemidef_sum _ fun β _ => ?_
      have hh : (Q α - Q β)ᴴ = Q α - Q β := by
        rw [conjTranspose_sub, (hQ α).eq, (hQ β).eq]
      simpa [hh] using hρ.conjTranspose_mul_mul_same (Q α - Q β)
    rw [hid] at h2
    have := h2.smul (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
    rwa [smul_smul, show ((1 / 2 : ℝ) : ℂ) * 2 = 1 by push_cast; norm_num, one_smul] at this
  have main : LoewnerLE (ptraceRight (S * ρ * S)) (((m : ℂ) ^ 2) • σ) := by
    unfold LoewnerLE at h ⊢
    have h1 : (∑ α, (σ - ptraceRight (Q α * ρ * Q α))).PosSemidef :=
      Matrix.posSemidef_sum _ fun α _ => h α
    have h1' := h1.smul (show (0 : ℂ) ≤ m by exact_mod_cast Nat.zero_le m)
    have h3 := ptraceRight_psd hD
    have e : ((m : ℂ) ^ 2) • σ - ptraceRight (S * ρ * S) =
        (m : ℂ) • (∑ α, (σ - ptraceRight (Q α * ρ * Q α))) +
          ptraceRight ((m : ℂ) • ∑ α, Q α * ρ * Q α - S * ρ * S) := by
      rw [ptraceRight_sub, ptraceRight_smul, ptraceRight_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_sub, smul_smul, ← pow_two]
      abel
    rw [e]
    exact h1'.add h3
  refine ⟨main, fun hSρ => ?_⟩
  have hSh : Sᴴ = S := by
    rw [hS, conjTranspose_sum]; exact Finset.sum_congr rfl fun α _ => (hQ α).eq
  have hρS : ρ * S = ρ := by
    have := congrArg conjTranspose hSρ
    rwa [conjTranspose_mul, hSh, hρ.isHermitian.eq] at this
  have : S * ρ * S = ρ := by rw [hSρ, hρS]
  rw [← this]
  exact main
