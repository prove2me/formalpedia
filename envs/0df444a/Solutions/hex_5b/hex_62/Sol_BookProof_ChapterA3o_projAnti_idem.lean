-- Prove2me | solution 1 for BookProof.ChapterA3o.projAnti_idem
-- status  : ACCEPTED   (prove)
-- author  : @miao
-- created : 2026-10-07T05:19:59.264903+00:00
-- url     : https://prove2.me/submissions/994a7cf7-570c-4f2b-be61-2cd097bef45f

-- Generated from ChapterA3o.lean — theorem BookProof.ChapterA3o.projAnti_idem
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_51.hex_6a.Def_ChapterA3j
import Mathlib
import Definitions.hex_9f.hex_04.Def_ChapterA3o
import Definitions.hex_8c.hex_7a.Def_ChapterA3n
open BookProof.ChapterA3n
open BookProof.ChapterA3o


open Matrix
open scoped BigOperators


open BookProof.ChapterA3 BookProof.ChapterA3j BookProof.ChapterA3n

private theorem local_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) :
    permMat σ * permMat τ = permMat (σ * τ) := by
  ext a c
  simp only [mul_apply]
  unfold permMat
  simp [Finset.sum_ite]
  rfl
private theorem local_signed {N : ℕ} :
    (∑ σ : Equiv.Perm (Fin N), signC σ • permMat σ) *
        (∑ σ : Equiv.Perm (Fin N), signC σ • permMat σ)
      = (Nat.factorial N : ℂ) • ∑ σ : Equiv.Perm (Fin N), signC σ • permMat σ := by
  have h_expand :
      (∑ σ : Equiv.Perm (Fin N), signC σ • permMat σ) *
          (∑ σ : Equiv.Perm (Fin N), signC σ • permMat σ)
        = ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
            (signC σ * signC τ) • permMat (σ * τ) := by
    simp only [Finset.sum_mul_sum]
    simp [mul_comm, smul_smul, local_mul]
  have h_inner_sum : ∀ σ : Equiv.Perm (Fin N),
      ∑ τ : Equiv.Perm (Fin N), (signC σ * signC τ) • permMat (σ * τ)
        = ∑ ρ : Equiv.Perm (Fin N), signC ρ • permMat ρ := by
    intro σ
    apply Finset.sum_bij (fun τ _ => σ * τ)
    · simp
    · aesop
    · exact fun b _ => ⟨σ⁻¹ * b, Finset.mem_univ _, by simp⟩
    · simp [signC]
  simp_all [Finset.card_univ, Fintype.card_perm]
  norm_num [Algebra.smul_def]

theorem solution {N : ℕ} : projAnti N * projAnti N = projAnti N := by
  have h : (Nat.factorial N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  unfold projAnti
  rw [Matrix.smul_mul, Matrix.mul_smul, local_signed, smul_smul, smul_smul,
    mul_assoc, inv_mul_cancel₀ h, mul_one]

#print axioms solution
