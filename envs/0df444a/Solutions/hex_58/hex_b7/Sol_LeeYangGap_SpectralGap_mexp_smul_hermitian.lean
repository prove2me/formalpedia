-- Prove2me | solution 1 for LeeYangGap.SpectralGap.mexp_smul_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:13:05.181271+00:00
-- url     : https://prove2.me/submissions/1d6bd9f4-b5a8-4923-a5d1-f4e1a8517e4a

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Operator ι)
    (hH : H.IsHermitian) (c : ℂ) :
    mexp (c • H) = (hH.eigenvectorUnitary : Operator ι) *
      Matrix.diagonal (fun l => Complex.exp (c * hH.eigenvalues l)) *
      star (hH.eigenvectorUnitary : Operator ι) := by
  set U : Operator ι := (hH.eigenvectorUnitary : Operator ι) with hU
  have hUs : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hinv : U⁻¹ = star U := Matrix.inv_eq_right_inv hUs
  have hunit : IsUnit U := ⟨⟨U, star U, hUs, Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2⟩, rfl⟩
  have hspec : H = U * Matrix.diagonal (fun l => (hH.eigenvalues l : ℂ)) * star U := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Function.comp_def] using this
  have hcH : c • H = U * Matrix.diagonal (fun l => c * (hH.eigenvalues l : ℂ)) * U⁻¹ := by
    rw [hinv]
    conv_lhs => rw [hspec]
    have hd : Matrix.diagonal (fun l => c * (hH.eigenvalues l : ℂ)) =
        c • Matrix.diagonal (fun l => (hH.eigenvalues l : ℂ)) := by
      ext i j; simp [Matrix.diagonal_apply]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul]
  unfold mexp
  rw [hcH, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, hinv]
  congr 2
  ext l
  simp [Complex.exp_eq_exp_ℂ, Pi.exp_def]
