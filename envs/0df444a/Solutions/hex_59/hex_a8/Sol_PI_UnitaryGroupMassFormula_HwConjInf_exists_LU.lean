-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.exists_LU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:07:15.634066+00:00
-- url     : https://prove2.me/submissions/76009375-47f2-4861-86e6-06179594062e

import Mathlib
import Definitions.hex_e7.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaN
import Definitions.hex_58.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DetLowUni
import Theorems.hex_98.hex_43.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_cc
import Theorems.hex_30.hex_ce.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_cl
import Theorems.hex_2b.hex_c8.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_lc
import Theorems.hex_a3.hex_26.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_ll
import Theorems.hex_27.hex_69.Thm_PI_UnitaryGroupMassFormula_HwConjInf_det_lowUni
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_cc
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_cl
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_lc
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_ll

set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution : ∀ (n : ℕ) (g : Matrix (Fin n) (Fin n) ℂ),
    (∀ k (hk : k < n), (g.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0) →
    ∃ L U : Matrix (Fin n) (Fin n) ℂ, LowUni L ∧ UpTri U ∧ g = L * U
  | 0, g, _ => ⟨1, g, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, by simp⟩
  | n + 1, g, hg => by
    set A : Matrix (Fin n) (Fin n) ℂ := g.submatrix Fin.castSucc Fin.castSucc with hA
    have hAk : ∀ k (hk : k < n), (A.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0 := by
      intro k hk
      have := hg k (by omega)
      convert this using 2
      ext i j; rfl
    obtain ⟨L', U', hL', hU', hLU⟩ := solution n A hAk
    have hdetA : A.det ≠ 0 := by
      have := hg n (by omega)
      convert this using 2
      ext i j; rfl
    have hdL : L'.det = 1 := det_lowUni hL'
    have hdU : U'.det ≠ 0 := by
      intro h0; apply hdetA; rw [hLU, Matrix.det_mul, h0, mul_zero]
    have iL : IsUnit L'.det := by rw [hdL]; exact isUnit_one
    have iU : IsUnit U'.det := isUnit_iff_ne_zero.2 hdU
    set c : Fin n → ℂ := fun j => g (Fin.last n) j.castSucc
    set b : Fin n → ℂ := fun i => g i.castSucc (Fin.last n)
    set r : Fin n → ℂ := Matrix.vecMul c U'⁻¹
    set q : Fin n → ℂ := L'⁻¹ *ᵥ b
    refine ⟨blk L' 0 r 1, blk U' q 0 (g (Fin.last n) (Fin.last n) - r ⬝ᵥ q), ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast j => exact absurd hij (not_lt.2 (Fin.castSucc_lt_last j).le)
      | cast i =>
        induction j using Fin.lastCases with
        | last => simp
        | cast j => simpa using hL'.1 i j (Fin.castSucc_lt_castSucc_iff.1 hij)
    · intro i
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simpa using hL'.2 i
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast j => simp
      | cast i =>
        induction j using Fin.lastCases with
        | last => exact absurd hij (not_lt.2 (Fin.castSucc_lt_last i).le)
        | cast j => simpa using hU' i j (Fin.castSucc_lt_castSucc_iff.1 hij)
    · ext i j
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last =>
          simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, blk_lc, blk_cl, blk_ll]
          simp [dotProduct]
        | cast j =>
          simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, blk_lc, blk_cc, blk_ll, blk_lc]
          have : (Matrix.vecMul r U') j = c j := by
            simp only [r, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ iU, Matrix.vecMul_one]
          simp only [Pi.zero_apply, mul_zero, add_zero]
          exact this.symm
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, blk_cc, blk_cl, Pi.zero_apply, zero_mul, add_zero]
          have : (L' *ᵥ q) i = b i := by
            simp only [q, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ iL, Matrix.one_mulVec]
          exact this.symm
        | cast j =>
          simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, blk_cc, blk_cl, blk_lc, Pi.zero_apply, zero_mul,
            add_zero]
          rw [← Matrix.mul_apply, ← hLU]; rfl
end PI.UnitaryGroupMassFormula.HwConjInf
