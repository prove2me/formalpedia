-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InertDoubling.completion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:49:12.04065+00:00
-- url     : https://prove2.me/submissions/7a7fd326-b374-402b-affd-ca4e56392ef5

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_72.hex_62.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CompletionExists
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_InertDoubling_cT_submatrix
import Theorems.hex_8c.hex_60.Thm_GlobalTheory_CompanionTheory_InertDoubling_exists_block
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_96.hex_6f.Thm_Formalism_UG_P_cartan_exists_glint
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_d5.hex_e2.Thm_GlobalTheory_InertZeta_blk_last
import Theorems.hex_96.hex_6a.Thm_GlobalTheory_InertZeta_blk_mid
import Theorems.hex_58.hex_4d.Thm_GlobalTheory_InertZeta_blk_zero
import Theorems.hex_37.hex_a1.Thm_GlobalTheory_InertZeta_exists_trace_one
import Theorems.hex_94.hex_6b.Thm_GlobalTheory_InertZeta_val_mid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.InertZeta.blk_last
attribute [local simp] GlobalTheory.InertZeta.blk_mid
attribute [local simp] GlobalTheory.InertZeta.blk_zero
attribute [local simp] GlobalTheory.InertZeta.val_mid



set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix GlobalTheory.InertZeta GlobalTheory.Doubling GlobalTheory.SatakeWeyl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertDoubling
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n : ℕ}
namespace GlobalTheory.CompanionTheory.InertDoubling
theorem _root_.solution : Completion := by
  intro L _ _ ϖ σ q n hU g U V C hF
  obtain ⟨τ, hτ, hτ1⟩ := exists_trace_one hU
  have hσσ := hU.1
  have hσv := hU.2.1
  obtain ⟨hUi, hVi, hC, hgC, hone⟩ := hF
  have hg : cT σ (mat g) * antiJ L n * mat g = antiJ L n := g.2
  have hAB : cT σ C * antiJ L n * C = cT σ (mat g * C) * antiJ L n * (mat g * C) := by
    rw [cT_mul]
    calc cT σ C * antiJ L n * C = cT σ C * (cT σ (mat g) * antiJ L n * mat g) * C := by rw [hg]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hUV : U * C + V * (mat g * C) = 1 := by
    rw [← hone]; simp only [Matrix.add_mul, Matrix.mul_assoc]
  obtain ⟨k₀, k₁, h0, h1, h10, hu, hx, hy⟩ := exists_block hσσ hσv hτ hτ1 hC hgC hUi hVi hAB hUV
  have hmul : k₀.submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
      k₁.submatrix (finSumFinEquiv (m := n) (n := n)).symm finSumFinEquiv.symm = 1 := by
    rw [submatrix_mul_equiv, mul_eq_one_comm.1 h10, submatrix_one_equiv]
  obtain ⟨k, hki, hke⟩ := P.cartan_exists_glint (intL L) _ _ hmul (fun i j => h0 _ _) (fun i j => h1 _ _)
  refine ⟨k, ?_, hki, fun x => ?_⟩
  · show cT σ (k : Matrix _ _ L) * dblGram finSumFinEquiv (antiJ L n) * (k : Matrix _ _ L) = _
    rw [hke, cT_submatrix, dblGram, blkMat, submatrix_mul_equiv, submatrix_mul_equiv, hu]
  · rw [hke, mulVec_pairVec]
    have e : (k₀.submatrix (finSumFinEquiv (m := n) (n := n)).symm finSumFinEquiv.symm).submatrix finSumFinEquiv
        finSumFinEquiv = k₀ := by ext i j; simp
    rw [e, ← add_mulVec, ← add_mulVec, hx, hy]
end GlobalTheory.CompanionTheory.InertDoubling
