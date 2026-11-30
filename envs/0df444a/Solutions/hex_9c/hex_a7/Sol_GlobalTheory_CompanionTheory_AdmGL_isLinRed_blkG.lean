-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdmGL.isLinRed_blkG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:58:25.113475+00:00
-- url     : https://prove2.me/submissions/e47ed849-aca8-41c3-872b-28984178a95e

import Mathlib
import Definitions.hex_b7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlkConjTranspose
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_ff.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSetOfDetLineEqZero
import Theorems.hex_b8.hex_bf.Thm_GlobalTheory_CompanionTheory_AdmGL_blk_unblk_of_mem_closure
import Theorems.hex_59.hex_08.Thm_GlobalTheory_CompanionTheory_AdmGL_isPreconnected_blkG
import Theorems.hex_02.hex_9b.Thm_GlobalTheory_CompanionTheory_AdmGL_blk_inv
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_90.hex_c8.Thm_GlobalTheory_CompanionTheory_AdmGL_blk_conjTranspose
import Theorems.hex_dc.hex_76.Thm_GlobalTheory_CompanionTheory_AdmGL_blk_mul
import Theorems.hex_38.hex_21.Thm_GlobalTheory_CompanionTheory_AdmGL_blk_one
import Theorems.hex_08.hex_fe.Thm_GlobalTheory_CompanionTheory_AdmGL_mem_blkG_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.AdmGL.blk_conjTranspose
attribute [local simp] GlobalTheory.CompanionTheory.AdmGL.blk_mul
attribute [local simp] GlobalTheory.CompanionTheory.AdmGL.blk_one



set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdmGL
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a n : ℕ}
namespace GlobalTheory.CompanionTheory.AdmGL
theorem _root_.solution (e : Fin a × ι ≃ Fin n) : GlobalTheory.LinRed.IsLinRed (blkG e) where
  one_mem := ⟨1, isUnit_one, blk_one e⟩
  mul_mem := by
    rintro _ ⟨M, hM, rfl⟩ _ ⟨N, hN, rfl⟩
    exact ⟨M * N, IsUnit.mul hM hN, blk_mul e M N⟩
  isUnit := fun g hg => ((mem_blkG_iff e).1 hg).1
  inv_mem := by
    rintro _ ⟨M, hM, rfl⟩
    refine ⟨M⁻¹, ?_, (blk_inv e hM).symm⟩
    exact (Matrix.isUnit_nonsing_inv_iff).2 hM
  closed := fun g hg hcl => (mem_blkG_iff e).2 ⟨hg, blk_unblk_of_mem_closure e hcl⟩
  connected := isPreconnected_blkG e
  star_mem := by
    rintro _ ⟨M, hM, rfl⟩
    refine ⟨Mᴴ, ?_, blk_conjTranspose e M⟩
    have : IsUnit (star M) := IsUnit.star hM
    exact this
end GlobalTheory.CompanionTheory.AdmGL
