-- Prove2me | solution 1 for GlobalTheory.Hk.CommTD.mem_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:21:07.092004+00:00
-- url     : https://prove2.me/submissions/9848d56c-1c55-4083-8684-3252623a2434

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulOfDetZero
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond
import Theorems.hex_1b.hex_49.Thm_GlobalTheory_Hk_CommTD_zmod_of_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.CommTD
namespace GlobalTheory.Hk.CommTD
theorem _root_.solution {N l : ℕ} (γ : SL(2, ℤ)) (h10 : ((γ 1 0 : ℤ) : ZMod (N * l)) = 0)
    (h00 : ((γ 0 0 : ℤ) : ZMod N) = 1) : γ ∈ lev N l := by
  obtain ⟨hN, hl⟩ := zmod_of_mul h10
  refine ⟨(Gamma1_mem N γ).2 ⟨h00, ?_, hN⟩, Gamma0_mem.2 hl⟩
  have dγ := congrArg (Int.cast : ℤ → ZMod N) γ.det_coe
  rw [Matrix.det_fin_two] at dγ
  push_cast at dγ
  rw [h00, hN] at dγ
  linear_combination dγ
end GlobalTheory.Hk.CommTD
