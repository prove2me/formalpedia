-- Prove2me | solution 1 for GlobalTheory.T.parabolic_proj_shifted_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:11:00.328886+00:00
-- url     : https://prove2.me/submissions/7dd0c89c-8e4d-4fae-b63f-993f23f0b9e9

import Mathlib
import Definitions.hex_8a.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjShiftedEmbedding
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_48.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjShiftedEmbeddingStatement
import Theorems.hex_d4.hex_9c.Thm_GlobalTheory_CompanionTheory_BZPhiPG_HpgEmb_sEmb_HGP_mem_HPG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (i t : ℕ) (h : MirabolicParabolic k (i + 1) t), ∃ η : HPG k (i + 1) (t + 1), (η : Mir k ((i + 1) + t + 1)) = sEmb k ((i + 1) + t) (h : Mir k ((i + 1) + t)) ∧ pgProj k (i + 1) (t + 1) η = (levi k (i + 1) (gpProj k (i + 1) t h).1, (((gpProj k (i + 1) t h).2 : Mir k t) : GL (Fin (t + 1)) k)) := by
  first | exact @GlobalTheory.CompanionTheory.BZPhiPG.HpgEmb.sEmb_HGP_mem_HPG | exact GlobalTheory.CompanionTheory.BZPhiPG.HpgEmb.sEmb_HGP_mem_HPG | (intros; apply GlobalTheory.CompanionTheory.BZPhiPG.HpgEmb.sEmb_HGP_mem_HPG <;> assumption)
end _root_.GlobalTheory.T
