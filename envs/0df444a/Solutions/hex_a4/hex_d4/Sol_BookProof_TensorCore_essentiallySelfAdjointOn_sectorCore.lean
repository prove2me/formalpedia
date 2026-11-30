-- Prove2me | solution 1 for BookProof.TensorCore.essentiallySelfAdjointOn_sectorCore
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T20:20:49.937066+00:00
-- url     : https://prove2.me/submissions/fc0c704a-9295-45c8-9965-810b2662382f

-- Generated from ChapterTensorGraphCore.lean — solution of BookProof.TensorCore.essentiallySelfAdjointOn_sectorCore
import Mathlib
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Theorems.hex_69.hex_1b.Thm_BookProof_TensorCore_sectorCore_le_sectorDom
import Theorems.hex_73.hex_5b.Thm_BookProof_TensorCore_isGraphCore_sectorCore
import Theorems.hex_0b.hex_3e.Thm_BookProof_GraphCore_essentiallySelfAdjointOn_of_graphCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
open BookProof.TensorCore




open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier)
variable (A : D₂ →ₗ[ℂ] Hs.carrier)
variable (D : Submodule ℂ Hs.carrier)

set_option maxHeartbeats 1000000 in
theorem solution (hcore : IsGraphCore D A) (n : ℕ)
    (hesa : EssentiallySelfAdjointOn (sectorDom Hs D₂ n) (sectorOp Hs D₂ A n)) :
    EssentiallySelfAdjointOn (sectorCore Hs D₂ D n)
      (restrictOp (sectorOp Hs D₂ A n) (sectorCore_le_sectorDom Hs D₂ D n)) := essentiallySelfAdjointOn_of_graphCore _ _ (isGraphCore_sectorCore Hs D₂ A D hcore n) hesa
