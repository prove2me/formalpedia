-- Prove2me | solution 1 for BookProof.TwoParticleSector.essentiallySelfAdjointOn_bosonic
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-13T14:21:10.670586+00:00
-- url     : https://prove2.me/submissions/be7dbf01-f957-427c-b46b-d0b9b991e1ff

import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Mathlib
import Definitions.hex_23.hex_5f.Def_ChapterTwoParticleSectorEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Theorems.hex_18.hex_9f.Thm_BookProof_TwoParticleSector_isReducingProjection_bosonicProj
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Theorems.hex_0b.hex_15.Thm_BookProof_ReducedEsa_commutes_symProj
import Theorems.hex_3f.hex_8c.Thm_BookProof_TwoParticleSector_swapH_mem_sectorDom
import Theorems.hex_c7.hex_c8.Thm_BookProof_TwoParticleSector_sectorOp_swapH
import Theorems.hex_50.hex_9e.Thm_BookProof_ReducedEsa_essentiallySelfAdjointOn_red
open BookProof.TensorCore
open BookProof.TwoParticleSector

open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

noncomputable section

variable (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable {X}
variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier)
variable (A : D₂ →ₗ[ℂ] Hs.carrier)
variable (D : Submodule ℂ Hs.carrier)

theorem solution
    (hesa : EssentiallySelfAdjointOn (sectorDom Hs D₂ 2) (sectorOp Hs D₂ A 2)) :
    EssentiallySelfAdjointOn (F := sector (bosonicProj Hs))
      (redDom (bosonicProj Hs) (sectorDom Hs D₂ 2))
      (redOp (sectorOp Hs D₂ A 2) (isReducingProjection_bosonicProj Hs)
        (commutes_symProj (T := sectorOp Hs D₂ A 2)
          (hUD := fun _ hx => swapH_mem_sectorDom Hs D₂ hx) (sectorOp_swapH Hs D₂ A))) :=
  essentiallySelfAdjointOn_red _ _ hesa
