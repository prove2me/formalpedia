-- Prove2me | solution 1 for BookProof.TwoParticleSector.essentiallySelfAdjointOn_fermionic_core
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-09T22:22:51.400266+00:00
-- url     : https://prove2.me/submissions/9afe90d1-2ca2-428b-9931-88aa1438be1a

-- Generated from ChapterTwoParticleSectorEsa.lean — solution of BookProof.TwoParticleSector.essentiallySelfAdjointOn_fermionic_core
import Mathlib
import Definitions.hex_23.hex_5f.Def_ChapterTwoParticleSectorEsa
import Theorems.hex_8a.hex_53.Thm_BookProof_TwoParticleSector_swapH_mem_sectorCore
import Theorems.hex_e5.hex_06.Thm_BookProof_TwoParticleSector_restrictOp_sectorOp_swapH
import Theorems.hex_40.hex_86.Thm_BookProof_TwoParticleSector_isReducingProjection_fermionicProj
import Theorems.hex_5a.hex_0d.Thm_BookProof_ReducedEsa_asymProj_mem
import Theorems.hex_92.hex_b0.Thm_BookProof_ReducedEsa_commutes_asymProj
import Theorems.hex_50.hex_9e.Thm_BookProof_ReducedEsa_essentiallySelfAdjointOn_red
import Theorems.hex_a4.hex_d4.Thm_BookProof_TensorCore_essentiallySelfAdjointOn_sectorCore
import Theorems.hex_69.hex_1b.Thm_BookProof_TensorCore_sectorCore_le_sectorDom
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
open BookProof.TwoParticleSector




open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.DirectSumEsa
open BookProof.GraphCore
open BookProof.TensorCore

noncomputable section

variable (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable {X}
variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier)
variable (A : D₂ →ₗ[ℂ] Hs.carrier)
variable (D : Submodule ℂ Hs.carrier)

set_option maxHeartbeats 1000000 in
theorem solution (hcore : IsGraphCore D A)
    (hesa : EssentiallySelfAdjointOn (sectorDom Hs D₂ 2) (sectorOp Hs D₂ A 2)) :
    EssentiallySelfAdjointOn (F := sector (fermionicProj Hs))
      (redDom (fermionicProj Hs) (sectorCore Hs D₂ D 2))
      (redOp (restrictOp (sectorOp Hs D₂ A 2) (sectorCore_le_sectorDom Hs D₂ D 2))
        (isReducingProjection_fermionicProj Hs)
        (commutes_asymProj
          (T := restrictOp (sectorOp Hs D₂ A 2) (sectorCore_le_sectorDom Hs D₂ D 2))
          (hUD := fun _ hx => swapH_mem_sectorCore Hs D₂ D hx)
          (restrictOp_sectorOp_swapH Hs D₂ A D))) :=
  essentiallySelfAdjointOn_red _ _
      (essentiallySelfAdjointOn_sectorCore Hs D₂ A D hcore 2 hesa)
