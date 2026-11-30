-- Prove2me | solution 1 for BookProof.FockStatistics.bosonicFock_esa_inc
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-10T03:42:19.19122+00:00
-- url     : https://prove2.me/submissions/0928bca4-8925-4005-b4c5-763712fc685d

-- Generated from ChapterFockStatisticsEsa.lean — solution of BookProof.FockStatistics.bosonicFock_esa_inc
import Mathlib
import Definitions.hex_d9.hex_28.Def_ChapterFockStatisticsEsa
import Theorems.hex_71.hex_2f.Thm_BookProof_PermSector_essentiallySelfAdjointOn_bosonic
import Theorems.hex_87.hex_74.Thm_BookProof_DirectSumEsa_dsOp_essentiallySelfAdjointOn
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_2f.hex_54.Def_ChapterSecondQuantizationCoreEsa
import Definitions.hex_c4.hex_0f.Def_ChapterEsaOneParticleDGamma
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_78.hex_31.Def_ChapterFockStatisticsCompletion
import Definitions.hex_45.hex_72.Def_ChapterScalarDGammaEsa
import Theorems.hex_6b.hex_88.Thm_BookProof_FockStatistics_essentiallySelfAdjointOn_sectorDom_of_esa
open BookProof.TensorCore



open scoped TensorProduct ENNReal
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.TensorPerm BookProof.PermSector
open BookProof.SecondQuantizationCore BookProof.DirectSumEsa
open BookProof.FockStatistics
open BookProof.GroupAverage BookProof.TensorPerm BookProof.PermSector
open BookProof.SecondQuantizationCore BookProof.EsaOneParticle BookProof.DirectSumEsa

noncomputable section

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {Hs : IPSpace} [CompleteSpace Hs.carrier] {D : Submodule ℂ Hs.carrier}
  (A : D →ₗ[ℂ] Hs.carrier) (hdense : Dense (D : Set Hs.carrier)) (hsym : SymmetricOn D A)
  (hesa : EssentiallySelfAdjointOn D A)

set_option maxHeartbeats 1000000 in
include hdense hesa hsym in
theorem solution :
    EssentiallySelfAdjointOn (bosonicFockDom Hs D) (bosonicFockOp Hs D A) := 
  dsOp_essentiallySelfAdjointOn (fun n : ℕ => bosonicSectorOp Hs D A n)
      (fun n => essentiallySelfAdjointOn_bosonic Hs D A n
        (essentiallySelfAdjointOn_sectorDom_of_esa A hdense hsym hesa n))
