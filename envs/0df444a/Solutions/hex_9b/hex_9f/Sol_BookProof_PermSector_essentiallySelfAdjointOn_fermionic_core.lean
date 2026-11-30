-- Prove2me | solution 1 for BookProof.PermSector.essentiallySelfAdjointOn_fermionic_core
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-09T18:16:15.15614+00:00
-- url     : https://prove2.me/submissions/a97e48fc-bf20-4f6d-a1c0-3660c80a036c

-- Generated from ChapterPermutationSectorEsa.lean — solution of BookProof.PermSector.essentiallySelfAdjointOn_fermionic_core
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Theorems.hex_34.hex_f7.Thm_BookProof_PermSector_isReducingProjection_fermionicProj
import Theorems.hex_21.hex_46.Thm_BookProof_PermSector_signRep_mem_sectorCore
import Theorems.hex_41.hex_ea.Thm_BookProof_PermSector_signRep_commutes_sectorCore
import Theorems.hex_b9.hex_0f.Thm_BookProof_GroupAverage_UnitaryRep_avgProj_mem
import Theorems.hex_c7.hex_e0.Thm_BookProof_GroupAverage_UnitaryRep_commutes_avgProj
import Theorems.hex_50.hex_9e.Thm_BookProof_ReducedEsa_essentiallySelfAdjointOn_red
import Theorems.hex_a4.hex_d4.Thm_BookProof_TensorCore_essentiallySelfAdjointOn_sectorCore
import Theorems.hex_69.hex_1b.Thm_BookProof_TensorCore_sectorCore_le_sectorDom
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_99.hex_63.Def_ChapterGaugeUnconstrainedSpectrum
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
open BookProof.PermSector




open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.GroupAverage BookProof.TensorPerm
open BookProof.DirectSumEsa
open BookProof.ChapterGaugeUnconstrainedSpectrum
open BookProof.GraphCore
open BookProof.TensorCore

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

set_option maxHeartbeats 1000000 in
theorem solution (n : ℕ) (hcore : IsGraphCore D A)
    (hesa : EssentiallySelfAdjointOn (sectorDom Hs D₂ n) (sectorOp Hs D₂ A n)) :
    EssentiallySelfAdjointOn
      (redDom (fermionicProj Hs n) (sectorCore Hs D₂ D n))
      (redOp (restrictOp (sectorOp Hs D₂ A n) (sectorCore_le_sectorDom Hs D₂ D n))
        (isReducingProjection_fermionicProj Hs n)
        ((signRep Hs n).commutes_avgProj
          (hD := signRep_mem_sectorCore Hs D₂ D n)
          (signRep_commutes_sectorCore Hs D₂ A D n))) :=
  essentiallySelfAdjointOn_red _ _
      (essentiallySelfAdjointOn_sectorCore Hs D₂ A D hcore n hesa)
