-- Prove2me | solution 1 for BookProof.FockStatistics.deficiencyTrivialAt_of_pushOp
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T20:42:30.307699+00:00
-- url     : https://prove2.me/submissions/9825fb53-17c8-4d91-9e8a-996ebd8d3a96

-- Generated from ChapterFockStatisticsEsa.lean — solution of BookProof.FockStatistics.deficiencyTrivialAt_of_pushOp
import Mathlib
import Definitions.hex_d9.hex_28.Def_ChapterFockStatisticsEsa
import Theorems.hex_a5.hex_de.Thm_BookProof_GraphCore_pushOp_apply
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_2f.hex_54.Def_ChapterSecondQuantizationCoreEsa
import Definitions.hex_c4.hex_0f.Def_ChapterEsaOneParticleDGamma
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_78.hex_31.Def_ChapterFockStatisticsCompletion
open BookProof.FockStatistics




open scoped TensorProduct ENNReal
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.GroupAverage BookProof.TensorPerm BookProof.PermSector
open BookProof.SecondQuantizationCore BookProof.EsaOneParticle BookProof.DirectSumEsa
open BookProof.GraphCore

noncomputable section

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

set_option maxHeartbeats 1000000 in
theorem solution (U : F →ₗᵢ[ℂ] G) {D : Submodule ℂ F} (T : D →ₗ[ℂ] F)
    {z : ℂ} (h : DeficiencyTrivialAt (pushDom U D) (pushOp U T) z) :
    DeficiencyTrivialAt D T z := by

  intro w hw
  have hUw : U w = 0 := by
    refine h (U w) (fun V => ?_)
    obtain ⟨v₀, hv₀, hV⟩ := V.2
    have hx : (V : G) = U ((⟨v₀, hv₀⟩ : D) : F) := hV.symm
    rw [pushOp_apply U T V ⟨v₀, hv₀⟩ hx, hx, U.inner_map_map, U.inner_map_map]
    exact hw ⟨v₀, hv₀⟩
  exact U.injective (by rw [hUw, map_zero])
