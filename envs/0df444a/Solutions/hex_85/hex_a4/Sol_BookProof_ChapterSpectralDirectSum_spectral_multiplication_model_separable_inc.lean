-- Prove2me | solution 1 for BookProof.ChapterSpectralDirectSum.spectral_multiplication_model_separable_inc
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-17T18:57:52.830314+00:00
-- url     : https://prove2.me/submissions/d59284de-b11c-4566-bb77-2c9771a1f6d7

-- Generated from ChapterSpectralDirectSum.lean — solution of BookProof.ChapterSpectralDirectSum.spectral_multiplication_model_separable_inc
import Mathlib
import Definitions.hex_ee.hex_6e.Def_ChapterSpectralDirectSum
import Theorems.hex_66.hex_03.Thm_BookProof_ChapterSpectralDirectSum_range_cyclicEmbedding
import Theorems.hex_8e.hex_ce.Thm_BookProof_ChapterSpectralDirectSum_cyclicEmbedding_intertwines
import Theorems.hex_c0.hex_15.Thm_BookProof_ChapterSpectralDirectSum_orthogonalFamily_cyclicEmbedding
import Theorems.hex_0e.hex_36.Thm_BookProof_ChapterSpectralDirectSum_countable_orthogonalCyclicFamily
import Theorems.hex_69.hex_a9.Thm_BookProof_ChapterCyclicDecomposition_exists_cyclic_decomposition
import Definitions.hex_fe.hex_56.Def_ChapterAbelianGelfandModel
import Definitions.hex_88.hex_1b.Def_ChapterSpectralMultiplication
import Definitions.hex_59.hex_78.Def_ChapterCyclicDecomposition
import Definitions.hex_12.hex_00.Def_ChapterCyclicDirectSum
open BookProof.ChapterSpectralDirectSum



noncomputable section

open MeasureTheory Complex


open BookProof.ChapterAbelianGelfandModel BookProof.ChapterSpectralMultiplication
open BookProof.ChapterCyclicDecomposition BookProof.ChapterCyclicDirectSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →L[ℂ] H) (hT : IsStarNormal T) (xi : H)


set_option maxHeartbeats 1000000 in
include hT in
theorem solution [TopologicalSpace.SeparableSpace H] :
    ∃ (S : Set H) (mu : S → Measure (spectrum ℂ T))
      (V : ∀ x : S, Lp ℂ 2 (mu x) →ₗᵢ[ℂ] H),
      S.Countable ∧
      (∀ x : S, IsProbabilityMeasure (mu x)) ∧
      IsHilbertSum ℂ (fun x : S => Lp ℂ 2 (mu x)) V ∧
      (∀ (x : S) (u : Lp ℂ 2 (mu x)),
        V x (mulRep (mu x) (coordFn T) u) = T (V x u)) := by

  obtain ⟨S, hS, htop⟩ := exists_cyclic_decomposition T hT
  refine ⟨S, fun x => spectralMeasure T hT (x : H), fun x => cyclicEmbedding T hT (x : H),
    countable_orthogonalCyclicFamily T hT hS,
    fun x => isProbabilityMeasure_spectralMeasure T hT (x : H) (hS.1 (x : H) x.2), ?_,
    fun x u => cyclicEmbedding_intertwines T hT (x : H) u⟩
  refine IsHilbertSum.mk (orthogonalFamily_cyclicEmbedding T hT hS) ?_
  have hrange : (⨆ x : S, LinearMap.range (cyclicEmbedding T hT (x : H)).toLinearMap)
      = ⨆ x ∈ S, cyclicSubspace T hT x := by
    rw [iSup_subtype]
    exact iSup_congr fun x => iSup_congr fun _ => range_cyclicEmbedding T hT x
  rw [hrange, htop]
