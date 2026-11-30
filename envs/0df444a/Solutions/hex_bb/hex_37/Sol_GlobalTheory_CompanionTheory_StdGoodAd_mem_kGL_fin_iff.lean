-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StdGoodAd.mem_kGL_fin_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:54:48.053537+00:00
-- url     : https://prove2.me/submissions/21fc279a-2b6c-45dd-b682-71e09fb82214

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_1a.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSectionGood
import Theorems.hex_d1.hex_58.Thm_GlobalTheory_CompanionTheory_StdGoodAd_map_mem_unitary_of_mem_archCompact
import Theorems.hex_d3.hex_60.Thm_GlobalTheory_CompanionTheory_StdGoodAd_mem_archCompact_of_map_mem_unitary
import Theorems.hex_ac.hex_d6.Thm_GlobalTheory_CompanionTheory_StdGoodAd_mem_intAd_iff
import Theorems.hex_d7.hex_0a.Thm_GlobalTheory_CompanionTheory_StdGoodAd_mem_kGL_iff
import Theorems.hex_11.hex_5f.Thm_GroundTheory_Automorphic_Reduction_mem_maxCompact
import Theorems.hex_bf.hex_82.Thm_GroundTheory_Global_mem_valuationInteger_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdGoodAd
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.StdGoodAd
theorem _root_.solution {k : GL (Fin n) 𝔸[K]} : k ∈ (adStd K).kGL (Fin n) ↔ k ∈ maxCompact := by
  rw [mem_kGL_iff, mem_maxCompact]
  have hw : ∀ w : InfinitePlace K, (k : Matrix (Fin n) (Fin n) 𝔸[K]).map ((adStd K).φ w) =
      ((infAt w k : GL (Fin n) w.Completion) : Matrix (Fin n) (Fin n) w.Completion).map
        (InfinitePlace.Completion.extensionEmbedding w) := fun w => by
    ext i j
    rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun w => mem_archCompact_of_map_mem_unitary w (by rw [← hw]; exact h2 w), fun v => ?_⟩
    rw [GLnLocal.mem_integralGL_iff]
    refine ⟨fun i j => (GroundTheory.Global.mem_valuationInteger_iff _ _).2 (mem_intAd_iff.1 (h1 i j).1 v), fun i j => ?_⟩
    rw [← finAt_inv]
    exact (GroundTheory.Global.mem_valuationInteger_iff _ _).2 (mem_intAd_iff.1 (h1 i j).2 v)
  · rintro ⟨h1, h2⟩
    refine ⟨fun r c => ⟨mem_intAd_iff.2 fun v => ?_, mem_intAd_iff.2 fun v => ?_⟩,
      fun w : InfinitePlace K => ?_⟩
    · exact (GroundTheory.Global.mem_valuationInteger_iff _ _).1 (((GLnLocal.mem_integralGL_iff _ _).1 (h2 v)).1 r c)
    · have := ((GLnLocal.mem_integralGL_iff _ _).1 (h2 v)).2 r c
      rw [← finAt_inv] at this
      exact (GroundTheory.Global.mem_valuationInteger_iff _ _).1 this
    · rw [hw w]
      exact map_mem_unitary_of_mem_archCompact w (h1 w)
end GlobalTheory.CompanionTheory.StdGoodAd
