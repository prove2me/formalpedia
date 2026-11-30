-- Prove2me | solution 1 for GlobalTheory.SeqCx.prepend_part_mem_supported
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:01:32.644375+00:00
-- url     : https://prove2.me/submissions/d84914b3-b4c0-4368-ad4c-f39ee52aa541

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_f4.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainBoundaryPrefixChain
import Definitions.hex_2a.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainCycleRetractionOfLinkExact
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_SeqCx_bd_mem_supported_of_eraseIdx
import Theorems.hex_ac.hex_bb.Thm_GlobalTheory_SeqCx_mapDomain_mem_supported_of_maps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open Classical
noncomputable section
open GlobalTheory GlobalTheory.SeqCx
namespace GlobalTheory.SeqCx
theorem _root_.solution {V : Type} (τ : List V) {A B : Set (List V)}
    (h : ∀ w ∈ A, ∀ i < τ.length, τ.eraseIdx i ++ w ∈ B) {y : List V →₀ ℤ}
    (hy : y ∈ Finsupp.supported ℤ ℤ A) :
    (y.sum fun w a => a • Finsupp.mapDomain (fun σ => σ ++ w) (bd V (Finsupp.single τ 1)))
      ∈ Finsupp.supported ℤ ℤ B := by
  refine Submodule.finsuppSum_mem ℤ _ y _ fun w hw => Submodule.smul_mem _ _ ?_
  have hwA : w ∈ A := (Finsupp.mem_supported ℤ y).1 hy (Finsupp.mem_support_iff.2 hw)
  have hb : bd V (Finsupp.single τ 1) ∈
      Finsupp.supported ℤ ℤ {σ | ∃ i < τ.length, σ = τ.eraseIdx i} := by
    refine bd_mem_supported_of_eraseIdx (A := {τ}) ?_ (Finsupp.single_mem_supported ℤ 1 (Set.mem_singleton τ))
    intro l hl i hi
    obtain rfl := Set.mem_singleton_iff.1 hl
    exact ⟨i, hi, rfl⟩
  refine mapDomain_mem_supported_of_maps _ ?_ hb
  intro σ hσ
  obtain ⟨i, hi, rfl⟩ := hσ
  exact h w hwA i hi
end GlobalTheory.SeqCx
