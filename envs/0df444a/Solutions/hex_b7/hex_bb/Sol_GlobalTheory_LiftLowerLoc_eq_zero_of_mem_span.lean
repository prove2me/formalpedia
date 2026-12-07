-- Prove2me | solution 1 for GlobalTheory.LiftLowerLoc.eq_zero_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:01.442112+00:00
-- url     : https://prove2.me/submissions/98a9f5af-496c-4cfc-a2bb-5550b183a549

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_99.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatPartitionOfUnity
import Definitions.hex_87.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRankDeficientReduction
import Definitions.hex_08.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemSpan
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeilM GlobalTheory.SplitFlip
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.LiftLowerLoc
namespace GlobalTheory.LiftLowerLoc
theorem _root_.solution {X : Type} [TopologicalSpace X] (φ : GlobalTheory.WeilM.SB X →ₗ[ℂ] ℂ) (G : Set (X → ℂ))
    (hG : ∀ g ∈ G, ∃ hg : g ∈ GlobalTheory.WeilM.SB X, φ ⟨g, hg⟩ = 0) (Ψ : GlobalTheory.WeilM.SB X)
    (hΨ : Ψ.1 ∈ Submodule.span ℂ G) : φ Ψ = 0 := by
  have hle : Submodule.span ℂ G ≤ (LinearMap.ker φ).map (GlobalTheory.WeilM.SB X).subtype := by
    refine Submodule.span_le.2 fun g hg => ?_
    obtain ⟨hg', h0⟩ := hG g hg
    exact ⟨⟨g, hg'⟩, h0, rfl⟩
  obtain ⟨y, hy, hy'⟩ := hle hΨ
  have : y = Ψ := Subtype.ext hy'
  rw [← this]; exact hy
end GlobalTheory.LiftLowerLoc
