-- Prove2me | solution 1 for GlobalTheory.KZ.LevelOneFrac.eventually_nhdsNE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:41:01.062128+00:00
-- url     : https://prove2.me/submissions/cf958ea3-0206-4f51-a284-761fcee3b5b9

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_b2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariant
import Theorems.hex_e1.hex_69.Thm_P2M_GlobalTheory_KZ_LevelOneFrac_isOpen_Hs__9e8bfd66f340

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.LevelOneFrac
open Filter Topology Polynomial
namespace GlobalTheory.KZ.LevelOneFrac
theorem _root_.solution {P : ℂ → Prop} (h : ∀ᶠ w in codiscreteWithin Hs, P w) {z : ℂ} (hz : z ∈ Hs) :
    ∀ᶠ w in 𝓝[≠] z, P w := by
  rw [Filter.Eventually, mem_codiscreteWithin] at h
  have h1 := Filter.disjoint_principal_right.1 (h z hz)
  have h2 : ∀ᶠ w in 𝓝[≠] z, w ∈ Hs := nhdsWithin_le_nhds (isOpen_Hs'.mem_nhds hz)
  filter_upwards [h1, h2] with w hw1 hw2
  by_contra hP
  exact hw1 ⟨hw2, hP⟩
end GlobalTheory.KZ.LevelOneFrac
