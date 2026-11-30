-- Prove2me | solution 1 for GroundTheory.LocalField.exists_sub_coe_mem_span_ltEisenstein
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:15:32.712298+00:00
-- url     : https://prove2.me/submissions/77daad22-dfef-4277-a4a9-2e8a8b3d8288

import Mathlib
import Definitions.hex_ff.hex_35.Def_GroundTheory_LocalFields_LubinTateReciprocity_TwistedPoint
import Definitions.hex_82.hex_ae.Def_GroundTheory_LocalFields_CompletedUnramified
import Definitions.hex_94.hex_bb.Def_GroundTheory_LocalFields_LubinTateTower
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Definitions.hex_96.hex_ae.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_DescentPowerSubgroups
import Definitions.hex_3b.hex_bf.Def_GroundTheory_LocalFields_LubinTateReciprocity_Descent
import Theorems.hex_81.hex_05.Thm_GroundTheory_LocalField_isDistinguishedAt_ltEisenstein
import Theorems.hex_d4.hex_23.Thm_GroundTheory_LocalField_isAdicComplete_integer
import Theorems.hex_c4.hex_a2.Thm_GroundTheory_LocalField_rootEval_coe
import Theorems.hex_50.hex_a3.Thm_GroundTheory_LocalField_rootEval_eq_rootEval_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup
open scoped Topology
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]} (hπ : Irreducible π) (m : ℕ)
include hπ
namespace GroundTheory.LocalField
theorem _root_.solution (G : 𝒪[K]⟦X⟧) :
    ∃ h : Polynomial 𝒪[K], G - (h : 𝒪[K]⟦X⟧) ∈ Ideal.span {((ltEisenstein π m : Polynomial 𝒪[K]) :
      𝒪[K]⟦X⟧)} := by
  have := isAdicComplete_integer K
  have hP := isDistinguishedAt_ltEisenstein hπ m
  obtain ⟨h, hh⟩ := AdjoinRoot.mk_surjective (rootEval hP G)
  exact ⟨h, (rootEval_eq_rootEval_iff hP G h).mp (by rw [rootEval_coe, hh])⟩
end GroundTheory.LocalField
