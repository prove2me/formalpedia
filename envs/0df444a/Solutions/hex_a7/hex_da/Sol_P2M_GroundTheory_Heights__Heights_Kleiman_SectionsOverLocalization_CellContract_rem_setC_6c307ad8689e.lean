-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_setC_6c307ad8689e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:40:27.474134+00:00
-- url     : https://prove2.me/submissions/8b08045f-243e-4f98-a533-078f2b063876

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
import Theorems.hex_26.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_apply_of_ne_a309565ccf21
import Theorems.hex_e7.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_apply_self_aba04919264c
import Theorems.hex_ce.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_setC_apply_mem_293de974b8f0
import Theorems.hex_3e.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_setC_apply_not_mem_8e82f9d38b04

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
noncomputable section
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
omit [Fintype K]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
theorem _root_.solution {c : ∀ k, ι k} {T : Finset K} {I : ∀ k, Finset (ι k)} {l : K} (i : ι l) (hl : l ∉ T) :
    setC c T (rem I ⟨l, i⟩) = rem (setC c T I) ⟨l, i⟩ := by
  funext j
  by_cases hj : j ∈ T
  · have : j ≠ l := fun e => hl (e ▸ hj)
    rw [setC_apply_mem hj, rem_apply_of_ne i this, setC_apply_mem hj]
  · rw [setC_apply_not_mem hj]
    by_cases hjl : j = l
    · subst hjl; rw [rem_apply_self, rem_apply_self, setC_apply_not_mem hj]
    · rw [rem_apply_of_ne i hjl, rem_apply_of_ne i hjl, setC_apply_not_mem hj]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
