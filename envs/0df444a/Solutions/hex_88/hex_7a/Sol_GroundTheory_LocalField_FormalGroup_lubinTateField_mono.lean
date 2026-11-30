-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.lubinTateField_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:13:05.922578+00:00
-- url     : https://prove2.me/submissions/7a8f8697-a429-4bfc-a7d3-fff8c03885fa

import Mathlib
import Definitions.hex_94.hex_bb.Def_GroundTheory_LocalFields_LubinTateTower
import Definitions.hex_18.hex_99.Def_GroundTheory_LocalFields_LubinTatePrimitive
import Theorems.hex_3a.hex_6e.Thm_GroundTheory_LocalField_FormalGroup_lubinTateTorsion_mono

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
open IntermediateField
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial Topology
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f g : PowerSeries 𝒪[K]}
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (hf : IsLubinTateSeries π f) {m n : ℕ} (h : m ≤ n) :
    lubinTateField Ω hπ hf m ≤ lubinTateField Ω hπ hf n := by
  rw [lubinTateField, adjoin_le_iff]
  rintro _ ⟨x, hx, rfl⟩
  exact val_mem_lubinTateField hπ hf (lubinTateTorsion_mono hπ hf h hx)
end GroundTheory.LocalField.FormalGroup
