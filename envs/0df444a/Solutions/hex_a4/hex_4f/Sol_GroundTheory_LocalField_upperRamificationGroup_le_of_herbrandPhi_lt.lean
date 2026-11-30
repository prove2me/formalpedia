-- Prove2me | solution 1 for GroundTheory.LocalField.upperRamificationGroup_le_of_herbrandPhi_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:35:32.095252+00:00
-- url     : https://prove2.me/submissions/90e9abac-928a-4774-b0e9-1b9c1367624f

import Mathlib
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_fc.hex_81.Thm_GroundTheory_LocalField_herbrandPsi_strictMono
import Theorems.hex_e8.hex_d0.Thm_GroundTheory_LocalField_lowerRamificationGroup_antitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]
omit [IsGalois K L]
namespace GroundTheory.LocalField
theorem _root_.solution {j : ℕ} {w : ℝ} (hw : herbrandPhi K L j < w) :
    upperRamificationGroup K L w ≤ lowerRamificationGroup K L ((j : ℤ) + 1) := by
  have hψ : (j : ℝ) < herbrandPsi K L w := by
    rw [← herbrandPsi_herbrandPhi (K := K) (L := L) (j : ℝ)]
    exact herbrandPsi_strictMono hw
  show lowerRamificationGroup K L ⌈herbrandPsi K L w⌉ ≤ _
  exact lowerRamificationGroup_antitone K L (Int.add_one_le_iff.mpr (Int.lt_ceil.mpr hψ))
end GroundTheory.LocalField
