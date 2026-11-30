-- Prove2me | solution 1 for GroundTheory.LocalField.artinCharacter_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:31:13.170233+00:00
-- url     : https://prove2.me/submissions/9eeac4bd-cc92-4f21-9bf8-1099b8240246

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Theorems.hex_08.hex_cd.Thm_GroundTheory_LocalField_differentExponent_eq_sum_toNat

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
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L]
namespace GroundTheory.LocalField
theorem _root_.solution :
    artinCharacter K L 1 = ((residueDegree K L * differentExponent K L : ℕ) : ℤ) := by
  classical
  unfold artinCharacter
  rw [if_pos rfl, differentExponent_eq_sum_toNat]
end GroundTheory.LocalField
