-- Prove2me | solution 1 for GroundTheory.LocalField.lowerIndex_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:58:28.867106+00:00
-- url     : https://prove2.me/submissions/c8feb89f-e579-4852-8850-4ea359a3645d

import Mathlib
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
import Theorems.hex_84.hex_c6.Thm_GroundTheory_LocalField_lowerIndex_autCongr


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
namespace GroundTheory.LocalField
theorem _root_.solution (σ τ : L ≃ₐ[K] L) : lowerIndex K L (τ * σ * τ⁻¹) = lowerIndex K L σ := by
  rw [← lowerIndex_autCongr τ σ]
  congr 1
end GroundTheory.LocalField
