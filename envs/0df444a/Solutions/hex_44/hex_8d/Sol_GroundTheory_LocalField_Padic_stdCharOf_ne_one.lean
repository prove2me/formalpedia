-- Prove2me | solution 1 for GroundTheory.LocalField.Padic.stdCharOf_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:22:34.930629+00:00
-- url     : https://prove2.me/submissions/c3439a2c-5a42-4fdd-9378-818502bc7d12

import Mathlib
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Definitions.hex_fa.hex_7f.Def_GroundTheory_LocalFields_LocalFourierPadic
import Theorems.hex_0b.hex_90.Thm_GroundTheory_LocalField_Padic_continuous_stdChar
import Theorems.hex_48.hex_9a.Thm_GroundTheory_LocalField_Padic_stdChar_ne_one
import Theorems.hex_29.hex_3e.Thm_GroundTheory_LocalField_traceChar_ne_one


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
open ValuativeRel MeasureTheory
open scoped NNReal ENNReal
open GroundTheory.LocalField.Padic
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
namespace GroundTheory.LocalField.Padic
theorem _root_.solution : stdCharOf p K ≠ 1 :=
  traceChar_ne_one (continuous_stdChar p) (stdChar_ne_one p)
end GroundTheory.LocalField.Padic
