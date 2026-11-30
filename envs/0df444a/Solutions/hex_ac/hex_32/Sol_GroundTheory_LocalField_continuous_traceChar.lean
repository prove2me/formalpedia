-- Prove2me | solution 1 for GroundTheory.LocalField.continuous_traceChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:45:46.743728+00:00
-- url     : https://prove2.me/submissions/69872464-a1e6-46d8-b4b0-de13dd697ca1

import Mathlib
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_a9.hex_b5.Def_GroundTheory_LocalFields_LocalFourierExistence
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Theorems.hex_80.hex_71.Thm_GroundTheory_LocalField_isTrivialOn_traceChar_iff
import Theorems.hex_f7.hex_97.Thm_GroundTheory_LocalField_continuous_of_isTrivialOn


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
open ValuativeRel
open scoped nonZeroDivisors
attribute [local instance high] FaithfulSMul.to_isTorsionFree
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [ValuativeRel K] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension K L]
variable [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FiniteDimensional K L]
variable {ψ : AddChar K Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
include hψ hψ1
variable [Algebra.IsSeparable K L]
namespace GroundTheory.LocalField
theorem _root_.solution : Continuous (traceChar L ψ) :=
  continuous_of_isTrivialOn ((isTrivialOn_traceChar_iff hψ hψ1 _).mpr le_rfl)
end GroundTheory.LocalField
