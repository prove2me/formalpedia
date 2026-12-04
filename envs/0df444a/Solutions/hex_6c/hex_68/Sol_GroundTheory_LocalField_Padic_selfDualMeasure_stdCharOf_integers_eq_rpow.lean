-- Prove2me | solution 1 for GroundTheory.LocalField.Padic.selfDualMeasure_stdCharOf_integers_eq_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:08:38.094147+00:00
-- url     : https://prove2.me/submissions/8891a680-83af-4850-8833-1a0cfccc139d

import Mathlib
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Definitions.hex_fa.hex_7f.Def_GroundTheory_LocalFields_LocalFourierPadic
import Theorems.hex_1a.hex_b9.Thm_GroundTheory_LocalField_Padic_addCharConductor_stdCharOf
import Theorems.hex_dd.hex_06.Thm_GroundTheory_LocalField_selfDualMeasure_integers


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
variable [MeasurableSpace K] [BorelSpace K]
namespace GroundTheory.LocalField.Padic
theorem _root_.solution :
    selfDualMeasure (stdCharOf p K) (𝒪[K] : Set K) =
      ((residueCard K : ℝ≥0) ^ (-(differentExponent ℚ_[p] K : ℝ) / 2) : ℝ≥0) := by
  rw [selfDualMeasure_integers, addCharConductor_stdCharOf]
  push_cast
  rfl
end GroundTheory.LocalField.Padic
