-- Prove2me | solution 1 for GroundTheory.LocalField.Padic.selfDualMeasure_stdCharOf_integers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:39:09.119162+00:00
-- url     : https://prove2.me/submissions/3088ec57-eef5-41ef-bffe-fdf70174ec73

import Mathlib
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Definitions.hex_fa.hex_7f.Def_GroundTheory_LocalFields_LocalFourierPadic
import Theorems.hex_bd.hex_de.Thm_GroundTheory_LocalField_card_quotient_differentIdeal
import Theorems.hex_6c.hex_68.Thm_GroundTheory_LocalField_Padic_selfDualMeasure_stdCharOf_integers_eq_rpow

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
      ((Nat.card (𝒪[K] ⧸ differentIdeal 𝒪[ℚ_[p]] 𝒪[K]) : ℝ≥0) ^ (-(1 / 2 : ℝ)) : ℝ≥0) := by
  rw [selfDualMeasure_stdCharOf_integers_eq_rpow, card_quotient_differentIdeal, Nat.cast_pow,
    ← NNReal.rpow_natCast, ← NNReal.rpow_mul]
  congr 2
  ring
end GroundTheory.LocalField.Padic
