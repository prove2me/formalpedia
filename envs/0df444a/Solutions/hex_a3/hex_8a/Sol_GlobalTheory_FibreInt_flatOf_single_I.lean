-- Prove2me | solution 1 for GlobalTheory.FibreInt.flatOf_single_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:19:39.620127+00:00
-- url     : https://prove2.me/submissions/6f20b20e-1496-47ed-81f4-f226978e2758

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapFlatDerivativeStatement
import Definitions.hex_34.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgePowerEqFactorialDetStatement
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginaryStatement
import Definitions.hex_18.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormFibreIntegralEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FibreInt
namespace GlobalTheory.FibreInt
theorem _root_.solution {g : ℕ} (τ0 : Matrix (Fin g) (Fin g) ℂ) (i : Fin g) :
    flatOf τ0 (Pi.single i Complex.I) = Sum.elim ((τ0.map Complex.im)⁻¹ i)
      (-((τ0.map Complex.im)⁻¹ i ᵥ* τ0.map Complex.re)) := by
  have h1 : (fun k => ((Pi.single i Complex.I : Fin g → ℂ) k).im) = Pi.single i (1 : ℝ) := by
    ext k; by_cases h : k = i <;> simp [h]
  have h2 : (fun k => ((Pi.single i Complex.I : Fin g → ℂ) k).re) = 0 := by
    ext k; by_cases h : k = i <;> simp [h]
  simp only [flatOf, h1, h2, Matrix.single_one_vecMul, zero_sub]
  rfl
end GlobalTheory.FibreInt
