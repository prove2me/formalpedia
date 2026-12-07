-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.inv_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:16.387127+00:00
-- url     : https://prove2.me/submissions/0533d0b7-44a7-4bf6-a04a-db5532b7e405

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b0.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegralAbsoluteConvergence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.Automorphic
open GroundTheory.Automorphic.Adele2
open Ad3 Ad3.R
open scoped NumberField.AdeleRing
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg
namespace GlobalTheory.CompanionTheory.RankinSelberg
theorem _root_.solution (g : G2) : ((g⁻¹ : G2) : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) =
    (((GeneralLinearGroup.det g)⁻¹ : (𝔸[ℚ])ˣ) : 𝔸[ℚ]) • (g : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]).adjugate := by
  have h : (g : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]).det = ((GeneralLinearGroup.det g : (𝔸[ℚ])ˣ) : 𝔸[ℚ]) := rfl
  rw [Matrix.coe_units_inv, Matrix.inv_def, h, Ring.inverse_unit]
end GlobalTheory.CompanionTheory.RankinSelberg
