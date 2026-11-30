-- Prove2me | solution 1 for GlobalTheory.FrobeniusCharacterNorms.rpow_exp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:09:19.031745+00:00
-- url     : https://prove2.me/submissions/2c21e0c6-7830-418d-91d3-8bfaae805d60

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_13.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedFrobeniusEigenUnit
import Definitions.hex_d5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthWeightStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrobeniusCharacterNorms
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace GlobalTheory.FrobeniusCharacterNorms
theorem _root_.solution {q x y : ℝ} (hq : 1 < q) (h : q ^ x = q ^ y) : x = y := by
  have h2 := congrArg Real.log h
  rw [Real.log_rpow (by linarith), Real.log_rpow (by linarith)] at h2
  exact mul_right_cancel₀ (ne_of_gt (Real.log_pos hq)) h2
end GlobalTheory.FrobeniusCharacterNorms
