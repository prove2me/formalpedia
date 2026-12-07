-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftCuspidality.unipotent_mul_torus_commute
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T10:03:44.339367+00:00
-- url     : https://prove2.me/submissions/eb673611-400a-49e5-b79a-7d3c6ee26b7d

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_ed.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspidality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftCuspidality
open Ad3 Ad3.R
theorem solution (a : Jd) (x : 𝔸[ℚ]) :
    (uni2 x * dg2 a 1 : G2) = dg2 a 1 * uni2 (((a⁻¹ : Jd) : 𝔸[ℚ]) * x) := by
  apply Units.ext
  have ha : (a : 𝔸[ℚ]) * ((a⁻¹ : Jd) : 𝔸[ℚ]) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uni2, dg2, Matrix.mul_apply, Fin.sum_univ_two, ← mul_assoc, ha]
