-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSq.lam_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:10:15.974945+00:00
-- url     : https://prove2.me/submissions/56c12224-5be9-46a8-8a05-68853c50110e

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeSum
import Definitions.hex_f7.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalType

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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift toReal)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSq
open GroundTheory.Automorphic.AdelicGLn GroundTheory.Automorphic.GL2Classical UpperHalfPlane
namespace GlobalTheory.CompanionTheory.RSq
theorem _root_.solution {p : ℕ} (hp : 0 < p) (k : ℕ) :
    (p : ℝ) ^ (1 - (k : ℝ) / 2) = (Real.sqrt (p : ℝ)⁻¹) ^ k * p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : (Real.sqrt (p : ℝ)⁻¹) ^ k = (p : ℝ) ^ (-((k : ℝ) / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.inv_rpow hp'.le,
      ← Real.rpow_neg hp'.le]
    congr 1
    ring
  rw [h1, sub_eq_add_neg, Real.rpow_add hp', Real.rpow_one]
  ring
end GlobalTheory.CompanionTheory.RSq
