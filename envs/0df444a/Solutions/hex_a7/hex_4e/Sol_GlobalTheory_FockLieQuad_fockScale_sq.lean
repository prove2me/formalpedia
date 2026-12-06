-- Prove2me | solution 1 for GlobalTheory.FockLieQuad.fockScale_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:24:29.27168+00:00
-- url     : https://prove2.me/submissions/4ed0e9bd-b623-47a1-b6e8-3e68b4dfd3e7

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_44.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOInjective
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_be.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitianStatement
import Definitions.hex_3a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtHeisenbergMatrixCoeffRealLineSkewStatement
import Definitions.hex_d9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockOperatorActsByNoncompactQuadraticOps
import Theorems.hex_61.hex_bf.Thm_Formalism_L2_Theta_xi_zero_im_pos
import Theorems.hex_04.hex_9f.Thm_GlobalTheory_OrientedRealForm_realPlace_imaginaryGenerator_re_eq_zero
import Theorems.hex_48.hex_39.Thm_GlobalTheory_RealSymplForm_realPlace_imaginaryGenerator_re_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FockLieQuad
open Complex MvPolynomial
open scoped ComplexConjugate
open GlobalTheory.FockCompare GlobalTheory.FockIndep GlobalTheory.OrientedHeis
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T V W : HSp D}
namespace GlobalTheory.FockLieQuad
theorem _root_.solution (τ : D.what₂.Tau) :
    (fockScale D τ : ℂ) * fockScale D τ = 8 * Real.pi * (tauE D τ D.host.xi0).im := by
  have h1 := xi_zero_im_pos D τ
  have h2 : ‖tauE D τ D.host.xi0‖ = (tauE D τ D.host.xi0).im := by
    rw [← Complex.abs_im_eq_norm.2 (GlobalTheory.OrientedRealForm.realPlace_imaginaryGenerator_re_eq_zero τ), abs_of_pos h1]
  have h3 := Real.mul_self_sqrt (x := 2 * Real.pi * (tauE D τ D.host.xi0).im) (by positivity)
  have h4 : fockScale D τ * fockScale D τ = 8 * Real.pi * (tauE D τ D.host.xi0).im := by
    rw [fockScale, h2]; linear_combination 4 * h3
  exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) h4
end GlobalTheory.FockLieQuad
