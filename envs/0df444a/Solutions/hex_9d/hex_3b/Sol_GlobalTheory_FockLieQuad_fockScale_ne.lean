-- Prove2me | solution 1 for GlobalTheory.FockLieQuad.fockScale_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:31:07.570124+00:00
-- url     : https://prove2.me/submissions/95ba0d04-826a-43e6-beaa-bedec16ee9ef

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_44.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOInjective
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_be.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitianStatement
import Definitions.hex_3a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtHeisenbergMatrixCoeffRealLineSkewStatement
import Definitions.hex_d9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockOperatorActsByNoncompactQuadraticOps
import Theorems.hex_a7.hex_4e.Thm_GlobalTheory_FockLieQuad_fockScale_sq
import Theorems.hex_61.hex_bf.Thm_Formalism_L2_Theta_xi_zero_im_pos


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
theorem _root_.solution (τ : D.what₂.Tau) : (fockScale D τ : ℂ) ≠ 0 := by
  intro h
  have h1 := fockScale_sq (D := D) τ
  have h2 := xi_zero_im_pos D τ
  rw [h, mul_zero] at h1
  have h3 : (0 : ℝ) = 8 * Real.pi * (tauE D τ D.host.xi0).im := by exact_mod_cast h1
  have : (0 : ℝ) < 8 * Real.pi * (tauE D τ D.host.xi0).im := by positivity
  exact this.ne h3
end GlobalTheory.FockLieQuad
