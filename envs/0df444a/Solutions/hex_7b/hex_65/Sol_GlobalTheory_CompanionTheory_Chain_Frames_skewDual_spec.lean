-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Chain.Frames.skewDual_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:40:50.057609+00:00
-- url     : https://prove2.me/submissions/2922feb4-20ba-4c9e-9485-5ef4c8adfe69

import Mathlib
import Definitions.hex_10.hex_ea.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_IsOrthSplit
import Definitions.hex_11.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NormalFrame0
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsGLSubmatrix
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesExistG2OfStandardLattices
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomain
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharOfTrace
import Definitions.hex_5e.hex_31.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_WittDecompositionZeroSectionEmbedEqOne
import Theorems.hex_2c.hex_eb.Thm_GlobalTheory_DualPairCheck_star_purely_imaginary_eq_neg
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mi MeasureTheory NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Doubling
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.CompanionTheory.Chain.Frames
variable (F : Frames D)
variable {j : ℕ} (hj : j < D.R.m)
include hj
variable {r : ℕ} (hr : r = rho D j)
include hr
namespace GlobalTheory.CompanionTheory.Chain.Frames
theorem _root_.solution : (-D.host.xi0) • ((F.skewDual j r)ᴴ * (D.sp.Y j).gram * F.colMat j r) = 1 := by
  rw [skewDual, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, F.dual_col hj hr, smul_smul, star_inv₀,
    GlobalTheory.DualPairCheck.star_purely_imaginary_eq_neg, mul_inv_cancel₀ (neg_ne_zero.2 xi_zero_ne_zero), one_smul]
end GlobalTheory.CompanionTheory.Chain.Frames
