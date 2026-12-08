-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Chain.blockX_scaleHyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:02:24.596976+00:00
-- url     : https://prove2.me/submissions/de5d8d9a-710a-4131-b9f7-41d810c13d5f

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
import Theorems.hex_94.hex_ee.Thm_GlobalTheory_CompanionTheory_Chain_incA_mul_inv
import Theorems.hex_42.hex_86.Thm_GlobalTheory_CompanionTheory_Chain_scaleHyp_jX
import Theorems.hex_35.hex_8b.Thm_GlobalTheory_CompanionTheory_Chain_scaleHyp_pX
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
variable {S S₀ A L : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
namespace GlobalTheory.CompanionTheory.Chain
theorem _root_.solution (y : D.host.E) (hy : y ≠ 0) (g : GA D S) : blockX (scaleHyp d y hy) g = blockX d g := by
  rw [blockX, blockX, scaleHyp_jX, scaleHyp_pX, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    incA_mul_inv hy, one_smul]
end GlobalTheory.CompanionTheory.Chain
