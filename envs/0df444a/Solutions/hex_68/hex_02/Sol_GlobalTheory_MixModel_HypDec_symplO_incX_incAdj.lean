-- Prove2me | solution 1 for GlobalTheory.MixModel.HypDec.symplO_incX_incAdj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:58:54.026892+00:00
-- url     : https://prove2.me/submissions/e233b643-c1ad-435e-a6f4-0fd9c8b94caf

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompact
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_f6.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ContinuousResTSymm
import Definitions.hex_4d.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompProjAnisotropicAnisotropicEmbedding
import Definitions.hex_b7.hex_83.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittHyperbolicAnisotropicCommuteLevi
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Theorems.hex_6a.hex_bd.Thm_GlobalTheory_MixModel_pairT_adj
import Theorems.hex_2f.hex_f2.Thm_GlobalTheory_MixModel_HypDec_incAdj_apply
import Theorems.hex_05.hex_ee.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_trace0Unit_mul_conj_neg_inv
import Theorems.hex_53.hex_0c.Thm_GlobalTheory_MixModel_HypDec_hO_incX_incY
import Theorems.hex_86.hex_0e.Thm_GlobalTheory_MixModel_mul_trace_smul
import Theorems.hex_6c.hex_ba.Thm_GlobalTheory_MixModel_symplO_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixModel
variable {D : D7}
open GlobalTheory.MixModel.HypDec
variable {T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (S : HSp D)
namespace GlobalTheory.MixModel.HypDec
theorem _root_.solution (ξ : Mx D ρ S.rank) (y : Mx D S.rank ρ) :
    symplO S T (d.incX S ξ) (d.incAdj S y) = Algebra.trace (AF D.host.F) (AE D) (y ⬝ ξ).trace := by
  rw [symplO_eq, incAdj_apply, hO_incX_incY, pairT_adj]
  exact congrArg _ (mul_trace_smul wittDecomp_trace0Unit_mul_conj_neg_inv _)
end GlobalTheory.MixModel.HypDec
