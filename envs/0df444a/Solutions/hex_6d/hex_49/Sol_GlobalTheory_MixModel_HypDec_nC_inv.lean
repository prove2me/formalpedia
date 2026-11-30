-- Prove2me | solution 1 for GlobalTheory.MixModel.HypDec.nC_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:46:23.392584+00:00
-- url     : https://prove2.me/submissions/2c489878-05ba-45e5-b3b4-3a917ffd17d3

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
import Theorems.hex_a6.hex_07.Thm_GlobalTheory_MixModel_HypDec_nC_zero
import Theorems.hex_6d.hex_d0.Thm_GlobalTheory_MixModel_HypDec_nC_add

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
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
variable (b : Mx D ρ S₀.rank) (c : skewA D ρ)
namespace GlobalTheory.MixModel.HypDec
theorem _root_.solution : (d.nC c)⁻¹ = d.nC (-c) := by
  rw [inv_eq_iff_mul_eq_one, ← nC_add, add_neg_cancel, nC_zero]
end GlobalTheory.MixModel.HypDec
