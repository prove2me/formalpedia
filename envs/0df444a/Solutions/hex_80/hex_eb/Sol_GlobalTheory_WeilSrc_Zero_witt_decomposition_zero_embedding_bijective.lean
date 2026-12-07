-- Prove2me | solution 1 for GlobalTheory.WeilSrc.Zero.witt_decomposition_zero_embedding_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:27:49.290202+00:00
-- url     : https://prove2.me/submissions/85e996b3-cbb5-4598-a604-aac5000278e6

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_72.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctions
import Definitions.hex_51.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumTransportSourceRationalIsometry
import Theorems.hex_ef.hex_9d.Thm_GlobalTheory_WeilSrc_Zero_witt_decomposition_zero_embedding_left_inverse
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_injective
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.WeilSrc
variable {D : D7}
open GlobalTheory.WeilSrc.Zero
variable {S S₀ : HSp D} (d : HypDec S S₀ 0)
namespace GlobalTheory.WeilSrc.Zero
theorem _root_.solution : Function.Bijective d.emb0 :=
  ⟨d.wittDecomp_anisotropicEmbedding_injective, fun k => ⟨back d k, witt_decomposition_zero_embedding_left_inverse d k⟩⟩
end GlobalTheory.WeilSrc.Zero
