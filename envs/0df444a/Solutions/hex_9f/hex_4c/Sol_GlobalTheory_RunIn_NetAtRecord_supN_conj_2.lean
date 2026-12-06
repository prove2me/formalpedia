-- Prove2me | solution 2 for GlobalTheory.RunIn.NetAtRecord.supN_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:44:40.896521+00:00
-- url     : https://prove2.me/submissions/916b1fb0-9b2a-4b88-a055-a8a6dce58b10

import Mathlib
import Definitions.hex_71.hex_37.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNetDataFromHalfConjugateEmbeddingsStatement
import Definitions.hex_a0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsScalarEvaluationsCuspFormsFiniteNetStatement
import Definitions.hex_f5.hex_06.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_InnerEuclideanEmbeddingEqAverage
import Definitions.hex_9c.hex_0c.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAtExtExtAll
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_51.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SubMulPf
import Definitions.hex_0f.hex_f0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupNormFromNet
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_ff.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NetDataExists
import Theorems.hex_a0.hex_b0.Thm_GlobalTheory_RunIn_NetAtRecord_goodOf_conj
import Theorems.hex_cb.hex_d5.Thm_GlobalTheory_NetNormExamples_goodOf_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.NetNorms NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.RunIn
open GlobalTheory GlobalTheory.RunIn GlobalTheory.RunIn.NetAtRecord
namespace GlobalTheory.RunIn.NetAtRecord
theorem _root_.solution {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (w : WeightFamilies.Wt D j) (σ : T.Q.c.F →+* ℂ)
    (F : (recB h.toLawsCore).Cusp j w) :
    (recB h.toLawsCore).supN j w (ComplexEmbedding.conjugate σ) F = (recB h.toLawsCore).supN j w σ F := by
  have e : T.Ns j w (ComplexEmbedding.conjugate σ) = T.Ns j w σ := by
    funext f
    unfold Core.Ns
    rw [goodOf_conj]
  change cutN T.C T.Ns j w (ComplexEmbedding.conjugate σ) F = cutN T.C T.Ns j w σ F
  unfold cutN
  rw [e]
end GlobalTheory.RunIn.NetAtRecord
