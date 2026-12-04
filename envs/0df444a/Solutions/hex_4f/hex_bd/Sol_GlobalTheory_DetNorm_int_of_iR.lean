-- Prove2me | solution 1 for GlobalTheory.DetNorm.int_of_iR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:59:51.784583+00:00
-- url     : https://prove2.me/submissions/6a37eb59-977f-4b18-8671-880ecba19653

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_47.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneTmulSmulEqAddOfAlgebraMapEqAdd
import Theorems.hex_a7.hex_ea.Thm_GlobalTheory_DetNorm_int_of_locMap
import Theorems.hex_f5.hex_ef.Thm_GlobalTheory_DetNorm_cpt_iR
import Theorems.hex_51.hex_b9.Thm_GlobalTheory_QNorm_places_over
import Theorems.hex_fd.hex_a2.Thm_GlobalTheory_StdFrames_mem_OA_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.DetNorm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdFrames GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices Formalism.BasicNotions.Examples₂ Formalism.IndefR.Datum
variable {D : D7}
namespace GlobalTheory.DetNorm
theorem _root_.solution {a : FiniteAdeleRing (𝓞 D.host.F) D.host.F} (h : iR D a ∈ OA D) (v : HeightOneSpectrum (𝓞 D.host.F)) :
    a v ∈ v.adicCompletionIntegers D.host.F := by
  obtain ⟨Q, rfl⟩ := (GlobalTheory.QNorm.places_over D.host.F D.host.E).2.1 v
  exact int_of_locMap Q _ (cpt_iR Q a ▸ (mem_OA_iff _).1 h Q)
end GlobalTheory.DetNorm
