-- Prove2me | solution 2 for GlobalTheory.SlopeRec.T_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:22:21.613457+00:00
-- url     : https://prove2.me/submissions/53f5833b-a0bb-4d5f-aee5-05947c0e074c

import Mathlib
import Definitions.hex_0d.hex_31.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundOfConditionsWithErrorForFrames
import Definitions.hex_5a.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DescentConstants
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_07.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AMiEqAMinusQ
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_36.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaExponentIdentities
import Theorems.hex_3d.hex_0f.Thm_GlobalTheory_SlopeRec_ppTsq_nonneg
import Theorems.hex_aa.hex_30.Thm_GlobalTheory_SlopeRec_pageOf_PPT_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SlopeRec
open NumberField Finset Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (Q : ParamsT D L P)
namespace GlobalTheory.SlopeRec
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] (F : SlopeBoundLiftData K (pageOf Q)) (h : F.DY = dY D) :
    F.T = tR Q := by
  rw [SlopeBoundLiftData.T, pageOf_PPT_sq, h, tR, tN, ← Int.cast_natCast, Int.natCast_ceil_eq_ceil]
  · rfl
  · have := ppTsq_nonneg Q
    positivity
end GlobalTheory.SlopeRec
