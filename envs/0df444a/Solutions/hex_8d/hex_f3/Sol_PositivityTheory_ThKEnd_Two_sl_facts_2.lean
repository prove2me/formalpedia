-- Prove2me | solution 2 for PositivityTheory.ThKEnd.Two.sl_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:45:59.946931+00:00
-- url     : https://prove2.me/submissions/37152f40-e35e-4d6d-8420-f89b9173d719

import Definitions.hex_32.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_NonarchFiniteAdeleRing
import Definitions.hex_74.hex_ce.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StabClosed
import Definitions.hex_aa.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterOfIdeleClass
import Definitions.hex_66.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TensorIdeleNormalizedAbsIdeleHalfAtInfinity
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_4d.hex_8a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_AeFacts
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space
import Theorems.hex_9c.hex_7c.Thm_GroundTheory_Automorphic_AdelicGLn_locallyCompactSpace
import Theorems.hex_fe.hex_82.Thm_GroundTheory_Automorphic_AdelicGLn_t2Space
import Theorems.hex_f8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_t2Space
import Theorems.hex_10.hex_69.Thm_GroundTheory_Global_IdeleGroup_t2Space
import Theorems.hex_da.hex_2a.Thm_PositivityTheory_ThKEnd_Two_closedEmb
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open scoped TensorProduct NNReal Matrix MatrixGroups Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp
open GlobalTheory.Eis.Conv (halfE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {d : ℕ}
namespace PositivityTheory.ThKEnd.Two
theorem _root_.solution {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R]
    [SecondCountableTopology R] : LocallyCompactSpace SL(2, R) ∧ SecondCountableTopology SL(2, R) ∧ T2Space SL(2, R) :=
  haveI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) R) := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → R))
  haveI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) R) := inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → R))
  ⟨closedEmb.locallyCompactSpace, closedEmb.isEmbedding.secondCountableTopology, closedEmb.isEmbedding.t2Space⟩
end PositivityTheory.ThKEnd.Two
