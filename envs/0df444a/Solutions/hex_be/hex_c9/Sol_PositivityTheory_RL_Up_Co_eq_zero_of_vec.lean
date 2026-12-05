-- Prove2me | solution 1 for PositivityTheory.RL.Up.Co.eq_zero_of_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:49:09.582472+00:00
-- url     : https://prove2.me/submissions/20b998e7-5009-43e6-9849-46eac975fb79

import Mathlib
import Definitions.hex_cf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharLocalComponentNeOne
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_75.hex_bb.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieB
import Definitions.hex_76.hex_c2.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieD
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_dc.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieE
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_d8.hex_ba.Thm_PositivityTheory_RL_SeminormBoundRestriction_at_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical RealInnerProductSpace Real SchwartzMap
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealWeil Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open PositivityTheory.RL.Up.Co
variable {l : Type} [Fintype l] (c : Co F κ l)
namespace PositivityTheory.RL.Up.Co
theorem _root_.solution {p : (κ → AF F) × (κ → AF F)} (hp : At (evI F) p) (h : c.vec p = 0) : p = 0 := by
  have key : ∀ a : κ → AF F, At (evI F) a → (fun i => evI F (a i)) = 0 → a = 0 := fun a ha h0 => funext fun i =>
    Prod.ext ((InfiniteAdeleRing.ringEquiv_mixedSpace F).map_eq_zero_iff.1 (congrFun h0 i)) ((SeminormBoundRestriction.at_iff a).1 ha i)
  refine Prod.ext (key _ (fun a ha => congrArg Prod.fst (hp a ha)) ?_) (key _ (fun a ha => congrArg Prod.snd (hp a ha)) ?_)
  · exact c.e1.map_eq_zero_iff.1 (congrArg pPart h)
  · exact c.e2.map_eq_zero_iff.1 (congrArg qPart h)
end PositivityTheory.RL.Up.Co
