-- Prove2me | solution 1 for GlobalTheory.T.archimedean_level_subgroup_closed_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:58:41.914161+00:00
-- url     : https://prove2.me/submissions/18abdc29-92a6-488b-9c8d-c84d42d872fa

import Mathlib
import Definitions.hex_1f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanLevelSubgroupClosedMul
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_b6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanLevelSubgroupClosedMulStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f8.hex_e6.Thm_GlobalTheory_kInf_one_mul_commute_finPt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : ℕ) (W : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E d) (τ : ∀ w : InfinitePlace F, GlobalTheory.AdelicU.EmbOver E w), (1 : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ W.J) ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.KInf σ W τ ∧ (∀ k ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.KInf σ W τ, ∀ k' ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.KInf σ W τ, k * k' ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.KInf σ W τ) ∧ ∀ l ∈ GlobalTheory.ThKAdm.FinPt σ W, ∀ k ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.KInf σ W τ, l * k = k * l := by
  first | exact @GlobalTheory.kInf_one_mul_commute_finPt | exact GlobalTheory.kInf_one_mul_commute_finPt | (intros; apply GlobalTheory.kInf_one_mul_commute_finPt <;> assumption)
end _root_.GlobalTheory.T
