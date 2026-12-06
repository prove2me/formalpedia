-- Prove2me | solution 1 for GlobalTheory.T.cm_archimedean_split_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:00:42.450051+00:00
-- url     : https://prove2.me/submissions/a7f82f18-1833-426a-a3e1-a844c6ad0bab

import Mathlib
import Definitions.hex_4f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmArchimedeanSplitBijective
import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_f0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchPartFinIncl
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_0f.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmArchimedeanSplitBijectiveStatement
import Theorems.hex_1d.hex_88.Thm_GlobalTheory_ArchFinSplit_splitHom_bijective
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (τ : ∀ w : InfinitePlace F, EmbOver E w), IsCMExt F E σ → Function.Bijective (GlobalTheory.ArchFinSplit.splitHom τ) := by
  first | exact @GlobalTheory.ArchFinSplit.splitHom_bijective | exact GlobalTheory.ArchFinSplit.splitHom_bijective | (intros; apply GlobalTheory.ArchFinSplit.splitHom_bijective <;> assumption)
end _root_.GlobalTheory.T
