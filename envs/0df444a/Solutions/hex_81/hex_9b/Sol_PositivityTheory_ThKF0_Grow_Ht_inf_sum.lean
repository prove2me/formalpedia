-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.Ht.inf_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:16:01.11923+00:00
-- url     : https://prove2.me/submissions/14d4024a-9727-4475-a0ea-3c86c1571d4c

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Ht
open scoped Matrix NNReal ENNReal Classical TensorProduct
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F]
namespace PositivityTheory.ThKF0.Grow.Ht
theorem _root_.solution {ι : Type} [Fintype ι] (a : ι → mixedEmbedding.mixedSpace F) : ∑ i, inf (a i) = inf (∑ i, a i) := by
  let I : mixedEmbedding.mixedSpace F →+ AF F :=
    (AddMonoidHom.inl (Ainf F) (Af F)).comp (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm.toAddMonoidHom
  exact (map_sum I a Finset.univ).symm
end PositivityTheory.ThKF0.Grow.Ht
