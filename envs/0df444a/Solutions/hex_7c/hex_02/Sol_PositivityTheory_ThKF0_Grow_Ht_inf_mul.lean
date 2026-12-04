-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.Ht.inf_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:15:58.065347+00:00
-- url     : https://prove2.me/submissions/801df22c-4f43-49e0-9fa9-edaa84ee68ea

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf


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
theorem _root_.solution (a : mixedEmbedding.mixedSpace F) (z : AF F) : inf a * z = inf (a * evH z) := by
  refine Prod.ext ?_ (zero_mul _)
  change (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm a * z.1 =
    (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (a * InfiniteAdeleRing.ringEquiv_mixedSpace F z.1)
  rw [map_mul, RingEquiv.symm_apply_apply]
end PositivityTheory.ThKF0.Grow.Ht
