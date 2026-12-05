-- Prove2me | solution 1 for PositivityTheory.Mix.Adapt.rows_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:50:23.435641+00:00
-- url     : https://prove2.me/submissions/6972cdc2-00b8-4e86-9442-175c6033f366

import Definitions.hex_66.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptC
import Definitions.hex_a5.hex_90.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneC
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PositivityTheory PositivityTheory.Mix PositivityTheory.Mix.Adapt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n n₁ d : ℕ} {H : Plane E n n₁}
namespace PositivityTheory.Mix.Adapt
theorem _root_.solution {R : Type} (z : Matrix (Fin n₁) (Fin d) R) (a b : Fin d → R) : what₂ z a b (.inr 0) = a := rfl
end PositivityTheory.Mix.Adapt
