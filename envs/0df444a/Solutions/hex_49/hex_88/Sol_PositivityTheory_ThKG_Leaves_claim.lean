-- Prove2me | solution 1 for PositivityTheory.ThKG.Leaves.claim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:22:20.36099+00:00
-- url     : https://prove2.me/submissions/f3c78def-8be4-4666-bb8c-eaa23924b70d

import Definitions.hex_3d.hex_27.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_KeyAOf
import Definitions.hex_89.hex_d1.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_CtSmallCone
import Theorems.hex_20.hex_be.Thm_PositivityTheory_ThKG_Leaves_claim_of
import Theorems.hex_a4.hex_a9.Thm_PositivityTheory_ThKG_Leaves_below

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Leaves
variable (L : Leaves)
include L
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
  {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
variable {R : RealMaps F a a'} {Rf : FinMaps F a a'}
namespace PositivityTheory.ThKG.Leaves
theorem _root_.solution (m : IsMatched B G X om om' R Rf) : Claim B G X om om' R Rf := L.claim_of m (L.below _)
end PositivityTheory.ThKG.Leaves
