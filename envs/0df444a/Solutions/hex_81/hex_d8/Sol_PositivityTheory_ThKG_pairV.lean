-- Prove2me | solution 1 for PositivityTheory.ThKG.pairV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:15:24.577624+00:00
-- url     : https://prove2.me/submissions/992b362d-4c3d-4485-b9be-9ea97bc1bb2c

import Definitions.hex_41.hex_40.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PolDense
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_eb.hex_0f.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_IsLocallyConstantFinprodEvalV
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Theorems.hex_39.hex_23.Thm_PositivityTheory_ThKG_isHecke_div
import Theorems.hex_ad.hex_d0.Thm_PositivityTheory_ThKG_resEtaPow_div
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo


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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
variable {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
namespace PositivityTheory.ThKG
theorem _root_.solution (t : IsTriple B G X om om') :
    IsPair B G.M X.β (X.β / X.α) om (a - G.p) G.p (a + a' - (G.p + G.q)) (G.p + G.q) :=
  ⟨t.base, t.geo.hV, t.geo.hW, t.geo.hM, t.chars.heckeβ, isHecke_div t.chars.heckeβ t.chars.heckeα, t.chars.resβ,
    resEtaPow_div t.chars.resβ t.chars.resα, t.weil⟩
end PositivityTheory.ThKG
