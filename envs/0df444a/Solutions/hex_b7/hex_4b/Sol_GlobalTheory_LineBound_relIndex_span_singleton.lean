-- Prove2me | solution 1 for GlobalTheory.LineBound.relIndex_span_singleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:23:30.970199+00:00
-- url     : https://prove2.me/submissions/840b58da-2146-4d10-bd1b-1ab0906f288c

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GradedPieceSizesUnipotentLeviCompactMove
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5d.hex_6d.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_SpanMuMin
import Definitions.hex_db.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeastSizePowMulSqrtAbsNormLeProdNorms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Formalism.MainNotions.S GlobalTheory.Count Formalism.REAL Formalism.HN
noncomputable section
open GlobalTheory GlobalTheory.LineBound
namespace GlobalTheory.LineBound
theorem _root_.solution {K : Type} [Field K] [NumberField K] (𝔪 𝔟 : Ideal (𝓞 K)) (a : 𝓞 K)
    (ha : a ≠ 0) (h : Ideal.span {a} = 𝔪 * 𝔟) :
    (Ideal.span {a}).toAddSubgroup.relIndex 𝔟.toAddSubgroup = Ideal.absNorm 𝔪 := by
  have hle : Ideal.span {a} ≤ 𝔟 := by rw [h, mul_comm]; exact Ideal.mul_le_left
  have h1 := AddSubgroup.relIndex_mul_index
    (show (Ideal.span {a}).toAddSubgroup ≤ 𝔟.toAddSubgroup from hle)
  have h2 : (Ideal.span {a}).toAddSubgroup.index = Ideal.absNorm 𝔪 * Ideal.absNorm 𝔟 := by
    rw [← map_mul, ← h, Ideal.absNorm_apply]; rfl
  have h3 : 𝔟.toAddSubgroup.index = Ideal.absNorm 𝔟 := by rw [Ideal.absNorm_apply]; rfl
  have hb : 𝔟 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h
    exact ha h
  have hb0 : Ideal.absNorm 𝔟 ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  rw [h2, h3] at h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hb0) h1
end GlobalTheory.LineBound
