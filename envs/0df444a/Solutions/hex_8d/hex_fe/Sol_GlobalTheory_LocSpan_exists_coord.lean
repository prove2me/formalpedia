-- Prove2me | solution 1 for GlobalTheory.LocSpan.exists_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T18:49:01.644314+00:00
-- url     : https://prove2.me/submissions/af95fae8-7b30-4131-b324-e0cee0a38879

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_bd.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemIntegersLocalisationIffSumCmData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.S.Loc ValuativeRel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LocSpan
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace GlobalTheory.LocSpan
theorem _root_.solution (hc : Formalism.BasicNotions.CMData F E) (θ : E) (hθ : θ - star θ ≠ 0) (x : E) :
    ∃ a b : F, x = algebraMap F E a + algebraMap F E b * θ := by
  have hθ' : star θ - θ ≠ 0 := fun h => hθ (by rw [← neg_sub, h, neg_zero])
  obtain ⟨b, hb⟩ := (hc.fixed ((x - star x) / (θ - star θ))).1 (by
    rw [star_div₀, star_sub, star_sub, star_star, star_star]; field_simp; ring)
  obtain ⟨a, ha⟩ := (hc.fixed (x - (x - star x) / (θ - star θ) * θ)).1 (by
    rw [star_sub, star_mul, star_div₀, star_sub, star_sub, star_star, star_star]; field_simp; ring)
  exact ⟨a, b, by rw [ha, hb]; ring⟩
end GlobalTheory.LocSpan
