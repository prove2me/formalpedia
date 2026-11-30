-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_mul_pow_mem_forms_of_le_e3fc218386d7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:31:28.787434+00:00
-- url     : https://prove2.me/submissions/0f2db966-4cf3-44b5-8a94-ea70606a4114

import Mathlib
import Definitions.hex_e9.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSpanStepHomog
import Definitions.hex_76.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSpanStepLocal
import Definitions.hex_41.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSpanStepHomog
import Theorems.hex_51.hex_90.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_mul_forms_mem_f37788b88161
import Theorems.hex_fb.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_pow_mem_forms_0780d931acc0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SpanStepHomog
variable {K : Type} [Fintype K] {ι : K → Type} {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SpanStepHomog
theorem _root_.solution {q : ℕ} {w : Fin q → Ω} {j : Fin q} {c : Ω} {E E' : ℕ}
    (h : c * w j ^ E ∈ forms w E) (hle : E ≤ E') : c * w j ^ E' ∈ forms w E' := by
  have h' := mul_forms_mem h (pow_mem_forms w j (E' - E))
  rwa [mul_assoc, ← pow_add, Nat.add_sub_cancel' hle] at h'
end GroundTheory.Heights₂.Heights.HilbertSamuel.SpanStepHomog
