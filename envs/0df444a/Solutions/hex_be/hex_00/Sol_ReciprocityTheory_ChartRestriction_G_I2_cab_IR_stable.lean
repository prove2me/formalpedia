-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.cab_IR_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:29:04.913899+00:00
-- url     : https://prove2.me/submissions/8a4f85cc-393f-4fcb-b14b-949eaf69c7ff

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_a7.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActEMemSpanOmega
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_45.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelC
import Theorems.hex_3b.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_mem_of_span
import Theorems.hex_dc.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_I2_act_eq_actE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E}
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)} (hI : IsSplit P I) :
    ∀ (α : 𝓞 E) a, a ∈ IR I → act α a ∈ IR I := by
  intro α a ha
  rw [act_eq_actE]
  exact actE_mem_of_span (α : E) (I : Set (Vsp X.dim)) (IR I)
    (fun v hv => Submodule.subset_span (hI.stable α v hv)) a ha
end ReciprocityTheory.ChartRestriction.G.I2
