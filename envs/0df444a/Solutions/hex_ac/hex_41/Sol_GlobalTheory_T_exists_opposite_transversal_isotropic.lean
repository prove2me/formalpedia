-- Prove2me | solution 1 for GlobalTheory.T.exists_opposite_transversal_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T03:24:44.39019+00:00
-- url     : https://prove2.me/submissions/9304a033-9b59-421c-b9f9-b4481a0bce28

import Mathlib
import Definitions.hex_84.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOppositeTransversalIsotropic
import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_3c.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOppositeTransversalIsotropicStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_3c.hex_16.Thm_GlobalTheory_LowFilt_exists_opp_transv
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H) {X : Type} [AddCommGroup X] [Module (𝓞 E) X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (y : D.La →ₗ[𝓞 E] X) (n : ℕ), 0 < n → Cois D y n → ∀ Z Z₀ : Submodule (𝓞 E) D.La, IsOpp D Z Z₀ →
    Module.finrank (𝓞 E) Z = Module.finrank (𝓞 E) X →
    ∃ Z' : Submodule (𝓞 E) D.La, IsOpp D Z Z' ∧ ∀ x, ∃ b ∈ Z', ∃ e, y b = x + n • e := by
  first | exact @GlobalTheory.LowFilt.exists_opp_transv | exact GlobalTheory.LowFilt.exists_opp_transv | (intros; apply GlobalTheory.LowFilt.exists_opp_transv <;> assumption)
end _root_.GlobalTheory.T
