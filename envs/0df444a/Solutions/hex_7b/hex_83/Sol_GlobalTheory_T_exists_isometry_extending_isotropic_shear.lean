-- Prove2me | solution 1 for GlobalTheory.T.exists_isometry_extending_isotropic_shear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T02:22:17.072396+00:00
-- url     : https://prove2.me/submissions/e47ac375-e3a5-434b-aaa5-e64d683c57fc

import Mathlib
import Definitions.hex_bc.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsometryExtendingIsotropicShear
import Mathlib
import Definitions.hex_46.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivOfIsometryApply
import Definitions.hex_c9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsometryExtendingIsotropicShearStatement
import Theorems.hex_52.hex_04.Thm_GlobalTheory_HermWitt_exists_isometry_extend
import Theorems.hex_28.hex_a1.Thm_GlobalTheory_LowFilt_IsOpp_exists_isometry_extend
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H) (N : ℕ), 0 < N → ∀ Z Z' : Submodule (𝓞 E) D.La, IsOpp D Z Z' → ∀ t : Z →ₗ[𝓞 E] D.La,
    (∀ z : Z, ∃ e ∈ perp D Z', t z = (z : D.La) + N • e) → (∀ z z' : Z, D.EF (t z) (t z') = 0) →
    ∃ g : D.La →ₗ[𝓞 E] D.La, (∀ a b, D.EF (g a) (g b) = D.EF a b) ∧ (∀ a, ∃ e, g a = a + N • e) ∧ ∀ z : Z, g z = t z := by
  first | exact @GlobalTheory.LowFilt.IsOpp.exists_isometry_extend | exact GlobalTheory.LowFilt.IsOpp.exists_isometry_extend | (intros; apply GlobalTheory.LowFilt.IsOpp.exists_isometry_extend <;> assumption)
end _root_.GlobalTheory.T
