-- Prove2me | solution 1 for GlobalTheory.BoxPowerProbe.val_tau_tate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:51:42.071638+00:00
-- url     : https://prove2.me/submissions/ce9f519e-7c1a-4066-93ea-51b57ccc0d8d

import Mathlib
import Definitions.hex_f6.hex_82.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GPowPf
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerRosatiTauBalAction
import Definitions.hex_2a.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesMetRankOne
import Definitions.hex_5c.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_InhTate
import Definitions.hex_e6.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ConclusionNotEmpty
import Theorems.hex_2a.hex_8f.Thm_GlobalTheory_BoxPowerProbe_good_tate
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Out.InhTate
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BoxPowerProbe
namespace GlobalTheory.BoxPowerProbe
theorem _root_.solution (a b : ℤ) (z : (TK InhTate.R).left) (J) :
    val (tatePre.tau a b) (𝟙 _) z J = gm (𝟙 _) z ⊤ (pi0 ^ (2 * a * b)) := by
  unfold val
  erw [tau_isConst a b]
  exact gm_res _ z _ ((good_tate z J).mem _ _) _
end GlobalTheory.BoxPowerProbe
