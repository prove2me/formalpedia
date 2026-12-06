-- Prove2me | solution 2 for GlobalTheory.T.nonempty_component_complexUniformisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T23:26:18.526484+00:00
-- url     : https://prove2.me/submissions/ee912896-e559-4740-811b-77162b376bcd

import Mathlib
import Definitions.hex_98.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NonemptyComponentComplexUniformisation
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_80.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NonemptyComponentComplexUniformisationStatement
import Theorems.hex_67.hex_80.Thm_GlobalTheory_nonempty_comp_of_isUnf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r), GoodEmb c σ → IsUnf U → 1 ≤ r → Nonempty U.Comp := by
  first | exact @GlobalTheory.nonempty_comp_of_isUnf | exact GlobalTheory.nonempty_comp_of_isUnf | (intros; apply GlobalTheory.nonempty_comp_of_isUnf <;> assumption)
end _root_.GlobalTheory.T
