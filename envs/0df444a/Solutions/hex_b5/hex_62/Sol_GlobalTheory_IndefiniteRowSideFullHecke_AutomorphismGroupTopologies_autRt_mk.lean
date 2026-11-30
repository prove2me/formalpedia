-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.AutomorphismGroupTopologies.autRt_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:41:31.051885+00:00
-- url     : https://prove2.me/submissions/5753ff91-6f11-4932-b65a-825533383533

import Mathlib
import Definitions.hex_12.hex_6c.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ConjugateFieldNorm
import Definitions.hex_b6.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CuspFormLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.AutomorphismGroupTopologies
open NumberField IsDedekindDomain MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm
open scoped TensorProduct
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra F E] {r : ℕ}
namespace GlobalTheory.IndefiniteRowSideFullHecke.AutomorphismGroupTopologies
theorem _root_.solution (V : HSpace E r) (h g : GA F V) : autRt F V h (autMk F V g) = autMk F V (g * h) := rfl
end GlobalTheory.IndefiniteRowSideFullHecke.AutomorphismGroupTopologies
