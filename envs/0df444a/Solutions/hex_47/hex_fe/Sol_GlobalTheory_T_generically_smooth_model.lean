-- Prove2me | solution 1 for GlobalTheory.T.generically_smooth_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:51:43.943481+00:00
-- url     : https://prove2.me/submissions/ed4e58cf-9297-496f-a93b-5d3490a25d45

import Mathlib
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericallySmoothModel
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_90.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericallySmoothModelStatement
import Theorems.hex_7d.hex_b9.Thm_GlobalTheory_ModelCharts_genSmooth_model


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (M : Model Y), GenSmooth M.p Y.dim := by
  first | exact @GlobalTheory.ModelCharts.genSmooth_model | exact GlobalTheory.ModelCharts.genSmooth_model | (intros; apply GlobalTheory.ModelCharts.genSmooth_model <;> assumption)
end _root_.GlobalTheory.T
