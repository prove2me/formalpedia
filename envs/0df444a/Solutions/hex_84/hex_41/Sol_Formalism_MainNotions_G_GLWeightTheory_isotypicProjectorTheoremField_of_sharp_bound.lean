-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.isotypicProjectorTheoremField_of_sharp_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:16:00.170894+00:00
-- url     : https://prove2.me/submissions/4bd71576-f26e-4bed-9e1e-198a55c5586e

import Definitions.hex_f0.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_SchurInvariantProjectionTrace
import Definitions.hex_64.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LatticeTheoremOfTraceFormula
import Definitions.hex_a0.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorTraceFormula
import Theorems.hex_aa.hex_06.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_projector_trace_formula
import Theorems.hex_19.hex_1d.Thm_Formalism_MainNotions_G_GLWeightTheory_lattice_theorem_of_trace_formula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h : InvariantDenominatorEllPBound) : IsotypicProjectorTheoremField D :=
  lattice_theorem_of_trace_formula D h2 h (isotypic_projector_trace_formula D h2)
end Formalism.MainNotions.G.GLWeightTheory
