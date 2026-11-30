-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.CData.phOf_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:36:15.91585+00:00
-- url     : https://prove2.me/submissions/cb21837c-0ce0-4369-a792-71fc7b01890f

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_fc.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_CData_phOf_eq_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.MainNotions.BridgeLemma.CData
variable (X : CData)
namespace Formalism.MainNotions.BridgeLemma.CData
theorem _root_.solution
    (hloc : ∀ v, Integrable (phLoc (X.I.ε v) (X.σ v) (X.w v)) (Formalism.REAL.muG (X.I.ε v))) :
    Integrable (phOf X.I X.σ X.w) (Measure.pi fun v => Formalism.REAL.muG (X.I.ε v)) := by
  have h := Integrable.fintype_prod_dep (μ := fun v => Formalism.REAL.muG (X.I.ε v))
    (f := fun v => phLoc (X.I.ε v) (X.σ v) (X.w v)) hloc
  exact h.congr (Filter.Eventually.of_forall fun g => (X.phOf_eq_prod g).symm)
end Formalism.MainNotions.BridgeLemma.CData
