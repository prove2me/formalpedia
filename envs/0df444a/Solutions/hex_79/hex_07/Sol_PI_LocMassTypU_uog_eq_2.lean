-- Prove2me | solution 2 for PI.LocMassTypU.uog_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:31:37.571983+00:00
-- url     : https://prove2.me/submissions/2f776e44-f7af-40b9-b7a5-76a100e23cd5

import Definitions.hex_47.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_Development
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol MeasureTheory NumberField IsDedekindDomain
  Topology
open scoped TensorProduct
open PI.LocMassTypW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
theorem solution (g r : ℕ) : UOg (E := E) v g r = boxS (E := E) v (cG v g r) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
