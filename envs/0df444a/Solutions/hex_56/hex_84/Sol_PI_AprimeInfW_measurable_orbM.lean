-- Prove2me | solution 1 for PI.AprimeInfW.measurable_orbM
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:33:16.963214+00:00
-- url     : https://prove2.me/submissions/43d0055f-12c9-45eb-a4dc-86566c813ce9

import Mathlib
import Definitions.hex_7e.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushCut
import Definitions.hex_9a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SplitG
import Definitions.hex_de.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushInv
import Theorems.hex_e4.hex_dd.Thm_PI_AprimeInfW_continuous_orbM
import Theorems.hex_b0.hex_7b.Thm_PI_AprimeInfW_fd_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
theorem solution {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) : Measurable (orbM X u') := by
  haveI : FiniteDimensional X.B.I.F X.B.I.E := fd_of X
  have : BorelSpace (HA (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J) := ⟨rfl⟩
  exact (continuous_orbM X u').measurable
