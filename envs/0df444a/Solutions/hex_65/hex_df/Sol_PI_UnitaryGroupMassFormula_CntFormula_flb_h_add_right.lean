-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.flb_h_add_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:26:30.802192+00:00
-- url     : https://prove2.me/submissions/fac1ee8c-33f1-4af9-a5c7-39bdb104868e

import Mathlib
import Definitions.hex_e6.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGF
import Definitions.hex_2c.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_FlbHZeroRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S Module
open ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V]
    (H : Loc.HermSp M V) (x y y' : V) : H.h x (y + y') = H.h x y + H.h x y' := by
  rw [H.h_herm (y + y') x, H.h_add_left, map_add, ← H.h_herm, ← H.h_herm]
end PI.UnitaryGroupMassFormula.CntFormula
