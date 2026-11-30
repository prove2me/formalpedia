-- Prove2me | solution 1 for PI.LocHerm.Glue.h_sub_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:09:12.008088+00:00
-- url     : https://prove2.me/submissions/4eb71cf7-4be2-462c-829c-0761b91c99e6

import Definitions.hex_a1.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_LocGlueOfPair
import Definitions.hex_22.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_MemOfProjEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.Glue
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
namespace PI.LocHerm.Glue
theorem _root_.solution (x x' y : V) : H.h (x - x') y = H.h x y - H.h x' y := by
  rw [sub_eq_add_neg, ← neg_one_smul E x', H.h_add_left, H.h_smul_left]
  ring
end PI.LocHerm.Glue
