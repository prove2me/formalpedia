-- Prove2me | solution 1 for Formalism.IndefR.Eqv.infPart_eq_zero_iff_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:22:47.02455+00:00
-- url     : https://prove2.me/submissions/4b1b0d42-960d-4c1b-877f-604a9da1c027

import Definitions.hex_9d.hex_d8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThetaSquareIntegrable
import Mathlib
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_7a.hex_90.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobFrame
import Theorems.hex_04.hex_52.Thm_Formalism_IndefR_Eqv_infPart_eq_zero_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (x : AE D) : infPart D x = 0 ↔ eFin D • x = x := by
  rw [infPart_eq_zero_iff, ← (cED D).injective.eq_iff, map_smul]
  constructor
  · intro h
    funext a
    show eFin D * cED D x a = cED D x a
    exact Prod.ext (show 0 * (cED D x a).1 = (cED D x a).1 by rw [h a, zero_mul])
      (show 1 * (cED D x a).2 = (cED D x a).2 from one_mul _)
  · intro h a
    have h2 : 0 * (cED D x a).1 = (cED D x a).1 := congrArg Prod.fst (congrFun h a)
    rw [zero_mul] at h2
    exact h2.symm
end Formalism.IndefR.Eqv
