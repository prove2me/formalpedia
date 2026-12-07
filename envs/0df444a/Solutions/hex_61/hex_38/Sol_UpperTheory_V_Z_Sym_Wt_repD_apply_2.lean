-- Prove2me | solution 2 for UpperTheory.V.Z.Sym.Wt.repD_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:41:27.90477+00:00
-- url     : https://prove2.me/submissions/df5ca89d-a8ff-4458-ab80-aceb82b48079

import Mathlib
import Definitions.hex_6c.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_RepGApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Wt
theorem solution (I : Type) [Fintype I] (n : ℕ) (e : ℤ) (g : I → GL (Fin 2) ℂ) :
    repD I n e g = (detE 2 e g : ℂ) • mRep 2 _ g := by 
  rfl
