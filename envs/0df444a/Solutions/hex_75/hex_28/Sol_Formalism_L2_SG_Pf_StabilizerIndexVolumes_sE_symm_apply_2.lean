-- Prove2me | solution 2 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.sE_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:10:56.050873+00:00
-- url     : https://prove2.me/submissions/3d5aaeb2-aa9c-4374-9771-2dc57b9236db

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_8c.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SESymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
  {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (g : ι → S.V) (hG : IsUnit (gramOf g).det) (X Y : Matrix ι ι E) (hXY : X * Y = 1)
    (hYX : Y * X = 1) (v : S.V) : (sE g hG X Y hXY hYX).symm v = sL g Y v := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
