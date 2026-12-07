-- Prove2me | solution 2 for GlobalTheory.SwapStd.swapEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:22:36.83982+00:00
-- url     : https://prove2.me/submissions/ff8ff25b-400c-422f-af2d-847af4aa0e54

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardLatticeDualVectorsChangeUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
noncomputable section
open GlobalTheory GlobalTheory.SwapStd
open Formalism.MainNotions.S.LocNG Formalism.MainNotions.KappaEndpoints
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
variable (A B : FrameD H r)
theorem solution (hf : B.f = A.f) (x : V) : swapEquiv A B hf x = swapMap A B x := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
