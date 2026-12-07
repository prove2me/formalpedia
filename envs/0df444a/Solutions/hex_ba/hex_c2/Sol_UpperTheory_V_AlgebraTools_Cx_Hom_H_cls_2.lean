-- Prove2me | solution 2 for UpperTheory.V.AlgebraTools.Cx.Hom.H_cls
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:34:06.341315+00:00
-- url     : https://prove2.me/submissions/2aaad85d-b236-408d-9734-9a0b40e35697

import Mathlib
import Definitions.hex_b9.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ContinuousContractNth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
attribute [instance] Cx.grp Cx.mod
open UpperTheory.V.AlgebraTools.Cx
variable {A : Type} [CommRing A]
open UpperTheory.V.AlgebraTools.Cx.Hom
variable {K L N : Cx A}
theorem solution (φ : Hom K L) {n : ℕ} (z : K.Z n) : φ.H n (K.cls z) = L.cls (φ.Z n z) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
