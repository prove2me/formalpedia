-- Prove2me | solution 3 for GlobalTheory.IntTerm.recFrame_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:11:57.953843+00:00
-- url     : https://prove2.me/submissions/ff5dcc8b-e49a-4e48-872f-9af3df75288b

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
open Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
theorem solution (u : D.what₂.Word) :
    recFrame D u = coMat (D.sp.Y 0) (Fin.snoc (α := fun _ => (D.sp.Y 0).V) D.sp.hypE (D.zmOf u)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
