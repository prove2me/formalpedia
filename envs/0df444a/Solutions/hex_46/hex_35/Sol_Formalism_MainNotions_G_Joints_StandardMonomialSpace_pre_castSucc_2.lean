-- Prove2me | solution 2 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.pre_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:23:32.335327+00:00
-- url     : https://prove2.me/submissions/155af0e8-ff83-4960-b3fd-8794fc6fa5a8

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
theorem solution {N : ℕ} (i : Fin N) : pre i.castSucc = {k : Fin N | k < i} := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
