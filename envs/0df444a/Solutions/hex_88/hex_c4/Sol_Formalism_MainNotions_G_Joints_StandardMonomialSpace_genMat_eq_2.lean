-- Prove2me | solution 2 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.genMat_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:44:03.045389+00:00
-- url     : https://prove2.me/submissions/42a6b8ec-3688-4639-a742-30c9d4663ec5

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
variable {R R' : Type} [CommRing R] [CommRing R']
theorem solution (R : Type) [CommRing R] (n : ℕ) : genMat R n = Matrix.mvPolynomialX (Fin n) (Fin n) R := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
