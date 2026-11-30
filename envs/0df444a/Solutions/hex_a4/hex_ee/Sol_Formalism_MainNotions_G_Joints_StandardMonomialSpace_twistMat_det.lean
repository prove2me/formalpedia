-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.twistMat_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:53:25.006137+00:00
-- url     : https://prove2.me/submissions/dfd0dcaa-78cf-4427-9c33-5e5c48b40d19

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_0a.hex_8f.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_gL_mul_gLinv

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
variable {R : Type} [CommRing R]
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (n : ℕ) (j : Fin n) (k : ℤ) : (twistMat R n j k).det = LaurentPolynomial.T k := by
  unfold twistMat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j),
    mul_right_comm, ← Matrix.det_mul, gL_mul_gLinv, Matrix.det_one, one_mul]
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
