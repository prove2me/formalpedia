-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.LamL_w_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:59:23.576071+00:00
-- url     : https://prove2.me/submissions/c13b9de3-168c-4ea6-9391-e9185b8b773f

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_5b.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ExteriorWedgeSqZero
import Theorems.hex_35.hex_45.Thm_Formalism_MainNotions_LemmaBAlt_img_wedge
import Theorems.hex_a4.hex_31.Thm_Formalism_MainNotions_LemmaBAlt_LamL_single
import Theorems.hex_ac.hex_4d.Thm_Formalism_MainNotions_LemmaBAlt_w_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {k : ℕ} {A : Type*} [CommRing A]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (m : Matrix (Fin k) (Fin k) A) (a : Fin k) (I : Finset (Fin k)) (c : A) :
    LamL m (exteriorWedge A a (Pi.single I c)) = c • Wop (m a) (img m I) := by
  rw [w_single]
  split_ifs with ha
  · rw [map_zero, (img_wedge m I a).1 ha, smul_zero]
  · rw [LamL_single, (img_wedge m I a).2 ha, smul_smul, mul_comm]
end Formalism.MainNotions.LemmaBAlt
