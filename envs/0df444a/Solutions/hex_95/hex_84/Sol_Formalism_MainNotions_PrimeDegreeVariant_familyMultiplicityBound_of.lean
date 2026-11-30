-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.familyMultiplicityBound_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:07:36.115714+00:00
-- url     : https://prove2.me/submissions/e419e319-28ff-4035-8534-791db3bbe902

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_fd.hex_3d.Thm_Formalism_MainNotions_PrimeDegreeVariant_latticeChain_succ_of_partial
import Theorems.hex_92.hex_e4.Thm_Formalism_MainNotions_PrimeDegreeVariant_levelBound_of_ratio

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open Formalism.MainNotions
variable {ε : ℝ}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (Fm : FamP ε) (YF : ProvF Fm) (h1 : Adm1aF Fm YF) (h2 : FamilyRatioTendsZero Fm) : familyMultiplicityBoundConst Fm YF 8 := by
  obtain ⟨x0, hx0⟩ := h2 12
  refine ⟨x0, fun x hx hx1 i => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, hL⟩ := h1 x hx1 i
  exact latticeChain_succ_of_partial _ 8 le_rfl hL (levelBound_of_ratio _ (hx0 x hx hx1 i))
end Formalism.MainNotions.PrimeDegreeVariant
