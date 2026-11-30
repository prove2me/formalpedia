-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.stmtAtA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:40:48.272053+00:00
-- url     : https://prove2.me/submissions/5853d76c-8697-4e86-959d-d144d72f3e1c

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_82.hex_52.Thm_Formalism_MainNotions_PrimeDegreeVariant_rowMultiplicity_of
import Theorems.hex_95.hex_84.Thm_Formalism_MainNotions_PrimeDegreeVariant_familyMultiplicityBound_of
import Theorems.hex_bf.hex_e6.Thm_Formalism_MainNotions_PrimeDegreeVariant_stmtFA_exact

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
theorem _root_.solution (Fm : FamP ε) (YF : ProvF Fm) : FamilyPartAImplication Fm YF := by
  rintro ⟨h1, h2⟩
  obtain ⟨e1, e2, e3, e4⟩ := stmtFA_exact Fm YF h1
  obtain ⟨x0, hx0⟩ := familyMultiplicityBound_of Fm YF h1 h2
  refine ⟨e1, e2, e3, e4, ⟨8, x0, fun x hx hx1 i => ?_⟩, ⟨8, familyMultiplicityBound_of Fm YF h1 h2⟩⟩
  obtain ⟨-, -, -, -, -, hTt, hR, -⟩ := h1 x hx1 i
  exact rowMultiplicity_of _ 8 hTt hR (hx0 x hx hx1 i)
end Formalism.MainNotions.PrimeDegreeVariant
