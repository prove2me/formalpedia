-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.stmtAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:58:58.327883+00:00
-- url     : https://prove2.me/submissions/0fd1bcce-6b82-4bf0-9ddf-837e0fb35903

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_94.hex_0e.Thm_Formalism_MainNotions_PrimeDegreeVariant_stmtAtA
import Theorems.hex_a1.hex_09.Thm_Formalism_MainNotions_PrimeDegreeVariant_stmtFD
import Theorems.hex_c2.hex_22.Thm_Formalism_MainNotions_PrimeDegreeVariant_stmtAtK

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
theorem _root_.solution (Fm : FamP ε) (YF : ProvF Fm) (sB : FamilyPartBImplication Fm YF) : ErrorExponentStatement Fm YF := by
  rintro ⟨h6, ⟨hD, h1⟩, ⟨h50, h52⟩, hL⟩
  obtain ⟨pC, p0, pT⟩ := sB ⟨h6, h1, ⟨h50, h52⟩⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := stmtAtA Fm YF ⟨h1, h52⟩
  exact ⟨pC, p0, stmtFD Fm 0 hD, e2, e3, e4, e5, pT, stmtAtK Fm YF ⟨h1, ⟨h50, h52⟩, hL⟩, e1, e6⟩
end Formalism.MainNotions.PrimeDegreeVariant
