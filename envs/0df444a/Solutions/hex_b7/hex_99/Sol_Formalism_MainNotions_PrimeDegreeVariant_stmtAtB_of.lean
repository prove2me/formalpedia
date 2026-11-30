-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.stmtAtB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:16:09.390872+00:00
-- url     : https://prove2.me/submissions/7773a179-6bbf-4842-9b8b-4ddc25ad1bea

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_7e.hex_ec.Thm_Formalism_MainNotions_PrimeDegreeVariant_stmt5Thr_of
import Theorems.hex_95.hex_84.Thm_Formalism_MainNotions_PrimeDegreeVariant_familyMultiplicityBound_of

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
theorem _root_.solution (Fm : FamP ε) (YF : ProvF Fm) (pC : ConclusionC) (p0 : ∀ x (i : Fm.Ix x), Conclusion0 (Fm.D x i))
    (H : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (C : ℝ), GGFromIrreducibility (YF x hx i) C) : FamilyPartBImplication Fm YF := by
  rintro ⟨-, h1, ⟨h50, h52⟩⟩
  have h4 : Conclusion4a := by
    obtain ⟨-, -, -, -, -, -, ⟨C4, h4, -⟩, -⟩ := pC
    exact h4
  exact ⟨pC, p0, stmt5Thr_of Fm YF H ⟨h50, h52⟩ (fun x hx i => (h1 x hx i).2.2.2.2.2.1)
    ⟨8, familyMultiplicityBound_of Fm YF h1 h52⟩ h4⟩
end Formalism.MainNotions.PrimeDegreeVariant
