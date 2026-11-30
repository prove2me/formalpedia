-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.branchingTranspose_of_branching
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:41:02.224814+00:00
-- url     : https://prove2.me/submissions/59dd0c24-bcf6-4166-8274-b1be53f040c8

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant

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
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (H : Conclusion6) : BranchingTransposeMap := by
  intro n N h lam sg hI
  obtain ⟨-, -, -, -, io, br, -, hbr, -⟩ := H n N h lam sg hI
  exact ⟨br, hbr⟩
end Formalism.MainNotions.PrimeDegreeVariant
