-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.FamilyFreeObjectInputs.toA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:46:00.525059+00:00
-- url     : https://prove2.me/submissions/f62dd63f-187a-4318-b176-24999393bbe0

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
open Formalism.MainNotions
variable {ε : ℝ}
namespace Formalism.MainNotions.PrimeDegreeVariant
namespace FamilyFreeObjectInputs
theorem _root_.solution {Fm : FamP ε} {YF : ProvF Fm} (h : FamilyFreeObjectInputs Fm YF) : AdmFA Fm YF := by
  obtain ⟨-, ⟨-, h1⟩, -, h52⟩ := h
  exact ⟨h1, h52⟩
end FamilyFreeObjectInputs
end Formalism.MainNotions.PrimeDegreeVariant
