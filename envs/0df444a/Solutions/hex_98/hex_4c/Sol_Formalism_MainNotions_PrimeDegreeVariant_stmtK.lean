-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.stmtK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:47:55.562213+00:00
-- url     : https://prove2.me/submissions/ef3d2fe2-6522-4e46-a833-51731718f5d4

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_8a.hex_e0.Thm_Formalism_MainNotions_PrimeDegreeVariant_idempotentCentral_holds
import Theorems.hex_74.hex_25.Thm_Formalism_MainNotions_PrimeDegreeVariant_baseChange_preserves_unitary_of
import Theorems.hex_0a.hex_8d.Thm_Formalism_MainNotions_PrimeDegreeVariant_idempotent_acts_trivially_of
import Theorems.hex_f5.hex_01.Thm_Formalism_MainNotions_PrimeDegreeVariant_chainConstantPassage_of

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
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (Y : Prov D X) (C : ℝ) : KernelFormRational Y C := by
  intro h
  obtain ⟨⟨hA, hB, hth, hE, hT, -, -, -, -, hC⟩, hn, hL⟩ := h
  exact chainConstantPassage_of Y C (idempotentCentral_holds D) (baseChange_preserves_unitary_of Y hA hB hth) (idempotent_acts_trivially_of Y hE) hT hL hn (by linarith)
end Formalism.MainNotions.PrimeDegreeVariant
