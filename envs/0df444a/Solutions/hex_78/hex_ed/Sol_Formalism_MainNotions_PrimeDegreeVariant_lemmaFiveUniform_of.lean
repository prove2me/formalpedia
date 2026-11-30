-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.lemmaFiveUniform_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:40:22.059825+00:00
-- url     : https://prove2.me/submissions/5da47905-d278-43bb-8edf-e317fb0245df

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_4e.hex_03.Thm_Formalism_MainNotions_PrimeDegreeVariant_chainConstantPassage_mono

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
theorem _root_.solution (Fm : FamP ε) (h : LemmaFiveLargeConstants Fm) (hk : familyChainConstantPassage Fm) : FamilyLemmaFiveUniform Fm := by
  obtain ⟨C0, hC0⟩ := h
  obtain ⟨Ck, hCk⟩ := hk
  exact ⟨max C0 Ck, hC0 _ (le_max_left _ _), chainConstantPassage_mono Fm hCk (le_max_right _ _)⟩
end Formalism.MainNotions.PrimeDegreeVariant
