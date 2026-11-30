-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.stmtFA_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:31:07.858054+00:00
-- url     : https://prove2.me/submissions/50ecf4bb-fa36-45a6-993a-217011fafbc0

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
import Theorems.hex_de.hex_e9.Thm_Formalism_MainNotions_PrimeDegreeVariant_adm1_alt_level0
import Theorems.hex_d2.hex_b2.Thm_Formalism_MainNotions_PrimeDegreeVariant_adm1_alt_levelS
import Theorems.hex_2d.hex_4f.Thm_Formalism_MainNotions_PrimeDegreeVariant_thetaUpInV0_of
import Theorems.hex_5e.hex_fa.Thm_Formalism_MainNotions_PrimeDegreeVariant_thetaUpInV0_iff_sharp
import Theorems.hex_f1.hex_4c.Thm_Formalism_MainNotions_PrimeDegreeVariant_exactMultiplicityOne_of
import Theorems.hex_88.hex_63.Thm_Formalism_MainNotions_PrimeDegreeVariant_exactRowOccurrence_of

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
theorem _root_.solution (Fm : FamP ε) (YF : ProvF Fm) (h1 : Adm1aF Fm YF) :
    Conclusion1Family Fm YF ∧ familyThetaUpInV0 Fm ∧ familyThetaUpInV0Small Fm ∧ familyExactRowOccurrence Fm := by
  refine ⟨fun x hx i => ?_, fun x hx i => ?_, fun x hx i => ?_, fun x hx i => ?_⟩
  · obtain ⟨hA, hB, hth, hE, -⟩ := h1 x hx i
    exact ⟨baseChange_preserves_unitary_of _ hA hB hth, idempotent_acts_trivially_of _ hE⟩
  · obtain ⟨hA, hB, hth, hE, hT, -⟩ := h1 x hx i
    exact (thetaUpInV0_iff_sharp _).2 (thetaUpInV0_of _ _ _ _ (idempotentCentral_holds _) (baseChange_preserves_unitary_of _ hA hB hth) (idempotent_acts_trivially_of _ hE) hT.levelS)
  · obtain ⟨hA, hB, hth, hE, hT, -⟩ := h1 x hx i
    exact thetaUpInV0_of _ _ _ _ (idempotentCentral_holds _) (baseChange_preserves_unitary_of _ hA hB hth) (idempotent_acts_trivially_of _ hE) hT.level0
  · obtain ⟨-, -, -, -, -, hTt, hR, hL⟩ := h1 x hx i
    exact exactRowOccurrence_of _ hTt hR (exactMultiplicityOne_of _ hL)
end Formalism.MainNotions.PrimeDegreeVariant
