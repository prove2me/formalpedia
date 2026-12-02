-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.InvCutPfL.invCutPf_ker_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:19:08.987888+00:00
-- url     : https://prove2.me/submissions/c615005a-cf4c-4852-a6da-6482840b1890

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvLevCoreOfParts
import Definitions.hex_c8.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsUnitOfMk
import Definitions.hex_4c.hex_cd.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LevBasicsD
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_4c.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_ReductionZeroOfPrincipalUnit
import Theorems.hex_41.hex_51.Thm_Formalism_MainNotions_UnusedSlot80_InvCutPfL_invCutPf_rho_red
import Theorems.hex_19.hex_df.Thm_Formalism_MainNotions_UnusedSlot80_InvCutPfL_reduction_zero_of_principal_unit
import Theorems.hex_fe.hex_28.Thm_Formalism_MainNotions_UnusedSlot80_InvCutPfL_invCutPf_orderOf
import Theorems.hex_dd.hex_c9.Thm_Formalism_MainNotions_UnusedSlot80_InvCutPfL_invCutPf_card_ker
import Theorems.hex_1a.hex_98.Thm_Formalism_MainNotions_UnusedSlot80_RatAlg_Cop_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.InvCutPfL
open Formalism.MainNotions.N.Ln03 Formalism.MainNotions.UnusedSlot80.InvCut
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.UnusedSlot80.InvCutPfL
theorem _root_.solution (hl2 : l ≠ 2) (s : ℕ) (u : ℤ_[l]ˣ)
    (h1 : (u : ℤ_[l]) - 1 ∈ Ideal.span {(l : ℤ_[l])})
    (h2 : (u : ℤ_[l]) - 1 ∉ Ideal.span {(l : ℤ_[l]) ^ 2}) :
    (invCutPf_rho (l := l) s).ker = Subgroup.zpowers (redU l s u) := by
  haveI : NeZero (l ^ (s + 1)) := ⟨(pos_pow l s).ne'⟩
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · rw [Subgroup.zpowers_le, MonoidHom.mem_ker, invCutPf_rho_red, reduction_zero_of_principal_unit u h1]
  · rw [Nat.card_zpowers, invCutPf_orderOf hl2 s u h1 h2, invCutPf_card_ker]
end Formalism.MainNotions.UnusedSlot80.InvCutPfL
