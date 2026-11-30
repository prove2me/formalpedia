-- Prove2me | solution 1 for Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br.exists_eO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:45:43.317885+00:00
-- url     : https://prove2.me/submissions/a52a3a47-3e7d-4754-a0d0-83018a84252f

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_39.hex_4d.Def_Formalism_CharacterColumnKernels_Assemble
import Definitions.hex_e3.hex_b4.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CongMem
import Definitions.hex_4d.hex_3b.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CharacterColumnKernelsOfBlockChiCOfBlockChiOne
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_a6.hex_23.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_IsUnitDetOfConst
import Definitions.hex_5f.hex_87.Def_Formalism_CharacterColumnKernels_StatLowestInZ
import Definitions.hex_10.hex_ba.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CharacterColumnKernelLengthBound
import Definitions.hex_eb.hex_8c.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_MemCcIdealIffForall
import Definitions.hex_c4.hex_21.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SumIteLe
import Definitions.hex_5e.hex_ea.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SplitFibre
import Definitions.hex_8f.hex_81.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SpacedProductLowerBound
import Definitions.hex_04.hex_30.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_IdemNormalForm
import Mathlib
import Definitions.hex_15.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SmulEqZeroIffCrit
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Theorems.hex_a9.hex_d0.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_l_ne_zero
import Theorems.hex_cd.hex_70.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_l_not_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module IsDiscreteValuationRing Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.TruncatedSeriesCountingIdentities
open Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (i : N.Loc)
namespace Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br
theorem _root_.solution : ∃ e : ℕ, e ≠ 0 ∧ addVal (N.O i) ((N.l i : ℕ) : N.O i) = (e : ℕ∞) := by
  have h0 := l_ne_zero N i
  have h1 := l_not_unit N i
  have htop : addVal (N.O i) ((N.l i : ℕ) : N.O i) ≠ ⊤ := fun h =>
    h0 ((IsDiscreteValuationRing.addVal_eq_top_iff).mp h)
  refine ⟨(addVal (N.O i) ((N.l i : ℕ) : N.O i)).toNat, ?_, (ENat.coe_toNat htop).symm⟩
  intro h
  rcases ENat.toNat_eq_zero.mp h with h | h
  · exact h1 ((IsDiscreteValuationRing.addVal_eq_zero_iff).mp h)
  · exact htop h
end Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br
