-- Prove2me | solution 1 for GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan.mem_range_iff_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:00:59.197503+00:00
-- url     : https://prove2.me/submissions/6ba66836-1de4-434f-ad7d-dc0b65825c13

import Mathlib
import Definitions.hex_66.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTB
import Definitions.hex_c9.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealPins
import Definitions.hex_b9.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealRec
import Definitions.hex_d3.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NMjT
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_ab.hex_d9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SemilinearExtensionBases
import Definitions.hex_fe.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FractionalBaseInclusion
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBasisTensor
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FractionFieldEmbeddingCompat
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_6a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsFurther
import Definitions.hex_f1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeFamilyAdoptionSecond
import Theorems.hex_84.hex_01.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_avg_fix
import Theorems.hex_4d.hex_d9.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_avg_type
import Theorems.hex_1c.hex_4a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_avg
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a3.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_OSAux_avg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroupAverageFixedPoints
noncomputable section
open scoped TensorProduct
open Module
open GroupAverageFixedPoints.GlobalTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan
variable {F M Γ : Type} [Field F] [AddCommGroup M] [Module F M] [Group Γ] [Fintype Γ]
variable (a : Γ →* Module.End F M) (P : Subgroup Γ) [Fintype P] (t : P →* Fˣ) (E : Module.End F M)
namespace GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan
theorem _root_.solution (hc : (Fintype.card P : F) ≠ 0) (x : M) :
    x ∈ LinearMap.range (E * avg a P t) ↔
      ∃ y, (∀ u : P, a (u : Γ) y = ((t u : Fˣ) : F) • y) ∧ E y = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨avg a P t y, fun u => avg_type a P t u y, rfl⟩
  · rintro ⟨y, h, rfl⟩
    exact ⟨y, by rw [Module.End.mul_apply, avg_fix a P t hc h]⟩
end GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan
