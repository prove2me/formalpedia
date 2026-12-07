-- Prove2me | solution 1 for GlobalTheory.HaarFinVol.haarGL_image_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T20:55:56.13851+00:00
-- url     : https://prove2.me/submissions/39272091-f704-485f-883f-840b483c133a

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapInfiniteGLHaarMeasureMulLeft
import Definitions.hex_b9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarInfiniteGLLtTopOfInfiniteGLHaarMeasureLtTop
import Theorems.hex_d1.hex_dd.Thm_GlobalTheory_HaarLeftInv_measurePreserving_mul_left
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.HaarFinVol
open GlobalTheory.FlagMeas
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
namespace GlobalTheory.HaarFinVol
theorem _root_.solution (a : MatInf E j) (ha : 0 < detNorm E j a) (T : Set (MatInf E j)) :
    haarGL E j ((fun g => a * g) '' T) = haarGL E j T := by
  obtain ⟨hemb, hmp⟩ := GlobalTheory.HaarLeftInv.measurePreserving_mul_left E j a ha
  have := hemb.map_apply (haarGL E j) ((fun g => a * g) '' T)
  rw [hmp.map_eq, Set.preimage_image_eq T hemb.injective] at this
  exact this
end GlobalTheory.HaarFinVol
