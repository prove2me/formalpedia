-- Prove2me | solution 1 for GlobalTheory.HL.LocGenMass.span_act_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:58.102579+00:00
-- url     : https://prove2.me/submissions/db698384-1598-4b7c-856f-8f35bd9354fd

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_2e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianTotalMassLeGenericMass
import Definitions.hex_e6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassOrbitClass
import Definitions.hex_a5.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverRelationUniqueness
import Definitions.hex_3c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverFrameCoordinates
import Definitions.hex_93.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsCorrespond
import Definitions.hex_f9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesLocalHeightEqResidueCard
import Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportUnitaryMass
import Definitions.hex_8b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFrameClassesTotalWeightLe
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualLatticeUnipotentTranslateStandard
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemPerpSpan
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_fb.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassClassEqWeightCount
import Theorems.hex_bb.hex_be.Thm_P2M_GlobalTheory_HL_LocGenMass_act_one__dd261846a38c
import Theorems.hex_f6.hex_0c.Thm_GlobalTheory_HL_FrameClass_smul_mem
import Theorems.hex_cd.hex_f8.Thm_GlobalTheory_HL_FrameStabLat_span_le
import Theorems.hex_a4.hex_14.Thm_GlobalTheory_HL_GoodClass_UpU_inv
import Theorems.hex_2c.hex_ae.Thm_GlobalTheory_HL_PairingClass_Tied_inv
import Theorems.hex_00.hex_79.Thm_GlobalTheory_HL_PairingClass_UT_inv
import Theorems.hex_88.hex_2a.Thm_GlobalTheory_HL_PairingClass_act_act
import Theorems.hex_84.hex_d2.Thm_GlobalTheory_ThickOrbit_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.LocGenMass
open GlobalTheory.HL.PairingClass
namespace GlobalTheory.HL.LocGenMass
theorem _root_.solution {E : Type} [CommRing E] {V : Type} [AddCommGroup V] [Module E V] {n : ℕ}
    (O : Subring E) (g₀ : Fin n → V) (C : Matrix (Fin n) (Fin n) E) (hU : UT C) (hC : IntM O C) :
    Submodule.span O (Set.range (act g₀ C)) = Submodule.span O (Set.range g₀) := by
  have key : ∀ (g : Fin n → V) (D : Matrix (Fin n) (Fin n) E), IntM O D →
      Submodule.span O (Set.range (act g D)) ≤ Submodule.span O (Set.range g) := by
    intro g D hD
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem _ (⟨D i j, hD i j⟩ : O) (Submodule.subset_span ⟨i, rfl⟩)
  refine le_antisymm (key _ _ hC) ?_
  obtain ⟨B, -, hCB, -, hint⟩ := hU.inv
  have e : act (act g₀ C) B = g₀ := by rw [act_act, hCB, act_one']
  have := key (act g₀ C) B (hint O hC)
  rwa [e] at this
end GlobalTheory.HL.LocGenMass
