-- Prove2me | solution 1 for GlobalTheory.HL.MoveSame.indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:56:35.805941+00:00
-- url     : https://prove2.me/submissions/dcf756df-f902-45e1-8b6b-bd340730db4a

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_9c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermInvariantsIndependentOfWitnesses
import Definitions.hex_3c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetFramesDatumMovePropertiesStatement
import Definitions.hex_62.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MoveLatticeIsTermSameDatumWithWitnessesStatement
import Definitions.hex_ea.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianMovePreservesFrameLatticeLevels
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7d.hex_1b.Thm_GlobalTheory_CommonDenominator_main
import Theorems.hex_72.hex_a0.Thm_GlobalTheory_FrameBasic_main
import Theorems.hex_b0.hex_2d.Thm_GlobalTheory_FrameLevel_main
import Theorems.hex_2b.hex_20.Thm_GlobalTheory_HL_MoveWit_main
import Theorems.hex_e1.hex_15.Thm_GlobalTheory_HL_TermBasic_map_mem
import Theorems.hex_22.hex_62.Thm_GlobalTheory_HL_TermBasic_self_mem
import Theorems.hex_84.hex_b1.Thm_GlobalTheory_HL_TermBasic_spanTo_top
import Theorems.hex_7b.hex_fe.Thm_GlobalTheory_LengthDualFunctional_main
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_LengthQuotientSpanValuation_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.MoveSame
open GlobalTheory.HL.Eichler
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable {L : LocE F E} {r k : ℕ} (S : Frames L r k)
variable [IsNonarchimedeanLocalField F] [CharZero F]
namespace GlobalTheory.HL.MoveSame
theorem _root_.solution {n n' : S.GLV} (hn : n ∈ S.N) (hn' : n' ∈ S.N') :
    LinearIndependent E (Sum.elim (fun b => n (S.f b)) (fun b => n' (S.f' b))) := by
  have hg : ∀ a (j : Fin r), hf L S.Hm (S.f a) (S.f j.castSucc) = 0 := fun a j => by
    simp [S.gram, Fin.castSucc_ne_last]
  have hg' : ∀ a (j : Fin r), hf L S.Hm (S.f' a) (S.f' j.castSucc) = 0 := fun a j => by
    simp [S.gram', Fin.castSucc_ne_last]
  obtain ⟨hli, -⟩ := FrameBasic.main L r k S
  obtain ⟨l1, l2, l3⟩ := linearIndependent_sum.1 hli
  refine LinearIndependent.sum_type (l1.map' n.toLinearMap (LinearEquiv.ker _))
    (l2.map' n'.toLinearMap (LinearEquiv.ker _)) (l3.mono ?_ ?_)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨b, rfl⟩
    have := TermBasic.map_mem hg hn (r + 1) (TermBasic.self_mem S S.f b.2)
    rw [TermBasic.spanTo_top] at this
    exact this
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨b, rfl⟩
    have := TermBasic.map_mem hg' hn' (r + 1) (TermBasic.self_mem S S.f' b.2)
    rw [TermBasic.spanTo_top] at this
    exact this
end GlobalTheory.HL.MoveSame
