-- Prove2me | solution 1 for GlobalTheory.FrameAct.sup_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T07:21:16.030674+00:00
-- url     : https://prove2.me/submissions/00ad94c3-e6a8-403f-9da5-c7392cdc3c1b

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_bf.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_77.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramesCharactersAgreeCommonStabiliserStatement
import Definitions.hex_e7.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermInvariantsIndependentOfWitnessesStatement
import Definitions.hex_f3.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesStabilizerActsOnTerms
import Theorems.hex_9d.hex_96.Thm_GlobalTheory_FrameAct_map_iff_of
import Theorems.hex_e6.hex_c1.Thm_GlobalTheory_FrameAct_spanTo_iff
import Theorems.hex_3a.hex_09.Thm_P2M_GlobalTheory_FrameAct_spanTo_iff__721488b8eec6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.FrameAct
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable {L : LocE F E} {r k : ℕ} (S : Frames L r k)
namespace GlobalTheory.FrameAct
theorem _root_.solution (h : S.GLV) (hh : h ∈ S.St) (J : ℕ) (v : S.V) :
    h v ∈ S.spanTo S.f J ⊔ S.spanTo S.f' J ↔ v ∈ S.spanTo S.f J ⊔ S.spanTo S.f' J := by
  have hS : ∀ h' ∈ S.St, ∀ w ∈ S.spanTo S.f J ⊔ S.spanTo S.f' J,
      h' w ∈ S.spanTo S.f J ⊔ S.spanTo S.f' J := by
    intro h' hh' w hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add]
    exact Submodule.add_mem_sup ((spanTo_iff S h' hh' J a).2 ha) ((spanTo_iff' S h' hh' J b).2 hb)
  exact map_iff_of S _ S.St hS h hh v
end GlobalTheory.FrameAct
