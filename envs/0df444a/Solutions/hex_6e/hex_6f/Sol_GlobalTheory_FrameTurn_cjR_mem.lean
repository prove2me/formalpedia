-- Prove2me | solution 1 for GlobalTheory.FrameTurn.cjR_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:23:02.746775+00:00
-- url     : https://prove2.me/submissions/848fec6a-15b9-4992-a02c-e71fc6dd06ca

import Mathlib
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_38.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormSqLeadMinorTurnP
import Theorems.hex_ed.hex_92.Thm_GlobalTheory_FrameTurn_cj_exp
import Theorems.hex_7e.hex_25.Thm_GlobalTheory_FrameTurn_cj_smul
import Theorems.hex_28.hex_37.Thm_GlobalTheory_FrameTurn_unrealify_realify

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open Formalism.QuantumDeterminants Formalism.MainNotions.S.ThB MeasureTheory Matrix
noncomputable section
open GlobalTheory GlobalTheory.FrameTurn
variable {m : ℕ}
namespace GlobalTheory.FrameTurn
theorem _root_.solution {d : Fin m → ℂ} (h : Uni d) {S : Set (Matrix (Fin m) (Fin m) ℂ)} (hS : ∀ g ∈ S, cj d g ∈ S) :
    ∀ x ∈ lieE S, cjR d x ∈ lieE S := by
  intro x hx
  have : lieE S ≤ (lieE S).comap (cjR d) := by
    unfold lieE
    rw [Submodule.span_le]
    rintro _ ⟨X, hX, rfl⟩
    refine Submodule.subset_span ⟨cj d X, fun t => ?_, ?_⟩
    · rw [← cj_smul, cj_exp h]; exact hS _ (hX t)
    · show _ = (WithLp.equiv 2 _).symm (realifyFun (cj d (unrealify _)))
      rw [unrealify_realify]
  exact this hx
end GlobalTheory.FrameTurn
