-- Prove2me | solution 1 for GlobalTheory.LoopC.FixedLift.X_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:26:58.287715+00:00
-- url     : https://prove2.me/submissions/12a47de6-f4ab-4037-9e78-babd70b82763

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfUnimodular
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CentralMapMemIntegralUnipotentFixingFrame
import Definitions.hex_c4.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpendicularRankIdealBoundStatement
import Definitions.hex_11.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFramesPerpendicularVectorsStatement
import Definitions.hex_07.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramesSameGramDifferBySkewSolutionStatement
import Definitions.hex_2d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MinorSmulEqRowSpaceOfCofVecOrth
import Definitions.hex_f2.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_XClassesDenom
import Definitions.hex_4b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeNormMulAbsNormSq
import Definitions.hex_2d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardIntegralFramesFixedLiftLe
import Theorems.hex_1a.hex_49.Thm_GlobalTheory_LoopC_FixedLift_hT_symm0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FixedLift
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
  {Λ : Submodule (𝓞 E) S.V} {T : E} {F : LFlag S r T}
namespace GlobalTheory.LoopC.FixedLift
theorem _root_.solution {x y : S.V} (hx : x ∈ Xsp F) (hy : y ∈ Xsp F) : S.hT x y = 0 := by
  have h1 : ∀ a, S.hT (F.fl.e a) y = 0 := by
    intro a
    have : Xsp F ≤ LinearMap.ker (S.hT (F.fl.e a)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨b, rfl⟩
      exact F.fl.e_iso a b
    exact this hy
  have : Xsp F ≤ LinearMap.ker (S.hT y) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, rfl⟩
    exact hT_symm0 (h1 b)
  exact hT_symm0 (this hx)
end GlobalTheory.LoopC.FixedLift
