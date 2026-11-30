-- Prove2me | solution 1 for GlobalTheory.RowStab.iso_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:54:55.07831+00:00
-- url     : https://prove2.me/submissions/9a02145b-0413-43f0-b970-e5e6c7469856

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_ec.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemIpowSmulOfSmulMem
import Definitions.hex_d0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianUnipotentGeneratorMapIsometryStatement
import Definitions.hex_c8.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianUnipotentGeneratorMapCompNegStatement
import Definitions.hex_0f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ReferenceLatticeMemOfMemInnerSpanStatement
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RefLatticeStabilizerMiddleBottomLayers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.RowStab
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
variable (N : NF H r)
namespace GlobalTheory.RowStab
theorem _root_.solution (F : FlagD H r) : ∀ x ∈ F.X, ∀ y ∈ F.X, H.B x y = 0 := by
  have h1 : ∀ a : Fin r, ∀ y ∈ F.X, H.B (F.e a.castSucc) y = 0 := by
    intro a y hy
    have : F.X ≤ LinearMap.ker (H.B (F.e a.castSucc)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨b, -, rfl⟩
      exact F.iso a b
    exact this hy
  intro x hx y hy
  have : F.X ≤ LinearMap.ker (H.B.flip y) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, -, rfl⟩
    exact h1 b y hy
  exact this hx
end GlobalTheory.RowStab
