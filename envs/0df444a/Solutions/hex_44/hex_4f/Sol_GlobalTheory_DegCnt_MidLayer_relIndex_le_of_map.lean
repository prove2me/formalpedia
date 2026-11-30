-- Prove2me | solution 1 for GlobalTheory.DegCnt.MidLayer.relIndex_le_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:48:50.018348+00:00
-- url     : https://prove2.me/submissions/c4e8cac1-1291-42d2-b58f-7754b8a7a0a4

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_b9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolEqInfMulSupAndMono
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormTerminalDeterminantStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_62.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnramStatement
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeMiddleLayerEichlerLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.MidLayer
namespace GlobalTheory.DegCnt.MidLayer
theorem _root_.solution {G₁ G : Type} [AddCommGroup G₁] [AddCommGroup G] (φ : G₁ →+ G)
    {P₁ Q₁ : AddSubgroup G₁} {P Q : AddSubgroup G} (hP : P ≤ Q ⊔ P₁.map φ) (hQ : Q₁ ≤ Q.comap φ)
    (h : Q₁.relIndex P₁ ≠ 0) : Q.relIndex P ≠ 0 ∧ Q.relIndex P ≤ Q₁.relIndex P₁ := by
  have h1 : (Q.comap φ).relIndex P₁ ≠ 0 := fun h0 => h (AddSubgroup.relIndex_eq_zero_of_le_left hQ h0)
  have h2 : (Q.comap φ).relIndex P₁ ≤ Q₁.relIndex P₁ := AddSubgroup.relIndex_le_of_le_left hQ h
  rw [AddSubgroup.relIndex_comap] at h1 h2
  have h3 : Q.relIndex (P₁.map φ ⊔ Q) ≠ 0 := by rwa [AddSubgroup.relIndex_sup_right]
  have hle : P ⊔ Q ≤ P₁.map φ ⊔ Q := sup_le (hP.trans (sup_le le_sup_right le_sup_left)) le_sup_right
  have h4 : Q.relIndex (P ⊔ Q) ≤ Q.relIndex (P₁.map φ ⊔ Q) := AddSubgroup.relIndex_le_of_le_right hle h3
  rw [AddSubgroup.relIndex_sup_right, AddSubgroup.relIndex_sup_right] at h4
  refine ⟨?_, h4.trans h2⟩
  rw [← AddSubgroup.relIndex_sup_right]
  exact fun h0 => h3 (AddSubgroup.relIndex_eq_zero_of_le_right hle h0)
end GlobalTheory.DegCnt.MidLayer
