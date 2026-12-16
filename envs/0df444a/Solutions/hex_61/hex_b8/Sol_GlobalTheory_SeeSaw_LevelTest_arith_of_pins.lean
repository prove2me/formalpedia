-- Prove2me | solution 1 for GlobalTheory.SeeSaw.LevelTest.arith_of_pins
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:01:03.314671+00:00
-- url     : https://prove2.me/submissions/067946b2-e865-47f3-9f8c-59d5f9727775

import Mathlib
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BaseMatrixGlApply
import Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinnedWithFinIff
import Definitions.hex_69.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstVertexIteratedLevelChainInFrame
import Definitions.hex_7f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetricPositionLevelShapeOnParabolic
import Definitions.hex_39.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceIdempotentUnderEqOfLiesOver
import Definitions.hex_9a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnifUnit
import Definitions.hex_86.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelPrimeSplitsCompletelyInCmField
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterEqOneIntegralUnitsUnramifiedAdelic
import Definitions.hex_05.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LatNotSelfDual
import Theorems.hex_67.hex_df.Thm_GlobalTheory_SeeSaw_LevelTest_arith_iff
import Theorems.hex_05.hex_65.Thm_GlobalTheory_SeeSaw_LevelTest_charUnramAt_of
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LatPair GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (CharUnramAt)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (colGroup colChar)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.LevelTest
variable {D : D7} {u : D.what₂.Word} {a : XPart D u} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {ι : Type} (o : OffX a k ι) (G : ∀ PP : a.c.Pg, GX a o.ζ₀ PP.1)
namespace GlobalTheory.SeeSaw.LevelTest
theorem _root_.solution (hc : a.c.Is) (hP : GlobalTheory.Core.Mi.IsTypePlaces a.c.Pg) (ho : PinOffX o) (hL : a.Lz.SigOK ∧ a.Lz.IsPosDef) :
    Arith o G := by
  refine (arith_iff o G (fun i => (ho.overT _).1 ⟨i, rfl⟩) hP.1).2 ⟨fun v hv => ⟨fun x h1 _ h3 h4 => hc.chars.2.1 x h1 h3 h4,
    fun j h1 h2 => charUnramAt_of fun w hw => ?_⟩, hL⟩
  have := hc.unr ⟨j - 1, by omega⟩ w (fun h => hv (hw ▸ h))
  rwa [show j - 1 + 1 = j by omega] at this
end GlobalTheory.SeeSaw.LevelTest
