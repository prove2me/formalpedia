-- Prove2me | solution 1 for GlobalTheory.SeeSaw.LevelTest.unif_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T14:22:03.144046+00:00
-- url     : https://prove2.me/submissions/f4bd2d88-9be7-425d-a430-e9c00a9b9d44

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
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_27.hex_d9.Thm_GlobalTheory_FinPl_SplitApprox_exists_nat
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_55.hex_c8.Thm_PI_SplitIntLoc_Proof_mem_max_iff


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
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (q : GlobalTheory.FinPl.SplitPt D K) {PP : Formalism.L2.DIV.Pl D.host.E}
namespace GlobalTheory.SeeSaw.LevelTest
theorem _root_.solution (ϖ : Unif K) {π : Kˣ} (h : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif π) : valuation K ((ϖ.1 : 𝒪[K]) : K) = valuation K (π : K) := by
  have hq := (GlobalTheory.FinPl.SplitApprox.exists_nat ϖ).1
  refine le_antisymm ((h _).1 hq) ?_
  have h1 := (h _).2 le_rfl
  have hm : (⟨(π : K), h1.le⟩ : 𝒪[K]) ∈ maximalIdeal 𝒪[K] := Valuation.Integer.not_isUnit_iff_valuation_lt_one.2 h1
  obtain ⟨r, hr⟩ := ϖ.mem_max_iff.1 hm
  have hr' : (π : K) = ((ϖ.1 : 𝒪[K]) : K) * r := congrArg (fun x : 𝒪[K] => (x : K)) hr
  rw [hr', map_mul]; exact mul_le_of_le_one_right' r.2
end GlobalTheory.SeeSaw.LevelTest
