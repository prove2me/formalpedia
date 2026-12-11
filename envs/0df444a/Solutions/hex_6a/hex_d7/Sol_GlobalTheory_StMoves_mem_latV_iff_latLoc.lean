-- Prove2me | solution 1 for GlobalTheory.StMoves.mem_latV_iff_latLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T20:57:59.5+00:00
-- url     : https://prove2.me/submissions/da29b03e-7c4d-488a-8387-b22dc2b8361d

import Mathlib
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_5c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevAtZ
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_c2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemFrameStabilizerIffLocalStabilizer
import Definitions.hex_a8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompactOpenLatticeStabilizerAtPlaces
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlaceOfSupportedStabilizer
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSuppVecLocEq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a0.hex_b9.Thm_GlobalTheory_AdelicU_mem_latHat_iff
import Theorems.hex_53.hex_69.Thm_GlobalTheory_FinPl_KOpen_mem_latV_iff
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_FinPl_mem_supportedOnPlacesIdeal_iff_components_zero_elsewhere
import Theorems.hex_24.hex_e7.Thm_GlobalTheory_LatticeLocalGlobal_mem_latHat_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.LatPair GlobalTheory.SeeSaw GlobalTheory.FinPl ValuativeRel
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.StMoves
variable {D : D7}
set_option maxHeartbeats 1600000
namespace GlobalTheory.StMoves
theorem _root_.solution (V : HSp D) (L : Lat V) (hL : L.FG) (v : Pl D) (y : Fin V.rank → AE D)
    (hy : ∀ i, y i ∈ idAt D (· = v)) :
    y ∈ GlobalTheory.FinPl.latV V L (· = v) ↔
      GlobalTheory.AdelicU.vecLoc v (finPart D ∘ y) ∈ GlobalTheory.AdelicU.latLoc D.host.F L v := by
  rw [GlobalTheory.FinPl.KOpen.mem_latV_iff V L _ y hy, GlobalTheory.AdelicU.mem_latHat_iff hL]
  refine ⟨fun h => h v, fun h w => ?_⟩
  by_cases e : w = v
  · subst e; exact h
  · have h0 : GlobalTheory.AdelicU.vecLoc w (finPart D ∘ y) = 0 :=
      funext fun i => ((mem_supportedOnPlacesIdeal_iff_components_zero_elsewhere D _ _).1 (hy i)).2 w e
    rw [h0]; exact zero_mem _
end GlobalTheory.StMoves
