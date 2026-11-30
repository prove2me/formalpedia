-- Prove2me | solution 1 for GlobalTheory.Grow.ModGrowth.translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:04:30.365141+00:00
-- url     : https://prove2.me/submissions/7afa8c73-39a6-4eed-9f95-e638062b1389

import Mathlib
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_ce.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_QuotIntegrableIffCutoff
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Theorems.hex_8b.hex_cb.Thm_GlobalTheory_Grow_modGrowth_iff_exp
import Theorems.hex_0f.hex_8f.Thm_GlobalTheory_Grow_ModGrowthExp_translate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V W : HSp D)
variable {X : Type} [NormedAddCommGroup X]
variable {V W}
namespace GlobalTheory.Grow
namespace ModGrowth
theorem _root_.solution {f : GA D V → X} (h : ModGrowth V f) (a b : GA D V) :
    ModGrowth V fun g => f (a * g * b) := by
  obtain ⟨A, hA⟩ := modGrowth_iff_exp.1 h
  exact modGrowth_iff_exp.2 ⟨A, hA.translate a b⟩
end ModGrowth
end GlobalTheory.Grow
