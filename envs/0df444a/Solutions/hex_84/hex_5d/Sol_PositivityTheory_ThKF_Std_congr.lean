-- Prove2me | solution 1 for PositivityTheory.ThKF.Std.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:28:58.880486+00:00
-- url     : https://prove2.me/submissions/23cdedff-0c30-4990-9cf7-e6d99268ef1e

import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKF
namespace Std
theorem _root_.solution {φ w : ∀ v : Pl F, (κ → Fv F v) → ℂ} (hw : Std w) (h : ∀ᶠ v in cofinite, φ v = w v) : Std φ := by
  filter_upwards [hw, h] with v h1 h2 using h2.trans h1
end Std
end PositivityTheory.ThKF
