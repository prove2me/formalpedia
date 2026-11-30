-- Prove2me | solution 1 for GlobalTheory.PeterssonRigid.gram_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:51:04.800602+00:00
-- url     : https://prove2.me/submissions/233e8e00-eb1c-4e04-9aab-50afa5840cec

import Mathlib
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsometryApplyEqOfFormSubNeZero
import Definitions.hex_eb.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameRealUnitaryOrbitGramRigid
import Theorems.hex_ca.hex_51.Thm_GlobalTheory_PeterssonRigid_conjT_isHermitian
import Theorems.hex_71.hex_33.Thm_GlobalTheory_PeterssonRigid_map_Gm_isHermitian
import Theorems.hex_0f.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_gram_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
open GlobalTheory GlobalTheory.PeterssonRigid
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.PeterssonRigid
theorem _root_.solution {r : ℕ} (X : Data E r) (τ : E →+* ℂ) (m : Matrix (Fin r) (Fin r) ℂ) :
    (gram τ X.Gm m).IsHermitian := by
  rw [FrameDegreeData.gram_eq]
  exact conjT_isHermitian (map_Gm_isHermitian X τ) m
end GlobalTheory.PeterssonRigid
