-- Prove2me | solution 1 for CompanionTheory.ThKR.LL.isUnit_big
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T17:32:03.341865+00:00
-- url     : https://prove2.me/submissions/9b062d90-5d7e-4a7f-923f-029e9059d47d

import Definitions.hex_5f.hex_d7.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_HasDerivAtSchwartzToL2
import Definitions.hex_64.hex_d7.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_IsoOfIntegral
import Theorems.hex_18.hex_05.Thm_CompanionTheory_ThKR_LL_Intw_mul
import Theorems.hex_98.hex_5f.Thm_CompanionTheory_ThKR_LL_Iso_mul
import Theorems.hex_65.hex_68.Thm_CompanionTheory_ThKR_LL_isUnit_ph
import Theorems.hex_d2.hex_8c.Thm_CompanionTheory_ThKR_LL_isUnit_dil
import Theorems.hex_11.hex_31.Thm_CompanionTheory_ThKR_LL_isUnit_fou
import Theorems.hex_6f.hex_db.Thm_CompanionTheory_ThKR_LL_isUnit_fouInv
import Theorems.hex_63.hex_ba.Thm_CompanionTheory_ThKR_LL_LD_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix GlobalTheory.RealWeil CompanionTheory.ThKF.E Filter Topology
open scoped Real RealInnerProductSpace FourierTransform
open CompanionTheory CompanionTheory.ThKR CompanionTheory.ThKR.LL
variable {l : Type} [Fintype l]
namespace CompanionTheory.ThKR.LL
theorem _root_.solution {Ai : Eu l →L[ℝ] Eu l} (h : IsUnit Ai) (B C : Eu l →L[ℝ] Eu l) {c : ℝ} (hc : c ≠ 0) :
    IsUnit (big Ai B C c) := by
  refine (isUnit_ph _).mul (IsUnit.mul ?_ (isUnit_fou.mul ((isUnit_ph _).mul isUnit_fouInv)))
  rw [Algebra.smul_def]
  exact ((IsUnit.mk0 (c : ℂ) (by simpa using hc)).map _).mul (isUnit_dil h)
end CompanionTheory.ThKR.LL
