-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cnd_tauS_le_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:29:21.167052+00:00
-- url     : https://prove2.me/submissions/442615f7-74b9-41cc-9ea5-18399016d38f

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_4f.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) {C₁ : ℝ} (hC₁ : 1 ≤ C₁) (hq : 1 ≤ X.qq) (hY : 2 ≤ cn_Y X) :
    cn_tauS X C₁ ≤ 1 / 2 := by
  have hqR : (1 : ℝ) ≤ (X.qq : ℝ) := by exact_mod_cast hq
  have h1 : (1 : ℝ) ≤ C₁ * (X.qq : ℝ) := by nlinarith
  have h2 : cn_tauS X C₁ ≤ cn_Y X ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h3 : cn_Y X ^ (-(1 : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ (by norm_num) hY
  exact le_trans h2 h3
end Formalism.MainNotions.LeviCoordinates
