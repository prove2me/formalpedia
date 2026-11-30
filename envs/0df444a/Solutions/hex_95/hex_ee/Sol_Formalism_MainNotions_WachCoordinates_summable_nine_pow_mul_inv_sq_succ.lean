-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.summable_nine_pow_mul_inv_sq_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:06:42.26438+00:00
-- url     : https://prove2.me/submissions/5c45ca34-d4ae-43cd-ab89-5f595e015338

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_e5.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_BoundedNumeratorPowerSummability

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution (l : ℕ) (hl : 3 ≤ l) (n : ℕ) (H : ZMod n → ℕ) (h : ℕ) (c : ZMod n) (K : ℝ)
    (hK : 0 ≤ K) (hH : ∀ x, H x ≤ 2 * h) :
    Summable fun a : ℕ => ((H (c + ((a + 1 : ℕ) : ZMod n)) : ℝ) + K + 3) / ((l : ℝ) - 1) ^ a := by
  have hl' : (3 : ℝ) ≤ l := by exact_mod_cast hl
  have hgeo : Summable fun a : ℕ => ((2 * h : ℝ) + K + 3) * (((l : ℝ) - 1)⁻¹) ^ a := by
    apply Summable.mul_left
    apply summable_geometric_of_lt_one
    · apply inv_nonneg.mpr; linarith
    · apply inv_lt_one_of_one_lt₀; linarith
  refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) hgeo
  · apply div_nonneg
    · positivity
    · apply pow_nonneg; linarith
  · rw [inv_pow, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right
    · have : (H (c + ((a + 1 : ℕ) : ZMod n)) : ℝ) ≤ 2 * h := by exact_mod_cast hH _
      linarith
    · apply pow_nonneg; linarith
end Formalism.MainNotions.WachCoordinates
