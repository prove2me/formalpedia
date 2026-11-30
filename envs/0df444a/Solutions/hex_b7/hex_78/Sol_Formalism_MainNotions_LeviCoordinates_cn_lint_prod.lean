-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_lint_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:00:38.099857+00:00
-- url     : https://prove2.me/submissions/98cc321d-7857-44a1-b082-8d5ef9cf192b

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_de.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnDensNonneg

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
open MeasureTheory Finset
open scoped ENNReal
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {a : ℕ} (h : Fin a → ℝ → ℝ) (hi : ∀ i, Integrable (h i)) (h0 : ∀ i t, 0 ≤ h i t) :
    ∫⁻ t : Fin a → ℝ, ENNReal.ofReal (∏ i, h i (t i)) = ENNReal.ofReal (∏ i, ∫ s, h i s) := by
  rw [← integral_fintype_prod_volume_eq_prod]
  refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
  · exact Integrable.fintype_prod hi
  · exact Filter.Eventually.of_forall fun t => Finset.prod_nonneg fun i _ => h0 i (t i)
end Formalism.MainNotions.LeviCoordinates
