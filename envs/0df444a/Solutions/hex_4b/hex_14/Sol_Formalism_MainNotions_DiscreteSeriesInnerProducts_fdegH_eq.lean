-- Prove2me | solution 1 for Formalism.MainNotions.DiscreteSeriesInnerProducts.fdegH_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:44:12.767052+00:00
-- url     : https://prove2.me/submissions/bca81ace-cbec-402b-9c20-57e4f29dd2a5

import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_84.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FramedTwoCoboundaries
import Definitions.hex_9b.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionElement
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Theorems.hex_e0.hex_8c.Thm_Formalism_MainNotions_DiscreteSeriesInnerProducts_integral_normSq_coef
import Theorems.hex_e1.hex_44.Thm_Formalism_MainNotions_DiscreteSeriesInnerProducts_inner_self_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DiscreteSeriesInnerProducts
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.TheoremBConstants
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.DiscreteSeriesInnerProducts
theorem _root_.solution {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)} {μG : Measure (Mt k r)} {d : ℝ}
    (hd : 0 < d) (hS : ∀ v w v' w' : H,
      ∫ x, ⟪w, σ (Matrix.of x) v⟫_ℂ * star ⟪w', σ (Matrix.of x) v'⟫_ℂ ∂μG = ⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ / (d : ℂ))
    {w0 : H} (hw : w0 ≠ 0) : fdegH μG σ w0 = d := by
  have e := hS w0 w0 w0 w0
  have hI : ∫ x, ⟪w0, σ (Matrix.of x) w0⟫_ℂ * star ⟪w0, σ (Matrix.of x) w0⟫_ℂ ∂μG =
      ((∫ x, ‖⟪w0, σ (Matrix.of x) w0⟫_ℂ‖ ^ 2 ∂μG : ℝ) : ℂ) := integral_normSq_coef
  rw [hI, inner_self_C] at e
  have hn : 0 < ‖w0‖ := norm_pos_iff.2 hw
  have e' : (∫ x, ‖⟪w0, σ (Matrix.of x) w0⟫_ℂ‖ ^ 2 ∂μG) = ‖w0‖ ^ 4 / d := by
    have : (((∫ x, ‖⟪w0, σ (Matrix.of x) w0⟫_ℂ‖ ^ 2 ∂μG : ℝ)) : ℂ) = ((‖w0‖ ^ 4 / d : ℝ) : ℂ) := by
      rw [e]; push_cast; ring_nf
    exact_mod_cast this
  unfold fdegH
  rw [e']
  field_simp
end Formalism.MainNotions.DiscreteSeriesInnerProducts
