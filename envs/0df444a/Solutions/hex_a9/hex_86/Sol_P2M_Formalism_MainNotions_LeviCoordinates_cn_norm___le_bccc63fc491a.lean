-- Prove2me | solution 1 for P2M_Formalism_MainNotions_LeviCoordinates_cn_norm___le_bccc63fc491a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:11:52.187282+00:00
-- url     : https://prove2.me/submissions/ad4e9d51-2c3f-434a-bea3-1e4156128228

import Definitions.hex_de.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnDensNonneg
import Definitions.hex_ed.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnKappaBoundAbs
import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Theorems.hex_41.hex_08.Thm_Formalism_HermitianLatticeCounting_Final_S7_posTypeBound
import Theorems.hex_0c.hex_7f.Thm_Formalism_MainNotions_BridgeLemma_CData_fdegAll_nonneg
import Theorems.hex_a6.hex_74.Thm_Formalism_MainNotions_BridgeLemma_positive_type_notation_eq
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
theorem _root_.solution (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (y : X.I.GA) :
    ‖X.φ y‖ ≤ fdegAll X.I X.σ X.w * (X.e 1).re := by
  have hp : X.I.IsPosType X.e := hX.1.2.2.2.2.2.2.1.2.2.2.1
  have he : ‖X.e y.2‖ ≤ (X.e 1).re := Formalism.HermitianLatticeCounting.Final.S7.posTypeBound X.I.Gf X.e (positive_type_notation_eq X.I hp) y.2
  have hm : ∀ v, ‖coefOn (X.σ v) (X.w v) (X.w v) (y.1 v)‖ ≤ 1 := by
    intro v
    have hU : IsURepOn (UJset (X.I.ε v)) (X.σ v) := (hX.2.1.1 v).2.2.1
    have hw : ‖X.w v‖ = 1 := (hX.2.1.2.1 v).1
    unfold coefOn
    refine le_trans (norm_inner_le_norm _ _) ?_
    rw [hU.2.1 _ (y.1 v).2, hw]
    norm_num
  unfold CData.φ phe phOf
  rw [norm_mul, norm_mul, norm_star, norm_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg X.fdegAll_nonneg]
  have h1 : ∏ v, ‖coefOn (X.σ v) (X.w v) (X.w v) (y.1 v)‖ ≤ 1 :=
    Finset.prod_le_one (fun v _ => norm_nonneg _) fun v _ => hm v
  have h2 := X.fdegAll_nonneg
  have h3 : 0 ≤ ∏ v, ‖coefOn (X.σ v) (X.w v) (X.w v) (y.1 v)‖ := Finset.prod_nonneg fun v _ => norm_nonneg _
  calc fdegAll X.I X.σ X.w * (∏ v, ‖coefOn (X.σ v) (X.w v) (X.w v) (y.1 v)‖) * ‖X.e y.2‖
      ≤ fdegAll X.I X.σ X.w * 1 * (X.e 1).re := by gcongr
    _ = _ := by ring
end Formalism.MainNotions.LeviCoordinates
