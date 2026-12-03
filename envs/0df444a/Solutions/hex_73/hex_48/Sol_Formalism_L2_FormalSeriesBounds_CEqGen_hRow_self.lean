-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.CEqGen.hRow_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T04:45:06.354793+00:00
-- url     : https://prove2.me/submissions/ba73a82d-2d61-4c27-8563-140921b28583

import Definitions.hex_d9.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_UnshiftEvalEqSubstRawUnit
import Definitions.hex_6c.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives
import Theorems.hex_5f.hex_bf.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_expPt_self0
import Theorems.hex_a0.hex_d9.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_subst_E_hCol
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.CEqGen
open Formalism.IncomingBounds PartialDerivEval RowTiePCEq RowTiePCEqSum RowTiePCEqDer ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0)
namespace Formalism.L2.FormalSeriesBounds.CEqGen
theorem _root_.solution : (Y.rawSelf p).hRow = ∑ col, (colU Y p col).hRow := by
  have hES := MvPowerSeries.hasSubst_of_constantCoeff_zero (expPt_self0 Y p)
  show ((Y.k : ℕ) : C) • MvPowerSeries.subst (fun q : Fin 2 × (Fin 2 × Fin dd) => (Y.rawSelf p).expPt q.1 q.2)
    (∑ col, hCol col Y.h) = ∑ col, ((Y.k : ℕ) : C) •
      MvPowerSeries.subst (fun q : Fin 2 × Fin dd => (colU Y p col).expPt q.1 q.2) Y.h
  rw [← MvPowerSeries.coe_substAlgHom hES, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [MvPowerSeries.coe_substAlgHom, subst_E_hCol]
end Formalism.L2.FormalSeriesBounds.CEqGen
