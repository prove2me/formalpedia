-- Prove2me | solution 1 for GlobalTheory.PTypicalTangent.lg_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:30:45.387329+00:00
-- url     : https://prove2.me/submissions/81b4147d-f98f-47ef-a669-33b760d15a90

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_ca.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtRescaleGood
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_31.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPTypicalTangent
import Theorems.hex_aa.hex_31.Thm_GlobalTheory_PTypicalTangent_lg_low
import Theorems.hex_35.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Sh_pt_hK_of_low
import Theorems.hex_b8.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_Sh_pt_subst_agree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PTypicalTangent
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open Classical
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
namespace GlobalTheory.PTypicalTangent
theorem _root_.solution (G : LogFGL v d) {τ : Type*} {x y : Fin d → MvPowerSeries τ C}
    (hx : ∀ a, constantCoeff (x a) = 0) (hy : ∀ a, constantCoeff (y a) = 0) (k : ℕ)
    (h : PTAgree k x y) (a : Fin d) (e : τ →₀ ℕ) (he : e.degree < k) :
    coeff e (subst x (G.lg a)) = coeff e (subst y (G.lg a)) := by
  have hsx : HasSubst x := hasSubst_of_constantCoeff_zero hx
  have hsy : HasSubst y := hasSubst_of_constantCoeff_zero hy
  have split : ∀ z : Fin d → MvPowerSeries τ C, HasSubst z →
      subst z (G.lg a) = z a + subst z (G.lg a - X a) := by
    intro z hz; rw [subst_sub hz, subst_X hz]; ring
  rw [split x hsx, split y hsy, map_add, map_add, h a e he,
    pt_subst_agree hsx hsy hx hy (G.lg a - X a) k h (pt_hK_of_low (lg_low G a) x y) e
      (by omega)]
end GlobalTheory.PTypicalTangent
