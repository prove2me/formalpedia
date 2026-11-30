-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.LF.InvFun.constantCoeff_lim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:18:07.693052+00:00
-- url     : https://prove2.me/submissions/e57e1aeb-fe0d-4098-abbf-72223834019b

import Mathlib
import Definitions.hex_6c.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun
import Theorems.hex_38.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_constantCoeff_it
import Theorems.hex_7b.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_coeff_lim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.LF ReciprocityTheory.ChartRestriction.G.LF.InvFun
variable {σ R : Type} [CommRing R]
variable [Fintype σ] [DecidableEq σ] (φ : σ → MvPowerSeries σ R) (L M : Matrix σ σ R)
  (hnl : ∀ i, 2 ≤ (nl φ L i).order)
include hnl
namespace ReciprocityTheory.ChartRestriction.G.LF.InvFun
theorem _root_.solution (i : σ) : constantCoeff (lim φ L M i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lim, map_zero, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_it φ L M hnl]
end ReciprocityTheory.ChartRestriction.G.LF.InvFun
