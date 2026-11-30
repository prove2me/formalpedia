-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.LF.InvFun.order_lim_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:34:14.691453+00:00
-- url     : https://prove2.me/submissions/200d5575-f5a6-43a5-88ce-439a58f9665e

import Mathlib
import Definitions.hex_6c.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun
import Theorems.hex_90.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_coeff_it_stable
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
theorem _root_.solution (n : ℕ) (i : σ) : ((n + 1 : ℕ) : ℕ∞) ≤ (lim φ L M i - it φ L M n i).order := by
  apply le_order
  intro e he
  have he' : e.degree ≤ n := by
    have : e.degree < n + 1 := by exact_mod_cast he
    omega
  rw [map_sub, coeff_lim, sub_eq_zero, ← Nat.add_sub_cancel' he']
  exact (coeff_it_stable φ L M hnl e.degree (n - e.degree) e le_rfl i).symm
end ReciprocityTheory.ChartRestriction.G.LF.InvFun
