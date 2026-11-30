-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.LF.InvFun.subst_lim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:44:57.3243+00:00
-- url     : https://prove2.me/submissions/43301592-ac2e-4a67-9068-d3fea7d946d6

import Mathlib
import Definitions.hex_6c.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun
import Theorems.hex_a9.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_subst_sub_subst_order
import Theorems.hex_84.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_order_lin
import Theorems.hex_5c.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_lin_sub
import Theorems.hex_13.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_lin_lin
import Theorems.hex_c6.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_lin_one
import Theorems.hex_1f.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_subst_lin
import Theorems.hex_38.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_constantCoeff_it
import Theorems.hex_55.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_order_lim_sub
import Theorems.hex_5b.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_constantCoeff_lim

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
theorem _root_.solution (hLM : L * M = 1) (i : σ) : subst (lim φ L M) (φ i) = X i := by
  have hc := constantCoeff_lim φ L M hnl
  have hs : HasSubst (lim φ L M) := hasSubst_of_constantCoeff_zero hc
  have hφ : φ i = nl φ L i + lin L (fun j => X j) i := by rw [nl, sub_add_cancel]
  have key : ∀ n : ℕ, ((n + 1 : ℕ) : ℕ∞) ≤ (subst (lim φ L M) (φ i) - X i).order := by
    intro n
    have hX : X i = lin L (it φ L M (n + 1)) i + subst (it φ L M n) (nl φ L i) := by
      rw [show it φ L M (n + 1) = lin M (fun j => X j - subst (it φ L M n) (nl φ L j)) from rfl,
        lin_lin, hLM, lin_one, sub_add_cancel]
    have e : subst (lim φ L M) (φ i) - X i =
        (subst (lim φ L M) (nl φ L i) - subst (it φ L M n) (nl φ L i)) +
          lin L (fun j => lim φ L M j - it φ L M (n + 1) j) i := by
      rw [← lin_sub, hφ, subst_add hs, subst_lin _ hs, hX]; ring
    rw [e]
    refine le_trans (le_min ?_ ?_) min_order_le_add
    · refine le_trans ?_ (subst_sub_subst_order _ _ hc (constantCoeff_it φ L M hnl n) (n + 1)
        (fun l => order_lim_sub φ L M hnl n l) _ (hnl i))
      exact_mod_cast (by omega : n + 1 ≤ n + 1 + 1)
    · refine order_lin _ _ _ (fun j => le_trans ?_ (order_lim_sub φ L M hnl (n + 1) j)) i
      exact_mod_cast (by omega : n + 1 ≤ n + 1 + 1)
  ext e
  rw [← sub_eq_zero, ← map_sub]
  apply coeff_of_lt_order
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self e.degree) (key e.degree)
end ReciprocityTheory.ChartRestriction.G.LF.InvFun
