-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.TB.MV.monoVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:24:18.708242+00:00
-- url     : https://prove2.me/submissions/10322069-35a8-4e7e-8b9d-f9ad781229b9

import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_0b.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_MonoVal
import Theorems.hex_65.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_TB_MV_coeff_fold
import Theorems.hex_1a.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_TB_MV_dof_single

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.MV
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace ReciprocityTheory.ChartRestriction.G.TB.MV
theorem _root_.solution : MonoValSt := by
  intro k _ d ι _ j hj α g
  classical
  by_cases h01 : (1 : k) = 0
  · haveI : Subsingleton k := subsingleton_of_zero_eq_one h01.symm
    exact Subsingleton.elim _ _
  · simp only [DpolyOf, MvPolynomial.support_monomial, if_neg h01, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl, map_one, one_mul, DmonOf, dof_single]
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [ite_true, map_one, one_mul]
    have hcd : Function.Injective (fun l : ι => ((0 : Fin 1), j l)) :=
      fun a b h => hj (Prod.mk.inj h).2
    have hf := coeff_fold (k := k) (fun l : ι => ((0 : Fin 1), j l)) hcd α g
      (Finset.univ : Finset ι).toList (Finset.nodup_toList _) 0
    try simp only at hf
    rw [hf]
    simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.one_ascFactorial, Finset.sum_map_toList,
      Finset.prod_map_toList]
    rw [mul_comm]
    try push_cast
    try rfl
end ReciprocityTheory.ChartRestriction.G.TB.MV
