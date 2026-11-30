-- Prove2me | solution 1 for Kyprianou.Ch05.indexOneNormalisedTailLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:49:30.946181+00:00
-- url     : https://prove2.me/submissions/b0c4cf9f-ea87-4ea3-ad4e-fabfe5fb67ce

import Theorems.hex_5a.hex_00.Thm_Kyprianou_Ch05_levySquaredDeficitTailBoundV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- At regular variation index one all normalised positive Levy tails vanish. -/
theorem solution (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (h : IsKilledLaplaceTriplet 0 d Pi Phi) (l : Filter Real)
    (hp : ∀ᶠ x in l, 0 < x) (hPhi : ∀ t : Real, 0 < t → 0 < Phi t)
    (hRV : Tendsto (fun x : Real => Phi (2*(1/x))/Phi (1/x)) l (nhds 2))
    (e : Real) (he : 0 < e) :
    Tendsto (fun x : Real => (Pi (Ioi (e*x))).toReal/Phi (1/x)) l (nhds 0) := by
  let C := (1-Real.exp (-e))^2
  have hc : 0 < C := sq_pos_of_pos (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos he)))
  have hh := ((tendsto_const_nhds (x := (2 : Real))).sub hRV).div_const C
  rw [sub_self,zero_div] at hh
  apply squeeze_zero' _ _ hh
  · filter_upwards [hp] with x hx
    exact div_nonneg ENNReal.toReal_nonneg (hPhi _ (one_div_pos.mpr hx)).le
  · filter_upwards [hp] with x hx
    have hs : 0 < 1/x := one_div_pos.mpr hx
    have hpos := hPhi _ hs
    have h := levySquaredDeficitTailBoundV1 d Pi Phi h (1/x) e hs he
    rw [show e/(1/x) = e*x by field_simp [hx.ne']] at h
    apply (le_div_iff₀ hc).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hpos).mpr
    rw [sub_mul,div_mul_cancel₀ _ hpos.ne']
    exact h
