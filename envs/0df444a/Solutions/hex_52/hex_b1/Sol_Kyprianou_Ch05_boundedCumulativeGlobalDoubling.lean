-- Prove2me | solution 1 for Kyprianou.Ch05.boundedCumulativeGlobalDoubling
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:34:57.43704+00:00
-- url     : https://prove2.me/submissions/776eac9c-57d2-4fd4-9cc4-eaafab60786f

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open Filter Set
set_option autoImplicit false

/-- A bounded monotone cumulative function with a positive regular-variation ratio at zero satisfies a global doubling inequality. -/
theorem solution (F : Real → Real) (rho : Real) (hrho : 0 ≤ rho)
    (hm : Monotone F) (hn : ∀ x : Real, 0 ≤ F x)
    (hbounded : ∃ M : Real, ∀ x : Real, F x ≤ M)
    (hpos : ∀ᶠ x in nhdsWithin (0:Real) (Ioi 0), 0 < F x)
    (hDouble : Tendsto (fun x : Real => F (2*x)/F x)
      (nhdsWithin (0:Real) (Ioi 0)) (nhds ((2:Real)^rho))) :
    ∃ p : Real, 0 ≤ p ∧ ∀ x : Real, 0 < x → F (2*x) ≤ (2:Real)^p*F x := by
  let l := nhdsWithin (0:Real) (Ioi 0)
  have hp : (2:Real)^rho < (2:Real)^(rho+1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hd : ∀ᶠ x in l, 0 < F x ∧ F (2*x) ≤ (2:Real)^(rho+1)*F x := by
    filter_upwards [hpos,hDouble.eventually (Iio_mem_nhds hp)] with x hx hh
    exact ⟨hx,((div_lt_iff₀ hx).mp hh).le⟩
  obtain ⟨a,ha,hda⟩ := (nhdsGT_basis_Ioc (0:Real)).eventually_iff.mp hd
  have hfa : 0 < F a := (hda (show a ∈ Ioc (0:Real) a from ⟨ha,le_rfl⟩)).1
  obtain ⟨M,hM⟩ := hbounded
  have ht : Tendsto (fun p : Real => (2:Real)^p) atTop atTop :=
    tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)
  obtain ⟨b,hb⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (M/F a)))
  let p := max (rho+1) b
  have hp0 : 0 ≤ p := (by linarith : 0 ≤ rho+1).trans (le_max_left _ _)
  refine ⟨p,hp0,?_⟩
  intro x hx
  by_cases hxa : x ≤ a
  · exact ((hda (show x ∈ Ioc (0:Real) a from ⟨hx,hxa⟩)).2).trans
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_left _ _)) (hn x))
  · have h := (div_le_iff₀ hfa).mp (hb p (le_max_right _ _))
    exact (hM _).trans (h.trans (mul_le_mul_of_nonneg_left (hm (le_of_not_ge hxa))
      (Real.rpow_nonneg (by norm_num) _)))
