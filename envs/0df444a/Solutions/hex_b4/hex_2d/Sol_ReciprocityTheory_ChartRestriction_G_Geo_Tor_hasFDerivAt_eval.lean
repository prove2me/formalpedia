-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.hasFDerivAt_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:29:16.200799+00:00
-- url     : https://prove2.me/submissions/63c59ade-8ea3-486a-89f2-910340efb9c8

import Mathlib
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open MvPolynomial
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {I : Type} [Fintype I] [DecidableEq I] (p : MvPolynomial I ℂ) (x : I → ℂ) :
    HasFDerivAt (fun x => eval x p) (∑ i, eval x (pderiv i p) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) i) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a x
  | add p q hp hq =>
    refine ((hp.add hq).congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => map_add _ _ _)
    simp [add_smul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    refine ((hp.mul (hasFDerivAt_apply (𝕜 := ℂ) j x)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp)
    simp [pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm, apply_ite, add_comm]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
