-- Prove2me | solution 1 for SYK.GaussianChaos.partialList_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:05:09.49395+00:00
-- url     : https://prove2.me/submissions/ab2dcf94-6be0-4e45-90fa-00d3fc1a27ad

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Theorems.hex_64.hex_2a.Thm_SYK_GaussianChaos_contDiff_coordDeriv_succ
public import Theorems.hex_10.hex_70.Thm_SYK_GaussianChaos_coordDeriv_comm

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution {l k : List ι} (hp : l.Perm k)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ l.length f) :
    partialList l f = partialList k f := by
  induction hp generalizing f with
  | nil => rfl
  | @cons i l k hp ih =>
      exact ih (contDiff_coordDeriv_succ i l.length hf)
  | swap i j l =>
      simp only [partialList]
      rw [coordDeriv_comm j i (hf.of_le (by
        exact_mod_cast (show 2 ≤ (j :: i :: l).length by simp)))]
  | trans hp hq ih ih' =>
      exact (ih hf).trans (ih' (by simpa only [← hp.length_eq] using hf))
end SYK.GaussianChaos
