-- Prove2me | solution 1 for Nikodym.LowerBound.eventually_sum_choose_le_hilbert
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:44:45.171287+00:00
-- url     : https://prove2.me/submissions/d07b7628-7b45-4851-bbed-360d66c25555

import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Definitions.hex_f2.hex_5f.Def_Nikodym_LowerBound_Algebra_ProperCut
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
import Definitions.hex_60.hex_49.Def_Nikodym_LowerBound_Algebra_Assembly
import Theorems.hex_d3.hex_53.Thm_Nikodym_LowerBound_coeff_coeffProj
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.coeff_coeffProj
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {I : Ideal (MvPolynomial (Fin d) K)} {Δ : ℕ}
    {e : Fin Δ → ℕ}
    (hlow : ∀ t, ∑ i ∈ Finset.univ.filter (fun i ↦ e i ≤ t),
      (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t) :
    ∀ᶠ t : ℕ in Filter.atTop,
      ∑ i, (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t := by
  filter_upwards [Filter.eventually_ge_atTop (∑ i, e i)] with t ht
  have h : Finset.univ.filter (fun i ↦ e i ≤ t) = (Finset.univ : Finset (Fin Δ)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans ht
  simpa [h] using hlow t
end Nikodym.LowerBound
