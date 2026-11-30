-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.torus_zero_set_measure_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T16:03:36.653037+00:00
-- url     : https://prove2.me/submissions/e71ab6fd-439e-471c-9a19-9262ea1c1df8

import Definitions.hex_9a.hex_64.Def_ReciprocityTheory_SemistableReduction_TorusMeanB
import Definitions.hex_bc.hex_99.Def_ReciprocityTheory_SemistableReduction_TorusMeanC
import Theorems.hex_26.hex_23.Thm_ReciprocityTheory_MultiplicativeHeights_exists_top_coeffIn
import Theorems.hex_ec.hex_93.Thm_ReciprocityTheory_MultiplicativeHeights_eval_const_of_vars_empty
import Theorems.hex_34.hex_54.Thm_ReciprocityTheory_MultiplicativeHeights_measurableSet_zeroTorus
import Theorems.hex_b5.hex_9d.Thm_ReciprocityTheory_MultiplicativeHeights_tmSlice_coeff
import Theorems.hex_93.hex_c4.Thm_ReciprocityTheory_MultiplicativeHeights_tm_eval_update
import Theorems.hex_4d.hex_40.Thm_ReciprocityTheory_MultiplicativeHeights_tm_measure_null
import Theorems.hex_a1.hex_03.Thm_ReciprocityTheory_MultiplicativeHeights_torusPoint_update
import Theorems.hex_63.hex_9b.Thm_ReciprocityTheory_MultiplicativeHeights_vars_coeffIn_subset
import Theorems.hex_64.hex_71.Thm_ReciprocityTheory_MultiplicativeHeights_zero_set_circ_null


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open MeasureTheory Real Function
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace ReciprocityTheory.MultiplicativeHeights
theorem _root_.solution (S : Finset ι) : ∀ f : MvPolynomial ι ℂ, f.vars ⊆ S → f ≠ 0 →
    torusProb ι {θ | MvPolynomial.eval (torusPoint θ) f = 0} = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro f hS hf
    have hc : MvPolynomial.constantCoeff f ≠ 0 := by
      intro h0
      apply hf
      apply MvPolynomial.funext
      intro x
      rw [eval_const_of_vars_empty f hS, h0]
      simp
    have : {θ : ι → ℝ | MvPolynomial.eval (torusPoint θ) f = 0} = ∅ := by
      ext θ
      simp [eval_const_of_vars_empty f hS, hc]
    rw [this, measure_empty]
  | insert i S' hi ih =>
    intro f hS hf
    obtain ⟨d, hd, htop⟩ := exists_top_coeffIn i f hf
    have hg : torusProb ι {θ | MvPolynomial.eval (torusPoint θ) (coeffIn i d f) = 0} = 0 := by
      apply ih _ _ hd
      intro j hj
      have h1 := vars_coeffIn_subset i d f hj
      rw [Finset.mem_erase] at h1
      have h2 := hS h1.2
      rw [Finset.mem_insert] at h2
      exact h2.resolve_left h1.1
    apply tm_measure_null i (measurableSet_zeroTorus f)
    have hae : ∀ᵐ θ ∂(torusProb ι), MvPolynomial.eval (torusPoint θ) (coeffIn i d f) ≠ 0 := by
      rw [ae_iff]; simpa using hg
    filter_upwards [hae] with θ hθ
    have hp : tmSlice i (torusPoint θ) f ≠ 0 := by
      intro h0
      apply hθ
      rw [← tmSlice_coeff, h0, Polynomial.coeff_zero]
    have := zero_set_circ_null _ hp
    convert this using 3 with t
    simp only [torusPoint_update, tm_eval_update]
end ReciprocityTheory.MultiplicativeHeights
