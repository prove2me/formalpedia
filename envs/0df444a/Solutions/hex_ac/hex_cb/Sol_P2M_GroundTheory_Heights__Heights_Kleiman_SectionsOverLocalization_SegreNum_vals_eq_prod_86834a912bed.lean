-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_vals_eq_prod_86834a912bed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:17:03.019156+00:00
-- url     : https://prove2.me/submissions/d9812887-c3f7-4c55-9b6f-8ff10d05f143

import Mathlib
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
import Theorems.hex_ee.hex_48.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_vals_mul_le_6d4bd6f573ff
import Theorems.hex_61.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_vals_single_le_d6545b50ca17
import Theorems.hex_59.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_vals_zero_259ff94eeb7e
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial Filter
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
variable {F : Type} [Field F] {K : Type} [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra F Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
theorem _root_.solution [Fintype K] (y : (Σ k, ι k) → Ω) (d : K → ℕ) :
    vals F y d = ∏ k, vals F y (Pi.single k 1) ^ d k := by
  induction hn : ∑ k, d k generalizing d with
  | zero =>
    have hd : d = 0 := funext fun k => by
      simpa using (Finset.sum_eq_zero_iff.mp hn) k (Finset.mem_univ _)
    subst hd
    simp [vals_zero]
  | succ n ih =>
    obtain ⟨k, hk⟩ : ∃ k, d k ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hn
    set d' : K → ℕ := d - Pi.single k 1 with hd'
    have hd : d = d' + Pi.single k 1 := by
      funext j
      by_cases hj : j = k
      · subst hj
        simp [hd']
        omega
      · simp [hd', hj]
    have hs : ∑ j, d' j = n := by
      rw [hd] at hn
      simp only [Pi.add_apply, Finset.sum_add_distrib] at hn
      simpa using hn
    rw [hd, le_antisymm (vals_single_le y _ k) (vals_mul_le y _ _), ih _ hs]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
    simp
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
