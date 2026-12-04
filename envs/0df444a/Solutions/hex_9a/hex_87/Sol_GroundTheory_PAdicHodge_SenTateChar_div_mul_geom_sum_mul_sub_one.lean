-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.div_mul_geom_sum_mul_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:50:49.484482+00:00
-- url     : https://prove2.me/submissions/40b0b892-d36e-4477-a291-4a68bf7811f7

import Mathlib
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep
import Definitions.hex_52.hex_3c.Def_GroundTheory_PAdicHodge_SenTateCharClosure
import Definitions.hex_ad.hex_a5.Def_GroundTheory_PAdicHodge_SenTateCharTrace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime]
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}
omit [FiniteDimensional ℚ_[p] K]
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution (e q : ℕ) :
    (e : ℝ) / p * (∑ i ∈ Finset.range q, (p : ℝ) ^ (-(i : ℤ))) * ((p : ℝ) - 1) =
      e - e * (p : ℝ) ^ (-(q : ℤ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp1 : (p : ℝ)⁻¹ ≠ 1 := by
    rw [Ne, inv_eq_one]; exact_mod_cast hp.out.one_lt.ne'
  have hr : ∑ i ∈ Finset.range q, (p : ℝ) ^ (-(i : ℤ)) = ∑ i ∈ Finset.range q, ((p : ℝ)⁻¹) ^ i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hr, geom_sum_eq hp1, zpow_neg, zpow_natCast, inv_pow]
  have hp1' : (p : ℝ)⁻¹ - 1 ≠ 0 := sub_ne_zero.2 hp1
  have hp1'' : (1 : ℝ) - p ≠ 0 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    linarith
  field_simp
  ring
end GroundTheory.PAdicHodge.SenTateChar
