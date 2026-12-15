-- Prove2me | solution 1 for Noncomputability.Advances.decay_criterion
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:13:46.622897+00:00
-- url     : https://prove2.me/submissions/b3ea822b-dba3-4aca-b53c-8b2997d76e84

import Definitions.hex_4b.hex_4d.Def_NCLimits
import Definitions.hex_aa.hex_8a.Def_NCOverlap

/- Advances.Decay.Criterion -/
section
/-! # The entropy threshold, including equality -/
noncomputable section
namespace Noncomputability.Advances
open Nonadditivity

variable (T : Channel) (R : ℝ)

theorem base_mono {r : ℝ} (h : R ≤ r) : Lambda T R ≤ Lambda T r := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  apply root_le_of_pow T R (base_pos T r).le
  apply le_trans _ (overlap_le_pow T r n)
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  have hb : rankBudget R n ≤ rankBudget r n := by
    unfold rankBudget
    exact Nat.pow_le_pow_right (by decide) (Nat.floor_mono
      (mul_le_mul_of_nonneg_left h (by positivity)))
  unfold overlap
  exact maxMass_le _ _ fun v hv s hs => mass_le_maxMass _ _ v hv s (hs.trans hb)

theorem decay_criterion (hR : 0 ≤ R) :
    (R < T.hInf ↔ Lambda T R < 1) ∧ (Lambda T R < 1 ↔ RationalDecay T R) := by
  refine ⟨⟨?_,?_⟩,(rational_decay_iff T R).symm⟩
  · intro h
    obtain ⟨b,hb,hb',hw⟩ := eventual_decay T R hR h
    exact (base_le_eventual T R hR hb.le hw).trans_lt hb'
  · intro h
    have neg : Scalar.log2 (Lambda T R) < 0 :=
      div_neg_of_neg_of_pos (Real.log_neg (base_pos T R) h) Scalar.log_two_pos
    apply lt_of_lt_of_le _
      (entropy_of_decay T R _ hR (base_pos T R) h (overlap_le_pow T R))
    linarith only [neg]

theorem decay_loss (hR : 0 ≤ R) (hlt : R < T.hInf) :
    0 < -Scalar.log2 (Lambda T R) ∧ -Scalar.log2 (Lambda T R) ≤ T.hInf - R := by
  have h := (decay_criterion T R hR).1.mp hlt
  exact ⟨neg_pos.mpr (div_neg_of_neg_of_pos
      (Real.log_neg (base_pos T R) h) Scalar.log_two_pos),
    by linarith only [entropy_of_decay T R _ hR (base_pos T R) h (overlap_le_pow T R)]⟩

theorem decay_lower (hR : 0 ≤ R) :
    min 1 ((2 : ℝ) ^ (R - T.hInf)) ≤ Lambda T R := by
  by_cases h : R < T.hInf
  · apply (min_le_right _ _).trans
    have hlog : R - T.hInf ≤ Real.log (Lambda T R) / Real.log 2 := by
      change R - T.hInf ≤ Scalar.log2 _
      linarith only [(decay_loss T R hR h).2]
    rw [Real.rpow_def_of_pos (by norm_num),mul_comm]
    exact (Real.exp_le_exp.mpr ((le_div_iff₀ Scalar.log_two_pos).mp hlog)).trans_eq
      (Real.exp_log (base_pos T R))
  · exact (min_le_left _ _).trans (not_lt.mp (mt (decay_criterion T R hR).1.mpr h))

end Noncomputability.Advances
end
end

open Noncomputability Noncomputability.Advances
open Nonadditivity

theorem solution : ∀ (T : Channel) (R : ℝ) (hR : 0 ≤ R),
    (R < T.hInf ↔ Lambda T R < 1) ∧ (Lambda T R < 1 ↔ RationalDecay T R) :=
  @Noncomputability.Advances.decay_criterion
