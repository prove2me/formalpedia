-- Prove2me | solution 1 for Noncomputability.Advances.overlap_one_of_small
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:20:59.545651+00:00
-- url     : https://prove2.me/submissions/c86a39eb-9bec-4f80-8ecd-abbebc3d409e

import Definitions.hex_aa.hex_8a.Def_NCOverlap
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/- Advances.Decay.PolynomialSmall -/
section
/-!
# A rank budget covering the smaller tensor factor

If the smaller local dimension is one, the overlap is one at every
blocklength and rate. In general it suffices that the rank budget covers
the whole smaller block factor.
-/

noncomputable section
namespace Noncomputability.Advances
open Nonadditivity Channels RegularizedHolevo Noncomputability.Advances.Dilation
open scoped Matrix

theorem overlap_one_of_full_budget (T : Channel) (R : ℝ) (n : ℕ)
    (h : (min T.output T.env) ^ (n+1) ≤ rankBudget R n) : overlap T R n = 1 := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  let N := positiveTensorPower T.kraus n
  obtain ⟨j⟩ := (inferInstance : Nonempty (PositiveTensorIndex (Fin T.input) n))
  let u : PositiveTensorIndex (Fin T.input) n → ℂ := fun i => if i = j then 1 else 0
  have hu : energy u = 1 := basis_unit j
  have hr : (reshape (iso N *ᵥ u)).rank ≤ rankBudget R n := by
    apply le_trans _ h
    rcases le_total T.output T.env with hl | hl
    · rw [min_eq_left hl]
      simpa only [positiveTensorIndex_card, Fintype.card_fin] using
        (reshape (iso N *ᵥ u)).rank_le_card_height
    · rw [min_eq_right hl]
      simpa only [positiveTensorIndex_card, Fintype.card_fin] using
        (reshape (iso N *ᵥ u)).rank_le_card_width
  have he := (Dilation.maxMass_le_iff N (rankBudget R n) _ (overlap_pos T R n).le).mp
    le_rfl (iso N *ᵥ u) (by rw [energy_iso, hu]) hr
  rw [energy_proj, Matrix.mulVec_mulVec, isometry, Matrix.one_mulVec, hu] at he
  exact le_antisymm (overlap_le_one T R n) he

theorem overlap_one_of_small (T : Channel) (R : ℝ) (_hR : 0 ≤ R)
    (h : min T.output T.env = 1) (n : ℕ) : overlap T R n = 1 := by
  apply overlap_one_of_full_budget
  rw [h, one_pow]
  exact rankBudget_pos R n

end Noncomputability.Advances
end
end

open Noncomputability Noncomputability.Advances

theorem solution : ∀ (T : Channel) (R : ℝ) (hR : 0 ≤ R)
    (h : min T.output T.env = 1) (n : ℕ), overlap T R n = 1 :=
  @Noncomputability.Advances.overlap_one_of_small
