-- Prove2me | solution 1 for Noncomputability.Advances.block_rates_unique
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:18:27.2711+00:00
-- url     : https://prove2.me/submissions/ce31dd51-65a6-458b-b3cd-27498073742d

import Definitions.hex_28.hex_57.Def_NCChannels
import Definitions.hex_89.hex_ac.Def_NCCode05
import Definitions.hex_e2.hex_6b.Def_NCModel

/- Manuscript.Intrinsic -/
section
/-! # The blocklength promise depends only on the Choi matrix -/

namespace Noncomputability.Advances
open CapacityPositivity

/-- Two dilations of the same real rational channel agree at every length.
For coherent and private information, compare the strict rational cuts
using the common Choi description of each tensor power. -/
theorem block_rates_unique {s : MatrixCode} {T U : Channel}
    (hT : Encodes s T) (hU : Encodes s U) :
    (∀ n, T.q n = U.q n ∧ T.p n = U.p n ∧ T.c n = U.c n ∧ T.h n = U.h n) ∧
    ∀ δ : ℝ, CloseRates δ T ↔ CloseRates δ U := by
  have same {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
      (cuts : ∀ r : ℚ, 0 ≤ r → ((r : ℝ) < x ↔ (r : ℝ) < y)) : x = y := by
    apply eq_of_forall_rat_lt_iff_lt
    intro r
    rcases lt_or_ge r 0 with hr | hr
    · have h : (r : ℝ) < 0 := Rat.cast_lt_zero.mpr hr
      exact iff_of_true (h.trans_le hx) (h.trans_le hy)
    · exact cuts r hr
  have q (n : ℕ) : T.q n = U.q n := by
    apply same (T.q_nonneg n) (U.q_nonneg n)
    intro r hr
    have hn : (0 : ℝ) < (↑(n + 1 : ℕ) : ℝ) := by positivity
    simpa only [Channel.q_power, Channel.grouped, mul_comm (r : ℝ), mul_lt_mul_iff_right₀ hn]
      using (quantumTest_iff (hT.power n) hr n).trans (quantumTest_iff (hU.power n) hr n).symm
  have p (n : ℕ) : T.p n = U.p n := by
    apply same ((T.q_nonneg n).trans (T.q_le_p n)) ((U.q_nonneg n).trans (U.q_le_p n))
    intro r hr
    have hn : (0 : ℝ) < (↑(n + 1 : ℕ) : ℝ) := by positivity
    simpa only [Channel.p_power, Channel.grouped, mul_comm (r : ℝ), mul_lt_mul_iff_right₀ hn]
      using (privateTest_iff (hT.power n) hr n).trans (privateTest_iff (hU.power n) hr n).symm
  refine ⟨fun n => ⟨q n, p n, hT.c_eq hU n, hT.h_eq hU n⟩, fun δ => ?_⟩
  simp only [CloseRates, q, hT.c_eq hU]

end Noncomputability.Advances
end

open Noncomputability

theorem solution : ∀ {s : MatrixCode} {T U : Channel}
    (hT : Encodes s T) (hU : Encodes s U),
    (∀ n, T.q n = U.q n ∧ T.p n = U.p n ∧ T.c n = U.c n ∧ T.h n = U.h n) ∧
    ∀ δ : ℝ, CloseRates δ T ↔ CloseRates δ U :=
  @Noncomputability.Advances.block_rates_unique
