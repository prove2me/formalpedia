-- Prove2me | solution 1 for PrimeGaps.chen_isolation_bounds
-- status  : ACCEPTED   (prove)
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:52:45.019863+00:00
-- url     : https://prove2.me/submissions/2738f047-c6f1-4cd1-b860-33fb81def727

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
import Theorems.hex_40.hex_2b.Thm_PrimeGaps_chen_fixed
import Theorems.hex_fd.hex_af.Thm_PrimeGaps_chen_growing

set_option autoImplicit false
section
/-! Public entry point. All cited results from analytic number theory enter
as explicit hypotheses in theorem statements. -/
namespace PrimeGaps







end PrimeGaps

namespace PrimeGaps

/-- Two-sided isolation for the Chen pairs, with the estimates separated
so a fixed margin only needs the arithmetic progression bound. -/
theorem chen_isolation_bounds :
    (LewulisAP → ∀ M : ℕ, ChenLower (fun _ => M) 2) ∧
    (LewulisAP → PrimorialPNT → ∀ c ε : ℝ, 0 < c → 0 < ε →
      ChenLower (margin c) (2+c+ε)) :=
  ⟨chen_fixed, fun h p _ _ hc he => chen_growing h p hc he⟩



end PrimeGaps
end

theorem solution : (PrimeGaps.LewulisAP → ∀ (M : ℕ), PrimeGaps.ChenLower (fun x => M) 2) ∧
  (PrimeGaps.LewulisAP →
    PrimeGaps.PrimorialPNT → ∀ (c ε : ℝ), 0 < c → 0 < ε → PrimeGaps.ChenLower (PrimeGaps.margin c) (2 + c + ε)) := @PrimeGaps.chen_isolation_bounds
