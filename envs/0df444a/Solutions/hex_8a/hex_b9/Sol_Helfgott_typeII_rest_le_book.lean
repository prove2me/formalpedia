-- Prove2me | solution 1 for Helfgott.typeII_rest_le_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T02:29:30.337711+00:00
-- url     : https://prove2.me/submissions/ca324fc7-b89b-4ca9-9e20-c61fbdb91022

import Mathlib
import Definitions.hex_46.hex_bb.Def_V2T32_TIIRest
import Theorems.hex_4d.hex_4f.Thm_Helfgott_div_totient_lt_book

open Real

namespace Helfgott

instance : TernaryGoldbach.MinorArcs.RestInputs :=
  ⟨fun {q} hq {r} hr hqr => div_totient_lt_book hq hr hqr⟩

end Helfgott

open TernaryGoldbach.MinorArcs

theorem solution {T t c : ℝ} {q : ℕ} (hT : 6e6 ≤ T) (ht2 : 2 ≤ t) (htT : t ≤ T / 3)
    (hct : t ≤ c) (hc : c ≤ 1.0015 * t) (hq : 1 ≤ q) (hqT : (q : ℝ) ≤ T) :
    4 * √(TernaryGoldbach.MinorArcs.kap1 (T ^ 3) (TernaryGoldbach.MinorArcs.U1 T t)
          (TernaryGoldbach.MinorArcs.V1 T) * q * T ^ 3 / (2 * Nat.totient q)) *
        (2 * √(T ^ 3 / TernaryGoldbach.MinorArcs.U1 T t) + √(Real.log c) * (2 * rexp 1 * √c +
          4 * √(T ^ 3 / TernaryGoldbach.MinorArcs.U1 T t /
            Real.log (T ^ 3 / TernaryGoldbach.MinorArcs.U1 T t / c)))) +
      8 * 1.4262 * T ^ 3 * √(TernaryGoldbach.MinorArcs.kap1 (T ^ 3)
          (TernaryGoldbach.MinorArcs.U1 T t) (TernaryGoldbach.MinorArcs.V1 T) *
          (1 / 2 + 1 / TernaryGoldbach.MinorArcs.U1 T t)) /
        √(TernaryGoldbach.MinorArcs.V1 T) ≤
      3.2 * (T ^ 2 * √T) :=
  TernaryGoldbach.MinorArcs.typeII_rest_le hT ht2 htT hct hc hq hqT
