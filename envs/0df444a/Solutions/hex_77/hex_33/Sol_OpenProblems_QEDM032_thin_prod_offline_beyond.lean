-- Prove2me | solution 1 for OpenProblems.QEDM032.thin_prod_offline_beyond
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-02T19:53:50.46888+00:00
-- url     : https://prove2.me/submissions/4d08481d-a067-483e-9b07-e39f9e7d06c4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Theorems.hex_21.hex_02.Thm_OpenProblems_QEDM032_thin_prod_offline_at_max
import Theorems.hex_85.hex_a9.Thm_OpenProblems_QEDM032_thin_prod_offline_nonpos

/-!
QED-M032: the offline thin-product theorem at every `ε ≤ 0.17843`.

The target asks for `Good ε` for every `ε ≤ 17843/100000`.  The proof splits at `ε = 0`.

* For `ε ≤ 0` the constraint `1 ≤ D ≤ N^ε` forces `D = 1` (for `N ≥ 1`, `N^ε ≤ 1`;
  `N = 0` occurs only at `ε = 0`, where `0^0 = 1` and again `D = 1`).  This is the
  child `thin_prod_offline_nonpos`: with `D = 1` each requested entry is a single
  product, and there are at most `N²` requested pairs.

* For `0 < ε ≤ 17843/100000`, every instance of `ThinProd ε K` is an instance of
  `ThinProd (17843/100000) K`: the encoding does not depend on the exponent, and
  `N^ε ≤ N^(17843/100000)` because `N ≥ 1` (which follows from `0 < ε` and
  `1 ≤ D ≤ N^ε`).  Hence `Good` is monotone in the exponent on positive exponents,
  and the endpoint child `thin_prod_offline_at_max` gives `Good ε`.
-/

namespace OpenProblems.QEDM032

/-- `Good` is monotone in the exponent on positive exponents: the encoding does not depend on
the exponent, and a larger exponent only enlarges the instance class. -/
lemma good_mono {ε ε' : ℝ} (hpos : 0 < ε') (hle : ε' ≤ ε) (hg : Good ε) : Good ε' := by
  obtain ⟨γ, hγ, hK⟩ := hg
  refine ⟨γ, hγ, fun K => ?_⟩
  obtain ⟨A, C, hAC⟩ := hK K
  refine ⟨A, C, ?_⟩
  intro x w hw
  have hNpos : 0 < x.N := by
    by_contra h
    have hN0 : x.N = 0 := Nat.eq_zero_of_not_pos h
    have hpow : (x.N : ℝ) ^ ε' = 0 := by
      rw [hN0]
      simpa using Real.zero_rpow (ne_of_gt hpos)
    have hDle : (x.D : ℝ) ≤ 0 := by
      calc (x.D : ℝ) ≤ (x.N : ℝ) ^ ε' := x.hD.2
        _ = 0 := hpow
    have hDpos : (0 : ℝ) < (x.D : ℝ) := by exact_mod_cast x.hD.1
    linarith
  let x' : ThinInst ε K :=
    { N := x.N, D := x.D, X := x.X, Y := x.Y, pairs := x.pairs,
      hD := ⟨x.hD.1,
        le_trans x.hD.2 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hNpos) hle)⟩,
      hX := x.hX, hY := x.hY, hP := x.hP }
  have henc : x'.enc = x.enc := rfl
  have hw' : WROK A.wc ((ThinProd ε K).enc x') w := by
    simpa [ThinProd, henc] using hw
  obtain ⟨out, hrun, hcorr⟩ := hAC x' w hw'
  refine ⟨out, ?_, ?_⟩
  · simpa [ThinProd, henc] using hrun
  · simpa [ThinProd, x', ThinInst.prod] using hcorr

end OpenProblems.QEDM032

/-- QED-M032: `Good ε` for every `ε ≤ 17843/100000`. -/
theorem solution (ε : ℝ) (hε : ε ≤ 17843 / 100000) : OpenProblems.QEDM032.Good ε := by
  by_cases h0 : ε ≤ 0
  · exact OpenProblems.QEDM032.thin_prod_offline_nonpos ε h0
  · have h0' : 0 < ε := not_le.mp h0
    exact OpenProblems.QEDM032.good_mono h0' hε OpenProblems.QEDM032.thin_prod_offline_at_max
