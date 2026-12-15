-- Prove2me | solution 1 for Helfgott.typeII_first_book_free5
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-15T16:41:47.388155+00:00
-- url     : https://prove2.me/submissions/f9d8dbba-34de-42e4-be47-5192006ba944

import Mathlib
import Definitions.hex_e0.hex_7a.Def_TGRZ_FCDefs
import Definitions.hex_26.hex_01.Def_TGRZ_TypeIDefs2_free
import Definitions.hex_eb.hex_fd.Def_TGRZ_Cxtbook
import Definitions.hex_fd.hex_6c.Def_V2T30_TIIDefs
import Definitions.hex_00.hex_01.Def_V2T31_TIIFirst_free
import Theorems.hex_d4.hex_c7.Thm_Helfgott_typeII_637_book_free4
import Theorems.hex_24.hex_0a.Thm_Helfgott_typeII_640_book_free4
import Theorems.hex_90.hex_5b.Thm_Helfgott_typeII_rest_le_book_free
set_option maxRecDepth 4000000
set_option maxHeartbeats 1600000

open Real

theorem solution {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : ∃ k : ℤ, 2 * α = (a : ℝ) / (q : ℝ) + δ / (T ^ 3) + k)
    (hδQ : |δ / (T ^ 3)| ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ 2)))
    (hqQ : (q : ℝ) ≤ 3 / 4 * T ^ 2) (hqT : (q : ℝ) ≤ T / 6) :
    ‖Helfgott.typeIIbook α (T ^ 3) (Helfgott.U1book T (Helfgott.delta0book δ * q)) (Helfgott.V1book T)‖ ≤
      T ^ 3 / √(Helfgott.delta0book δ * Nat.totient q) *
          (√(Helfgott.Cxtbook T (Helfgott.delta0book δ * q) * (Real.log (Helfgott.delta0book δ * q) + 0.002) +
              Real.log (4 * (Helfgott.delta0book δ * q)) / 2) *
            √(0.30214 * Real.log (Helfgott.delta0book δ * q) + 0.7468)) +
        3.2 * (T ^ 2 * √T) := by
  haveI : TernaryGoldbach.MinorArcs.TIIInputs :=
    { h637 := Helfgott.typeII_637_book_free4
      h640 := Helfgott.typeII_640_book_free4
      hrest := Helfgott.typeII_rest_le_book_free }
  have hA : TernaryGoldbach.MinorArcs.Approx2 α (T ^ 3) δ a q (3 / 4 * T ^ 2) :=
    ⟨hq1, hcop, hα, hδQ, hqQ⟩
  have h := TernaryGoldbach.MinorArcs.typeII_first (α := α) (δ := δ) (T := T) (a := a) (q := q)
    hT hA hqT
  simpa only [Helfgott.U1book, Helfgott.V1book, Helfgott.delta0book, Helfgott.Cxtbook,
    TernaryGoldbach.MinorArcs.U1, TernaryGoldbach.MinorArcs.V1, TernaryGoldbach.MinorArcs.delta0,
    TernaryGoldbach.MinorArcs.Cxt] using h
