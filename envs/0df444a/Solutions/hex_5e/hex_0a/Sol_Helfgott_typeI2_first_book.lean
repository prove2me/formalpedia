-- Prove2me | solution 1 for Helfgott.typeI2_first_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-11T22:48:01.172998+00:00
-- url     : https://prove2.me/submissions/8a0e7902-8128-4cfd-b41e-0d6f21119ef4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book
import Theorems.hex_a7.hex_6d.Thm_Helfgott_sum_vonMangoldt_lt_book
import Theorems.hex_5a.hex_5b.Thm_Helfgott_mertens_lower_book
import Theorems.hex_74.hex_f5.Thm_Helfgott_sum_vonMangoldt_le_a14
import Theorems.hex_a2.hex_18.Thm_Helfgott_sum_vonMangoldt_mul_lt_a17
import Theorems.hex_5c.hex_c4.Thm_Helfgott_sum_vonMangoldt_div_le_log
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification
import Definitions.hex_b0.hex_e2.Def_V2FC2f_TypeI2First
import Definitions.hex_80.hex_5d.Def_V2ProbeEtaBridge
import Definitions.hex_e0.hex_7a.Def_TGRZ_FCDefs
import Definitions.hex_39.hex_a4.Def_TGRZ_TypeIDefs2

open MeasureTheory
open scoped BigOperators Classical

theorem solution {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : ∃ k : ℤ, 2 * α = (a : ℝ) / (q : ℝ) + δ / (T ^ 3) + k)
    (hδQ : |δ / (T ^ 3)| ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ 2)))
    (hqQ : (q : ℝ) ≤ 3 / 4 * T ^ 2) (hqT : (q : ℝ) ≤ T / 6) :
    ‖Helfgott.typeI2book α (T ^ 3) (Helfgott.U1book T (Helfgott.delta0book δ * q))
        (Helfgott.V1book T)‖ ≤
      2.5106 * (T ^ 3 / √(Helfgott.delta0book δ * q)) +
        2.8 * (2 * T ^ 3 / (Helfgott.delta0book δ * Nat.totient q)) +
        (15.267 * Real.log (Helfgott.delta0book δ * q) + 21.46) *
          (2 * T ^ 3 / (Helfgott.delta0book δ * q)) + 0.556 * (T ^ 2 * √T) := by
  haveI hRam : Fact TernaryGoldbach.RamareMoebius :=
    ⟨fun x hx => Helfgott.ramare_moebius_book x hx⟩
  haveI hP : Fact TernaryGoldbach.PlattGRH := ⟨WeakGoldbach.platt_grh_verification⟩
  have hA : TernaryGoldbach.MinorArcs.Approx2 α (T ^ 3) δ a q (3 / 4 * T ^ 2) :=
    ⟨hq1, hcop, hα, hδQ, hqQ⟩
  have h := TernaryGoldbach.MinorArcs.typeI2_first
    (hPsi := fun y hy => Helfgott.sum_vonMangoldt_lt_book y hy)
    (hLow := fun x hx => Helfgott.mertens_lower_book x hx)
    (hA14 := fun y hy => Helfgott.sum_vonMangoldt_le_a14 y hy)
    (hA17 := fun y hy => Helfgott.sum_vonMangoldt_mul_lt_a17 y hy)
    (hDiv := fun x hx => Helfgott.sum_vonMangoldt_div_le_log x hx)
    (α := α) (δ := δ) (T := T) (a := a) (q := q) hT hA hqT
  simpa [TernaryGoldbach.MinorArcs.U1, TernaryGoldbach.MinorArcs.V1,
    TernaryGoldbach.MinorArcs.delta0, Helfgott.U1book, Helfgott.V1book,
    Helfgott.delta0book, Helfgott.typeI2book,
    TernaryGoldbach.MinorArcs.typeI2,
    TernaryGoldbach.MinorArcs.probe_e, TernaryGoldbach.MinorArcs.probe_eta] using h
