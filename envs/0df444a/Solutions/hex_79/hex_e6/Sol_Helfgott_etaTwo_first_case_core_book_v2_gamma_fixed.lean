-- Prove2me | solution 1 for Helfgott.etaTwo_first_case_core_book_v2_gamma_fixed
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-15T16:57:19.973002+00:00
-- url     : https://prove2.me/submissions/0b765c7e-4eec-45a7-9243-27683b57b5ed

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Definitions.hex_eb.hex_fd.Def_TGRZ_Cxtbook
import Definitions.hex_ba.hex_8a.Def_V2T28_Theorem311First
import Definitions.hex_f6.hex_66.Def_V2T29_EtaTwoBridge
import Theorems.hex_ce.hex_7b.Thm_Helfgott_typeI1_first_book_free
import Theorems.hex_06.hex_e2.Thm_Helfgott_typeI2_first_book_free
import Theorems.hex_6b.hex_43.Thm_Helfgott_typeII_first_book_free5
import Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book

set_option maxRecDepth 4000000
set_option maxHeartbeats 1600000

open MeasureTheory
open Real
open scoped BigOperators Classical

theorem solution (x δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hx : 2.16e20 ≤ x)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / x : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * x ^ (2 / 3 : ℝ))
    (hδ : |δ / x| ≤ 1 / ((q : ℝ) * (3 / 4 * x ^ (2 / 3 : ℝ))))
    (hqT : (q : ℝ) ≤ x ^ (1 / 3 : ℝ) / 6) :
    ‖Helfgott.coordinatedExpSum Helfgott.etaTwo x α‖ ≤
      (Helfgott.Rbook x (max 2 (|δ| / 4) * (q : ℝ)) * Real.log (max 2 (|δ| / 4) * (q : ℝ)) + 0.8764) /
          √(max 2 (|δ| / 4) * (Nat.totient q : ℝ)) * x +
        2.511 * x / √(max 2 (|δ| / 4) * (q : ℝ)) +
        2 * x / (max 2 (|δ| / 4) * (q : ℝ)) *
          ((q : ℝ) / (Nat.totient q : ℝ) * (13 / 4 * Real.log (max 2 (|δ| / 4) * (q : ℝ)) + 7.82) +
            13.66 * Real.log (max 2 (|δ| / 4) * (q : ℝ)) + 37.55) +
        3.8 * x ^ (5 / 6 : ℝ) := by
  have hx0 : 0 < x := by norm_num at hx ⊢; linarith
  -- representatives
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, α = ((t : ℝ) : AddCircle (1 : ℝ)) :=
    ⟨((AddCircle.equivIoc 1 0 α : Set.Ioc (0:ℝ) (0+1)) : ℝ),
      (AddCircle.coe_equivIoc (p := (1:ℝ)) (a := (0:ℝ)) (y := α)).symm⟩
  set T : ℝ := x ^ (1 / 3 : ℝ) with hTdef
  have hT3 : T ^ 3 = x := by
    rw [hTdef, ← Real.rpow_natCast (x ^ (1/3:ℝ)) 3, ← Real.rpow_mul hx0.le]
    norm_num
  have hT2 : T ^ 2 = x ^ (2 / 3 : ℝ) := by
    rw [hTdef, ← Real.rpow_natCast (x ^ (1/3:ℝ)) 2, ← Real.rpow_mul hx0.le]
    norm_num
  have hT : (6e6 : ℝ) ≤ T := by
    have h63 : ((6e6:ℝ)) ^ 3 ≤ x := by norm_num at hx ⊢; linarith
    calc (6e6 : ℝ) = (((6e6:ℝ)) ^ 3) ^ (1/3:ℝ) := by
          rw [← Real.rpow_natCast (6e6:ℝ) 3, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ x ^ (1/3:ℝ) := Real.rpow_le_rpow (by norm_num) h63 (by norm_num)
      _ = T := hTdef.symm
  have h56 : x ^ (5 / 6 : ℝ) = T ^ 2 * √T := by
    rw [hTdef, Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ (1/3:ℝ)) 2,
      ← Real.rpow_add (by positivity), ← Real.rpow_mul hx0.le]
    norm_num
  -- `∃ k`
  have hk : ∃ k : ℤ, 2 * t = (a:ℝ) / (q:ℝ) + δ / x + k := by
    have h2t : ((t + t : ℝ) : AddCircle (1:ℝ)) = (((a:ℝ)/(q:ℝ) + δ / x : ℝ) : AddCircle (1:ℝ)) := by
      rw [AddCircle.coe_add]; exact happrox
    have hz : (((2 * t - ((a:ℝ)/(q:ℝ) + δ / x)) : ℝ) : AddCircle (1:ℝ)) = 0 := by
      rw [show (2 * t - ((a:ℝ)/(q:ℝ) + δ / x)) = ((t + t) - ((a:ℝ)/(q:ℝ) + δ / x)) by ring,
        AddCircle.coe_sub, h2t, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).1 hz
    refine ⟨n, ?_⟩
    have hn' : (n : ℝ) = 2 * t - ((a:ℝ)/(q:ℝ) + δ / x) := by
      simpa using hn
    push_cast
    linarith
  have hA : TernaryGoldbach.MinorArcs.Approx2 t (T ^ 3) δ a q (3 / 4 * T ^ 2) := by
    refine ⟨hq1, hcop, ?_, ?_, ?_⟩
    · obtain ⟨k, hk'⟩ := hk
      exact ⟨k, by rw [hk', ← hT3]⟩
    · rw [hT3, hT2]; exact hδ
    · rw [hT2]; exact hqQ
  -- the two large bounds, from the gamma-free nodes
  haveI hRam : Fact TernaryGoldbach.RamareMoebius := ⟨Helfgott.ramare_moebius_book⟩
  haveI : TernaryGoldbach.MinorArcs.T311Inputs := by
    refine ⟨?_, ?_⟩
    · intro α' δ' T' a' q' hT' h' hqT'
      exact Helfgott.typeI2_first_book_free (α := α') (δ := δ') (T := T') (a := a') (q := q')
        hT' h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2 hqT'
    · intro α' δ' T' a' q' hT' h' hqT'
      exact Helfgott.typeII_first_book_free5 (α := α') (δ := δ') (T := T') (a := a') (q := q')
        hT' h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2 hqT'
  have hmain := TernaryGoldbach.MinorArcs.theorem_3_1_1_first (T := T) (α := t) (δ := δ) (a := a) (q := q) hT hA (by rw [hTdef]; exact hqT)
  rw [Helfgott.coordinatedExpSum_eq_S, Helfgott.etaTwo_eq_eta2]
  rw [show max 2 (|δ| / 4) = TernaryGoldbach.MinorArcs.delta0 δ from rfl]
  -- the gamma numerical constant unfolds to the book functional:
  -- `Rbook x t = 0.27125 * Cxtbook (x^(1/3)) t + 0.41415`, and `T` is `x^(1/3)`.
  have hR : Helfgott.Rbook x (TernaryGoldbach.MinorArcs.delta0 δ * (q : ℝ)) =
      0.27125 * TernaryGoldbach.MinorArcs.Cxt T (TernaryGoldbach.MinorArcs.delta0 δ * (q : ℝ)) + 0.41415 := by
    rfl
  rw [hR]
  -- bring `hmain` into the shape of the goal (`T ^ 3 = x`, `T ^ 2 * √T = x^(5/6)`)
  rw [← h56] at hmain
  rw [hT3] at hmain
  exact hmain
