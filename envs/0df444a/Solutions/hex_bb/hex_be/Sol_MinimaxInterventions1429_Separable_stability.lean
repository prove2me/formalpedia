-- Prove2me | solution 1 for MinimaxInterventions1429.Separable.stability
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:11:51.820688+00:00
-- url     : https://prove2.me/submissions/aa1d1e5a-9ff6-4ca4-84b2-3048f368b6f9

import Definitions.hex_81.hex_b8.Def_MinimaxInterventions1429_Separable_Model

set_option autoImplicit false

open scoped BigOperators
open MinimaxInterventions1429.Separable

private theorem nt_objective_le_add {m k : ℕ} [NeZero m] [NeZero k]
    (X Y : Table m k) (c : ℝ)
    (hXY : ∀ g h, X g h ≤ Y g h + c) (p : Mixture k) :
    objective X p ≤ objective Y p + c := by
  apply ciSup_le
  intro g
  calc
    ∑ h, X g h * p.val h ≤ ∑ h, (Y g h + c) * p.val h := by
      exact Finset.sum_le_sum fun h _ =>
        mul_le_mul_of_nonneg_right (hXY g h) (p.property.1 h)
    _ = (∑ h, Y g h * p.val h) + c := by
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, p.property.2, mul_one]
    _ ≤ objective Y p + c := by
      have hrow : (∑ h, Y g h * p.val h) ≤ objective Y p :=
        le_ciSup
          (Set.finite_range (fun i : Fin m => ∑ h, Y i h * p.val h)).bddAbove g
      linarith only [hrow]

theorem solution {m k : ℕ} [NeZero m] [NeZero k]
    (hm : 2 ≤ m) (hk : 2 ≤ k) (L M B : Table m k) (hL : InCube L)
    (τ : ℝ) (hd : quotientDist M L ≤ τ) (p : Mixture k)
    (hp : Optimal (M + B) 0 p) : Optimal (L + B) (2 * τ) p := by
  let upper : ℝ := ⨆ g : Fin m, ⨆ h : Fin k, (M - L) g h
  let lower : ℝ := ⨅ g : Fin m, ⨅ h : Fin k, (M - L) g h
  have hupper : ∀ g h, (M - L) g h ≤ upper := by
    intro g h
    have hh : (M - L) g h ≤ ⨆ j : Fin k, (M - L) g j :=
      le_ciSup (Set.finite_range (fun j : Fin k => (M - L) g j)).bddAbove h
    have hg : (⨆ j : Fin k, (M - L) g j) ≤ upper :=
      le_ciSup
        (Set.finite_range (fun i : Fin m => ⨆ j : Fin k, (M - L) i j)).bddAbove g
    exact hh.trans hg
  have hlower : ∀ g h, lower ≤ (M - L) g h := by
    intro g h
    have hg : lower ≤ ⨅ j : Fin k, (M - L) g j :=
      ciInf_le
        (Set.finite_range (fun i : Fin m => ⨅ j : Fin k, (M - L) i j)).bddBelow g
    have hh : (⨅ j : Fin k, (M - L) g j) ≤ (M - L) g h :=
      ciInf_le (Set.finite_range (fun j : Fin k => (M - L) g j)).bddBelow h
    exact hg.trans hh
  have hosc : upper - lower ≤ 2 * τ := by
    change (upper - lower) / 2 ≤ τ at hd
    linarith
  intro q
  have hleft : objective (L + B) p ≤ objective (M + B) p + (-lower) := by
    apply nt_objective_le_add
    intro g h
    have he := hlower g h
    change lower ≤ M g h - L g h at he
    change L g h + B g h ≤ M g h + B g h + (-lower)
    linarith
  have hright : objective (M + B) q ≤ objective (L + B) q + upper := by
    apply nt_objective_le_add
    intro g h
    have he := hupper g h
    change M g h - L g h ≤ upper at he
    change M g h + B g h ≤ L g h + B g h + upper
    linarith
  have hoptimal := hp q
  linarith
