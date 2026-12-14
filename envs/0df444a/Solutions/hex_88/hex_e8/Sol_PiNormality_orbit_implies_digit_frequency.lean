-- Prove2me | solution 1 for PiNormality.orbit_implies_digit_frequency
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T09:11:21.182408+00:00
-- url     : https://prove2.me/submissions/ba8465ea-2fb9-4f6c-8e77-ba211a79b767

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

open Filter Topology

namespace PiNormality

/-! ## The orbit–digit bridge

`geometric_orbit_equidistributed` (the open equidistribution conjecture for π)
implies that each digit appears with frequency `1/b`.  Stated with the digit at
the *next* place, `⌊b · {π b^k}⌋`, which is `⌊π b^{k+1}⌋ mod b`; the pointwise
interval/digit translation is then exact, so the two counting functions coincide
on the nose (no index shift).  Conditional on the orbit hypothesis: no open
statement is assumed. -/

/-- Interval membership of `{x}` with the digit-`d` interval is the same as
fixing the next base-`b` digit: `⌊b · {x}⌋ = d`. -/
lemma fract_mem_iff_floor_mul (b : ℕ) (hb : 0 < b) {x : ℝ} (_hx : 0 ≤ x)
    (d : ℕ) (_hd : d < b) :
    Int.fract x ∈ Set.Ico ((d : ℝ) / (b : ℝ)) (((d : ℝ) + 1) / (b : ℝ)) ↔
      Nat.floor ((b : ℝ) * Int.fract x) = d := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hbf0 : 0 ≤ (b : ℝ) * Int.fract x := by positivity
  rw [Nat.floor_eq_iff hbf0]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [div_le_iff₀ hbR] at h1; linarith
    · rw [lt_div_iff₀ hbR] at h2; linarith
  · rintro ⟨h1, h2⟩
    constructor
    · rw [div_le_iff₀ hbR]; linarith
    · rw [lt_div_iff₀ hbR]; linarith

/-- **Orbit equidistribution implies digit frequencies.**  If the geometric
orbit of `π` is equidistributed modulo one — the open
`PiNormality.geometric_orbit_equidistributed` — then, for every base `b ≥ 2` and
digit `d < b`, the next digit `⌊b · {π b^k}⌋` equals `d` on a set of density
`1/b`.  (The next digit at step `k` is the digit of `π` at position `k + 1`:
`⌊b · {π b^k}⌋ = ⌊π b^{k+1}⌋ mod b`; converting to the literal `mod` form is a
separate arithmetic step.)  Conditional: the conjecture appears as a hypothesis,
so the result carries no open obligation. -/
theorem orbit_implies_digit_frequency_aux (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d < b)
    (h : ∀ (a c : ℝ), 0 ≤ a → a ≤ c → c ≤ 1 →
      Filter.Tendsto (fun n : ℕ =>
        (((Finset.range n).filter (fun k =>
          Int.fract (Real.pi * (b : ℝ) ^ k) ∈ Set.Ico a c)).card : ℝ) / (n : ℝ))
        Filter.atTop (nhds (c - a))) :
    Filter.Tendsto (fun n : ℕ =>
      (((Finset.range n).filter (fun k =>
        Nat.floor ((b : ℝ) * Int.fract (Real.pi * (b : ℝ) ^ k)) = d)).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / (b : ℝ))) := by
  have hb0 : 0 < b := by omega
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb0
  have hdb : (d : ℝ) < (b : ℝ) := by exact_mod_cast hd
  have h0 : (0 : ℝ) ≤ (d : ℝ) / (b : ℝ) := by positivity
  have h1 : (d : ℝ) / (b : ℝ) ≤ ((d : ℝ) + 1) / (b : ℝ) := by
    gcongr; linarith
  have h2 : ((d : ℝ) + 1) / (b : ℝ) ≤ 1 := by
    rw [div_le_one hbR]
    have : (d : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hd)
    linarith
  have hlim := h _ _ h0 h1 h2
  have hfun : ∀ n : ℕ, (Finset.range n).filter (fun k =>
        Nat.floor ((b : ℝ) * Int.fract (Real.pi * (b : ℝ) ^ k)) = d) =
      (Finset.range n).filter (fun k =>
        Int.fract (Real.pi * (b : ℝ) ^ k) ∈
          Set.Ico ((d : ℝ) / (b : ℝ)) (((d : ℝ) + 1) / (b : ℝ))) := by
    intro n
    exact Finset.filter_congr (fun k _ =>
      (fract_mem_iff_floor_mul b hb0 (by positivity) d hd).symm)
  have hlimv : ((d : ℝ) + 1) / (b : ℝ) - (d : ℝ) / (b : ℝ) = 1 / (b : ℝ) := by
    field_simp
    ring
  simp only [← hfun, hlimv] at hlim
  exact hlim

end PiNormality

open PiNormality in
/-- **Orbit equidistribution implies digit frequencies** — the pi, base-`b`
instance, in this environment, of the general bridge already proved on the
platform as `NormalityConnector.baseNormal_of_intervalEquidistributed` (id
`f5b717de-0b54-4162-a4c8-ddfb826545e1`, Mathlib `c5ea0035`, not importable
here).  Conditional on the open
`PiNormality.geometric_orbit_equidistributed`; no open obligation. -/
theorem solution (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d < b)
    (h : ∀ (a c : ℝ), 0 ≤ a → a ≤ c → c ≤ 1 →
      Filter.Tendsto (fun n : ℕ =>
        (((Finset.range n).filter (fun k =>
          Int.fract (Real.pi * (b : ℝ) ^ k) ∈ Set.Ico a c)).card : ℝ) / (n : ℝ))
        Filter.atTop (nhds (c - a))) :
    Filter.Tendsto (fun n : ℕ =>
      (((Finset.range n).filter (fun k =>
        Nat.floor ((b : ℝ) * Int.fract (Real.pi * (b : ℝ) ^ k)) = d)).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / (b : ℝ))) :=
  orbit_implies_digit_frequency_aux b hb d hd h
