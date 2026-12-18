-- Prove2me | solution 1 for WeldedTreeHard.query_lower_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:16:34.256438+00:00
-- url     : https://prove2.me/submissions/f89d1864-ebe8-434c-b948-e20696dbe328
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_46.hex_9e.Def_WeldedTreeHard_Paths
import Theorems.hex_de.hex_2a.Thm_WeldedTreeHard_theorem_4_1

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

open WeldedTreeHard

namespace QLB

/-- The arithmetic of the lower bound: `p ≤ X ≤ C q⁶ / N^{1/4}` in the main regime forces
`c · 2^{n/24} ≤ q`. -/
lemma key (p C : ℝ) (hp : 0 < p) (hC : 0 < C) (n q : ℕ) (hq : 1 ≤ q) (X : ℝ)
    (hX : 16 ≤ n → (q : ℝ) ≤ Real.sqrt (2 ^ n) / 100 →
      X ≤ C * (q : ℝ) ^ 6 / (2 ^ n : ℝ) ^ ((1 : ℝ) / 4))
    (hpX : p ≤ X) :
    min (min (1 / 100) ((2 : ℝ) ^ (-(16 : ℝ) / 24))) ((p / C) ^ ((1 : ℝ) / 6)) *
      (2 : ℝ) ^ ((n : ℝ) / 24) ≤ q := by
  set c := min (min (1 / 100) ((2 : ℝ) ^ (-(16 : ℝ) / 24))) ((p / C) ^ ((1 : ℝ) / 6)) with hc
  have hc1 : c ≤ 1 / 100 := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ (2 : ℝ) ^ (-(16 : ℝ) / 24) := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ (p / C) ^ ((1 : ℝ) / 6) := min_le_right _ _
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 24) := by positivity
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
  by_cases h16 : 16 ≤ n
  · by_cases hqN : (q : ℝ) ≤ Real.sqrt (2 ^ n) / 100
    · have h1 := hpX.trans (hX h16 hqN)
      have hN4 : (2 ^ n : ℝ) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ ((n : ℝ) / 4) := by
        rw [hpow, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [hN4] at h1
      have hN4pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 4) := by positivity
      have h2 : p / C * (2 : ℝ) ^ ((n : ℝ) / 4) ≤ (q : ℝ) ^ 6 := by
        rw [le_div_iff₀ hN4pos] at h1
        rw [div_mul_eq_mul_div, div_le_iff₀ hC]
        linarith
      have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)] at h3
      have h6 : ((q : ℝ) ^ 6) ^ ((1 : ℝ) / 6) = q := by
        rw [show ((1 : ℝ) / 6) = ((6 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
      rw [h6, show (n : ℝ) / 4 * (1 / 6) = (n : ℝ) / 24 by ring] at h3
      calc c * (2 : ℝ) ^ ((n : ℝ) / 24) ≤ (p / C) ^ ((1 : ℝ) / 6) * (2 : ℝ) ^ ((n : ℝ) / 24) :=
            mul_le_mul_of_nonneg_right hc3 h2pos.le
        _ ≤ q := h3
    · push_neg at hqN
      have hs : Real.sqrt (2 ^ n) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, hpow, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      have hle : (2 : ℝ) ^ ((n : ℝ) / 24) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith)
      rw [hs] at hqN
      calc c * (2 : ℝ) ^ ((n : ℝ) / 24) ≤ 1 / 100 * (2 : ℝ) ^ ((n : ℝ) / 2) :=
            mul_le_mul hc1 hle h2pos.le (by norm_num)
        _ = (2 : ℝ) ^ ((n : ℝ) / 2) / 100 := by ring
        _ ≤ q := hqN.le
  · push_neg at h16
    have hle : (2 : ℝ) ^ (-(16 : ℝ) / 24) * (2 : ℝ) ^ ((n : ℝ) / 24) ≤ 1 := by
      rw [← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      have : (n : ℝ) < 16 := by exact_mod_cast h16
      linarith
    calc c * (2 : ℝ) ^ ((n : ℝ) / 24) ≤ (2 : ℝ) ^ (-(16 : ℝ) / 24) * (2 : ℝ) ^ ((n : ℝ) / 24) :=
          mul_le_mul_of_nonneg_right hc2 h2pos.le
      _ ≤ 1 := hle
      _ ≤ q := hq1

end QLB

/-- **Query lower bound** (Miloschewsky–Podder, arXiv:2609.20651v1, Section 1, p. 3, and abstract):
any quantum algorithm must make at least `Ω(N^{1/24}) = Ω(2^{n/24})` queries to the oracle to produce a
path from entrance to exit with constant probability.

**Formalization Note.** For every success probability `p ∈ (0, 1]` there is a constant `c > 0` (depending
on `p` only) such that every algorithm with `q ≥ 1` queries (any finite workspace, any output map) that
succeeds with probability at least `p` on a welded tree of even height `n` (any valid instance)
makes `q ≥ c · 2^{n/24}` queries; for `σ ∼ D_sing` and for `σ ∼ D_prod`, with the success event of
`theorem_4_1`. -/

theorem solution :
    ∀ p : ℝ, 0 < p → p ≤ 1 →
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, Even n →
      ∀ G : WeldedInstance n, G.IsValid →
      ∀ (W : Type) [Fintype W] [DecidableEq W] (q : ℕ), 1 ≤ q →
      ∀ (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
        (out : ((Qubits (2 * n + 1) × Fin 3) × Qubits (2 * n + 1)) × W → List (Fin 3 × Qubits (2 * n + 1))),
        (p ≤ G.successProb (n / 2) A out → c * (2 : ℝ) ^ ((n : ℝ) / 24) ≤ q) ∧
        (p ≤ G.probOver (n / 2) (G.prodSupport (n / 2)) A
            (fun σ z => G.IsEntranceExitWalk (n / 2) σ (out z)) →
          c * (2 : ℝ) ^ ((n : ℝ) / 24) ≤ q) := by
  intro p hp hp1
  obtain ⟨C, hC, h41⟩ := WeldedTreeHard.theorem_4_1
  refine ⟨min (min (1 / 100) ((2 : ℝ) ^ (-(16 : ℝ) / 24))) ((p / C) ^ ((1 : ℝ) / 6)),
    by positivity, ?_⟩
  intro n hn G hG W _ _ q hq A out
  exact ⟨fun h => QLB.key p C hp hC n q hq _
      (fun h16 hqN => (h41 n hn h16 G hG W q hq hqN A out).1) h,
    fun h => QLB.key p C hp hC n q hq _
      (fun h16 hqN => (h41 n hn h16 G hG W q hq hqN A out).2) h⟩
