-- Prove2me | solution 1 for Kyprianou.Ch07.realClosedAdditiveSemigroupWithBothSignsIsGroupV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:34:05.870148+00:00
-- url     : https://prove2.me/submissions/6afc559e-6cb3-4e8d-80ec-334a5be61c45

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Filter Set
open scoped Topology
set_option autoImplicit false
theorem solution
    (S : Set ℝ) (hS : IsClosed S) (h0 : (0 : ℝ) ∈ S)
    (hAdd : ∀ ⦃x y : ℝ⦄, x ∈ S → y ∈ S → x+y ∈ S)
    (hp : ∃ x ∈ S, 0 < x) (hn : ∃ y ∈ S, y < 0) :
    ∀ x ∈ S, -x ∈ S := by
  have hPos (U : Set ℝ) (hU : IsClosed U) (hU0 : (0 : ℝ) ∈ U)
      (hUadd : ∀ ⦃x y : ℝ⦄, x ∈ U → y ∈ U → x+y ∈ U)
      (x y : ℝ) (hx : x ∈ U) (hy : y ∈ U) (hx0 : 0 < x) (hy0 : y < 0) :
      -x ∈ U := by
    have hNat (z : ℝ) (hz : z ∈ U) (n : ℕ) : (n : ℝ) * z ∈ U := by
      induction n with
      | zero => simpa using hU0
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul]
        exact hUadd ih hz
    let k (n : ℕ) : ℕ := ⌊(n : ℝ) * x / (-y)⌋₊
    let r (n : ℕ) : ℝ := (n : ℝ) * x + (k n : ℝ) * y
    have hpy : 0 < -y := neg_pos.mpr hy0
    have hk : Monotone k := by
      intro n m hnm
      apply Nat.floor_mono
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) hx0.le) hpy.le
    have hI (n : ℕ) : r n ∈ Icc 0 (-y) := by
      have hq : 0 ≤ (n : ℝ) * x / (-y) := by positivity
      have hL : (k n : ℝ) ≤ (n : ℝ) * x / (-y) := Nat.floor_le hq
      have hR : (n : ℝ) * x / (-y) < (k n : ℝ) + 1 := Nat.lt_floor_add_one _
      have hL' := (le_div_iff₀ hpy).mp hL
      have hR' := (div_lt_iff₀ hpy).mp hR
      change 0 ≤ (n : ℝ) * x + (k n : ℝ) * y ∧
        (n : ℝ) * x + (k n : ℝ) * y ≤ -y
      constructor <;> nlinarith
    obtain ⟨z, _, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hI
    have hshift : Tendsto (fun n => r (φ (n+1))) atTop (𝓝 z) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have hzero : Tendsto (fun n => r (φ (n+1)) - r (φ n)) atTop (𝓝 0) := by
      simpa using hshift.sub hlim
    have hmem (n : ℕ) : r (φ (n+1)) - r (φ n) - x ∈ U := by
      have hle : φ n + 1 ≤ φ (n+1) := hφ (Nat.lt_succ_self n)
      have hk' : k (φ n) ≤ k (φ (n+1)) := hk (by omega)
      have h1 := hNat x hx (φ (n+1) - (φ n + 1))
      have h2 := hNat y hy (k (φ (n+1)) - k (φ n))
      have he : r (φ (n+1)) - r (φ n) - x =
          ((φ (n+1) - (φ n + 1) : ℕ) : ℝ) * x +
            ((k (φ (n+1)) - k (φ n) : ℕ) : ℝ) * y := by
        rw [Nat.cast_sub hle, Nat.cast_sub hk', Nat.cast_add, Nat.cast_one]
        unfold r
        ring
      rw [he]
      exact hUadd h1 h2
    have ht : Tendsto (fun n => r (φ (n+1)) - r (φ n) - x) atTop (𝓝 (-x)) := by
      simpa using hzero.sub (tendsto_const_nhds (x := x))
    exact hU.mem_of_tendsto ht (Eventually.of_forall hmem)
  intro x hx
  rcases lt_trichotomy x 0 with h | h | h
  · obtain ⟨y, hy, hy0⟩ := hp
    let U : Set ℝ := (fun r : ℝ => -r) ⁻¹' S
    have hU : IsClosed U := hS.preimage continuous_neg
    have hU0 : (0 : ℝ) ∈ U := by simpa [U] using h0
    have hUa : ∀ ⦃r s : ℝ⦄, r ∈ U → s ∈ U → r+s ∈ U := by
      intro r s hr hs
      change - (r+s) ∈ S
      rw [neg_add]
      exact hAdd hr hs
    have hxr : -x ∈ U := by simpa [U] using hx
    have hyr : -y ∈ U := by simpa [U] using hy
    have a := hPos U hU hU0 hUa (-x) (-y) hxr hyr (neg_pos.mpr h) (neg_neg_of_pos hy0)
    simpa [U] using a
  · simpa [h] using h0
  · obtain ⟨y,hy,hy0⟩ := hn
    exact hPos S hS h0 hAdd x y hx hy h hy0

