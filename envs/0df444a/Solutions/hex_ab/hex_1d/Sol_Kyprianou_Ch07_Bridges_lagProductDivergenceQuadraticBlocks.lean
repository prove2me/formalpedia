-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.lagProductDivergenceQuadraticBlocks
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T04:16:05.494653+00:00
-- url     : https://prove2.me/submissions/593ec693-f56c-4f48-9bdd-56d1c42119ac

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (E : Nat → Set Omega)
    (hLag : ∀ i j : Nat, i<j → P (E i∩E j)≤P (E i)*P (E (j-i-1)))
    (hInf : (∑' n,P (E n))=⊤) :
    ∀ N : Nat, ∃ M : Nat, N≤M ∧
      0 < (∑ i ∈ Finset.Icc N M,P (E i)) ∧
      (∑ i ∈ Finset.Icc N M,∑ j ∈ Finset.Icc N M,P (E i∩E j)) ≤
        5*(∑ i ∈ Finset.Icc N M,P (E i))^2 := by
  intro N
  have hP1 : ∀ n : ℕ, P (E n) ≤ 1 := fun n =>
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hsup : (⨆ K : ℕ, ∑ i ∈ Finset.range K, P (E i)) = ⊤ := by
    rw [← ENNReal.tsum_eq_iSup_nat, hInf]
  have htop : (1 : ℝ≥0∞) + (N : ℝ≥0∞) + (N : ℝ≥0∞) < ⊤ := by finiteness
  rw [← hsup, lt_iSup_iff] at htop
  obtain ⟨K, hKgt⟩ := htop
  have hKbound : ∀ R : ℕ, ∑ i ∈ Finset.range R, P (E i) ≤ (R : ℝ≥0∞) := by
    intro R
    calc ∑ i ∈ Finset.range R, P (E i)
        ≤ (Finset.range R).card • (1 : ℝ≥0∞) :=
          Finset.sum_le_card_nsmul _ _ _ (fun i _ => hP1 i)
      _ = (R : ℝ≥0∞) := by simp
  have hKN : N + 1 ≤ K := by
    have hlt : (1 + 2 * N : ℕ) < K := by
      have hcast : ((1 + 2 * N : ℕ) : ℝ≥0∞) < (K : ℝ≥0∞) := by
        have h1 : ((1 + 2 * N : ℕ) : ℝ≥0∞) = 1 + (N : ℝ≥0∞) + (N : ℝ≥0∞) := by
          push_cast; ring
        rw [h1]
        exact hKgt.trans_le (hKbound K)
      exact Nat.cast_lt.mp hcast
    omega
  let M : ℕ := K - 1
  have hNM : N ≤ M := by omega
  have hKM : K = M + 1 := by omega
  let S : ℝ≥0∞ := ∑ i ∈ Finset.Icc N M, P (E i)
  let T : ℝ≥0∞ := ∑ i ∈ Finset.range (M + 1), P (E i)
  let Tpref : ℝ≥0∞ := ∑ i ∈ Finset.range N, P (E i)
  have hunion : Finset.range (M + 1) = Finset.range N ∪ Finset.Icc N M := by
    ext x; simp; omega
  have hdisj : Disjoint (Finset.range N) (Finset.Icc N M) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Icc] at hx1 hx2
    omega
  have hT_eq : T = Tpref + S := by
    dsimp [T, Tpref, S]
    rw [hunion, Finset.sum_union hdisj]
  have hTpref_le : Tpref ≤ (N : ℝ≥0∞) := hKbound N
  have hNS_lt : (N : ℝ≥0∞) + (1 + (N : ℝ≥0∞)) < (N : ℝ≥0∞) + S := by
    calc (N : ℝ≥0∞) + (1 + (N : ℝ≥0∞))
        = 1 + (N : ℝ≥0∞) + (N : ℝ≥0∞) := by ring
      _ < ∑ i ∈ Finset.range K, P (E i) := hKgt
      _ = T := by simp [T, hKM]
      _ = Tpref + S := hT_eq
      _ ≤ (N : ℝ≥0∞) + S := add_le_add hTpref_le le_rfl
  have hNS_le : 1 + (N : ℝ≥0∞) ≤ S :=
    ((ENNReal.add_lt_add_iff_left (ENNReal.natCast_ne_top N)).mp hNS_lt).le
  have h1S : 1 ≤ S := le_self_add.trans hNS_le
  have hSpos : 0 < S := lt_of_lt_of_le one_pos h1S
  have hT2S : T ≤ 2 * S := by
    calc T = Tpref + S := hT_eq
      _ ≤ (N : ℝ≥0∞) + S := add_le_add hTpref_le le_rfl
      _ ≤ S + S := add_le_add (le_add_self.trans hNS_le) le_rfl
      _ = 2 * S := by rw [two_mul]
  have hterm : ∀ i j : ℕ,
      P (E i ∩ E j) ≤
        (if i = j then P (E i) else 0) +
        (if i < j then P (E i) * P (E (j - i - 1)) else 0) +
        (if j < i then P (E j) * P (E (i - j - 1)) else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij.ne, hij, hij.not_gt, ↓reduceIte, zero_add, add_zero]
      exact hLag i j hij
    · simp
    · simp only [hji.ne', hji.not_gt, hji, ↓reduceIte, zero_add]
      rw [Set.inter_comm]
      exact hLag j i hji
  have hdiag : (∑ i ∈ Finset.Icc N M, ∑ j ∈ Finset.Icc N M,
      (if i = j then P (E i) else 0)) = S := by
    dsimp [S]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_ite_eq (Finset.Icc N M) i (fun _ => P (E i)), if_pos hi]
  have hupper : (∑ i ∈ Finset.Icc N M, ∑ j ∈ Finset.Icc N M,
      (if i < j then P (E i) * P (E (j - i - 1)) else 0)) ≤ S * T := by
    dsimp [S]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hinj : Set.InjOn (fun j => j - i - 1) ↑((Finset.Icc N M).filter (fun j => i < j)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
      omega
    have himg : ((Finset.Icc N M).filter (fun j => i < j)).image (fun j => j - i - 1) ⊆
        Finset.range (M + 1) := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    have hsub := Finset.sum_le_sum_of_subset (f := fun r => P (E r)) himg
    rw [Finset.sum_image hinj] at hsub
    exact hsub
  have hlower : (∑ i ∈ Finset.Icc N M, ∑ j ∈ Finset.Icc N M,
      (if j < i then P (E j) * P (E (i - j - 1)) else 0)) ≤ S * T := by
    rw [Finset.sum_comm]
    exact hupper
  have hdouble :
      (∑ i ∈ Finset.Icc N M, ∑ j ∈ Finset.Icc N M, P (E i ∩ E j)) ≤
        S + S * T + S * T := by
    calc (∑ i ∈ Finset.Icc N M, ∑ j ∈ Finset.Icc N M, P (E i ∩ E j))
        ≤ ∑ i ∈ Finset.Icc N M, ∑ j ∈ Finset.Icc N M,
            ((if i = j then P (E i) else 0) +
             (if i < j then P (E i) * P (E (j - i - 1)) else 0) +
             (if j < i then P (E j) * P (E (i - j - 1)) else 0)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = (∑ i ∈ Finset.Icc N M, ∑ j ∈ Finset.Icc N M, if i = j then P (E i) else 0) +
          (∑ i ∈ Finset.Icc N M, ∑ j ∈ Finset.Icc N M,
            if i < j then P (E i) * P (E (j - i - 1)) else 0) +
          (∑ i ∈ Finset.Icc N M, ∑ j ∈ Finset.Icc N M,
            if j < i then P (E j) * P (E (i - j - 1)) else 0) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ S + S * T + S * T := add_le_add (add_le_add hdiag.le hupper) hlower
  refine ⟨M, hNM, hSpos, ?_⟩
  calc (∑ i ∈ Finset.Icc N M, ∑ j ∈ Finset.Icc N M, P (E i ∩ E j))
      ≤ S + S * T + S * T := hdouble
    _ ≤ S * S + S * (2 * S) + S * (2 * S) := by
        have hSS : S ≤ S * S := by simpa using mul_le_mul_of_nonneg_left h1S zero_le
        have hST : S * T ≤ S * (2 * S) := mul_le_mul_of_nonneg_left hT2S zero_le
        exact add_le_add (add_le_add hSS hST) hST
    _ = 5 * S ^ 2 := by ring
