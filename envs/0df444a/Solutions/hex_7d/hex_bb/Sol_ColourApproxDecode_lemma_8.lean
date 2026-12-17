-- Prove2me | solution 1 for ColourApproxDecode.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:27:58.5357+00:00
-- url     : https://prove2.me/submissions/5c961611-d326-48c9-ba8e-77b8b751f4ba

import Mathlib
import Definitions.hex_7d.hex_18.Def_ColourApproxDecode_RhombusTree

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open ColourApproxDecode

namespace CAD8

lemma verts_coords (f : Tri) : ∀ w ∈ verts f,
    (w.1 = f.2.1 ∨ w.1 = f.2.1 + 1) ∧ (w.2 = f.2.2 ∨ w.2 = f.2.2 + 1) := by
  intro w hw
  obtain ⟨c, u, v⟩ := f
  simp only [verts, QECDecodingHardness.AllThree.triangleVertices] at hw
  cases c
  · simp only [Bool.false_eq_true, if_false, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp
  · simp only [if_true, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp

lemma tile_mod (x K : ℤ) (hK : 0 < K) : (x / 4) % K = (x % (4 * K)) / 4 := by
  have h1 : x = 4 * K * (x / (4 * K)) + x % (4 * K) := (Int.mul_ediv_add_emod x (4 * K)).symm
  have hr0 : 0 ≤ x % (4 * K) := Int.emod_nonneg _ (by positivity)
  have hr1 : x % (4 * K) < 4 * K := Int.emod_lt_of_pos _ (by positivity)
  have h2 : x / 4 = K * (x / (4 * K)) + x % (4 * K) / 4 := by
    conv_lhs => rw [h1]
    rw [show 4 * K * (x / (4 * K)) + x % (4 * K) = x % (4 * K) + 4 * (K * (x / (4 * K))) by ring]
    rw [Int.add_mul_ediv_left _ _ (by norm_num : (4 : ℤ) ≠ 0)]
    ring
  rw [h2, Int.add_comm, Int.add_mul_emod_self_left]
  apply Int.emod_eq_of_lt
  · exact Int.ediv_nonneg hr0 (by norm_num)
  · rw [Int.ediv_lt_iff_lt_mul (by norm_num)]
    linarith

lemma straddle (X D : ℤ) (hD : 0 < D) (h : X / D ≠ (X + 1) / D) :
    X % D = D - 1 ∧ (X + 1) % D = 0 := by
  have h1 : X = D * (X / D) + X % D := (Int.mul_ediv_add_emod X D).symm
  have hr0 : 0 ≤ X % D := Int.emod_nonneg _ hD.ne'
  have hr1 : X % D < D := Int.emod_lt_of_pos _ hD
  by_cases hr : X % D + 1 < D
  · exfalso
    apply h
    have : (X + 1) / D = X / D := by
      rw [show X + 1 = (X % D + 1) + D * (X / D) by linarith, Int.add_mul_ediv_left _ _ hD.ne']
      rw [Int.ediv_eq_zero_of_lt (by linarith) hr, zero_add]
    exact this.symm
  · have hXD : X % D = D - 1 := by omega
    refine ⟨hXD, ?_⟩
    rw [show X + 1 = 0 + D * (X / D + 1) by linarith, Int.add_mul_emod_self_left]
    simp

lemma ediv_ediv' (x : ℤ) (A B : ℕ) :
    x / (2 ^ A : ℤ) / (2 ^ B : ℤ) = x / (2 ^ (A + B) : ℤ) := by
  rw [Int.ediv_ediv_of_nonneg (by positivity), pow_add]

lemma emod_pred (B K : ℤ) (hK : 0 < K) (h : (B + 1) % K = 0) : B % K = K - 1 := by
  have h1 : B + 1 = K * ((B + 1) / K) := by
    have := Int.mul_ediv_add_emod (B + 1) K
    rw [h, add_zero] at this
    exact this.symm
  have : B = (K - 1) + K * ((B + 1) / K - 1) := by linarith
  rw [this, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by linarith) (by linarith)

end CAD8

open CAD8 in
theorem solution (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (o : ℤ × ℤ) (M : ℕ) (hM : IsPow2 M) (n : ℕ)
    (hn : n + 1 ≤ ℓ) (a b : ℤ) (ha : 0 ≤ a ∧ a < 2 ^ n) (hb : 0 ≤ b ∧ b < 2 ^ n) (s : Fin 4)
    (f : Tri) (hf : ∀ p ∈ verts f, InSideTile ℓ o n a b s p) :
    ∀ i : ℕ, i + 2 ≤ ℓ → ¬ IsForbidden ℓ o M i f := by
  intro i hi ⟨hbd, hnot⟩
  obtain ⟨p1, hp1, q1, hq1, hp1R, hq1R, hne⟩ := hbd
  set K : ℤ := (2 : ℤ) ^ (ℓ - 1 - (i + 1)) with hKdef
  have hKpos : 0 < K := by positivity
  have hD : (2 : ℤ) ^ (ℓ + 1 - (i + 1)) = 4 * K := by
    rw [hKdef, show ℓ + 1 - (i + 1) = (ℓ - 1 - (i + 1)) + 2 by omega, pow_add]
    ring
  -- the rhombus index at depth `i + 1` through tiles
  have hidx : ∀ x : ℤ, x / (2 : ℤ) ^ (ℓ + 1 - (i + 1)) = (x / 4) / K := by
    intro x
    rw [hD, Int.ediv_ediv_of_nonneg (by norm_num)]
  by_cases hni : i + 1 ≤ n
  · -- coarser level: all nodes lie in one depth-`n` rhombus
    apply hne
    have hp := (hf p1 hp1).2.1
    have hq := (hf q1 hq1).2.1
    have hnest : ∀ x : ℤ, x / (2 : ℤ) ^ (ℓ + 1 - (i + 1)) =
        x / (2 : ℤ) ^ (ℓ + 1 - n) / (2 : ℤ) ^ (n - (i + 1)) := by
      intro x
      rw [ediv_ediv', show ℓ + 1 - n + (n - (i + 1)) = ℓ + 1 - (i + 1) by omega]
    simp only [rhombusIdx, Prod.mk.injEq] at hp hq ⊢
    rw [hnest, hnest (p1.2 - o.2), hnest (q1.1 - o.1), hnest (q1.2 - o.2), hp.1, hp.2, hq.1, hq.2]
    exact ⟨rfl, rfl⟩
  · push Not at hni
    apply hnot
    intro p hp hpR
    refine ⟨hpR, ?_⟩
    -- divisibility of the tile counts
    have hKdvd : ∀ z : ℤ, (z * (2 : ℤ) ^ (ℓ - 1 - n)) % K = 0 := by
      intro z
      rw [hKdef, show ℓ - 1 - n = (ℓ - 1 - n - (ℓ - 1 - (i + 1))) + (ℓ - 1 - (i + 1)) by omega,
        pow_add, ← mul_assoc]
      exact Int.mul_emod_left _ _
    have hcoords := verts_coords f
    -- the coordinate along the side: both residues are `0` or `K - 1`
    have hstr : ∀ (c u : ℤ), (u - c) / (4 * K) ≠ (u + 1 - c) / (4 * K) →
        ∀ z : ℤ, (z = u ∨ z = u + 1) → ((z - c) / 4) % K = 0 ∨ ((z - c) / 4) % K = K - 1 := by
      intro c u hneq z hz
      have h4K : (0 : ℤ) < 4 * K := by positivity
      obtain ⟨h1, h2⟩ := straddle (u - c) (4 * K) h4K (by rwa [show u - c + 1 = u + 1 - c by ring])
      rcases hz with rfl | rfl
      · right
        rw [tile_mod _ _ hKpos, h1]
        omega
      · left
        rw [tile_mod _ _ hKpos, show u + 1 - c = u - c + 1 by ring, h2]
        simp
    -- case analysis on the side
    have hp' := hf p hp
    have hp1' := hf p1 hp1
    have hq1' := hf q1 hq1
    simp only [InSideTile, tileIdx] at hp' hp1' hq1'
    simp only [IsPortalTile, tileIdx, ← hKdef]
    simp only [rhombusIdx, ne_eq, Prod.mk.injEq, not_and_or] at hne
    rw [hidx, hidx (p1.2 - o.2), hidx (q1.1 - o.1), hidx (q1.2 - o.2)] at hne
    fin_cases s
    · -- bottom side: tile row `b K₀`
      simp only [Fin.zero_eta, Fin.isValue] at hp' hp1' hq1'
      have hB : ((p.2 - o.2) / 4) % K = 0 := by rw [hp'.2.2]; exact hKdvd b
      have hy : (p1.2 - o.2) / 4 / K = (q1.2 - o.2) / 4 / K := by rw [hp1'.2.2, hq1'.2.2]
      rcases hne with hx | hy'
      · have hxs : (f.2.1 - o.1) / (4 * K) ≠ (f.2.1 + 1 - o.1) / (4 * K) := by
          intro heq
          apply hx
          rw [Int.ediv_ediv_of_nonneg (by norm_num), Int.ediv_ediv_of_nonneg (by norm_num)]
          rcases (hcoords p1 hp1).1 with h1 | h1 <;> rcases (hcoords q1 hq1).1 with h2 | h2 <;>
            rw [h1, h2] <;> first | rfl | exact heq | exact heq.symm
        have hA := hstr o.1 f.2.1 hxs p.1 (hcoords p hp).1
        refine ⟨?_, Or.inr (Or.inl ⟨?_, Or.inl hB⟩)⟩
        · rcases hA with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact hA
      · exact absurd hy hy'
    · -- top side: tile row `b K₀ + K₀ - 1`
      simp only [Fin.mk_one, Fin.isValue] at hp' hp1' hq1'
      have hB : ((p.2 - o.2) / 4) % K = K - 1 := by
        apply emod_pred _ _ hKpos
        rw [hp'.2.2, show b * 2 ^ (ℓ - 1 - n) + 2 ^ (ℓ - 1 - n) - 1 + 1 =
          (b + 1) * 2 ^ (ℓ - 1 - n) by ring]
        exact hKdvd (b + 1)
      have hy : (p1.2 - o.2) / 4 / K = (q1.2 - o.2) / 4 / K := by rw [hp1'.2.2, hq1'.2.2]
      rcases hne with hx | hy'
      · have hxs : (f.2.1 - o.1) / (4 * K) ≠ (f.2.1 + 1 - o.1) / (4 * K) := by
          intro heq
          apply hx
          rw [Int.ediv_ediv_of_nonneg (by norm_num), Int.ediv_ediv_of_nonneg (by norm_num)]
          rcases (hcoords p1 hp1).1 with h1 | h1 <;> rcases (hcoords q1 hq1).1 with h2 | h2 <;>
            rw [h1, h2] <;> first | rfl | exact heq | exact heq.symm
        have hA := hstr o.1 f.2.1 hxs p.1 (hcoords p hp).1
        refine ⟨?_, Or.inr (Or.inl ⟨?_, Or.inr hB⟩)⟩
        · rcases hA with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact hA
      · exact absurd hy hy'
    · -- left diagonal side: tile column `a K₀`
      simp only [Fin.reduceFinMk, Fin.isValue] at hp' hp1' hq1'
      have hA : ((p.1 - o.1) / 4) % K = 0 := by rw [hp'.2.2]; exact hKdvd a
      have hx : (p1.1 - o.1) / 4 / K = (q1.1 - o.1) / 4 / K := by rw [hp1'.2.2, hq1'.2.2]
      rcases hne with hx' | hy
      · exact absurd hx hx'
      · have hys : (f.2.2 - o.2) / (4 * K) ≠ (f.2.2 + 1 - o.2) / (4 * K) := by
          intro heq
          apply hy
          rw [Int.ediv_ediv_of_nonneg (by norm_num), Int.ediv_ediv_of_nonneg (by norm_num)]
          rcases (hcoords p1 hp1).2 with h1 | h1 <;> rcases (hcoords q1 hq1).2 with h2 | h2 <;>
            rw [h1, h2] <;> first | rfl | exact heq | exact heq.symm
        have hB := hstr o.2 f.2.2 hys p.2 (hcoords p hp).2
        exact ⟨Or.inl hA, Or.inr (Or.inl ⟨Or.inl hA, hB⟩)⟩
    · -- right diagonal side: tile column `a K₀ + K₀ - 1`
      simp only [Fin.reduceFinMk, Fin.isValue] at hp' hp1' hq1'
      have hA : ((p.1 - o.1) / 4) % K = K - 1 := by
        apply emod_pred _ _ hKpos
        rw [hp'.2.2, show a * 2 ^ (ℓ - 1 - n) + 2 ^ (ℓ - 1 - n) - 1 + 1 =
          (a + 1) * 2 ^ (ℓ - 1 - n) by ring]
        exact hKdvd (a + 1)
      have hx : (p1.1 - o.1) / 4 / K = (q1.1 - o.1) / 4 / K := by rw [hp1'.2.2, hq1'.2.2]
      rcases hne with hx' | hy
      · exact absurd hx hx'
      · have hys : (f.2.2 - o.2) / (4 * K) ≠ (f.2.2 + 1 - o.2) / (4 * K) := by
          intro heq
          apply hy
          rw [Int.ediv_ediv_of_nonneg (by norm_num), Int.ediv_ediv_of_nonneg (by norm_num)]
          rcases (hcoords p1 hp1).2 with h1 | h1 <;> rcases (hcoords q1 hq1).2 with h2 | h2 <;>
            rw [h1, h2] <;> first | rfl | exact heq | exact heq.symm
        have hB := hstr o.2 f.2.2 hys p.2 (hcoords p hp).2
        exact ⟨Or.inr (Or.inl hA), Or.inr (Or.inl ⟨Or.inr hA, hB⟩)⟩
