-- Prove2me | solution 1 for CompositeSAA.subadditive_modulus_continuous_sublinear
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T15:35:30.762166+00:00
-- url     : https://prove2.me/submissions/e034e572-6907-417e-a435-445820b7ffe0

import Definitions.hex_1e.hex_dc.Def_CompositeSAA_IsModulus
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

namespace CompositeSAA

/-- Dentcheva, Lin, Penev, arXiv:2201.01338v1, proof of Theorem 4, p.7 (corrected): a
nondecreasing subadditive modulus of continuity `w` is continuous on `[0, ∞)` and has sublinear
growth: there are positive constants `α`, `β` with `w(t) ≤ α t + β` for all `t ≥ 0`.

**Formalization Note** Correction: the printed claim ("Any subadditive modulus of continuity is
continuous") omits "nondecreasing" and is false without it: `w(t) = t` on `[0, 1]`, `w(t) = 1/2`
for `t > 1` is a subadditive modulus, discontinuous at `1`. -/
theorem _root_.solution (w : ℝ → ℝ) (hw : IsModulus w)
    (hmono : MonotoneOn w (Set.Ici 0))
    (hsub : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → w (s + t) ≤ w s + w t) :
    ContinuousOn w (Set.Ici 0) ∧
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ t : ℝ, 0 ≤ t → w t ≤ α * t + β := by
  have step {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : w y - w x ≤ w (y - x) := by
    have h := hsub x (y - x) hx (sub_nonneg.mpr hxy)
    rw [show x + (y - x) = y by ring] at h
    exact sub_le_iff_le_add.mpr (by linarith only [h])
  have hab (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : |w x - w y| ≤ w |x - y| := by
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr (hmono hx hy hxy)), neg_sub,
          abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      exact step hx hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hy hx hyx)), abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact step hy hyx
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hnear⟩ := Metric.tendsto_nhdsWithin_nhds.mp hw.2.2 ε hε
    refine ⟨δ, hδ, ?_⟩
    intro y hy hd
    by_cases hxy : y = x
    · simpa [hxy] using hε
    have hdif : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    rw [Real.dist_eq] at hd
    have hsmall : dist |y - x| 0 < δ := by simpa [Real.dist_eq] using hd
    have hwsmall := hnear hdif hsmall
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hw.2.1 _ (abs_nonneg _))] at hwsmall
    rw [Real.dist_eq]
    exact (hab y x hy hx).trans_lt hwsmall
  · have hw1 : 0 ≤ w 1 := hw.2.1 1 zero_le_one
    have hn (n : ℕ) : w (n : ℝ) ≤ (n : ℝ) * w 1 := by
      induction n with
      | zero => simp [hw.1]
      | succ n ih =>
        simp only [Nat.cast_succ, add_mul, one_mul]
        exact (hsub (n : ℝ) 1 (by positivity) zero_le_one).trans (add_le_add ih le_rfl)
    refine ⟨w 1 + 1, w 1 + 1, by linarith, by linarith, ?_⟩
    intro t ht
    have htceil := Nat.le_ceil t
    have hm := hmono ht (show 0 ≤ (⌈t⌉₊ : ℝ) by positivity) htceil
    have hb := hm.trans (hn ⌈t⌉₊)
    have hceil := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one ht).le hw1
    nlinarith only [hb, hceil, ht]


end CompositeSAA
