-- Prove2me | solution 1 for FillingPositions.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:32:44.170217+00:00
-- url     : https://prove2.me/submissions/affc458e-0cfe-44f1-bfc5-f9a04c1b4fda

import Definitions.hex_80.hex_23.Def_FillingPositions_Analysis
open FillingPositions Finset
theorem solution {N : ℕ} (hN : 2 ≤ N) (f g : Fin N → ℝ) (hf : IsFullSupportPMF f) (hg : IsPMF g)
    (D : ℝ) (hD : 0 < D) (a : Mechanism N) (ha : IsFeasible f g D a) :
    Antitone (allocProb a) := by
  have hd : 0 < (N : ℝ)-1 := by apply sub_pos.mpr; exact_mod_cast (show 1 < N by omega)
  have mono : StrictMono (gridPt N) := fun i j h => div_lt_div_of_pos_right (by exact_mod_cast h) hd
  have eqfull (i : Fin N) (v : Fin N → ℝ) :
      ∑ k ∈ Ici i, v k * a i k = ∑ k, v k * a i k :=
    sum_subset (subset_univ _) fun k _ hk => by simp [ha.1.2.2.2 i k (lt_of_not_ge fun h => hk (mem_Ici.mpr h))]
  have bound (i j : Fin N) : ∑ k, (gridPt N k-gridPt N i)*a j k ≤
      ∑ k, (gridPt N k-gridPt N i)*a i k := by
    rw [← eqfull i]
    apply le_trans _ (ha.1.2.1 i j)
    apply neg_le_neg_iff.mp
    rw [← sum_neg_distrib, ← sum_neg_distrib]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro k _ hk
    apply neg_nonneg.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (mono.monotone (le_of_not_ge fun h => hk (mem_Ici.mpr h)))) (ha.1.1 j k)
  intro i j hij
  obtain he | he := hij.eq_or_lt
  · simp [he]
  have h1 := bound i j
  have h2 := bound j i
  simp only [sub_mul, sum_sub_distrib, ← mul_sum] at h1 h2
  have e (t : Fin N) : allocProb a t = ∑ k, a t k := by simpa [allocProb] using eqfull t (fun _ => 1)
  rw [e,e]
  exact le_of_not_gt fun h => by linarith [mul_pos (sub_pos.mpr (mono he)) (sub_pos.mpr h)]
