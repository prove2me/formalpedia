-- Prove2me | solution 1 for LittleCharity.GMMS.lemma_17_b
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:52:35.353892+00:00
-- url     : https://prove2.me/submissions/4722afff-07ca-4b1f-9fb1-18d33d76f6a1

import Definitions.hex_1e.hex_c7.Def_LittleCharity_GMMS_Setting

set_option autoImplicit false

open LittleCharity.GMMS

theorem solution {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (hadd : LittleCharity.MMS.IsAdditive v)
    (X : Fin n → Finset (Fin m)) (hX : LittleCharity.EFX.IsPartialAllocation X)
    (hEFX : LittleCharity.MMS.IsEFX v X)
    (hpool : ∀ i, v i (LittleCharity.EFX.pool X) ≤ v i (X i))
    (s : Fin n) (hs : LittleCharity.EFX.IsSource v X s) (i : Fin n) :
    v i (donate X s s) ≤ 2 * v i (donate X s i) := by
  classical
  by_cases his : i = s
  · subst i
    have hnonneg := hadd.2 s (donate X s s)
    linarith
  · have hdisj : Disjoint (X s) (LittleCharity.EFX.pool X) := by
      apply Finset.disjoint_left.mpr
      intro g hgs hgp
      have hgnot := (Finset.mem_sdiff.mp hgp).2
      exact hgnot (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hgs⟩)
    have hadd_union :
        v i (X s ∪ LittleCharity.EFX.pool X) =
          v i (X s) + v i (LittleCharity.EFX.pool X) := by
      rw [hadd.1 i (X s ∪ LittleCharity.EFX.pool X), Finset.sum_union hdisj,
        ← hadd.1 i (X s), ← hadd.1 i (LittleCharity.EFX.pool X)]
    have hsource : v i (X s) ≤ v i (X i) := le_of_not_gt (hs i)
    simp only [donate, Function.update_self, Function.update_of_ne his]
    rw [hadd_union]
    linarith [hpool i]
