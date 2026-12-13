-- Prove2me | solution 1 for MindUploadOpen.GoodCoverPaths.walk_contains_path
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T16:01:49.572845+00:00
-- url     : https://prove2.me/submissions/eda13da1-a2f3-49e0-9bbb-8677b3760fec

import Definitions.hex_b8.hex_28.Def_MOP_GoodCoverPaths

open MindUploadOpen.GoodCoverPaths

theorem solution
    (n k : ℕ) (C : MindUploadOpen.ConvexCodes.Code n)
    (v : Fin (k + 1) → Finset (Fin n))
    (h : MindUploadOpen.GoodCoverPaths.FeasibleWalk C v) :
    MindUploadOpen.GoodCoverPaths.HasFeasiblePath C (v 0) (v (Fin.last k)) := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hinj : Function.Injective v
    · exact ⟨k, v, rfl, rfl, hinj, h⟩
    have hrep : ∃ i j : Fin (k + 1), i < j ∧ v i = v j := by
      unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨i,j,he,hne⟩ := hinj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨i,j,hlt,he⟩
      · exact ⟨j,i,hgt,he.symm⟩
    obtain ⟨i,j,hij,heq⟩ := hrep
    have hij' : i.val < j.val := hij
    have hjk : j.val ≤ k := Nat.le_of_lt_succ j.isLt
    let d := j.val - i.val
    let k' := k - d
    have hd : i.val + d = j.val := by dsimp [d]; omega
    have hdk : d ≤ k := by dsimp [d]; omega
    have hpos : 0 < d := by dsimp [d]; omega
    have hk' : k' < k := by dsimp [k']; omega
    have hsum : k' + d = k := by dsimp [k']; omega
    have hik' : i.val ≤ k' := by omega
    let f (t : Fin (k' + 1)) : Fin (k + 1) :=
      ⟨if t.val < i.val then t.val else t.val + d, by
        have ht := t.isLt
        split <;> omega⟩
    have hf : StrictMono f := by
      intro x y hxy
      have hxy' : x.val < y.val := hxy
      change (f x).val < (f y).val
      dsimp [f]
      split <;> split <;> omega
    let w : Fin (k' + 1) → Finset (Fin n) := v ∘ f
    have hfirst : w 0 = v 0 := by
      change v (f 0) = v 0
      by_cases hi : 0 < i.val
      · congr 1
        apply Fin.ext
        change (if 0 < i.val then 0 else 0 + d) = 0
        simp [hi]
      · have hi0 : i = 0 := by apply Fin.ext; change i.val = 0; omega
        have hj0 : f 0 = j := by
          apply Fin.ext
          change (if 0 < i.val then 0 else 0 + d) = j.val
          rw [if_neg hi]
          have : i.val = 0 := by omega
          omega
        rw [hj0, ← heq, hi0]
    have hlast : w (Fin.last k') = v (Fin.last k) := by
      change v (f (Fin.last k')) = v (Fin.last k)
      congr 1
      apply Fin.ext
      change (if k' < i.val then k' else k' + d) = k
      rw [if_neg (not_lt_of_ge hik'), hsum]
    have hadj (a : Fin k') : Adjacent (w a.castSucc) (w a.succ) := by
      change Adjacent (v (f a.castSucc)) (v (f a.succ))
      have ha' := a.isLt
      by_cases ha : a.val < i.val
      · let b : Fin k := ⟨a.val, by omega⟩
        have hfa : f a.castSucc = b.castSucc := by
          apply Fin.ext
          change (if a.val < i.val then a.val else a.val + d) = a.val
          exact if_pos ha
        rw [hfa]
        by_cases hb : a.val + 1 < i.val
        · have hfb : f a.succ = b.succ := by
            apply Fin.ext
            change (if a.val + 1 < i.val then a.val + 1 else a.val + 1 + d) = a.val + 1
            exact if_pos hb
          rw [hfb]
          exact h.2.1 b
        · have hbi : b.succ = i := by apply Fin.ext; change a.val + 1 = i.val; omega
          have hfj : f a.succ = j := by
            apply Fin.ext
            change (if a.val + 1 < i.val then a.val + 1 else a.val + 1 + d) = j.val
            rw [if_neg hb]
            omega
          rw [hfj, ← heq, ← hbi]
          exact h.2.1 b
      · have hb : ¬ a.val + 1 < i.val := by omega
        let b : Fin k := ⟨a.val + d, by omega⟩
        have hfa : f a.castSucc = b.castSucc := by
          apply Fin.ext
          change (if a.val < i.val then a.val else a.val + d) = a.val + d
          exact if_neg ha
        have hfb : f a.succ = b.succ := by
          apply Fin.ext
          change (if a.val + 1 < i.val then a.val + 1 else a.val + 1 + d) = a.val + d + 1
          rw [if_neg hb]
          omega
        rw [hfa,hfb]
        exact h.2.1 b
    have hw : FeasibleWalk C w := by
      refine ⟨fun t => h.1 (f t), hadj, ?_⟩
      intro x y z hxy hyz
      exact h.2.2 (f x) (f y) (f z) (hf hxy) (hf hyz)
    have hh := ih k' hk' w hw
    rwa [hfirst, hlast] at hh
