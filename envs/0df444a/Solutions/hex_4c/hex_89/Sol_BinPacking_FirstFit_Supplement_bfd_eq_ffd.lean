-- Prove2me | solution 1 for BinPacking.FirstFit.Supplement.bfd_eq_ffd
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:23:35.777806+00:00
-- url     : https://prove2.me/submissions/391e6471-9c17-4577-9b7b-5ce6a5c2b459

import Mathlib
import Definitions.hex_7d.hex_b8.Def_BinPacking_Decreasing_Model

open BinPacking

/-- Theorem 3.5 (Johnson et al. 1974, p. 314): if every element of the list `L` (of reals in
`(0, 1]`) lies in `[1/5, 1]`, then best-fit decreasing and first-fit decreasing use the same
number of bins, `BFD(L) = FFD(L)`. -/
theorem solution (L : List ℝ) (hL : BinPacking.Decreasing.IsList L)
    (h5 : ∀ a ∈ L, (1 / 5 : ℝ) ≤ a) :
    BinPacking.Decreasing.BFD L = BinPacking.Decreasing.FFD L := by
      classical
      obtain ⟨κ, hκ⟩ : ∃ κ : ℝ → ℝ → ℝ, ∀ t x, κ t x =
          if 4/5 < x then 2 else if 3/5 < x ∧ x + t ≤ 1 then 3 else x := ⟨_, fun _ _ => rfl⟩
      have hpl_lt : ∀ (F : List (List ℝ)) (j : ℕ) (a : ℝ) (hj : j < F.length),
          BinPacking.Decreasing.placeAt F j a = F.set j (F[j] ++ [a]) := by
        intro F j a hj
        unfold BinPacking.Decreasing.placeAt
        rw [if_pos hj]
        apply List.ext_getElem (by simp)
        intro n h1 h2
        simp only [List.getElem_mapIdx, List.getElem_set]
        by_cases h : n = j
        · subst h; simp
        · simp [h, Ne.symm h]
      have hpl_ge : ∀ (F : List (List ℝ)) (j : ℕ) (a : ℝ), F.length ≤ j →
          BinPacking.Decreasing.placeAt F j a = F ++ [[a]] := by
        intro F j a hj
        unfold BinPacking.Decreasing.placeAt
        rw [if_neg (by omega)]
      have hperm_set : ∀ (l : List ℝ) (n : ℕ) (v : ℝ) (h : n < l.length),
          (l.set n v).Perm (v :: l.eraseIdx n) := by
        intro l n v h
        have := List.getElem_cons_eraseIdx_perm (l := l.set n v) (n := n) (by simpa using h)
        simpa [List.eraseIdx_set_eq] using this.symm
      have hstep : ∀ (f : List ℝ → ℝ) (X Y : List (List ℝ)) (i j : ℕ) (hi : i < X.length)
          (hj : j < Y.length) (u : ℝ), (X.map f).Perm (Y.map f) → f X[i] = f Y[j] →
          f (X[i] ++ [u]) = f (Y[j] ++ [u]) →
          ((X.set i (X[i] ++ [u])).map f).Perm ((Y.set j (Y[j] ++ [u])).map f) := by
        intro f X Y i j hi hj u hp h1 h2
        rw [List.map_set, List.map_set]
        refine (hperm_set _ _ _ (by simpa using hi)).trans ?_
        refine List.Perm.trans ?_ (hperm_set _ _ _ (by simpa using hj)).symm
        rw [h2, List.perm_cons]
        have e1 := List.getElem_cons_eraseIdx_perm (l := X.map f) (n := i) (by simpa using hi)
        have e2 := List.getElem_cons_eraseIdx_perm (l := Y.map f) (n := j) (by simpa using hj)
        simp only [List.getElem_map] at e1 e2
        rw [h1] at e1
        exact (List.perm_cons _).1 (e1.trans (hp.trans e2.symm))
      have hκval : ∀ y x, (κ y x = 2 ∧ 4/5 < x) ∨ (κ y x = 3 ∧ x ≤ 4/5 ∧ 3/5 < x ∧ x + y ≤ 1) ∨
          (κ y x = x ∧ x ≤ 4/5 ∧ ¬ (3/5 < x ∧ x + y ≤ 1)) := by
        intro y x
        rw [hκ]
        by_cases h1 : 4/5 < x
        · left; exact ⟨if_pos h1, h1⟩
        · right
          rw [if_neg h1]
          by_cases h2 : 3/5 < x ∧ x + y ≤ 1
          · left; exact ⟨if_pos h2, by linarith, h2.1, h2.2⟩
          · right; exact ⟨if_neg h2, by linarith, h2⟩
      have hcross : ∀ (y : ℝ), 1/5 ≤ y → ∀ (X Y : List (List ℝ)),
          (X.map (fun b => κ y b.sum)).Perm (Y.map (fun b => κ y b.sum)) →
          ∀ k (hk : k < Y.length), Y[k].sum + y ≤ 1 → ∃ k' : ℕ, ∃ hk' : k' < X.length,
            X[k'].sum + y ≤ 1 ∧ (Y[k].sum ≤ 3/5 → X[k'].sum = Y[k].sum) ∧
            (3/5 < Y[k].sum → 3/5 < X[k'].sum) := by
        intro y hy X Y hp k hk hfit
        have hmem : κ y Y[k].sum ∈ X.map (fun b => κ y b.sum) :=
          hp.symm.subset (List.mem_map.2 ⟨Y[k], List.getElem_mem hk, rfl⟩)
        obtain ⟨b, hb, hbe⟩ := List.mem_map.1 hmem
        obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.1 hb
        refine ⟨k', hk', ?_⟩
        have hfit45 : Y[k].sum ≤ 4/5 := by linarith
        rcases hκval y Y[k].sum with ⟨e1, e2⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3⟩ <;>
          rcases hκval y X[k'].sum with ⟨f1, f2⟩ | ⟨f1, f2, f3, f4⟩ | ⟨f1, f2, f3⟩
        all_goals rw [e1, f1] at hbe
        all_goals first
          | (exfalso; linarith)
          | exact ⟨f4, fun h => absurd h (by linarith), fun _ => f3⟩
          | exact ⟨by rw [hbe]; exact hfit, fun _ => hbe, fun h => absurd ⟨h, hfit⟩ e3⟩
      have key : ∀ (l : List ℝ) (F B : List (List ℝ)) (t : ℝ),
          l.Pairwise (fun a b => b ≤ a) → (∀ a ∈ l, 1/5 ≤ a ∧ a ≤ t) →
          (∀ k (hk : k < F.length), t ≤ F[k].sum) →
          (∀ k m (hk : k < F.length) (hm : m < F.length), k < m → F[m].sum ≤ 4/5 →
              F[m].sum ≤ F[k].sum ∨ 3/5 < F[k].sum) →
          (F.map (fun b => κ t b.sum)).Perm (B.map (fun b => κ t b.sum)) →
          (l.foldl (fun bins a => BinPacking.Decreasing.placeAt bins
              (BinPacking.Decreasing.ffChoice bins a) a) F).length =
          (l.foldl (fun bins a => BinPacking.Decreasing.placeAt bins
              (BinPacking.Decreasing.bfChoice bins a) a) B).length := by
        intro l
        induction l with
        | nil =>
          intro F B t _ _ _ _ hp
          simpa using hp.length_eq
        | cons y l ih =>
          intro F B t hs hb hlow hP hperm0
          simp only [List.foldl_cons]
          rw [List.pairwise_cons] at hs
          have hy5 : 1/5 ≤ y := (hb y (by simp)).1
          have hyt : y ≤ t := (hb y (by simp)).2
          have hg : ∀ x, κ y x = (fun v => if v = 2 then 2 else if v = 3 then 3 else κ y v) (κ t x) := by
            intro x
            rcases hκval t x with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
            · rw [h1]; simp only [if_pos rfl]
              rcases hκval y x with ⟨e, _⟩ | ⟨_, e, _⟩ | ⟨_, e, _⟩
              · exact e
              · linarith
              · linarith
            · rw [h1]; simp only [if_neg (show (3:ℝ) ≠ 2 by norm_num), if_pos rfl]
              rcases hκval y x with ⟨_, e⟩ | ⟨e, _⟩ | ⟨_, _, e⟩
              · linarith
              · exact e
              · exact absurd ⟨h3, by linarith⟩ e
            · rw [h1]; simp only [if_neg (show x ≠ 2 by intro h; linarith),
                if_neg (show x ≠ 3 by intro h; linarith)]
          have hperm : (F.map (fun b => κ y b.sum)).Perm (B.map (fun b => κ y b.sum)) := by
            have e : ∀ X : List (List ℝ), X.map (fun b => κ y b.sum) =
                (X.map (fun b => κ t b.sum)).map
                  (fun v => if v = 2 then 2 else if v = 3 then 3 else κ y v) := by
              intro X; rw [List.map_map]; exact List.map_congr_left (fun b _ => hg b.sum)
            rw [e F, e B]; exact hperm0.map _
          set p := BinPacking.Decreasing.ffChoice F y with hpdef
          set q := BinPacking.Decreasing.bfChoice B y with hqdef
          have hp_le : p ≤ F.length := List.findIdx_le_length
          have hpfit : ∀ h : p < F.length, F[p].sum + y ≤ 1 := by
            intro h
            have := List.findIdx_getElem (p := fun B : List ℝ => decide (B.sum + y ≤ 1)) (xs := F) (w := h)
            simp only [decide_eq_true_eq] at this
            exact this
          have hpbefore : ∀ k (hk : k < F.length), k < p → 1 < F[k].sum + y := by
            intro k hk hkp
            have := List.not_of_lt_findIdx (p := fun B : List ℝ => decide (B.sum + y ≤ 1)) (xs := F) hkp
            simp only [decide_eq_false_iff_not, not_le] at this
            exact this
          have hqspec : ∀ h : q < B.length, B[q].sum + y ≤ 1 ∧
              ∀ k (hk : k < B.length), B[k].sum + y ≤ 1 → B[k].sum ≤ B[q].sum := by
            intro h
            have := List.findIdx_getElem (p := fun b : List ℝ => decide (b.sum + y ≤ 1 ∧
              ∀ B' ∈ B, B'.sum + y ≤ 1 → B'.sum ≤ b.sum)) (xs := B) (w := h)
            simp only [decide_eq_true_eq] at this
            exact ⟨this.1, fun k hk hf => this.2 _ (List.getElem_mem hk) hf⟩
          have hqex : ∀ k (hk : k < B.length), B[k].sum + y ≤ 1 → q < B.length := by
            intro k hk hf
            apply List.findIdx_lt_length_of_exists
            obtain ⟨b, hb, hbf, hbmax⟩ : ∃ b ∈ B, b.sum + y ≤ 1 ∧
                ∀ B' ∈ B, B'.sum + y ≤ 1 → B'.sum ≤ b.sum := by
              have hne : (B.filter (fun b => decide (b.sum + y ≤ 1))).toFinset.Nonempty :=
                ⟨B[k], by simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]; exact ⟨List.getElem_mem hk, hf⟩⟩
              obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image _ (fun b : List ℝ => b.sum) hne
              simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hb
              exact ⟨b, hb.1, hb.2, fun B' hB' hf' => hmax B' (by
                simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]; exact ⟨hB', hf'⟩)⟩
            exact ⟨b, hb, by simp only [decide_eq_true_eq]; exact ⟨hbf, hbmax⟩⟩
          by_cases hpl : p < F.length
          · have hFfit := hpfit hpl
            obtain ⟨k0, hk0, hk0fit, -, -⟩ := hcross y hy5 B F hperm.symm p hpl hFfit
            have hql : q < B.length := hqex k0 hk0 hk0fit
            obtain ⟨hBfit, hBmax⟩ := hqspec hql
            have hval : κ y F[p].sum = κ y B[q].sum ∧ κ y (F[p].sum + y) = κ y (B[q].sum + y) := by
              by_cases hc : 3/5 < F[p].sum
              · obtain ⟨k1, hk1, hk1fit, -, hk1b⟩ := hcross y hy5 B F hperm.symm p hpl hFfit
                have hq35 : 3/5 < B[q].sum := lt_of_lt_of_le (hk1b hc) (hBmax k1 hk1 hk1fit)
                have a1 : κ y F[p].sum = 3 := by
                  rw [hκ, if_neg (by linarith), if_pos ⟨hc, hFfit⟩]
                have a2 : κ y B[q].sum = 3 := by
                  rw [hκ, if_neg (by linarith), if_pos ⟨hq35, hBfit⟩]
                have a3 : κ y (F[p].sum + y) = 2 := by rw [hκ, if_pos (by linarith)]
                have a4 : κ y (B[q].sum + y) = 2 := by rw [hκ, if_pos (by linarith)]
                rw [a1, a2, a3, a4]; exact ⟨rfl, rfl⟩
              · push_neg at hc
                have hFmaxlike : ∀ k (hk : k < F.length), F[k].sum + y ≤ 1 → F[k].sum ≤ F[p].sum := by
                  intro k hk hkf
                  rcases lt_trichotomy k p with h | h | h
                  · linarith [hpbefore k hk h]
                  · subst h; exact le_refl _
                  · rcases hP p k hpl hk h (by linarith) with h' | h'
                    · exact h'
                    · linarith
                obtain ⟨k2, hk2, hk2fit, hk2a, hk2b⟩ := hcross y hy5 F B hperm q hql hBfit
                have hq35 : B[q].sum ≤ 3/5 := by
                  by_contra hcon
                  push_neg at hcon
                  have := hk2b hcon
                  have := hFmaxlike k2 hk2 hk2fit
                  linarith
                have h1 : B[q].sum ≤ F[p].sum := by
                  rw [← hk2a hq35]; exact hFmaxlike k2 hk2 hk2fit
                obtain ⟨k3, hk3, hk3fit, hk3a, -⟩ := hcross y hy5 B F hperm.symm p hpl hFfit
                have h2 : F[p].sum ≤ B[q].sum := by
                  rw [← hk3a hc]; exact hBmax k3 hk3 hk3fit
                have heq : B[q].sum = F[p].sum := le_antisymm h1 h2
                rw [heq]; exact ⟨rfl, rfl⟩
            rw [hpl_lt F p y hpl, hpl_lt B q y hql]
            apply ih _ _ y hs.2 (fun a ha => ⟨(hb a (by simp [ha])).1, hs.1 a ha⟩)
            · intro k hk
              have hk' : k < F.length := by simpa using hk
              rw [List.getElem_set]
              split_ifs with h
              · subst h
                simp only [List.sum_append, List.sum_singleton]
                linarith [hlow p hpl]
              · exact le_trans hyt (hlow k hk')
            · intro k m hk hm hkm h45
              have hk' : k < F.length := by simpa using hk
              have hm' : m < F.length := by simpa using hm
              simp only [List.getElem_set] at h45 ⊢
              by_cases hpm : p = m
              · have hpk : p ≠ k := by omega
                rw [if_pos hpm] at h45
                rw [if_pos hpm, if_neg hpk]
                simp only [List.sum_append, List.sum_singleton] at h45 ⊢
                have hkp : k < p := by omega
                have := hpbefore k hk' hkp
                have hlp := hlow p hpl
                by_cases h3 : 3/5 < F[k].sum
                · right; exact h3
                · left; push_neg at h3
                  simp only [hpm] at h45 hlp ⊢
                  linarith
              · rw [if_neg hpm] at h45
                rw [if_neg hpm]
                by_cases hpk : p = k
                · rw [if_pos hpk]
                  simp only [List.sum_append, List.sum_singleton]
                  have hpm2 : p < m := by omega
                  rcases hP p m hpl hm' hpm2 h45 with h' | h'
                  · left; simp only [hpk] at h' ⊢; linarith
                  · right; simp only [hpk] at h' ⊢; linarith
                · rw [if_neg hpk]; exact hP k m hk' hm' hkm h45
            · exact hstep (fun b => κ y b.sum) F B p q hpl hql y hperm hval.1
                (by simpa only [List.sum_append, List.sum_singleton] using hval.2)
          · have hnoF : ∀ k (hk : k < F.length), 1 < F[k].sum + y :=
              fun k hk => hpbefore k hk (by omega)
            have hql : ¬ q < B.length := by
              intro hql
              obtain ⟨k2, hk2, hk2fit, -, -⟩ := hcross y hy5 F B hperm q hql (hqspec hql).1
              linarith [hnoF k2 hk2]
            rw [hpl_ge F p y (not_lt.1 hpl), hpl_ge B q y (not_lt.1 hql)]
            apply ih _ _ y hs.2 (fun a ha => ⟨(hb a (by simp [ha])).1, hs.1 a ha⟩)
            · intro k hk
              rw [List.getElem_append]
              split_ifs with h
              · exact le_trans hyt (hlow k h)
              · simp
            · intro k m hk hm hkm h45
              simp only [List.length_append, List.length_singleton] at hk hm
              have hk' : k < F.length := by omega
              rw [List.getElem_append_left hk']
              by_cases hm' : m < F.length
              · rw [List.getElem_append_left hm'] at h45 ⊢
                exact hP k m hk' hm' hkm h45
              · have hmF : m = F.length := by omega
                subst hmF
                left
                simp
                exact le_trans hyt (hlow k hk')
            · simp only [List.map_append, List.map_cons, List.map_nil]
              exact hperm.append_right _
      have hsort : (BinPacking.Decreasing.sortDesc L).Pairwise (fun a b => b ≤ a) := by
        have := List.pairwise_mergeSort (le := fun a b : ℝ => decide (b ≤ a))
          (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; linarith)
          (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total b a) L
        unfold BinPacking.Decreasing.sortDesc
        exact this.imp (fun h => by simpa using h)
      have hmem : ∀ a ∈ BinPacking.Decreasing.sortDesc L, 1/5 ≤ a ∧ a ≤ 1 := by
        intro a ha
        have ha' : a ∈ L := (List.mergeSort_perm L _).subset ha
        exact ⟨h5 a ha', (hL a ha').2⟩
      have := key (BinPacking.Decreasing.sortDesc L) [] [] 1 hsort hmem
        (fun k hk => by simp at hk) (fun k m hk => by simp at hk) (by simp)
      unfold BinPacking.Decreasing.BFD BinPacking.Decreasing.FFD BinPacking.Decreasing.BF
        BinPacking.Decreasing.FF BinPacking.Decreasing.run
      exact this.symm
