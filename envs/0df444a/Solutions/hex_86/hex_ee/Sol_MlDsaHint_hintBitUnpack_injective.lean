-- Prove2me | solution 1 for MlDsaHint.hintBitUnpack_injective
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T03:12:27.108497+00:00
-- url     : https://prove2.me/submissions/daa81e36-cc1f-431c-b9a8-ebf92d31ec2c

import Mathlib
import Definitions.hex_ab.hex_57.Def_MlDsaHint

open MlDsaHint

private theorem readRow_spec (y : List (Fin 256)) (first stop : ℕ) :
    ∀ (n idx : ℕ) (l : List (Fin 256)), first ≤ idx → stop - idx = n →
      readRow y first idx stop = some l →
      l = (List.range' idx (stop - idx)).map (fun m => y.getD m 0) ∧
      (∀ a b, idx ≤ a → a < b → b < stop → y.getD a 0 < y.getD b 0) ∧
      (first < idx → idx < stop → y.getD (idx - 1) 0 < y.getD idx 0) := by
  intro n
  induction n with
  | zero =>
    intro idx l hf hn h
    rw [readRow] at h
    have hlt : ¬ idx < stop := by omega
    rw [if_neg hlt] at h
    have : l = [] := (Option.some.inj h).symm
    subst this
    refine ⟨?_, ?_, ?_⟩
    · rw [hn]; rfl
    · intro a b h1 h2 h3; omega
    · intro _ h2; omega
  | succ n ih =>
    intro idx l hf hn h
    have hlt : idx < stop := by omega
    rw [readRow, if_pos hlt] at h
    by_cases hc : first < idx ∧ y.getD (idx - 1) 0 ≥ y.getD idx 0
    · rw [if_pos hc] at h; exact absurd h (by simp)
    · rw [if_neg hc] at h
      cases hr : readRow y first (idx + 1) stop with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some l' =>
        rw [hr] at h
        have hl : y.getD idx 0 :: l' = l := Option.some.inj h
        subst hl
        obtain ⟨e1, e2, e3⟩ := ih (idx + 1) l' (by omega) (by omega) hr
        have hs : stop - idx = (stop - (idx + 1)) + 1 := by omega
        have hstep : ∀ (hh : idx + 1 < stop), y.getD idx 0 < y.getD (idx + 1) 0 := by
          intro hh
          have := e3 (by omega) hh
          simpa using this
        refine ⟨?_, ?_, ?_⟩
        · rw [hs, List.range'_succ, List.map_cons, e1]
        · intro a b h1 h2 h3
          by_cases ha : a = idx
          · rw [ha]
            by_cases hb' : b = idx + 1
            · rw [hb']; exact hstep (by omega)
            · exact lt_trans (hstep (by omega)) (e2 (idx + 1) b le_rfl (by omega) h3)
          · exact e2 a b (by omega) h2 h3
        · intro h1 _
          push Not at hc
          exact hc h1

private theorem ofNat_val (x : Fin 256) : Fin.ofNat 256 x.val = x := by
  apply Fin.ext
  simp [Fin.val_ofNat, Nat.mod_eq_of_lt x.isLt]

private theorem sort_toFinset_of_mono (l : List (Fin 256)) (idx stop : ℕ) (y : List (Fin 256))
    (hl : l = (List.range' idx (stop - idx)).map (fun m => y.getD m 0))
    (hm : ∀ a b, idx ≤ a → a < b → b < stop → y.getD a 0 < y.getD b 0) :
    l.toFinset.sort (· ≤ ·) = l := by
  have hp : l.Pairwise (· < ·) := by
    rw [hl, List.pairwise_map]
    refine (List.pairwise_lt_range' (s := idx) (n := stop - idx)).imp_of_mem ?_
    intro a b ha hb hab
    rw [List.mem_range'_1] at ha hb
    exact hm a b ha.1 hab (by omega)
  have hnd : l.Nodup := hp.imp (fun h => ne_of_lt h)
  exact (List.toFinset_sort (· ≤ ·) hnd).2 (hp.imp (fun h => le_of_lt h))

private theorem unpackRows_spec (y : List (Fin 256)) (ω : ℕ) :
    ∀ (k i idx : ℕ) (rows : List (Finset (Fin 256))) (e : ℕ), idx ≤ ω →
      unpackRows y ω k i idx = some (rows, e) →
      rows.length = k ∧ idx ≤ e ∧ e ≤ ω ∧
      packRows rows idx = ((List.range' idx (e - idx)).map (fun m => y.getD m 0),
        (List.range' i k).map (fun j => y.getD (ω + j) 0)) := by
  intro k
  induction k with
  | zero =>
    intro i idx rows e hidx h
    rw [unpackRows] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
    subst h1; subst h2
    simp [packRows, hidx]
  | succ k ih =>
    intro i idx rows e hidx h
    rw [unpackRows] at h
    try simp only at h
    by_cases hc : (y.getD (ω + i) 0).val < idx ∨ ω < (y.getD (ω + i) 0).val
    · rw [if_pos hc] at h; exact absurd h (by simp)
    · rw [if_neg hc] at h
      push Not at hc
      cases hr : readRow y idx idx (y.getD (ω + i) 0).val with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some l =>
        rw [hr] at h
        try simp only at h
        cases hu : unpackRows y ω k (i + 1) (y.getD (ω + i) 0).val with
        | none => rw [hu] at h; exact absurd h (by simp)
        | some p =>
          rw [hu] at h
          obtain ⟨rows', e'⟩ := p
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hrows, he⟩ := h
          subst hrows; subst he
          obtain ⟨r1, r2, r3, r4⟩ := ih (i + 1) _ rows' e' hc.2 hu
          obtain ⟨l1, l2, -⟩ := readRow_spec y idx (y.getD (ω + i) 0).val _ idx l le_rfl rfl hr
          have hsort := sort_toFinset_of_mono l idx _ y l1 l2
          have hlen : l.length = (y.getD (ω + i) 0).val - idx := by rw [l1]; simp
          refine ⟨by simp [r1], by omega, r3, ?_⟩
          rw [packRows, hsort, hlen, Nat.add_sub_cancel' hc.1, r4]
          simp only
          refine Prod.ext ?_ ?_
          · simp only
            have happ : List.range' idx ((y.getD (ω + i) 0).val - idx) ++
                List.range' (y.getD (ω + i) 0).val (e' - (y.getD (ω + i) 0).val) =
                List.range' idx (e' - idx) := by
              have h := List.range'_append (s := idx) (m := (y.getD (ω + i) 0).val - idx)
                (n := e' - (y.getD (ω + i) 0).val) (step := 1)
              rw [show idx + 1 * ((y.getD (ω + i) 0).val - idx) = (y.getD (ω + i) 0).val by omega,
                show (y.getD (ω + i) 0).val - idx + (e' - (y.getD (ω + i) 0).val) = e' - idx by omega] at h
              exact h
            rw [l1, ← List.map_append, happ]
          · simp only
            rw [List.range'_succ, List.map_cons]
            congr 1
            have := ofNat_val (y.getD (ω + i) 0)
            exact this

private theorem packRows_fst_length (h : List (Finset (Fin 256))) (n : ℕ) :
    (packRows h n).1.length = (h.map Finset.card).sum := by
  induction h generalizing n with
  | nil => simp [packRows]
  | cons s t ih => simp [packRows, ih, Finset.length_sort]

private theorem strict_aux (ω k : ℕ) (hω : ω < 256) (y : List (Fin 256)) (hy : y.length = ω + k)
    (h : List (Finset (Fin 256))) (hu : hintBitUnpack ω k y = some h) :
    h.length = k ∧ (h.map Finset.card).sum ≤ ω ∧ hintBitPack ω h = y := by
  unfold hintBitUnpack at hu
  cases hr : unpackRows y ω k 0 0 with
  | none => rw [hr] at hu; exact absurd hu (by simp)
  | some p =>
    obtain ⟨rows, e⟩ := p
    rw [hr] at hu
    simp only at hu
    by_cases hz : (List.range' e (ω - e)).all (fun n => decide (y.getD n 0 = 0)) = true
    · rw [if_pos hz] at hu
      have hrows : rows = h := Option.some.inj hu
      subst hrows
      obtain ⟨r1, r2, r3, r4⟩ := unpackRows_spec y ω k 0 0 rows e (Nat.zero_le _) hr
      have hz' : ∀ n, e ≤ n → n < ω → y.getD n 0 = 0 := by
        intro n h1 h2
        rw [List.all_eq_true] at hz
        have := hz n (by rw [List.mem_range'_1]; omega)
        simpa using this
      have hsum : (rows.map Finset.card).sum = e := by
        have := packRows_fst_length rows 0
        rw [r4] at this
        simp at this
        omega
      refine ⟨r1, by omega, ?_⟩
      unfold hintBitPack
      rw [r4]
      simp only [List.length_map, List.length_range', Nat.sub_zero]
      apply List.ext_getElem
      · simp [List.length_append, List.length_replicate, hy]; omega
      · intro n h1 h2
        by_cases hn1 : n < e
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
          simp [List.getElem_range']
          rw [List.getElem?_eq_getElem h2]; rfl
        · by_cases hn2 : n < ω
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
            simp
            have := hz' n (by omega) hn2
            rw [List.getD_eq_getElem _ _ h2] at this
            exact this.symm
          · rw [List.getElem_append_right (by simp; omega)]
            simp [List.getElem_range']
            have e1 : ω + (n - (e + (ω - e))) = n := by omega
            rw [e1, List.getElem?_eq_getElem h2]; rfl
    · rw [if_neg hz] at hu; exact absurd hu (by simp)

theorem solution (ω k : ℕ) (hω : ω < 256) (y₁ y₂ : List (Fin 256))
    (h₁ : y₁.length = ω + k) (h₂ : y₂.length = ω + k) (h : List (Finset (Fin 256)))
    (hu₁ : hintBitUnpack ω k y₁ = some h) (hu₂ : hintBitUnpack ω k y₂ = some h) : y₁ = y₂ := by
  have a := (strict_aux ω k hω y₁ h₁ h hu₁).2.2
  have b := (strict_aux ω k hω y₂ h₂ h hu₂).2.2
  rw [← a, ← b]
