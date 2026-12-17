-- Prove2me | solution 1 for SparseTCount.proposition_3_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:29:09.274076+00:00
-- url     : https://prove2.me/submissions/4be3b1ed-a41c-42bf-8371-ab92d8746523

import Mathlib
import Definitions.hex_eb.hex_82.Def_SparseTCount_MultilevelHash

open SparseTCount
open QAlgorithms
open SparseTCount.HashLevels

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide

private lemma hash_hash {n m L : ℕ} (H : HashLevels n L) (i : Fin L) (st : RegState n m L H.dim) :
    H.hashStep i (H.hashStep i st) = st := by
  cases st with
  | mk I O T A C Hh =>
    simp only [hashStep, Function.update_self, Function.update_idem]
    congr 1
    apply Function.update_eq_self_iff.mpr
    funext k
    simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]

private lemma flag_flag {n m L : ℕ} (H : HashLevels n L) (i : Fin L) (st : RegState n m L H.dim) :
    H.flagStep i (H.flagStep i st) = st := by
  cases st with
  | mk I O T A C Hh =>
    have hne : Fin.castSucc i ≠ i.succ := Fin.castSucc_lt_succ.ne
    simp only [flagStep, Function.update_self, Function.update_idem, Function.update_of_ne hne]
    congr 1
    apply Function.update_eq_self_iff.mpr
    cases A i.succ <;> cases A (Fin.castSucc i) <;> cases C i <;> rfl

private lemma qrom_qrom {n m L : ℕ} (H : HashLevels n L) (S : Finset (Qubits n)) (d : DataVec n m)
    (i : Fin L) (st : RegState n m L H.dim) :
    H.qromStep S d i (H.qromStep S d i st) = st := by
  cases st with
  | mk I O T A C Hh =>
    simp only [qromStep, Function.update_self, Function.update_idem, Bool.xor_assoc,
      Bool.xor_self, Bool.xor_false, Function.update_eq_self]

private lemma levelRev_level {n m L : ℕ} (H : HashLevels n L) (S : Finset (Qubits n))
    (d : DataVec n m) (i : Fin L) (st : RegState n m L H.dim) :
    H.levelRev S d i (H.level S d i st) = st := by
  simp only [level, levelRev, hash_hash, flag_flag, qrom_qrom]

private lemma level_setO {n m L : ℕ} (H : HashLevels n L) (S : Finset (Qubits n))
    (d : DataVec n m) (i : Fin L) (st : RegState n m L H.dim) (v : Qubits m) :
    H.level S d i { st with O := v } = { H.level S d i st with O := v } := by
  cases st; rfl

private lemma levelRev_setO {n m L : ℕ} (H : HashLevels n L) (S : Finset (Qubits n))
    (d : DataVec n m) (i : Fin L) (st : RegState n m L H.dim) (v : Qubits m) :
    H.levelRev S d i { st with O := v } = { H.levelRev S d i st with O := v } := by
  cases st; rfl

private lemma foldl_levelRev_setO {n m L : ℕ} (H : HashLevels n L) (S : Finset (Qubits n))
    (d : DataVec n m) (l : List (Fin L)) (st : RegState n m L H.dim) (v : Qubits m) :
    l.foldl (fun s i => H.levelRev S d i s) { st with O := v } =
      { l.foldl (fun s i => H.levelRev S d i s) st with O := v } := by
  induction l generalizing st with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [levelRev_setO, ih]

private lemma foldl_rev_cancel {n m L : ℕ} (H : HashLevels n L) (S : Finset (Qubits n))
    (d : DataVec n m) (l : List (Fin L)) (st : RegState n m L H.dim) :
    l.reverse.foldl (fun s i => H.levelRev S d i s) (l.foldl (fun s i => H.level S d i s) st) = st := by
  induction l generalizing st with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, ih, List.foldl_nil,
      levelRev_level]

/-- The state after the forward pass of Algorithm 3.2 (levels `0, …, L-1`). -/
private noncomputable def fwdOf {n m L : ℕ} (H : HashLevels n L) (S : Finset (Qubits n))
    (d : DataVec n m) (st : RegState n m L H.dim) : RegState n m L H.dim :=
  (List.finRange L).foldl (fun s i => H.level S d i s) st

/-- Algorithm 3.2 changes only the output register, which receives `O ⊕ T` of the forward pass. -/
private lemma alg32_eq {n m L : ℕ} (H : HashLevels n L) (S : Finset (Qubits n))
    (d : DataVec n m) (st : RegState n m L H.dim) :
    H.alg32 S d st =
      { st with O := (fun k => xor ((fwdOf H S d st).O k) ((fwdOf H S d st).T k)) } := by
  unfold alg32
  simp only
  have hc : ∀ fwd : RegState n m L H.dim,
      H.copyStep fwd = { fwd with O := (fun k => xor (fwd.O k) (fwd.T k)) } := fun fwd => rfl
  rw [hc, foldl_levelRev_setO, foldl_rev_cancel]
  rfl

private lemma level_fields {n m L : ℕ} (H : HashLevels n L) (S : Finset (Qubits n))
    (d : DataVec n m) (i : Fin L) (st : RegState n m L H.dim) (hH : st.H i = 0) :
    (H.level S d i st).I = st.I ∧ (H.level S d i st).O = st.O ∧ (H.level S d i st).H = st.H ∧
    (H.level S d i st).A = Function.update st.A i.succ (xor (st.A i.succ) (xor (st.A i.castSucc)
      (xor (st.C i) (st.A i.castSucc && (H.table S d i (linHash (H.mat i) st.I)).1)))) ∧
    (H.level S d i st).C = Function.update st.C i
      (xor (st.C i) (st.A i.castSucc && (H.table S d i (linHash (H.mat i) st.I)).1)) ∧
    (H.level S d i st).T = fun k => xor (st.T k)
      (st.A i.castSucc && (H.table S d i (linHash (H.mat i) st.I)).2 k) := by
  have hne : Fin.castSucc i ≠ i.succ := Fin.castSucc_lt_succ.ne
  cases st with
  | mk I O T A C Hh =>
    simp only at hH
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simp only [level, hashStep, flagStep, qromStep, Function.update_self, Function.update_idem]
      apply Function.update_eq_self_iff.mpr
      funext k
      simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
    · simp only [level, hashStep, flagStep, qromStep, Function.update_self, hH, zero_add]
    · simp only [level, hashStep, flagStep, qromStep, Function.update_self, hH, zero_add]
    · simp only [level, hashStep, flagStep, qromStep, Function.update_self, hH, zero_add]

section Forward

variable {n m L : ℕ} (H : HashLevels n L) (S : Finset (Qubits n)) (d : DataVec n m) (x : Qubits n)

/-- The singleton flag `c_j` of the level-`j` table at the bucket of `x`. -/
noncomputable def p33c (j : ℕ) : Bool :=
  if h : j < L then (H.table S d ⟨j, h⟩ (linHash (H.mat ⟨j, h⟩) x)).1 else false

/-- The data `d_j` of the level-`j` table at the bucket of `x`. -/
noncomputable def p33e (j : ℕ) : Qubits m :=
  if h : j < L then (H.table S d ⟨j, h⟩ (linHash (H.mat ⟨j, h⟩) x)).2 else zeros m

/-- The active flag `A_j` after the forward pass. -/
noncomputable def p33act : ℕ → Bool
  | 0 => true
  | j + 1 => p33act j && !(p33c H S d x j)

/-- The temporary register `T` after `j` levels. -/
noncomputable def p33tv : ℕ → Qubits m
  | 0 => zeros m
  | j + 1 => fun k => xor (p33tv j k) (p33act H S d x j && p33e H S d x j k)

/-- The register contents after `k` forward levels. -/
private def FInv (k : ℕ) (st : RegState n m L H.dim) : Prop :=
  st.I = x ∧ st.O = zeros m ∧ st.H = (fun _ _ => 0) ∧
  (∀ j : Fin (L + 1), st.A j = if j.val ≤ k then p33act H S d x j.val else false) ∧
  (∀ j : Fin L, st.C j = if j.val < k then (p33act H S d x j.val && p33c H S d x j.val) else false) ∧
  st.T = p33tv H S d x k

private lemma finv_zero : FInv H S d x 0 (H.initState (m := m) x) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl⟩
  · intro j
    simp only [initState, Nat.le_zero, Fin.val_eq_zero_iff]
    split_ifs with h
    · subst h; simp [p33act]
    · simp [h]
  · intro j
    simp [initState]

private lemma finv_succ (k : ℕ) (hk : k < L) (st : RegState n m L H.dim) (h : FInv H S d x k st) :
    FInv H S d x (k + 1) (H.level S d ⟨k, hk⟩ st) := by
  obtain ⟨hI, hO, hH, hA, hC, hT⟩ := h
  have hH0 : st.H ⟨k, hk⟩ = 0 := by rw [hH]; rfl
  obtain ⟨fI, fO, fH, fA, fC, fT⟩ := level_fields H S d ⟨k, hk⟩ st hH0
  have hAs : st.A (Fin.succ ⟨k, hk⟩) = false := by
    rw [hA]; simp
  have hAc : st.A (Fin.castSucc ⟨k, hk⟩) = p33act H S d x k := by
    rw [hA]; simp
  have hCk : st.C ⟨k, hk⟩ = false := by
    rw [hC]; simp
  have hc : (H.table S d ⟨k, hk⟩ (linHash (H.mat ⟨k, hk⟩) st.I)).1 = p33c H S d x k := by
    rw [hI]; simp [p33c, hk]
  have he : (H.table S d ⟨k, hk⟩ (linHash (H.mat ⟨k, hk⟩) st.I)).2 = p33e H S d x k := by
    rw [hI]; simp [p33e, hk]
  refine ⟨by rw [fI, hI], by rw [fO, hO], by rw [fH, hH], ?_, ?_, ?_⟩
  · intro j
    rw [fA, hAs, hAc, hCk, hc]
    by_cases hj : j = Fin.succ ⟨k, hk⟩
    · subst hj
      simp only [Function.update_self, Fin.val_succ, le_refl, if_true, p33act]
      cases p33act H S d x k <;> cases p33c H S d x k <;> rfl
    · rw [Function.update_of_ne hj, hA]
      have : j.val ≠ k + 1 := fun h' => hj (Fin.ext (by simp [h']))
      by_cases hjk : j.val ≤ k
      · simp [hjk, show j.val ≤ k + 1 by omega]
      · simp [hjk, show ¬ j.val ≤ k + 1 by omega]
  · intro j
    rw [fC, hAc, hCk, hc]
    by_cases hj : j = ⟨k, hk⟩
    · subst hj
      simp
    · rw [Function.update_of_ne hj, hC]
      have : j.val ≠ k := fun h' => hj (Fin.ext h')
      by_cases hjk : j.val < k
      · simp [hjk, show j.val < k + 1 by omega]
      · simp [hjk, show ¬ j.val < k + 1 by omega]
  · rw [fT, hT, hAc, he]
    rfl

private lemma finv_take (k : ℕ) (hk : k ≤ L) :
    FInv H S d x k (((List.finRange L).take k).foldl (fun s i => H.level S d i s)
      (H.initState (m := m) x)) := by
  induction k with
  | zero => simpa using finv_zero H S d x
  | succ k ih =>
    have hkL : k < L := by omega
    have htake : (List.finRange L).take (k + 1) = (List.finRange L).take k ++ [⟨k, hkL⟩] := by
      rw [List.take_add_one]
      congr 1
      rw [List.getElem?_eq_getElem (by simpa using hkL), List.getElem_finRange]
      rfl
    rw [htake, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact finv_succ H S d x k hkL _ (ih (by omega))

private lemma finv_fwd : FInv H S d x L (fwdOf H S d (H.initState (m := m) x)) := by
  have := finv_take H S d x L le_rfl
  rwa [List.take_of_length_le (by simp)] at this

end Forward

section Tables

variable {n m L : ℕ} (H : HashLevels n L) (S : Finset (Qubits n)) (d : DataVec n m)

private lemma table_fst_false (i : Fin L) (u : Fin (H.dim i) → ZMod 2)
    (h : (H.table S d i u).1 = false) : (H.table S d i u).2 = zeros m := by
  unfold table at h ⊢
  simp only at h ⊢
  split_ifs at h ⊢ with hc
  all_goals first | rfl | simp at h

private lemma table_fst_true (i : Fin L) (u : Fin (H.dim i) → ZMod 2)
    (h : (H.table S d i u).1 = true) :
    ∃ y ∈ H.lev S i, linHash (H.mat i) y = u ∧ (H.table S d i u).2 = d y ∧
      ∀ z ∈ H.lev S i, linHash (H.mat i) z = u → z = y := by
  unfold table at h ⊢
  simp only at h ⊢
  split_ifs at h ⊢ with hc
  · have hyB := Classical.choose_spec (Finset.card_eq_one.mp hc)
    set y := Classical.choose (Finset.card_eq_one.mp hc)
    have hmem : y ∈ (H.lev S i).filter (fun z => linHash (H.mat i) z = u) := by
      rw [hyB]; simp
    refine ⟨y, (Finset.mem_filter.1 hmem).1, (Finset.mem_filter.1 hmem).2, rfl, ?_⟩
    intro z hz hzu
    have hz' : z ∈ (H.lev S i).filter (fun z => linHash (H.mat i) z = u) :=
      Finset.mem_filter.2 ⟨hz, hzu⟩
    rw [hyB] at hz'
    simpa using hz'

private lemma table_fst_true_of (i : Fin L) (u : Fin (H.dim i) → ZMod 2) (y : Qubits n)
    (hy : y ∈ H.lev S i) (hyu : linHash (H.mat i) y = u)
    (huniq : ∀ z ∈ H.lev S i, linHash (H.mat i) z = u → z = y) :
    (H.table S d i u).1 = true := by
  unfold table
  simp only
  rw [dif_pos]
  apply Finset.card_eq_one.2 ⟨y, ?_⟩
  ext z
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, hzu⟩; exact huniq z hz hzu
  · rintro rfl; exact ⟨hy, hyu⟩

private lemma mem_nonSingleton' {X β : Type} {T : Finset X} {h : X → β} {x : X} :
    x ∈ nonSingleton T h ↔ x ∈ T ∧ ∃ y ∈ T, y ≠ x ∧ h y = h x := by
  simp only [nonSingleton, Finset.mem_filter]

private lemma lev_subset : ∀ j : ℕ, H.lev S j ⊆ S
  | 0 => Finset.Subset.refl _
  | j + 1 => by
    show (if h : j < L then nonSingleton (H.lev S j) (linHash (H.mat ⟨j, h⟩)) else ∅) ⊆ S
    split_ifs with h
    · intro y hy
      exact lev_subset j (mem_nonSingleton'.1 hy).1
    · exact Finset.empty_subset _

private lemma mem_lev_succ (x : Qubits n) (j : ℕ) (hj : j < L) (hx : x ∈ H.lev S j)
    (hc : (H.table S d ⟨j, hj⟩ (linHash (H.mat ⟨j, hj⟩) x)).1 = false) :
    x ∈ H.lev S (j + 1) := by
  have hex : ∃ y ∈ H.lev S j, y ≠ x ∧ linHash (H.mat ⟨j, hj⟩) y = linHash (H.mat ⟨j, hj⟩) x := by
    by_contra hne
    push Not at hne
    have := table_fst_true_of H S d ⟨j, hj⟩ (linHash (H.mat ⟨j, hj⟩) x) x hx rfl
      (fun z hz hzu => by
        by_contra hzx
        exact (hne z hz hzx) hzu)
    rw [this] at hc
    exact Bool.noConfusion hc
  show x ∈ (if h : j < L then nonSingleton (H.lev S j) (linHash (H.mat ⟨j, h⟩)) else ∅)
  rw [dif_pos hj]
  exact mem_nonSingleton'.2 ⟨hx, hex⟩

end Tables

section Char

variable {n m L : ℕ} (H : HashLevels n L) (S : Finset (Qubits n)) (d : DataVec n m) (x : Qubits n)

private lemma p33e_of_c_false (k : ℕ) (h : p33c H S d x k = false) : p33e H S d x k = zeros m := by
  unfold p33c at h
  unfold p33e
  split_ifs with hk
  · rw [dif_pos hk] at h
    exact table_fst_false H S d _ _ h
  · rfl

private lemma tv_char (k : ℕ) :
    (p33act H S d x k = true ∧ p33tv H S d x k = zeros m ∧ ∀ j < k, p33c H S d x j = false) ∨
    (p33act H S d x k = false ∧ ∃ j < k, p33c H S d x j = true ∧
      (∀ j' < j, p33c H S d x j' = false) ∧ p33tv H S d x k = p33e H S d x j) := by
  induction k with
  | zero => exact Or.inl ⟨rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    rcases ih with ⟨hA, hT, hc⟩ | ⟨hA, j, hjk, hcj, hpre, hT⟩
    · cases hck : p33c H S d x k
      · left
        refine ⟨?_, ?_, ?_⟩
        · simp only [p33act, hA, hck, Bool.not_false, Bool.and_self]
        · have he := p33e_of_c_false H S d x k hck
          funext i
          simp only [p33tv, hA, hT, he, zeros, Bool.true_and, Bool.xor_false]
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
          · exact hc j h
          · rw [h]; exact hck
      · right
        refine ⟨?_, k, Nat.lt_succ_self k, hck, hc, ?_⟩
        · simp only [p33act, hA, hck, Bool.not_true, Bool.and_false]
        · funext i
          simp only [p33tv, hA, hT, zeros, Bool.true_and, Bool.false_xor]
    · right
      refine ⟨?_, j, Nat.lt_succ_of_lt hjk, hcj, hpre, ?_⟩
      · simp only [p33act, hA, Bool.false_and]
      · funext i
        simp only [p33tv, hA, hT, Bool.false_and, Bool.xor_false]

/-- An element of `S` stays unresolved through every level whose singleton flag is off. -/
private lemma mem_lev_of_c_false (hxS : x ∈ S) (j : ℕ) (hjL : j ≤ L)
    (hc : ∀ j' < j, p33c H S d x j' = false) : x ∈ H.lev S j := by
  induction j with
  | zero => exact hxS
  | succ j ih =>
    have hjL' : j < L := by omega
    have hx := ih (by omega) (fun j' hj' => hc j' (by omega))
    have hcj := hc j (Nat.lt_succ_self j)
    unfold p33c at hcj
    rw [dif_pos hjL'] at hcj
    exact mem_lev_succ H S d x j hjL' hx hcj

end Char

theorem solution {n m : ℕ} (S : Finset (Qubits n)) (d : DataVec n m) (hS : supp d = S)
    {L : ℕ} (H : HashLevels n L) (hL : H.lev S L = ∅) (x : Qubits n) :
    ∃ v : Qubits m,
      H.alg32 S d (H.initState (m := m) x) = { H.initState (m := m) x with O := v } ∧
      (x ∈ S → v = d x) ∧ (x ∉ S → v = zeros m ∨ ∃ y ∈ S, v = d y) := by
  obtain ⟨_, hO, _, _, _, hT⟩ := finv_fwd H S d x
  refine ⟨p33tv H S d x L, ?_, ?_, ?_⟩
  · rw [alg32_eq, hO, hT]
    congr 1
    funext k
    simp [zeros]
  · intro hxS
    rcases tv_char H S d x L with ⟨_, _, hc⟩ | ⟨_, j, hjL, hcj, hpre, hTj⟩
    · exfalso
      have hmem := mem_lev_of_c_false H S d x hxS L le_rfl hc
      rw [hL] at hmem
      exact Finset.notMem_empty x hmem
    · have hxj := mem_lev_of_c_false H S d x hxS j hjL.le hpre
      unfold p33c at hcj
      rw [dif_pos hjL] at hcj
      obtain ⟨y, _, _, hey, huniq⟩ := table_fst_true H S d ⟨j, hjL⟩ _ hcj
      have hxy : x = y := huniq x hxj rfl
      rw [hTj]
      unfold p33e
      rw [dif_pos hjL, hey, hxy]
  · intro _
    rcases tv_char H S d x L with ⟨_, hT0, _⟩ | ⟨_, j, hjL, hcj, _, hTj⟩
    · exact Or.inl hT0
    · right
      unfold p33c at hcj
      rw [dif_pos hjL] at hcj
      obtain ⟨y, hy, _, hey, _⟩ := table_fst_true H S d ⟨j, hjL⟩ _ hcj
      refine ⟨y, lev_subset H S j hy, ?_⟩
      rw [hTj]
      unfold p33e
      rw [dif_pos hjL, hey]
