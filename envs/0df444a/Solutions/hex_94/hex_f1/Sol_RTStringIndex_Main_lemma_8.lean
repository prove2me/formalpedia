-- Prove2me | solution 1 for RTStringIndex.Main.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:28:54.684738+00:00
-- url     : https://prove2.me/submissions/c7cb9880-4318-4880-9041-87d4c92401d7

import Mathlib
import Definitions.hex_54.hex_6d.Def_RTStringIndex_Main_SuffixTree

set_option autoImplicit false

open RTStringIndex.Main

theorem l8_lcp_tail {α : Type} [DecidableEq α] (x y : List α) (i : ℕ)
    (h : i + 1 ≤ lcpLen x y) : i ≤ lcpLen x.tail y.tail := by
  cases x with
  | nil => simp [lcpLen, lcpStr] at h
  | cons a x =>
    cases y with
    | nil => simp [lcpLen, lcpStr] at h
    | cons b y =>
      unfold lcpLen lcpStr at h
      split_ifs at h with hab
      · simp at h; simpa [lcpLen] using h
      · simp at h

theorem l8_lcp_drop {α : Type} [DecidableEq α] (m : ℕ) : ∀ (x y : List α) (i : ℕ),
    m + i ≤ lcpLen x y → i ≤ lcpLen (x.drop m) (y.drop m) := by
  induction m with
  | zero => intro x y i h; simpa using h
  | succ m ih =>
    intro x y i h
    have := ih x y (i + 1) (by omega)
    have := l8_lcp_tail _ _ _ this
    simpa [List.tail_drop] using this

theorem l8_lcp_len {α : Type} [DecidableEq α] : ∀ (x y : List α), lcpLen x y ≤ y.length := by
  intro x
  induction x with
  | nil => intro y; simp [lcpLen, lcpStr]
  | cons a x ih =>
    intro y
    cases y with
    | nil => simp [lcpLen, lcpStr]
    | cons b y =>
      unfold lcpLen lcpStr
      split_ifs
      · simp; have := ih y; simp [lcpLen] at this; omega
      · simp

theorem l8_closed_drop {α : Type} (Y : Finset (List α))
    (hY : ∀ y ∈ Y, 2 ≤ y.length → y.tail ∈ Y) (m : ℕ) :
    ∀ y ∈ Y, m + 1 ≤ y.length → y.drop m ∈ Y := by
  induction m with
  | zero => intro y hy _; simpa using hy
  | succ m ih =>
    intro y hy hl
    have h1 := ih y hy (by omega)
    have h2 := hY _ h1 (by simp; omega)
    simpa [List.tail_drop] using h2

theorem l8_generic {α : Type} [DecidableEq α] (Y : Finset (List α))
    (hY : ∀ y ∈ Y, 2 ≤ y.length → y.tail ∈ Y) (Z Z' : List α) (m i : ℕ) (hi : 1 ≤ i)
    (hZ : Z.drop m = Z') (h : lcpSet Z' Y < i) : lcpSet Z Y < m + i := by
  by_contra hc
  push_neg at hc
  unfold lcpSet at hc
  rw [Finset.le_sup_iff (by simp; omega)] at hc
  obtain ⟨y, hy, hle⟩ := hc
  have hlen := l8_lcp_len Z y
  have hyd := l8_closed_drop Y hY m y hy (by omega)
  have := l8_lcp_drop m Z y i hle
  rw [hZ] at this
  have : lcpLen Z' (y.drop m) ≤ lcpSet Z' Y := Finset.le_sup (f := lcpLen Z') hyd
  omega

theorem l8_suf_closed (T : List ℕ) :
    ∀ y ∈ suffixes T, 2 ≤ y.length → y.tail ∈ suffixes T := by
  intro y hy hl
  simp only [suffixes, Finset.mem_image, Finset.mem_range] at hy ⊢
  obtain ⟨k, hk, rfl⟩ := hy
  refine ⟨k + 1, ?_, ?_⟩
  · simp at hl; omega
  · simp [List.tail_drop]

theorem l8_chr_cons (a : ℕ) (L : List ℕ) :
    (a :: L).map (fun a => (a : Chr)) = (a : Chr) :: L.map (fun a => (a : Chr)) := by
  simp

theorem l8_sufSet_tail (T : List ℕ) :
    ∀ z ∈ sufSet T, 2 ≤ z.length → z.tail ∈ sufSet T := by
  intro z hz hl
  simp only [sufSet, Finset.mem_image, Finset.mem_range] at hz ⊢
  obtain ⟨k, hk, rfl⟩ := hz
  simp [term] at hl
  refine ⟨k + 1, by omega, ?_⟩
  have : T.drop k = T[k]'(by omega) :: T.drop (k+1) := by
    rw [List.drop_eq_getElem_cons]
  simp only [term]
  rw [this, l8_chr_cons]
  rfl

theorem l8_prefix_tail {α : Type} (w z : List α) (h : w <+: z) : w.tail <+: z.tail := by
  obtain ⟨t, rfl⟩ := h
  cases w with
  | nil => simp
  | cons a w => simp

theorem l8_loc_tail (T : List ℕ) (w : List Chr) (hw : IsLoc (sufSet T) w)
    (hl : 2 ≤ w.length) : IsLoc (sufSet T) w.tail := by
  obtain ⟨z, hz, hwz⟩ := hw
  refine ⟨z.tail, l8_sufSet_tail T z hz ?_, l8_prefix_tail _ _ hwz⟩
  have := hwz.length_le; omega

theorem l8_heavy_closed (T : List ℕ) (τ : ℝ) :
    ∀ y ∈ heavyLabels (sufSet T) τ, 2 ≤ y.length → y.tail ∈ heavyLabels (sufSet T) τ := by
  intro y hy hl
  simp only [heavyLabels, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset,
    List.mem_inits] at hy ⊢
  obtain ⟨⟨z, hz, hyz⟩, hnode, hw⟩ := hy
  have hloc : IsLoc (sufSet T) y.tail := l8_loc_tail T y ⟨z, hz, hyz⟩ hl
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨z', hz', h'⟩ := hloc; exact ⟨z', hz', h'⟩
  · refine ⟨hloc, ?_⟩
    rcases hnode.2 with h0 | hS | ⟨a, b, hab, ha, hb⟩
    · subst h0; simp at hl
    · right; left; exact l8_sufSet_tail T y hS hl
    · right; right
      obtain ⟨c, y', rfl⟩ : ∃ c y', y = c :: y' := by
        cases y with
        | nil => simp at hl
        | cons c y' => exact ⟨c, y', rfl⟩
      refine ⟨a, b, hab, ?_, ?_⟩
      · have := l8_loc_tail T _ ha (by simp at hl ⊢; try omega); simpa using this
      · have := l8_loc_tail T _ hb (by simp at hl ⊢; try omega); simpa using this
  · refine le_trans hw ?_
    have : weight (sufSet T) y ≤ weight (sufSet T) y.tail := by
      unfold weight
      apply Finset.card_le_card_of_injOn (fun z => z.tail)
      · intro z hz
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hz ⊢
        refine ⟨l8_sufSet_tail T z hz.1 ?_, l8_prefix_tail _ _ hz.2⟩
        have := hz.2.length_le; omega
      · intro z1 hz1 z2 hz2 heq
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hz1 hz2
        obtain ⟨t1, rfl⟩ := hz1.2
        obtain ⟨t2, rfl⟩ := hz2.2
        cases y with
        | nil => simp at hl
        | cons c y' => simp at heq; simp [heq]
    exact_mod_cast this

theorem l8_Sk_drop (A X : List ℕ) (i j : ℕ) (hij : i ≤ j) (hjd : j ≤ A.length) :
    (Sk A X j).drop (j - i) = Sk A X i := by
  unfold Sk
  rw [List.drop_append_of_le_length (by simp; omega)]
  rw [List.drop_drop]
  congr 2
  omega

theorem l8_Sk_drop_chr (A X : List ℕ) (i j : ℕ) (hij : i ≤ j) (hjd : j ≤ A.length) :
    ((Sk A X j).map (fun a => (a : Chr))).drop (j - i) = (Sk A X i).map (fun a => (a : Chr)) := by
  rw [← l8_Sk_drop A X i j hij hjd]
  generalize Sk A X j = L
  generalize j - i = m
  induction L generalizing m with
  | nil => simp
  | cons a L ih =>
    cases m with
    | zero => simp
    | succ m => rw [l8_chr_cons]; simp only [List.drop_succ_cons]; exact ih m

theorem solution (T X A : List ℕ) (τ : ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j)
    (hjd : j ≤ A.length) :
    (lcpSet ((Sk A X i).map (fun a => (a : Chr))) (heavyLabels (sufSet T) τ) < i →
      lcpSet ((Sk A X j).map (fun a => (a : Chr))) (heavyLabels (sufSet T) τ) < j) ∧
    (lcpSet (Sk A X i) (suffixes T) < i → lcpSet (Sk A X j) (suffixes T) < j) := by
  constructor
  · intro h
    have := l8_generic _ (l8_heavy_closed T τ) ((Sk A X j).map (fun a => (a : Chr)))
      ((Sk A X i).map (fun a => (a : Chr))) (j - i) i hi
      (l8_Sk_drop_chr A X i j hij hjd) h
    rwa [Nat.sub_add_cancel hij] at this
  · intro h
    have := l8_generic _ (l8_suf_closed T) (Sk A X j) (Sk A X i) (j - i) i hi
      (l8_Sk_drop A X i j hij hjd) h
    rwa [Nat.sub_add_cancel hij] at this
