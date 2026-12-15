-- Prove2me | solution 1 for RTStringIndex.Main.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:30:58.751612+00:00
-- url     : https://prove2.me/submissions/40357ba9-644f-42e7-8366-1188b3788510

import Mathlib
import Definitions.hex_9e.hex_c7.Def_RTStringIndex_Main_PST

set_option autoImplicit false

open RTStringIndex.Main

theorem l9_chr_cons (a : ℕ) (L : List ℕ) :
    (a :: L).map (fun a => (a : Chr)) = (a : Chr) :: L.map (fun a => (a : Chr)) := by
  simp

theorem l9_sufSet_tail (T : List ℕ) :
    ∀ z ∈ sufSet T, 2 ≤ z.length → z.tail ∈ sufSet T := by
  intro z hz hl
  simp only [sufSet, Finset.mem_image, Finset.mem_range] at hz ⊢
  obtain ⟨k, hk, rfl⟩ := hz
  simp [term] at hl
  refine ⟨k + 1, by omega, ?_⟩
  have : T.drop k = T[k]'(by omega) :: T.drop (k+1) := by
    rw [List.drop_eq_getElem_cons]
  simp only [term]
  rw [this, l9_chr_cons]
  rfl

theorem l9_closed_drop (Y : Finset (List Chr))
    (hY : ∀ y ∈ Y, 2 ≤ y.length → y.tail ∈ Y) (m : ℕ) :
    ∀ y ∈ Y, m + 1 ≤ y.length → y.drop m ∈ Y := by
  induction m with
  | zero => intro y hy _; simpa using hy
  | succ m ih =>
    intro y hy hl
    have h1 := ih y hy (by omega)
    have h2 := hY _ h1 (by simp; omega)
    simpa [List.tail_drop] using h2

theorem l9_sub (Y B : List ℕ) : sufSet Y ⊆ sufSet (B ++ Y) := by
  intro z hz
  simp only [sufSet, Finset.mem_image, Finset.mem_range] at hz ⊢
  obtain ⟨k, hk, rfl⟩ := hz
  refine ⟨B.length + k, by simp; omega, ?_⟩
  have : (B ++ Y).drop (B.length + k) = Y.drop k := by simp [List.drop_append]
  rw [this]

theorem l9_loc_mono (Y B : List ℕ) (ν : List Chr) (h : IsLoc (sufSet Y) ν) :
    IsLoc (sufSet (B ++ Y)) ν := by
  obtain ⟨z, hz, hp⟩ := h
  exact ⟨z, l9_sub Y B hz, hp⟩

theorem l9_node_mono (Y B : List ℕ) (ν : List Chr) (h : IsNode (sufSet Y) ν) :
    IsNode (sufSet (B ++ Y)) ν := by
  obtain ⟨hl, h2⟩ := h
  refine ⟨l9_loc_mono Y B ν hl, ?_⟩
  rcases h2 with h0 | hS | ⟨a, b, hab, ha, hb⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl (l9_sub Y B hS))
  · exact Or.inr (Or.inr ⟨a, b, hab, l9_loc_mono Y B _ ha, l9_loc_mono Y B _ hb⟩)

theorem l9_loc_suffix (Y : List ℕ) (s w : List Chr) (h : IsLoc (sufSet Y) (s ++ w)) :
    IsLoc (sufSet Y) w := by
  obtain ⟨z, hz, hp⟩ := h
  rcases eq_or_ne w [] with hw | hw
  · subst hw; exact ⟨z, hz, List.nil_prefix⟩
  · have hlen := hp.length_le
    have hwl : 1 ≤ w.length := by
      cases w with
      | nil => exact absurd rfl hw
      | cons _ _ => simp
    simp at hlen
    refine ⟨z.drop s.length, l9_closed_drop _ (l9_sufSet_tail Y) _ z hz (by omega), ?_⟩
    obtain ⟨t, rfl⟩ := hp
    simp

theorem l9_mem_suffix (Y : List ℕ) (s w : List Chr) (h : s ++ w ∈ sufSet Y) (hw : w ≠ []) :
    w ∈ sufSet Y := by
  have hwl : 1 ≤ w.length := by
    cases w with
    | nil => exact absurd rfl hw
    | cons _ _ => simp
  have := l9_closed_drop _ (l9_sufSet_tail Y) s.length (s ++ w) h (by simp; omega)
  simpa using this

theorem l9_node_suffix (Y : List ℕ) (s w : List Chr) (h : IsNode (sufSet Y) (s ++ w)) :
    IsNode (sufSet Y) w := by
  obtain ⟨hl, h2⟩ := h
  refine ⟨l9_loc_suffix Y s w hl, ?_⟩
  rcases eq_or_ne w [] with hw | hw
  · exact Or.inl hw
  rcases h2 with h0 | hS | ⟨a, b, hab, ha, hb⟩
  · simp at h0; exact Or.inl h0.2
  · exact Or.inr (Or.inl (l9_mem_suffix Y s w hS hw))
  · refine Or.inr (Or.inr ⟨a, b, hab, ?_, ?_⟩)
    · exact l9_loc_suffix Y s _ (by simpa using ha)
    · exact l9_loc_suffix Y s _ (by simpa using hb)

theorem l9_next {α : Type} (w z : List α) (h : w <+: z) (hne : w ≠ z) :
    ∃ c, w ++ [c] <+: z := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => simp at hne
  | cons c t => exact ⟨c, t, by simp⟩

theorem l9_next_eq {α : Type} (w z : List α) (c c' : α) (h : w ++ [c] <+: z)
    (h' : w ++ [c'] <+: z) : c = c' := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨t', ht'⟩ := h'
  simp at ht'
  exact ht'.1.symm

theorem l9_ext (Y : List ℕ) (s G H : List Chr) (hG : IsNode (sufSet Y) G)
    (hH : IsNode (sufSet Y) H) (n : ℕ) :
    ∀ w, G.length - w.length = n → w <+: G → s ++ w <+: H →
      ∃ u, IsNode (sufSet Y) u ∧ w <+: u ∧ u <+: G ∧ s ++ u <+: H := by
  induction n with
  | zero =>
    intro w hn hwG hsH
    have : w = G := hwG.eq_of_length (by have := hwG.length_le; omega)
    subst this
    exact ⟨w, hG, List.prefix_refl _, List.prefix_refl _, hsH⟩
  | succ n ih =>
    intro w hn hwG hsH
    by_cases hw : IsNode (sufSet Y) w
    · exact ⟨w, hw, List.prefix_refl _, hwG, hsH⟩
    have hwne : w ≠ G := by rintro rfl; exact hw hG
    have hsne : s ++ w ≠ H := by
      rintro rfl; exact hw (l9_node_suffix Y s w hH)
    obtain ⟨c, hc⟩ := l9_next w G hwG hwne
    obtain ⟨c', hc'⟩ := l9_next (s ++ w) H hsH hsne
    have hlocG : IsLoc (sufSet Y) G := hG.1
    have hlocH : IsLoc (sufSet Y) H := hH.1
    have hloc1 : IsLoc (sufSet Y) (w ++ [c]) := by
      obtain ⟨z, hz, hp⟩ := hlocG; exact ⟨z, hz, hc.trans hp⟩
    have hloc2 : IsLoc (sufSet Y) (w ++ [c']) := by
      apply l9_loc_suffix Y s
      obtain ⟨z, hz, hp⟩ := hlocH
      exact ⟨z, hz, by simpa using hc'.trans hp⟩
    have hcc : c = c' := by
      by_contra hne
      apply hw
      refine ⟨?_, Or.inr (Or.inr ⟨c, c', hne, hloc1, hloc2⟩)⟩
      obtain ⟨z, hz, hp⟩ := hloc1
      exact ⟨z, hz, (List.prefix_append w [c]).trans hp⟩
    subst hcc
    obtain ⟨u, hu, h1, h2, h3⟩ := ih (w ++ [c]) (by simp; omega) hc (by simpa using hc')
    exact ⟨u, hu, (List.prefix_append w [c]).trans h1, h2, h3⟩

theorem l9_inPath_iff (h : CPath) (ν : List Chr) :
    InPath h ν ↔ (∀ p, h.1 = some p → p <+: ν ∧ p ≠ ν) ∧ ν <+: h.2 := by
  rcases h with ⟨_ | p, t⟩ <;> simp [InPath]

theorem l9_inPath_ext (h : CPath) (x y : List Chr) (hx : InPath h x) (hxy : x <+: y)
    (hy : y <+: h.2) : InPath h y := by
  rw [l9_inPath_iff] at hx ⊢
  refine ⟨?_, hy⟩
  intro p hp
  obtain ⟨h1, h2⟩ := hx.1 p hp
  refine ⟨h1.trans hxy, ?_⟩
  rintro rfl
  exact h2 (h1.eq_of_length (le_antisymm h1.length_le hxy.length_le))

theorem l9_cand_iff (Y B : List ℕ) (τ : ℝ) (Big : Set (List Chr)) (D : Finset CPath)
    (lev : CPath → ℕ) (hadm : Admissible (sufSet Y) τ Big D lev) (g : CPath) (s : List Chr)
    (h' : CPath) : IsWCand (sufSet Y) D g s h' ↔ IsWCand (sufSet (B ++ Y)) D g s h' := by
  constructor
  · rintro ⟨hg, hh', u, hn, hin, hloc, hin'⟩
    exact ⟨hg, hh', u, l9_node_mono Y B u hn, hin, l9_loc_mono Y B _ hloc, hin'⟩
  · rintro ⟨hg, hh', u, _, hin, _, hin'⟩
    have hG : IsNode (sufSet Y) g.2 := hadm.1.1 _ (hadm.2.1 g hg)
    have hH : IsNode (sufSet Y) h'.2 := hadm.1.1 _ (hadm.2.1 h' hh')
    have hug : u <+: g.2 := ((l9_inPath_iff _ _).1 hin).2
    have hsu : s ++ u <+: h'.2 := ((l9_inPath_iff _ _).1 hin').2
    obtain ⟨u', hu', h1, h2, h3⟩ := l9_ext Y s g.2 h'.2 hG hH _ u rfl hug hsu
    refine ⟨hg, hh', u', hu', l9_inPath_ext g u u' hin h1 h2, ?_,
      l9_inPath_ext h' (s ++ u) (s ++ u') hin' (List.prefix_append_right_inj s |>.2 h1) h3⟩
    obtain ⟨z, hz, hp⟩ := hH.1
    exact ⟨z, hz, h3.trans hp⟩

theorem l10_Sk (A X : List ℕ) (i : ℕ) (hi1 : 1 ≤ i) (hid : i ≤ A.length) :
    Sk A X i = (A.drop (A.length - i)).take 1 ++ Sk A X (i - 1) := by
  unfold Sk
  rw [← List.append_assoc]
  congr 1
  have : A.length - (i - 1) = (A.length - i) + 1 := by omega
  rw [this, ← List.drop_drop, List.take_append_drop]

theorem solution (A X : List ℕ) (i : ℕ) (hi1 : 1 ≤ i) (hid : i ≤ A.length) (τ : ℝ)
    (Big : Set (List Chr)) (D : Finset CPath) (lev : CPath → ℕ)
    (hadm : Admissible (sufSet (Sk A X (i - 1))) τ Big D lev) :
    ∀ g ∈ D, ∀ s : List Chr,
      (∀ h', IsWLinkTarget (sufSet (Sk A X (i - 1))) D g s h' ↔
        IsWLinkTarget (sufSet (Sk A X i)) D g s h') ∧
      (wlinkNull (sufSet (Sk A X (i - 1))) D g s ↔ wlinkNull (sufSet (Sk A X i)) D g s) := by
  rw [l10_Sk A X i hi1 hid]
  intro g _ s
  have hc := l9_cand_iff (Sk A X (i - 1)) ((A.drop (A.length - i)).take 1) τ Big D lev hadm
  refine ⟨fun h' => ?_, ?_⟩
  · simp only [IsWLinkTarget, hc]
  · simp only [wlinkNull, hc]
