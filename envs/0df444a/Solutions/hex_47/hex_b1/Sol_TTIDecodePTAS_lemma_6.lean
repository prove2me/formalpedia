-- Prove2me | solution 1 for TTIDecodePTAS.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:20:16.884469+00:00
-- url     : https://prove2.me/submissions/33ee722e-2358-4996-b755-6a2c7ca78438

import Mathlib
import Definitions.hex_7c.hex_c0.Def_TTIDecodePTAS_Dissection

open Finset TTIDecodePTAS

lemma l6_key {L : ℕ} (A : ZMod L) (a b : ℕ) (δ : ℤ)
    (h : A + (a : ZMod L) + ((δ : ℤ) : ZMod L) = A + (b : ZMod L)) :
    (L : ℤ) ∣ (b : ℤ) - a - δ := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  linear_combination -h

lemma l6_key0 {L : ℕ} (A : ZMod L) (a b : ℕ)
    (h : A + (a : ZMod L) = A + (b : ZMod L)) :
    (L : ℤ) ∣ (b : ℤ) - a := by
  have := l6_key A a b 0 (by simpa using h)
  simpa using this

lemma l6_sdvdL (s0 i0 i : ℕ) (hi : i ≤ i0) : sideLen s0 i0 i ∣ s0 * 2 ^ i0 := by
  unfold sideLen
  exact mul_dvd_mul_left _ (pow_dvd_pow 2 (by omega))

lemma l6_sdvd (s0 i0 i j : ℕ) (hij : i ≤ j) : sideLen s0 i0 j ∣ sideLen s0 i0 i := by
  unfold sideLen
  exact mul_dvd_mul_left _ (pow_dvd_pow 2 (by omega))

lemma l6_s0dvd (s0 i0 i : ℕ) : s0 ∣ sideLen s0 i0 i := by
  unfold sideLen; exact dvd_mul_right _ _

lemma l6_mem_buf {L : ℕ} (s0 i0 : ℕ) (D : Shift) (T : Seg) (v : Site L)
    (hv : v ∈ buffer (L := L) 2 s0 i0 D T) :
    ∃ t' : ℕ, ∃ δ : ℤ, 0 < t' ∧ t' < sideLen s0 i0 T.lev ∧ -2 ≤ δ ∧ δ ≤ 2 ∧
      v = (if T.vert then ((segPt (L := L) s0 i0 D T t').1 + ((δ : ℤ) : ZMod L), (segPt (L := L) s0 i0 D T t').2)
        else ((segPt (L := L) s0 i0 D T t').1, (segPt (L := L) s0 i0 D T t').2 + ((δ : ℤ) : ZMod L))) := by
  simp only [buffer, segInterior, mem_image, mem_product, mem_Ioo, mem_Icc] at hv
  obtain ⟨⟨u, δ⟩, ⟨⟨t', ht', rfl⟩, hδ⟩, rfl⟩ := hv
  exact ⟨t', δ, ht'.1, ht'.2, by exact_mod_cast hδ.1, hδ.2, rfl⟩

lemma l6_mem_seg {L : ℕ} (s0 i0 : ℕ) (D : Shift) (T : Seg) (v : Site L)
    (hv : v ∈ segVerts (L := L) s0 i0 D T) :
    ∃ t : ℕ, t ≤ sideLen s0 i0 T.lev ∧ v = segPt s0 i0 D T t := by
  simp only [segVerts, mem_image, mem_range] at hv
  obtain ⟨t, ht, rfl⟩ := hv
  exact ⟨t, by omega, rfl⟩

lemma l6_seg_mem {L : ℕ} (s0 i0 : ℕ) (D : Shift) (T : Seg) (t : ℕ) (ht : t ≤ sideLen s0 i0 T.lev) :
    segPt (L := L) s0 i0 D T t ∈ segVerts (L := L) s0 i0 D T := by
  simp only [segVerts, mem_image, mem_range]
  exact ⟨t, by omega, rfl⟩

lemma l6_small (m x : ℤ) (hm : 3 ≤ m) (h : m ∣ x) (h1 : -2 ≤ x) (h2 : x ≤ 2) : x = 0 := by
  obtain ⟨k, rfl⟩ := h
  rcases lt_trichotomy k 0 with hk | hk | hk
  · nlinarith
  · simp [hk]
  · nlinarith

lemma l6_int (m x : ℤ) (h : m ∣ x) (h1 : 0 < x) (h2 : x < m) : False := by
  obtain ⟨k, rfl⟩ := h
  rcases lt_trichotomy k 0 with hk | hk | hk
  · nlinarith
  · simp [hk] at h1
  · nlinarith

lemma l6_tset (m t δ : ℤ) (hm : 3 ≤ m) (h : m ∣ t - δ) (ht0 : 0 ≤ t) (ht : t ≤ m)
    (h1 : -2 ≤ δ) (h2 : δ ≤ 2) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = m - 2 ∨ t = m - 1 ∨ t = m := by
  obtain ⟨k, hk⟩ := h
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · nlinarith
  · subst hk0; omega
  · rcases lt_trichotomy k 1 with hk1 | hk1 | hk1
    · omega
    · subst hk1; omega
    · nlinarith

lemma l6_core (s0 i0 L : ℕ) [NeZero L] (hL : L = s0 * 2 ^ i0) (hs0 : 3 ≤ s0) (D : Shift)
    (T T' : Seg) (hT : T.Valid i0) (hT' : T'.Valid i0) (t t' : ℕ) (δ : ℤ)
    (ht : t ≤ sideLen s0 i0 T.lev) (ht'0 : 0 < t') (ht' : t' < sideLen s0 i0 T'.lev)
    (hδ1 : -2 ≤ δ) (hδ2 : δ ≤ 2)
    (heq : (if T'.vert then ((segPt (L := L) s0 i0 D T' t').1 + ((δ : ℤ) : ZMod L), (segPt (L := L) s0 i0 D T' t').2)
        else ((segPt (L := L) s0 i0 D T' t').1, (segPt (L := L) s0 i0 D T' t').2 + ((δ : ℤ) : ZMod L)))
        = segPt (L := L) s0 i0 D T t)
    (hvn : (if T'.vert then ((segPt (L := L) s0 i0 D T' t').1 + ((δ : ℤ) : ZMod L), (segPt (L := L) s0 i0 D T' t').2)
        else ((segPt (L := L) s0 i0 D T' t').1, (segPt (L := L) s0 i0 D T' t').2 + ((δ : ℤ) : ZMod L)))
        ∉ segVerts (L := L) s0 i0 D T') :
    T'.lev < T.lev ∧ ((t : ℤ) = 0 ∨ (t : ℤ) = 1 ∨ (t : ℤ) = 2 ∨ (t : ℤ) = sideLen s0 i0 T.lev - 2 ∨
      (t : ℤ) = sideLen s0 i0 T.lev - 1 ∨ (t : ℤ) = sideLen s0 i0 T.lev) := by
  have hs0L : (s0 : ℤ) ∣ (L : ℤ) := by
    rw [hL]; exact Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)
  have hsL : ∀ i, i ≤ i0 → (sideLen s0 i0 i : ℤ) ∣ (L : ℤ) := fun i hi => by
    rw [hL]; exact Int.natCast_dvd_natCast.mpr (l6_sdvdL s0 i0 i hi)
  have hs0s : ∀ i k, (s0 : ℤ) ∣ ((k * sideLen s0 i0 i : ℕ) : ℤ) := fun i k =>
    Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right (l6_s0dvd s0 i0 i) _)
  have hss : ∀ i j k, i ≤ j → (sideLen s0 i0 j : ℤ) ∣ ((k * sideLen s0 i0 i : ℕ) : ℤ) := fun i j k h =>
    Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right (l6_sdvd s0 i0 i j h) _)
  have hsge : ∀ i, (3 : ℤ) ≤ sideLen s0 i0 i := fun i => by
    have : 1 ≤ 2 ^ (i0 - i) := Nat.one_le_two_pow
    unfold sideLen; push_cast
    have : (1:ℤ) ≤ 2 ^ (i0 - i) := by exact_mod_cast Nat.one_le_two_pow
    nlinarith
  obtain ⟨v1, l1, kx1, ky1⟩ := T
  obtain ⟨v2, l2, kx2, ky2⟩ := T'
  obtain ⟨hl1a, hl1b, -, -⟩ := hT
  obtain ⟨hl2a, hl2b, -, -⟩ := hT'
  simp only at ht ht' hl1a hl1b hl2a hl2b ⊢
  -- parallel case helper
  have par : v1 = v2 → False := by
    intro hv; subst hv
    have hδ0 : δ = 0 := by
      have fin : ∀ a b : ℕ, (L : ℤ) ∣ ((b * sideLen s0 i0 l1 : ℕ) : ℤ) - ((a * sideLen s0 i0 l2 : ℕ) : ℤ) - δ → δ = 0 := by
        intro a b h
        have h1 : (s0 : ℤ) ∣ ((b * sideLen s0 i0 l1 : ℕ) : ℤ) - ((a * sideLen s0 i0 l2 : ℕ) : ℤ) - δ := dvd_trans hs0L h
        have h2 : (s0 : ℤ) ∣ δ := by
          have := dvd_sub (dvd_sub (hs0s l1 b) (hs0s l2 a)) h1
          simpa using this
        exact l6_small s0 δ (by exact_mod_cast hs0) h2 hδ1 hδ2
      cases v1 <;> simp only [segPt, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at heq
      · exact fin _ _ (l6_key _ _ _ _ heq.2)
      · exact fin _ _ (l6_key _ _ _ _ heq.1)
    subst hδ0
    apply hvn
    have := l6_seg_mem (L := L) s0 i0 D ⟨v1, l2, kx2, ky2⟩ t' ht'.le
    cases v1 <;> simpa using this
  have hA : ∀ a b : ℕ, (L : ℤ) ∣ ((b * sideLen s0 i0 l1 : ℕ) : ℤ) - ((a * sideLen s0 i0 l2 + t' : ℕ) : ℤ) → l2 < l1 := by
    intro a b h
    by_contra hlt
    push Not at hlt
    have h1 := dvd_trans (hsL l2 hl2b) h
    have h2 : (sideLen s0 i0 l2 : ℤ) ∣ (t' : ℤ) := by
      have := dvd_sub (dvd_sub (hss l1 l2 b hlt) (hss l2 l2 a le_rfl)) h1
      push_cast at this ⊢
      simpa using this
    exact l6_int _ _ h2 (by exact_mod_cast ht'0) (by exact_mod_cast ht')
  have hB : ∀ a b : ℕ, l2 < l1 → (L : ℤ) ∣ ((b * sideLen s0 i0 l1 + t : ℕ) : ℤ) - ((a * sideLen s0 i0 l2 : ℕ) : ℤ) - δ →
      ((t : ℤ) = 0 ∨ (t : ℤ) = 1 ∨ (t : ℤ) = 2 ∨ (t : ℤ) = sideLen s0 i0 l1 - 2 ∨
      (t : ℤ) = sideLen s0 i0 l1 - 1 ∨ (t : ℤ) = sideLen s0 i0 l1) := by
    intro a b hlt h
    have h1 := dvd_trans (hsL l1 hl1b) h
    have h2 : (sideLen s0 i0 l1 : ℤ) ∣ (t : ℤ) - δ := by
      have := dvd_sub (dvd_sub (hss l1 l1 b le_rfl) (hss l2 l1 a hlt.le)) h1
      push_cast at this ⊢
      have e : ((b : ℤ) * (sideLen s0 i0 l1 : ℤ) - (a : ℤ) * (sideLen s0 i0 l2 : ℤ) -
          ((b : ℤ) * (sideLen s0 i0 l1 : ℤ) + (t : ℤ) - (a : ℤ) * (sideLen s0 i0 l2 : ℤ) - δ)) = -((t:ℤ) - δ) := by ring
      rw [e, dvd_neg] at this
      exact this
    exact l6_tset _ _ _ (hsge l1) h2 (by positivity) (by exact_mod_cast ht) hδ1 hδ2
  cases v1 <;> cases v2
  · exact absurd rfl par
  · simp only [segPt, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at heq
    have hl := hA _ _ (l6_key0 _ _ _ heq.2)
    exact ⟨hl, hB _ _ hl (l6_key _ _ _ _ heq.1)⟩
  · simp only [segPt, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at heq
    have hl := hA _ _ (l6_key0 _ _ _ heq.1)
    exact ⟨hl, hB _ _ hl (l6_key _ _ _ _ heq.2)⟩
  · exact absurd rfl par

open Classical in
theorem solution : ∃ A : ℕ, ∀ (s0 i0 L : ℕ) [NeZero L], L = s0 * 2 ^ i0 → 3 ≤ s0 →
    ∀ D : Shift, D.Valid s0 i0 → ∀ T : Seg, T.Valid i0 →
      (∀ T' : Seg, T'.Valid i0 → T' ≠ T → T.lev ≤ T'.lev →
        Disjoint (buffer (L := L) 2 s0 i0 D T' \ segVerts (L := L) s0 i0 D T') (segVerts (L := L) s0 i0 D T)) ∧
      ((segVerts (L := L) s0 i0 D T).filter (fun v => ∃ T' : Seg, T'.Valid i0 ∧ T'.lev < T.lev ∧
          v ∈ buffer (L := L) 2 s0 i0 D T' \ segVerts (L := L) s0 i0 D T')).card ≤ A := by
  refine ⟨6, ?_⟩
  intro s0 i0 L _ hL hs0 D _ T hT
  constructor
  · intro T' hT' _ hlev
    rw [Finset.disjoint_left]
    intro v hv hvT
    rw [mem_sdiff] at hv
    obtain ⟨hvb, hvn⟩ := hv
    obtain ⟨t', δ, ht'0, ht', hδ1, hδ2, rfl⟩ := l6_mem_buf s0 i0 D T' v hvb
    obtain ⟨t, ht, heq⟩ := l6_mem_seg s0 i0 D T _ hvT
    have := (l6_core s0 i0 L hL hs0 D T T' hT hT' t t' δ ht ht'0 ht' hδ1 hδ2 heq hvn).1
    omega
  · set S := sideLen s0 i0 T.lev
    have hsub : (segVerts (L := L) s0 i0 D T).filter (fun v => ∃ T' : Seg, T'.Valid i0 ∧ T'.lev < T.lev ∧
          v ∈ buffer (L := L) 2 s0 i0 D T' \ segVerts (L := L) s0 i0 D T') ⊆
        ({0, 1, 2, S - 2, S - 1, S} : Finset ℕ).image (segPt s0 i0 D T) := by
      intro v hv
      rw [mem_filter] at hv
      obtain ⟨hvT, T', hT', _, hv⟩ := hv
      rw [mem_sdiff] at hv
      obtain ⟨hvb, hvn⟩ := hv
      obtain ⟨t', δ, ht'0, ht', hδ1, hδ2, rfl⟩ := l6_mem_buf s0 i0 D T' v hvb
      obtain ⟨t, ht, heq⟩ := l6_mem_seg s0 i0 D T _ hvT
      have h := (l6_core s0 i0 L hL hs0 D T T' hT hT' t t' δ ht ht'0 ht' hδ1 hδ2 heq hvn).2
      rw [heq, mem_image]
      refine ⟨t, ?_, rfl⟩
      simp only [mem_insert, mem_singleton]
      omega
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ ≤ 6 := card_le_six
