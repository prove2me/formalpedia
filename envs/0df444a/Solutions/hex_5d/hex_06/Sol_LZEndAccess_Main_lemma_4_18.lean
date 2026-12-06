-- Prove2me | solution 1 for LZEndAccess.Main.lemma_4_18
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T04:37:22.154484+00:00
-- url     : https://prove2.me/submissions/0fcae97d-a9e5-4565-922f-68e8305dcfa5

import Mathlib
import Definitions.hex_08.hex_9a.Def_LZEndAccess_Main_LZEnd
import Definitions.hex_a3.hex_75.Def_LZEndAccess_Main_NaiveJumping

set_option autoImplicit false

namespace LZEndAccess.Main

namespace L418Proof

theorem ph_eq (Z : List Phrase) (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ Z.length) :
    ph Z t = Z[t - 1]'(by omega) := by
  unfold ph
  exact List.getD_eq_getElem _ _ _

theorem b_mono (S : List ℕ) (Z : List Phrase) (hZ : IsLZEnd S Z) :
    ∀ d s, 1 ≤ s → s + d ≤ Z.length → (ph Z s).b ≤ (ph Z (s + d)).b
  | 0, s, _, _ => le_rfl
  | d + 1, s, hs, hd => by
    have ih := b_mono S Z hZ d s hs (by omega)
    obtain ⟨_, _, _, hcons, hph⟩ := hZ
    have h1 := hcons (s + (d + 1)) (by omega) hd
    have h2 := (hph (s + (d + 1)) (by omega) hd).1
    have e : s + (d + 1) - 1 = s + d := by omega
    rw [e] at h1
    omega

theorem b_mono' (S : List ℕ) (Z : List Phrase) (hZ : IsLZEnd S Z) (s t : ℕ) (hs : 1 ≤ s)
    (hst : s ≤ t) (ht : t ≤ Z.length) : (ph Z s).b ≤ (ph Z t).b := by
  have := b_mono S Z hZ (t - s) s hs (by omega)
  rwa [show s + (t - s) = t by omega] at this

/-- The phrase index of `i` is at most any phrase index `s` with `i ≤ b_s`. -/
theorem pidx_le (Z : List Phrase) (i s : ℕ) (hs : 1 ≤ s) (hsz : s ≤ Z.length)
    (hb : i ≤ (ph Z s).b) : phraseIdx Z i ≤ s := by
  unfold phraseIdx
  by_contra hlt
  have h := List.not_of_lt_findIdx (p := fun (p : Phrase) => decide (i ≤ p.b)) (xs := Z)
    (i := s - 1) (by omega)
  rw [ph_eq Z s hs hsz] at hb
  simp only [decide_eq_false_iff_not] at h
  exact h hb

theorem pidx_spec (S : List ℕ) (Z : List Phrase) (hZ : IsLZEnd S Z) (i : ℕ) (hi : 1 ≤ i)
    (hin : i ≤ S.length) :
    1 ≤ phraseIdx Z i ∧ phraseIdx Z i ≤ Z.length ∧
      (ph Z (phraseIdx Z i)).a ≤ i ∧ i ≤ (ph Z (phraseIdx Z i)).b := by
  obtain ⟨hne, ha1, hbz, hcons, _⟩ := hZ
  have hzpos : 1 ≤ Z.length := List.length_pos_iff.mpr hne
  have hle : phraseIdx Z i ≤ Z.length := pidx_le Z i Z.length hzpos le_rfl (by omega)
  have hlt : Z.findIdx (fun (p : Phrase) => decide (i ≤ p.b)) < Z.length := by
    unfold phraseIdx at hle
    omega
  have hget := List.findIdx_getElem (p := fun (p : Phrase) => decide (i ≤ p.b)) (w := hlt)
  simp only [decide_eq_true_eq] at hget
  have hb : i ≤ (ph Z (phraseIdx Z i)).b := by
    rw [ph_eq Z _ (by unfold phraseIdx; omega) hle]
    simpa [phraseIdx] using hget
  refine ⟨by unfold phraseIdx; omega, hle, ?_, hb⟩
  by_cases h1 : phraseIdx Z i = 1
  · rw [h1]; omega
  · have h2 := hcons (phraseIdx Z i) (by unfold phraseIdx at h1 ⊢; omega) hle
    rw [h2]
    have h3 := List.not_of_lt_findIdx (p := fun (p : Phrase) => decide (i ≤ p.b)) (xs := Z)
      (i := phraseIdx Z i - 2) (by unfold phraseIdx at h1 ⊢; omega)
    simp only [decide_eq_false_iff_not, not_le] at h3
    rw [ph_eq Z (phraseIdx Z i - 1) (by unfold phraseIdx at h1 ⊢; omega) (by omega)]
    have e : phraseIdx Z i - 1 - 1 = phraseIdx Z i - 2 := by omega
    simp only [e]
    omega

theorem lemma_4_6 (S : List ℕ) (Z : List Phrase) (hZ : IsLZEnd S Z)
    (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ S.length) (j : ℕ) (hj : J Z i = some j) :
    IsLegalJump S Z i j := by
  obtain ⟨ht1, htz, hta, htb⟩ := pidx_spec S Z hZ i hi hin
  set t := phraseIdx Z i with ht
  unfold J at hj
  rw [← ht] at hj
  by_cases hsrc : (ph Z t).src = 0
  · rw [if_pos hsrc] at hj; cases hj
  rw [if_neg hsrc, Option.some.injEq] at hj
  subst hj
  have hph := (hZ.2.2.2.2 t ht1 htz)
  obtain ⟨hab, hcase⟩ := hph
  rcases hcase with ⟨h0, _⟩ | ⟨hs1, hst, hlen, hcopy⟩
  · exact absurd h0 hsrc
  set s := (ph Z t).src with hs
  have hbst : (ph Z s).b ≤ (ph Z t).b := b_mono' S Z hZ s t hs1 (by omega) htz
  unfold delta
  show IsLegalJump S Z i (i - ((ph Z t).b - (ph Z s).b))
  have hlen' : (ph Z t).len = (ph Z t).b + 1 - (ph Z t).a := rfl
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have := hcopy (i - (ph Z t).a) (by omega)
    have e1 : (ph Z t).a + (i - (ph Z t).a) = i := by omega
    have e2 : (ph Z s).b + 1 - (ph Z t).len + (i - (ph Z t).a) =
        i - ((ph Z t).b - (ph Z s).b) := by omega
    rw [e1, e2] at this
    exact this
  · -- the jump lands at or before `b_s`, so its phrase ends no later than `b_s`
    have hjs : i - ((ph Z t).b - (ph Z s).b) ≤ (ph Z s).b := by omega
    have hp := pidx_le Z (i - ((ph Z t).b - (ph Z s).b)) s hs1 (by omega) hjs
    obtain ⟨hq1, _, _, _⟩ := pidx_spec S Z hZ (i - ((ph Z t).b - (ph Z s).b)) (by omega)
      (by omega)
    have hbq := b_mono' S Z hZ _ s hq1 hp (by omega)
    unfold rVal
    rw [← ht]
    omega


theorem pidx_of_in (S : List ℕ) (Z : List Phrase) (hZ : IsLZEnd S Z) (t i : ℕ)
    (hi : InPhrase Z t i) : phraseIdx Z i = t := by
  obtain ⟨ht1, htz, hta, htb⟩ := hi
  have hle := pidx_le Z i t ht1 htz htb
  have hlen : i ≤ S.length := by
    have := b_mono' S Z hZ t Z.length ht1 htz le_rfl
    rw [hZ.2.2.1] at this
    omega
  obtain ⟨hq1, hqz, _, hqb⟩ := pidx_spec S Z hZ i (by
    have := (hZ.2.2.2.2 t ht1 htz).1
    by_cases h : t = 1
    · subst h; rw [hZ.2.1] at hta; omega
    · have := hZ.2.2.2.1 t (by omega) htz
      omega) hlen
  by_contra hne
  have hlt : phraseIdx Z i ≤ t - 1 := by omega
  have h1 := b_mono' S Z hZ (phraseIdx Z i) (t - 1) hq1 hlt (by omega)
  have h2 := hZ.2.2.2.1 t (by omega) htz
  omega

theorem key (S : List ℕ) (Z : List Phrase) (hZ : IsLZEnd S Z)
    (k : ℝ) (hk0 : 0 < k) (t i i' : ℕ)
    (hi : InPhrase Z t i) (hi' : InPhrase Z t i')
    (hbad : IsKBadJump Z k i) (hbad' : IsKBadJump Z k i')
    (j j' : ℕ) (hj : J Z i = some j) (hj' : J Z i' = some j')
    (hni : 1 ≤ i ∧ i ≤ S.length) (hni' : 1 ≤ i' ∧ i' ≤ S.length)
    (hlt : phraseIdx Z j < phraseIdx Z j') : False := by
  have hpi := pidx_of_in S Z hZ t i hi
  have hpi' := pidx_of_in S Z hZ t i' hi'
  have hn : ∀ x, InPhrase Z t x → x ≤ S.length := by
    intro x hx
    have := b_mono' S Z hZ t Z.length hx.1 hx.2.1 le_rfl
    rw [hZ.2.2.1] at this
    exact hx.2.2.2.trans this
  have hlj := lemma_4_6 S Z hZ i hni.1 hni.2 j hj
  have hlj' := lemma_4_6 S Z hZ i' hni'.1 hni'.2 j' hj'
  obtain ⟨hj1, hji, _, _⟩ := hlj
  obtain ⟨hj1', hji', _, _⟩ := hlj'
  obtain ⟨hq1, hqz, _, hqb⟩ := pidx_spec S Z hZ j hj1 (by have := hn i hi; omega)
  obtain ⟨hq1', hqz', _, _⟩ := pidx_spec S Z hZ j' hj1' (by have := hn i' hi'; omega)
  -- `j'` lies beyond the phrase of `j`
  have hgt : (ph Z (phraseIdx Z j)).b < j' := by
    by_contra hc
    have := pidx_le Z j' (phraseIdx Z j) hq1 hqz (by omega)
    omega
  -- both jumps use the same shift
  unfold J at hj hj'
  rw [hpi] at hj
  rw [hpi'] at hj'
  have hsrc : (ph Z t).src ≠ 0 := by
    intro h; rw [if_pos h] at hj; cases hj
  rw [if_neg hsrc, Option.some.injEq] at hj hj'
  obtain ⟨hr1, hr2, j0, hj0, hrj⟩ := hbad
  obtain ⟨hr1', hr2', _, _, _⟩ := hbad'
  have e0 : j0 = j := by
    unfold J at hj0; rw [hpi, if_neg hsrc, Option.some.injEq] at hj0; omega
  subst e0
  obtain ⟨_, _, _, htb⟩ := hi
  obtain ⟨_, _, _, htb'⟩ := hi'
  have hnat : rVal Z j0 + rVal Z i' < rVal Z i := by
    unfold rVal
    rw [hpi, hpi']
    omega
  have hcast : (rVal Z j0 : ℝ) + rVal Z i' < rVal Z i := by exact_mod_cast hnat
  linarith

theorem lemma_4_18 (S : List ℕ) (Z : List Phrase) (hZ : IsLZEnd S Z)
    (k : ℝ) (hk : k ∈ Klev S.length Z.length) (t i i' : ℕ)
    (hi : InPhrase Z t i) (hi' : InPhrase Z t i')
    (hbad : IsKBadJump Z k i) (hbad' : IsKBadJump Z k i') :
    ∃ t' j j', J Z i = some j ∧ J Z i' = some j' ∧ InPhrase Z t' j ∧ InPhrase Z t' j' := by
  have hk0 : 0 < k := by
    obtain ⟨e, rfl, _⟩ := hk
    positivity
  obtain ⟨_, _, j, hj, _⟩ := id hbad
  obtain ⟨_, _, j', hj', _⟩ := id hbad'
  have hn : ∀ x, InPhrase Z t x → 1 ≤ x ∧ x ≤ S.length := by
    intro x hx
    obtain ⟨ht1, htz, hta, htb⟩ := hx
    refine ⟨?_, ?_⟩
    · have := (hZ.2.2.2.2 1 le_rfl (by omega)).1
      have := b_mono' S Z hZ 1 t le_rfl ht1 htz
      by_cases h : t = 1
      · subst h; rw [hZ.2.1] at hta; omega
      · have := hZ.2.2.2.1 t (by omega) htz
        have := b_mono' S Z hZ 1 (t - 1) le_rfl (by omega) (by omega)
        rw [hZ.2.1] at *
        omega
    · have := b_mono' S Z hZ t Z.length ht1 htz le_rfl
      rw [hZ.2.2.1] at this
      omega
  obtain ⟨hj1, hji, _, _⟩ := lemma_4_6 S Z hZ i (hn i hi).1 (hn i hi).2 j hj
  obtain ⟨hj1', hji', _, _⟩ := lemma_4_6 S Z hZ i' (hn i' hi').1 (hn i' hi').2 j' hj'
  have sj := pidx_spec S Z hZ j hj1 (by have := (hn i hi).2; omega)
  have sj' := pidx_spec S Z hZ j' hj1' (by have := (hn i' hi').2; omega)
  rcases lt_trichotomy (phraseIdx Z j) (phraseIdx Z j') with h | h | h
  · exact (key S Z hZ k hk0 t i i' hi hi' hbad hbad' j j' hj hj' (hn i hi) (hn i' hi') h).elim
  · refine ⟨phraseIdx Z j, j, j', hj, hj', sj, ?_⟩
    rw [h]; exact sj'
  · exact (key S Z hZ k hk0 t i' i hi' hi hbad' hbad j' j hj' hj (hn i' hi') (hn i hi) h).elim

end L418Proof

end LZEndAccess.Main

open LZEndAccess.Main in
theorem solution (S : List ℕ) (Z : List Phrase) (hZ : IsLZEnd S Z)
    (k : ℝ) (hk : k ∈ Klev S.length Z.length) (t i i' : ℕ)
    (hi : InPhrase Z t i) (hi' : InPhrase Z t i')
    (hbad : IsKBadJump Z k i) (hbad' : IsKBadJump Z k i') :
    ∃ t' j j', J Z i = some j ∧ J Z i' = some j' ∧ InPhrase Z t' j ∧ InPhrase Z t' j' :=
  L418Proof.lemma_4_18 S Z hZ k hk t i i' hi hi' hbad hbad'

#print axioms solution
