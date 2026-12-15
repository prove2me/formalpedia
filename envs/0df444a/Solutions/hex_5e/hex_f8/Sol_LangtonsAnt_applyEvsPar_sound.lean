-- Prove2me | solution 1 for LangtonsAnt.applyEvsPar_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:22.517719+00:00
-- url     : https://prove2.me/submissions/bbb40550-2dc5-49c2-9f99-3fc7fcb007db

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
import Theorems.hex_98.hex_c0.Thm_LangtonsAnt_crossBwdChk_sound
import Theorems.hex_23.hex_f6.Thm_LangtonsAnt_crossFwdChk_sound
import Theorems.hex_a2.hex_ce.Thm_LangtonsAnt_seamChk_down
import Theorems.hex_23.hex_76.Thm_LangtonsAnt_seamChk_up

open LangtonsAnt in
theorem solution {d : Drift} {b : Block} {τ : State} (hb : b.Ok τ) {σ : State} {s₁ s₂ : Int} :
    ∀ (evs : List Ev) (a bb a' b' : Int), applyEvsPar d b evs a bb = some (a', b') →
      (∃ m₁ m₂, GuardedPar d.lvl P σ s₁ s₂ τ a bb m₁ m₂) →
      ∃ m₁ m₂, GuardedPar d.lvl P σ s₁ s₂ τ a' b' m₁ m₂
| [], a, bb, a', b', h, hg => by
    have e : a = a' ∧ bb = b' := by simpa [applyEvsPar] using h
    rw [← e.1, ← e.2]; exact hg
  | Ev.seam k t :: rest, a, bb, a', b', h, ⟨m₁, m₂, hg⟩ => by
    by_cases hk : k = 0
    · by_cases hc : (seamChk d b a t && decide (t ≤ bb)) = true
      · have h' : applyEvsPar d b rest t bb = some (a', b') := by simpa [applyEvsPar, hk, hc] using h
        rw [Bool.and_eq_true] at hc
        have htb : t ≤ bb := of_decide_eq_true hc.2
        apply solution hb rest t bb a' b' h'
        by_cases hs : a ≤ t
        · obtain ⟨hper, hant⟩ := seamChk_up hb hs hc.1
          exact ⟨m₁, m₂, GuardedPar.seamUp₁ hg hs htb hper hant⟩
        · obtain ⟨hper, hant⟩ := seamChk_down hb hs hc.1
          exact ⟨m₁, m₂, GuardedPar.seamDown₁ hg (by omega) hper hant⟩
      · simp [applyEvsPar, hk, hc] at h
    · by_cases hc : (seamChk d b bb t && decide (a ≤ t)) = true
      · have h' : applyEvsPar d b rest a t = some (a', b') := by simpa [applyEvsPar, hk, hc] using h
        rw [Bool.and_eq_true] at hc
        have hat : a ≤ t := of_decide_eq_true hc.2
        apply solution hb rest a t a' b' h'
        by_cases hs : bb ≤ t
        · obtain ⟨hper, hant⟩ := seamChk_up hb hs hc.1
          exact ⟨m₁, m₂, GuardedPar.seamUp₂ hg hs hper hant⟩
        · obtain ⟨hper, hant⟩ := seamChk_down hb hs hc.1
          exact ⟨m₁, m₂, GuardedPar.seamDown₂ hg (by omega) hat hper hant⟩
      · simp [applyEvsPar, hk, hc] at h
  | Ev.fwd k t :: rest, a, bb, a', b', h, ⟨m₁, m₂, hg⟩ => by
    by_cases hk : k = 0
    · by_cases hc : crossFwdChk d b t a = true
      · have h' : applyEvsPar d b rest t bb = some (a', b') := by simpa [applyEvsPar, hk, hc] using h
        exact solution hb rest t bb a' b' h'
          ⟨m₁ + 1, m₂, GuardedPar.forward₁ hg (crossFwdChk_sound hb hc)⟩
      · simp [applyEvsPar, hk, hc] at h
    · by_cases hc : (crossFwdChk d b t bb && decide (a ≤ t)) = true
      · have h' : applyEvsPar d b rest a t = some (a', b') := by simpa [applyEvsPar, hk, hc] using h
        rw [Bool.and_eq_true] at hc
        exact solution hb rest a t a' b' h'
          ⟨m₁, m₂ + 1, GuardedPar.forward₂ hg (crossFwdChk_sound hb hc.1) (of_decide_eq_true hc.2)⟩
      · simp [applyEvsPar, hk, hc] at h
  | Ev.bwd k t :: rest, a, bb, a', b', h, ⟨m₁, m₂, hg⟩ => by
    by_cases hk : k = 0
    · by_cases hc : (crossBwdChk d b a t && decide (t ≤ bb)) = true
      · have h' : applyEvsPar d b rest t bb = some (a', b') := by simpa [applyEvsPar, hk, hc] using h
        rw [Bool.and_eq_true] at hc
        exact solution hb rest t bb a' b' h'
          ⟨m₁ + 1, m₂, GuardedPar.backward₁ hg (crossBwdChk_sound hb hc.1) (of_decide_eq_true hc.2)⟩
      · simp [applyEvsPar, hk, hc] at h
    · by_cases hc : crossBwdChk d b bb t = true
      · have h' : applyEvsPar d b rest a t = some (a', b') := by simpa [applyEvsPar, hk, hc] using h
        exact solution hb rest a t a' b' h'
          ⟨m₁, m₂ + 1, GuardedPar.backward₂ hg (crossBwdChk_sound hb hc)⟩
      · simp [applyEvsPar, hk, hc] at h
