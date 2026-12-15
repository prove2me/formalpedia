-- Prove2me | solution 1 for LangtonsAnt.applyEvsPerp_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:21.967698+00:00
-- url     : https://prove2.me/submissions/ded2ff64-9e95-46bb-8a8a-03a993570fa5

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
import Theorems.hex_b0.hex_fc.Thm_LangtonsAnt_clearChk_sound
import Theorems.hex_98.hex_c0.Thm_LangtonsAnt_crossBwdChk_sound
import Theorems.hex_23.hex_f6.Thm_LangtonsAnt_crossFwdChk_sound
import Theorems.hex_a2.hex_ce.Thm_LangtonsAnt_seamChk_down
import Theorems.hex_23.hex_76.Thm_LangtonsAnt_seamChk_up

open LangtonsAnt in
theorem solution {d1 d2 : Drift} {b : Block} {τ : State} (hb : b.Ok τ) {σ : State} {s₁ s₂ : Int} :
    ∀ (evs : List Ev) (a bb a' b' : Int), applyEvsPerp d1 d2 b evs a bb = some (a', b') →
      (∃ m₁ m₂, GuardedPerp d1.lvl d2.lvl P σ s₁ s₂ τ a bb m₁ m₂) →
      ∃ m₁ m₂, GuardedPerp d1.lvl d2.lvl P σ s₁ s₂ τ a' b' m₁ m₂
| [], a, bb, a', b', h, hg => by
    have e : a = a' ∧ bb = b' := by simpa [applyEvsPerp] using h
    rw [← e.1, ← e.2]; exact hg
  | Ev.seam k t :: rest, a, bb, a', b', h, ⟨m₁, m₂, hg⟩ => by
    by_cases hk : k = 0
    · by_cases hc : seamChk d1 b a t = true
      · have h' : applyEvsPerp d1 d2 b rest t bb = some (a', b') := by simpa [applyEvsPerp, hk, hc] using h
        apply solution hb rest t bb a' b' h'
        by_cases hs : a ≤ t
        · obtain ⟨hper, hant⟩ := seamChk_up hb hs hc
          exact ⟨m₁, m₂, GuardedPerp.seamUp₁ hg hs hper hant⟩
        · obtain ⟨hper, hant⟩ := seamChk_down hb hs hc
          exact ⟨m₁, m₂, GuardedPerp.seamDown₁ hg (by omega) hper hant⟩
      · simp [applyEvsPerp, hk, hc] at h
    · by_cases hc : seamChk d2 b bb t = true
      · have h' : applyEvsPerp d1 d2 b rest a t = some (a', b') := by simpa [applyEvsPerp, hk, hc] using h
        apply solution hb rest a t a' b' h'
        by_cases hs : bb ≤ t
        · obtain ⟨hper, hant⟩ := seamChk_up hb hs hc
          exact ⟨m₁, m₂, GuardedPerp.seamUp₂ hg hs hper hant⟩
        · obtain ⟨hper, hant⟩ := seamChk_down hb hs hc
          exact ⟨m₁, m₂, GuardedPerp.seamDown₂ hg (by omega) hper hant⟩
      · simp [applyEvsPerp, hk, hc] at h
  | Ev.fwd k t :: rest, a, bb, a', b', h, ⟨m₁, m₂, hg⟩ => by
    by_cases hk : k = 0
    · by_cases hc : (crossFwdChk d1 b t a && clearChk d2 b.ps b.c'.pos bb) = true
      · have h' : applyEvsPerp d1 d2 b rest t bb = some (a', b') := by simpa [applyEvsPerp, hk, hc] using h
        rw [Bool.and_eq_true] at hc
        exact solution hb rest t bb a' b' h'
          ⟨m₁ + 1, m₂, GuardedPerp.forward₁ hg (crossFwdChk_sound hb hc.1) (clearChk_sound hb hc.2)⟩
      · simp [applyEvsPerp, hk, hc] at h
    · by_cases hc : (crossFwdChk d2 b t bb && clearChk d1 b.ps b.c'.pos a) = true
      · have h' : applyEvsPerp d1 d2 b rest a t = some (a', b') := by simpa [applyEvsPerp, hk, hc] using h
        rw [Bool.and_eq_true] at hc
        exact solution hb rest a t a' b' h'
          ⟨m₁, m₂ + 1, GuardedPerp.forward₂ hg (crossFwdChk_sound hb hc.1) (clearChk_sound hb hc.2)⟩
      · simp [applyEvsPerp, hk, hc] at h
  | Ev.bwd k t :: rest, a, bb, a', b', h, ⟨m₁, m₂, hg⟩ => by
    by_cases hk : k = 0
    · by_cases hc : (crossBwdChk d1 b a t && clearChk d2 b.ps b.c'.pos bb) = true
      · have h' : applyEvsPerp d1 d2 b rest t bb = some (a', b') := by simpa [applyEvsPerp, hk, hc] using h
        rw [Bool.and_eq_true] at hc
        exact solution hb rest t bb a' b' h'
          ⟨m₁ + 1, m₂, GuardedPerp.backward₁ hg (crossBwdChk_sound hb hc.1) (clearChk_sound hb hc.2)⟩
      · simp [applyEvsPerp, hk, hc] at h
    · by_cases hc : (crossBwdChk d2 b bb t && clearChk d1 b.ps b.c'.pos a) = true
      · have h' : applyEvsPerp d1 d2 b rest a t = some (a', b') := by simpa [applyEvsPerp, hk, hc] using h
        rw [Bool.and_eq_true] at hc
        exact solution hb rest a t a' b' h'
          ⟨m₁, m₂ + 1, GuardedPerp.backward₂ hg (crossBwdChk_sound hb hc.1) (clearChk_sound hb hc.2)⟩
      · simp [applyEvsPerp, hk, hc] at h
