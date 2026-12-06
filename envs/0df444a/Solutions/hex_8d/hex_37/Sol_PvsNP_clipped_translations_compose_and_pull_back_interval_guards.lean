-- Prove2me | solution 1 for PvsNP.clipped_translations_compose_and_pull_back_interval_guards
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T23:34:18.48253+00:00
-- url     : https://prove2.me/submissions/28cd1da4-2921-4383-8cb4-d9be5706bf50

import Mathlib

set_option autoImplicit false

set_option autoImplicit false

namespace PvsNP.ClippedTranslationContexts

def clip (lo hi x : ℤ) : ℤ := min hi (max lo x)

theorem clip_monotone (lo hi : ℤ) : Monotone (clip lo hi) :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

private theorem clip_bounds {lo hi : ℤ} (ordered : lo ≤ hi) (x : ℤ) :
    lo ≤ clip lo hi x ∧ clip lo hi x ≤ hi :=
  ⟨le_min ordered (le_max_left _ _), min_le_left _ _⟩

private theorem clip_nested {outerLo outerHi innerLo innerHi : ℤ}
    (low : outerLo ≤ innerLo) (mid : innerLo ≤ innerHi) (high : innerHi ≤ outerHi)
    (x : ℤ) :
    clip innerLo innerHi (clip outerLo outerHi x) = clip innerLo innerHi x := by
  by_cases hLow : outerLo ≤ x
  · by_cases hHigh : x ≤ outerHi
    · simp [clip, max_eq_right hLow, min_eq_right hHigh]
    · have hHigh' : outerHi ≤ x := by omega
      have hMid : innerLo ≤ x := mid.trans (high.trans hHigh')
      simp [clip, max_eq_right hLow, min_eq_left hHigh', max_eq_right (mid.trans high),
        min_eq_left high, max_eq_right hMid, min_eq_left (high.trans hHigh')]
  · have hLow' : x ≤ outerLo := by omega
    simp [clip, max_eq_left hLow', min_eq_right (low.trans (mid.trans high)),
      max_eq_left low, min_eq_right mid, max_eq_left (hLow'.trans low)]

/-- Two saturating translations compose exactly as a single shift
followed by clipping at the images of the inner interval's endpoints. -/
theorem clipped_translation_comp (innerLo innerHi innerShift outerLo outerHi outerShift x : ℤ)
    (innerOrdered : innerLo ≤ innerHi) (outerOrdered : outerLo ≤ outerHi) :
    let outer := fun y => clip outerLo outerHi (y + outerShift)
    outer (clip innerLo innerHi (x + innerShift)) =
      clip (outer innerLo) (outer innerHi) (x + (innerShift + outerShift)) := by
  let outer := fun y => clip outerLo outerHi (y + outerShift)
  have mono : Monotone outer :=
    fun _ _ h => clip_monotone _ _ (by omega)
  change outer (min innerHi (max innerLo (x + innerShift))) =
    clip (outer innerLo) (outer innerHi) (x + (innerShift + outerShift))
  rw [mono.map_min, mono.map_max]
  change clip (outer innerLo) (outer innerHi) (clip outerLo outerHi (x + innerShift + outerShift)) = _
  rw [clip_nested (clip_bounds outerOrdered _).1 (mono innerOrdered)
    (clip_bounds outerOrdered _).2]
  rw [add_assoc]

/-- An interval guard at exit pulls back to an interval at entry, or
is impossible because the clipping bounds exclude the guard. -/
theorem clipped_translation_interval_guard (lo hi shift lowGuard highGuard x : ℤ) :
    (lowGuard ≤ clip lo hi (x + shift) ∧ clip lo hi (x + shift) ≤ highGuard) ↔
      lowGuard ≤ hi ∧ (hi ≤ highGuard ∨ lo ≤ highGuard) ∧
      (lowGuard ≤ lo ∨ lowGuard - shift ≤ x) ∧
      (hi ≤ highGuard ∨ x ≤ highGuard - shift) := by
  simp only [clip, le_min_iff, le_max_iff, min_le_iff, max_le_iff]
  constructor
  · rintro ⟨⟨hHi, hLo | hInput⟩, hUpper | ⟨hLoUpper, hInputUpper⟩⟩
    · exact ⟨hHi, Or.inl hUpper, Or.inl hLo, Or.inl hUpper⟩
    · exact ⟨hHi, Or.inr hLoUpper, Or.inl hLo, Or.inr (by omega)⟩
    · exact ⟨hHi, Or.inl hUpper, Or.inr (by omega), Or.inl hUpper⟩
    · exact ⟨hHi, Or.inr hLoUpper, Or.inr (by omega), Or.inr (by omega)⟩
  · rintro ⟨hHi, hCanUpper, hLo, hAtUpper⟩
    have lower : lowGuard ≤ lo ∨ lowGuard ≤ x + shift :=
      hLo.imp_right (by omega)
    have upper : hi ≤ highGuard ∨ lo ≤ highGuard ∧ x + shift ≤ highGuard := by
      by_cases hUpper : hi ≤ highGuard
      · exact Or.inl hUpper
      · exact Or.inr ⟨hCanUpper.resolve_left hUpper, by
          have := hAtUpper.resolve_left hUpper
          omega⟩
    exact ⟨⟨hHi, lower⟩, upper⟩

theorem clipped_translation_interval_preimage (lo hi shift lowGuard highGuard x : ℤ)
    (ordered : lo ≤ hi) :
    (lowGuard ≤ clip lo hi (x + shift) ∧ clip lo hi (x + shift) ≤ highGuard) ↔
      lowGuard ≤ hi ∧ lo ≤ highGuard ∧
      (lowGuard ≤ lo ∨ lowGuard - shift ≤ x) ∧
      (hi ≤ highGuard ∨ x ≤ highGuard - shift) := by
  rw [clipped_translation_interval_guard]
  constructor
  · rintro ⟨hHi, hLo | hLo, hLeft, hRight⟩
    · exact ⟨hHi, ordered.trans hLo, hLeft, hRight⟩
    · exact ⟨hHi, hLo, hLeft, hRight⟩
  · rintro ⟨hHi, hLo, hLeft, hRight⟩
    exact ⟨hHi, Or.inr hLo, hLeft, hRight⟩

end PvsNP.ClippedTranslationContexts

theorem solution (innerLo innerHi innerShift outerLo outerHi outerShift x guardLo guardHi : ℤ)
    (innerOrdered : innerLo ≤ innerHi) (outerOrdered : outerLo ≤ outerHi) :
    let clip := fun (lo hi z : ℤ) => min hi (max lo z)
    let outer := fun y => clip outerLo outerHi (y + outerShift)
    (outer (clip innerLo innerHi (x + innerShift)) =
      clip (outer innerLo) (outer innerHi) (x + (innerShift + outerShift))) ∧
    ((guardLo ≤ outer x ∧ outer x ≤ guardHi) ↔
      guardLo ≤ outerHi ∧ outerLo ≤ guardHi ∧
      (guardLo ≤ outerLo ∨ guardLo - outerShift ≤ x) ∧
      (outerHi ≤ guardHi ∨ x ≤ guardHi - outerShift)) := by
  exact ⟨PvsNP.ClippedTranslationContexts.clipped_translation_comp
      innerLo innerHi innerShift outerLo outerHi outerShift x innerOrdered outerOrdered,
    PvsNP.ClippedTranslationContexts.clipped_translation_interval_preimage
      outerLo outerHi outerShift guardLo guardHi x outerOrdered⟩
