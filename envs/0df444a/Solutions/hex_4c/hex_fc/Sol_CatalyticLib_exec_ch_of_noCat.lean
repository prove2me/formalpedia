-- Prove2me | solution 1 for CatalyticLib.exec_ch_of_noCat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T21:24:25.197096+00:00
-- url     : https://prove2.me/submissions/75691636-fa7a-4551-bc3b-cd168b66905a

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_ac.hex_5b.Def_CatalyticLib_Frame

open CatalyticMatching.General CatalyticMatching.Impl CatalyticLib

theorem solution {R : ℕ} {x : List Bool} {w : ℕ} {P : Prog R} {s s' : St R} {t : ℕ}
    (he : Exec x w P s s' t) (h : noCat P) : s'.ch = s.ch := by
  induction he with
  | skip => rfl
  | op o s =>
    simp only [noCat] at h
    cases o <;> simp_all [opNoCat, Op.sem, setReg]
  | seq _ _ ih₁ ih₂ =>
    simp only [noCat] at h
    rw [ih₂ h.2, ih₁ h.1]
  | iteT _ _ ih =>
    simp only [noCat] at h
    exact ih h.1
  | iteF _ _ ih =>
    simp only [noCat] at h
    exact ih h.2
  | loopF _ => rfl
  | loopT _ _ _ ih₁ ih₂ =>
    have h' := h
    simp only [noCat] at h'
    rw [ih₂ h, ih₁ h']
