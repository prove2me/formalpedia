-- Prove2me | solution 1 for CatalyticLib.countProg_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T21:24:23.730177+00:00
-- url     : https://prove2.me/submissions/df80e1ed-d691-4e6d-a8d4-350db341ef6a

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_ac.hex_5b.Def_CatalyticLib_Frame

open CatalyticMatching.General CatalyticMatching.Impl CatalyticLib

theorem solution {R : ℕ} {x : List Bool} {w : ℕ} (r : Fin R) (s : St R) (p k : ℕ)
    (hp : s.ih = p + 1) (h1 : ∀ i < k, x[p + i]? = some true) (h2 : x[p + k]? ≠ some true)
    (hv : s.reg r + k < 2 ^ w) :
    ∃ s' t, Exec x w (countProg r) s s' t ∧ s'.reg r = s.reg r + k ∧ s'.ih = p + k + 1 ∧
      (∀ q, q ≠ r → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
      t ≤ 3 * k + 3 := by
  have hloop := Terminates.loop (x := x) (w := w) (c := .inSym (some true))
    (p := .seq (.op (.inc r)) (.op .inR))
    (fun s' => ∃ j, j ≤ k ∧ s'.ih = p + j + 1 ∧ s'.reg r = s.reg r + j ∧
      (∀ q, q ≠ r → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out)
    (fun s' => p + k + 1 - s'.ih) 2
    (by
      rintro s' ⟨j, hj, hih, hr, hfr, hcat, hout⟩ hc
      simp [Cond.eval, inSymAt, hih] at hc
      have hjk : j < k := by
        rcases Nat.lt_or_ge j k with h | h
        · exact h
        · have : j = k := le_antisymm hj h
          subst this; exact absurd hc h2
      have hlen : p + j < x.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hc
        exact absurd hc (by simp)
      have hmod : (s'.reg r + 1) % 2 ^ w = s'.reg r + 1 := Nat.mod_eq_of_lt (by omega)
      have hih' : (Op.sem x w .inR (Op.sem x w (.inc r) s')).ih = p + (j + 1) + 1 := by
        show (if s'.ih ≤ x.length then s'.ih + 1 else s'.ih) = _
        rw [hih, if_pos (by omega)]; omega
      refine ⟨_, 2, .seq (.op _ _) (.op _ _), ⟨⟨j + 1, hjk, hih', ?_, ?_, ?_, ?_⟩, ?_⟩, le_rfl⟩
      · have : (Op.sem x w .inR (Op.sem x w (.inc r) s')).reg r = (s'.reg r + 1) % 2 ^ w := by
          simp [Op.sem, setReg]
        rw [this, hmod, hr]; omega
      · intro q hq
        simp [Op.sem, setReg, hq]
        exact hfr q hq
      · simpa [Op.sem, setReg] using hcat
      · simpa [Op.sem, setReg] using hout
      · show p + k + 1 - (Op.sem x w .inR (Op.sem x w (.inc r) s')).ih < p + k + 1 - s'.ih
        rw [hih', hih]; omega)
  obtain ⟨s', t, he, ⟨⟨j, hj, hih, hr, hfr, hcat, hout⟩, hc⟩, ht⟩ := hloop s
    ⟨0, Nat.zero_le _, hp, rfl, fun _ _ => rfl, rfl, rfl⟩
  simp [Cond.eval, inSymAt, hih] at hc
  have hjk : j = k := by
    rcases Nat.lt_or_ge j k with h | h
    · exact absurd (h1 j h) hc
    · exact le_antisymm hj h
  subst hjk
  refine ⟨s', t, he, hr, hih, hfr, hcat, hout, ?_⟩
  rw [hp] at ht
  have : p + j + 1 - (p + 1) + 1 = j + 1 := by omega
  rw [this] at ht
  omega
