-- Prove2me | solution 1 for CatalyticLib.logProg_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T21:16:39.15355+00:00
-- url     : https://prove2.me/submissions/5872b03a-a3fe-4c34-b39c-400e5c45901d

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_5d.hex_80.Def_CatalyticLib_Macros

open CatalyticLib CatalyticMatching.General CatalyticMatching.Impl

theorem solution {R : ℕ} {x : List Bool} {w : ℕ} (src dst tmp : Fin R) (hdt : dst ≠ tmp) (s : St R)
    (hv : s.reg src < 2 ^ w) :
    ∃ s' t, Exec x w (logProg src dst tmp) s s' t ∧ s'.reg dst = Nat.log 2 (s.reg src) ∧
      (∀ q, q ≠ dst → q ≠ tmp → s'.reg q = s.reg q) ∧ s'.ih = s.ih ∧ s'.cat = s.cat ∧
      s'.out = s.out ∧ t ≤ 3 * Nat.log 2 (s.reg src) + 6 := by
  generalize hvdef : s.reg src = v at hv ⊢
  have hlv : Nat.log 2 v ≤ v := Nat.log_le_self 2 v
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.zero tmp))
    (p := .seq (.op (.inc dst)) (.op (.shr tmp)))
    (fun s' => s'.reg dst ≤ Nat.log 2 v ∧ s'.reg tmp = v / 2 ^ (s'.reg dst + 1) ∧
      (∀ q, q ≠ dst → q ≠ tmp → s'.reg q = s.reg q) ∧ s'.ih = s.ih ∧ s'.cat = s.cat ∧
      s'.out = s.out)
    (fun s' => Nat.log 2 v - s'.reg dst) 2
    (by
      rintro s' ⟨hj, htmp, hfr, hih, hcat, hout⟩ hc
      simp only [Cond.eval, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      have hpow : 2 ^ (s'.reg dst + 1) ≤ v := by
        by_contra hlt
        exact hc (by rw [htmp]; exact Nat.div_eq_of_lt (by omega))
      have hj1 : s'.reg dst + 1 ≤ Nat.log 2 v := Nat.le_log_of_pow_le (by norm_num) hpow
      have hmod : (s'.reg dst + 1) % 2 ^ w = s'.reg dst + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨_, 2, .seq (.op _ _) (.op _ _), ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, le_rfl⟩
      · simp [Op.sem, setReg, Function.update_apply, hdt, hmod]; omega
      · simp [Op.sem, setReg, Function.update_apply, hdt, hdt.symm, hmod, htmp]
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      · intro q h1 h2
        simp [Op.sem, setReg, Function.update_apply, h1, h2]
        exact hfr q h1 h2
      · simpa [Op.sem, setReg] using hih
      · simpa [Op.sem, setReg] using hcat
      · simpa [Op.sem, setReg] using hout
      · simp [Op.sem, setReg, Function.update_apply, hdt, hmod]; omega)
  obtain ⟨s', t, he, ⟨⟨hj, htmp, hfr, hih, hcat, hout⟩, hc⟩, ht⟩ := hloop
    (Op.sem x w (.clr dst) (Op.sem x w (.shr tmp) (Op.sem x w (.mov tmp src) s)))
    ⟨by simp [Op.sem, setReg],
     by simp [Op.sem, setReg, Function.update_apply, hdt, hdt.symm, hvdef],
     by
      intro q h1 h2
      simp [Op.sem, setReg, Function.update_apply, h1, h2],
     by simp [Op.sem, setReg], by simp [Op.sem, setReg], by simp [Op.sem, setReg]⟩
  simp only [Cond.eval, Bool.not_eq_false', beq_iff_eq] at hc
  refine ⟨s', _, .seq (.op _ _) (.seq (.op _ _) (.seq (.op _ _) he)), ?_, hfr, hih, hcat, hout, ?_⟩
  · have hlt : v < 2 ^ (s'.reg dst + 1) := by
      by_contra hge
      have := Nat.div_pos (Nat.le_of_not_lt hge) (by positivity : 0 < 2 ^ (s'.reg dst + 1))
      omega
    rcases Nat.eq_zero_or_pos v with h0 | h0
    · subst h0; simpa using hj
    · have := Nat.log_lt_of_lt_pow (by omega) hlt
      omega
  · have h0 : (Op.sem x w (.clr dst) (Op.sem x w (.shr tmp) (Op.sem x w (.mov tmp src) s))).reg dst
        = 0 := by simp [Op.sem, setReg]
    rw [h0] at ht
    omega
