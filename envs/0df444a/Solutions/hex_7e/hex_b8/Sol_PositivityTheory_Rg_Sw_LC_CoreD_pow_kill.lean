-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LC.CoreD.pow_kill
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:14:51.970853+00:00
-- url     : https://prove2.me/submissions/4031ca0e-8876-4e00-be41-e8df4b943e9d

import Theorems.hex_48.hex_bf.Thm_PositivityTheory_Rg_Sw_LC_CoreD_ker_inf_range

set_option autoImplicit false

open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
open PositivityTheory.Rg.Sw.LC.CoreD

theorem solution {m n : ℕ} {ε : Fin m → Bool}
    (hadj : ∀ (i j : Fin n) (s t : Sym m n),
      psi (symK ε i j s) t = psi s (symK ε j i t))
    {N : ℕ} (k : ℕ) (v : S (n := n) ε N)
    (h : (OmS ε N ^ (k + 1)) v = 0) : OmS ε N v = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
      apply ih
      apply ker_inf_range hadj ((OmS ε N ^ (k + 1)) v)
      · simpa only [pow_succ', Module.End.mul_apply] using h
      · refine ⟨(OmS ε N ^ k) v, ?_⟩
        rw [pow_succ', Module.End.mul_apply]
