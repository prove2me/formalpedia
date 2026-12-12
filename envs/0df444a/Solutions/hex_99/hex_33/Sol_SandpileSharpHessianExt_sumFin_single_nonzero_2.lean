-- Prove2me | solution 2 for SandpileSharpHessianExt.sumFin_single_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:13:29.582181+00:00
-- url     : https://prove2.me/submissions/82113ae4-e19f-40ef-9891-c01ed876d2da

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT
import Theorems.hex_31.hex_18.Thm_SandpileSharpHessianExt_sumFin_zero

open SandpileSharpHessianExt

theorem solution {n : Nat} (f : Fin n → Int) (i : Fin n)
    (hf : ∀ k, k ≠ i → f k = 0) : sumFin n f = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [sumFin]
    by_cases hlt : i.val < m
    · have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ i := by
        intro heq
        have hv : m = i.val := congrArg Fin.val heq
        omega
      have hlast : f ⟨m, Nat.lt_succ_self m⟩ = 0 := hf _ hne
      have hrec := ih (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) ⟨i.val, hlt⟩ (by
        intro k hk
        apply hf
        intro heq
        have hv : k.val = i.val := congrArg Fin.val heq
        exact hk (Fin.ext hv))
      have hfin : (⟨i.val, Nat.lt_succ_of_lt hlt⟩ : Fin (m + 1)) = i := Fin.ext rfl
      rw [hfin] at hrec
      omega
    · have hisLt := i.isLt
      have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by change i.val = m; omega)
      have hrest : sumFin m (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) = 0 :=
        sumFin_zero _ (fun k => by
          apply hf
          intro hki
          have hval : k.val = i.val := congrArg Fin.val hki
          have hklt := k.isLt
          have hival : i.val = m := congrArg Fin.val heq
          omega)
      rw [hrest, heq]
      omega
