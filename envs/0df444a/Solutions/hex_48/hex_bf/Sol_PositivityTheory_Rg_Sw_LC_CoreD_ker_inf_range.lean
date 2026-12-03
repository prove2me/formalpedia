-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LC.CoreD.ker_inf_range
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:10:13.297752+00:00
-- url     : https://prove2.me/submissions/941b8a69-7b9d-4313-93ca-8c60952a0c86

import Theorems.hex_24.hex_71.Thm_PositivityTheory_Rg_Sw_LC_CoreD_psi_Om
import Theorems.hex_c3.hex_01.Thm_PositivityTheory_Rg_Sw_LC_CoreD_psi_pos

set_option autoImplicit false

open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
open PositivityTheory.Rg.Sw.LC.CoreD

theorem solution {m n : ℕ} {ε : Fin m → Bool}
    (hadj : ∀ (i j : Fin n) (s t : Sym m n),
      psi (symK ε i j s) t = psi s (symK ε j i t))
    {N : ℕ} (v : S (n := n) ε N) (h0 : OmS ε N v = 0)
    (h1 : ∃ u, OmS ε N u = v) : v = 0 := by
  apply Subtype.ext
  by_contra hv
  have hp := psi_pos (v : Sym m n) hv
  obtain ⟨u, hu⟩ := h1
  have hv0 : Om ε (v : Sym m n) = 0 := congrArg Subtype.val h0
  have hu' : Om ε (u : Sym m n) = (v : Sym m n) := congrArg Subtype.val hu
  have hpsi := psi_Om hadj (u : Sym m n) (v : Sym m n)
  rw [hu', hv0] at hpsi
  have hzero : psi (u : Sym m n) 0 = 0 := by simp [psi]
  rw [hzero] at hpsi
  rw [hpsi] at hp
  exact lt_irrefl 0 hp
