-- Prove2me | solution 1 for PanopticFamilia.dup_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:06:46.954794+00:00
-- url     : https://prove2.me/submissions/15644704-2337-48ce-9535-cf61799d5878

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_3e.hex_d8.Def_PanopticFamilia
import Theorems.hex_c4.hex_07.Thm_PanopticFamilia_m_def
import Theorems.hex_b8.hex_08.Thm_PanopticFamilia_den_succ

set_option autoImplicit true
open PanopticFamilia
namespace PanopticFamilia
theorem _root_.solution (a b s v : ℝ) (n fp fn : ℕ) (hd : 0 < den a b n fp fn) :
    m a b s n fp fn < m a b (s + v) (n + 1) fp fn ↔ m a b s n fp fn < v := by
  have hd1 : (0 : ℝ) < den a b n fp fn + 1 := by linarith
  rw [m_def, m_def, den_succ, div_lt_div_iff₀ hd hd1, div_lt_iff₀ hd]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith
end PanopticFamilia
