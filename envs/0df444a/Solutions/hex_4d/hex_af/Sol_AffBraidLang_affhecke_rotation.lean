-- Prove2me | solution 1 for AffBraidLang.affhecke_rotation
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:30:05.901201+00:00
-- url     : https://prove2.me/submissions/0127b16f-7ffe-4801-b997-844e0f4e5d99

import Definitions.hex_0e.hex_e9.Def_AffBraidLang_hecke

open AffBraidLang

theorem solution (n : ℕ) [NeZero n] :
    ∃ ρ : MulAut (AffHecke n), ∀ i : Fin n, ρ (T n i) = T n (i + 1) :=
  ⟨(rotHecke n).toMulEquiv, fun i => rotHecke_T n i⟩

