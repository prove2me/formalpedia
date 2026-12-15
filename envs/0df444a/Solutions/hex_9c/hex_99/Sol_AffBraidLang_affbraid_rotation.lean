-- Prove2me | solution 1 for AffBraidLang.affbraid_rotation
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:57:37.293534+00:00
-- url     : https://prove2.me/submissions/91189476-be10-477d-b7ca-615461e51429

import Definitions.hex_aa.hex_25.Def_AffBraidLang_core

open AffBraidLang in
theorem solution (n : ℕ) [NeZero n] :
    ∃ ρ : MulAut (AffBraid n), ∀ i : Fin n, ρ (gen n i) = gen n (i + 1) :=
  ⟨rotAffEquiv n, rotAff_gen n⟩
