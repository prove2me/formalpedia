-- Prove2me | solution 1 for AffBraidLang.affbraid_epi_affweyl
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:57:36.616034+00:00
-- url     : https://prove2.me/submissions/56a2366d-1544-450b-9beb-d19c91845099

import Definitions.hex_aa.hex_25.Def_AffBraidLang_core

open AffBraidLang in
theorem solution (n : ℕ) [NeZero n] :
    ∃ f : AffBraid n →* AffWeyl n, Function.Surjective f ∧
      ∀ i : Fin n, f (gen n i) = genW n i :=
  ⟨affBraidToWeyl n, affBraidToWeyl_surjective n, affBraidToWeyl_gen n⟩
