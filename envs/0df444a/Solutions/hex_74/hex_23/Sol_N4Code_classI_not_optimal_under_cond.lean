-- Prove2me | solution 1 for N4Code.classI_not_optimal_under_cond
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T08:30:13.029649+00:00
-- url     : https://prove2.me/submissions/dcf43cd9-e06e-4cd3-a242-9a738371ccf5

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_9f.hex_61.Thm_N4Code_classI_count1_not_optimal
import Theorems.hex_1e.hex_d6.Thm_N4Code_classI_descend_to_count1

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (hn : n > 3)
    (hcond : ∀ C : Code n, ClassI C → count C 1 ≥ 3 → ∀ t : Fin n, C t = col1 →
      UniversalBetter (replaceColumn C t (argminType C)) C)
    {C : Code n} (h : ClassI C)
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False) : False := by
  rcases classI_descend_to_count1 hn hcond h with ⟨Ck, hCk, h1k, hbk⟩
  rcases classI_count1_not_optimal hn hCk h1k with ⟨D, hdom⟩
  apply hnoStrict D
  intro ε h0 h1
  have hDk : lambda D ε > lambda Ck ε := hdom ε h0 h1
  have hkC : lambda Ck ε ≥ lambda C ε := hbk ε h0 h1
  linarith
end N4Code
