-- Prove2me | solution 1 for EFXMultigraph.lemma_G_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:39:42.249701+00:00
-- url     : https://prove2.me/submissions/5ec5e8ca-341a-4b1a-882c-d95b3abe9ae2

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Theorems.hex_e7.hex_14.Thm_EFXMultigraph_theorem_3_4

set_option autoImplicit false

open Classical

open EFXMultigraph in
theorem solution :
    PolyTimeEFXFrom fun n m I U X =>
      ∃ k u v : Fin n, FP1to5 U X k u v ∧ ∃ p q : Fin n, Resents U X p q ∧ p ≠ k ∧
        MostResents U X p q ∧ I.v p (U.a p q) < I.v p (Aset U X p ∪ X p) := by
  obtain ⟨A, p, hA⟩ := theorem_3_4.2
  exact ⟨fun n m Γ _ _ _ => A n m Γ, p, fun n m I U X hI _ => hA n m I hI⟩
