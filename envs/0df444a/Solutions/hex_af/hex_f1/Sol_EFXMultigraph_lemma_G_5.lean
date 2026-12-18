-- Prove2me | solution 1 for EFXMultigraph.lemma_G_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:39:42.710926+00:00
-- url     : https://prove2.me/submissions/3f59b1dc-c488-43ed-81ec-21099c3bc2be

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
      ∃ k u v : Fin n, FP1to5 U X k u v ∧ ∃ r : Fin n, Resents U X k r ∧
        I.v r (X r) < I.v r (Aset U X r ∪ U.b k r) := by
  obtain ⟨A, p, hA⟩ := theorem_3_4.2
  exact ⟨fun n m Γ _ _ _ => A n m Γ, p, fun n m I U X hI _ => hA n m I hI⟩
