-- Prove2me | solution 1 for EFXMultigraph.lemma_G_1_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:39:46.673906+00:00
-- url     : https://prove2.me/submissions/72fd42af-370f-4128-a2b5-4c6831db9643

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
      IsHeightOne U X ∧ ∃ s t k : Fin n, [s, t, k].Nodup ∧ IsSupportPair U X s t ∧
        (∀ y, ¬ Resents U X s y) ∧ (∀ y, ¬ Resents U X t y) ∧ ¬ IsResented U X k ∧
        (∀ x, x ≠ k → x ≠ t → HoldsAtMostOneUnit U X x) ∧
        ∀ j, Possesses I.graph X k j (U.a k j) →
          I.v j ((Aset U X j \ I.graph.Eij j k) ∪ U.a k j) ≤ I.v j (X j) := by
  obtain ⟨A, p, hA⟩ := theorem_3_4.2
  exact ⟨fun n m Γ _ _ _ => A n m Γ, p, fun n m I U X hI _ => hA n m I hI⟩
