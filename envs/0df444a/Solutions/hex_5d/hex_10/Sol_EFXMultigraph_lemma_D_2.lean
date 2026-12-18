-- Prove2me | solution 1 for EFXMultigraph.lemma_D_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:13:46.236964+00:00
-- url     : https://prove2.me/submissions/8cd5c27a-c85f-4066-8d47-c18b639f5fdd

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_e1.hex_38.Thm_EFXMultigraph_lemma_D_2_ne
import Theorems.hex_f5.hex_5f.Thm_EFXMultigraph_lemma_D_2_kl

set_option autoImplicit false

open Classical

open EFXMultigraph in
theorem solution :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ i j k l : Fin n, Resents U X l j ∧ WeakMostResents U X k i ∧
        (∀ x, x ≠ l → HoldsAtMostOneUnit U X x) ∧ I.v j (X j) < I.v j (Dset U X j ∪ U.a j k) := by
  refine PolyTimeEFXFrom.mono (PolyTimeEFXFrom.or lemma_D_2_ne lemma_D_2_kl) ?_
  intro n m I U X _ ⟨hH, i, j, k, l, hlj, hW, hamo, hlt⟩
  by_cases hkl : k = l
  · right
    rw [hkl] at hW hlt
    exact ⟨hH, i, j, l, hlj, hW, hamo, hlt⟩
  · left
    exact ⟨hH, i, j, k, l, hkl, hlj, hW, hamo, hlt⟩
