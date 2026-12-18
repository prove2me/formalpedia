-- Prove2me | solution 2 for EFXMultigraph.lemma_G_9_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:39:48.494844+00:00
-- url     : https://prove2.me/submissions/120c5354-21b5-4920-b631-d6bb5975ad62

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
    PolyTimeFrom (fun n m I U X => InMainCaseF U X)
      (fun n m I U X Y => IsCompleteEFX I.v Y ∨
        ∃ k u v : Fin n, [k, u, v].Nodup ∧ FP9 U Y ∧
        FP1 U Y ∧ (∀ p, p ≠ u → Possesses I.graph Y k p (U.a k p) → U.a k p = U.b p k) ∧
        FP4 U Y u v ∧ FP5 U Y k u v ∧ FP6 U Y k ∧ FP7 U Y k ∧
        (∀ r j i : Fin n, Resents U Y k r → WeakMostResents U Y j i →
          (j = v ∨ ∃ w, Resents U Y j w) → I.v r (U.a j r ∪ Dset U Y r) ≤ I.v r (Y r))) := by
  obtain ⟨A, p, hA⟩ := theorem_3_4.2
  exact ⟨fun n m Γ _ _ _ => A n m Γ, p, fun n m I U X hI _ => ⟨Or.inl (hA n m I hI).1, (hA n m I hI).2⟩⟩
