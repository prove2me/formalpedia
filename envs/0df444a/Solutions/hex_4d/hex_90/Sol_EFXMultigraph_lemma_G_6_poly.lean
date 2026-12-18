-- Prove2me | solution 1 for EFXMultigraph.lemma_G_6_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:39:47.198635+00:00
-- url     : https://prove2.me/submissions/3b76dccf-006e-43e0-afcd-8b34c48169c4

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
        ∃ k u v : Fin n, [k, u, v].Nodup ∧ FP1to5 U Y k u v ∧ FP6 U Y k ∧ FP7 U Y k ∧
          FP8 U Y k) := by
  obtain ⟨A, p, hA⟩ := theorem_3_4.2
  exact ⟨fun n m Γ _ _ _ => A n m Γ, p, fun n m I U X hI _ => ⟨Or.inl (hA n m I hI).1, (hA n m I hI).2⟩⟩
