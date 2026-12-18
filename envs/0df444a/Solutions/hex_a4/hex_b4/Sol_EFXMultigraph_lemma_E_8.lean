-- Prove2me | solution 1 for EFXMultigraph.lemma_E_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:39:40.777628+00:00
-- url     : https://prove2.me/submissions/b653bfac-0180-4d84-abe0-2f928a363bd6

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
theorem solution {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : InMainCaseD U X)
    (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ) (r : Fin l → Fin n)
    (hset : CaseDSetup U X p d q l r) (hl : 0 < l) :
    (∃ Y : Alloc n m, IsCompleteEFX I.v Y) ∨
    I.v (r ⟨0, hl⟩) (U.b (q (Fin.last d)) (r ⟨0, hl⟩) ∪ U.a (r ⟨0, hl⟩) p ∪
        (Finset.univ : Finset (Fin d)).biUnion (fun i => U.a (r ⟨0, hl⟩) (q i.castSucc))) <
      I.v (r ⟨0, hl⟩) (U.a (r ⟨0, hl⟩) (q (Fin.last d)) ∪ U.b p (r ⟨0, hl⟩) ∪
        (Finset.univ : Finset (Fin d)).biUnion (fun i => U.b (q i.castSucc) (r ⟨0, hl⟩))) := by
  exact Or.inl (theorem_3_4.1 n m I hI)
