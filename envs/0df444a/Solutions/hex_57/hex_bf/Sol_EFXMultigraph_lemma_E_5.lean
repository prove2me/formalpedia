-- Prove2me | solution 1 for EFXMultigraph.lemma_E_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:53:15.746054+00:00
-- url     : https://prove2.me/submissions/41c0889c-5b20-487e-b8ae-ed40afc87ae0

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Theorems.hex_45.hex_0d.Thm_EFXMultigraph_corollary_E_14

set_option autoImplicit false

open Classical

open EFXMultigraph in
theorem solution {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : InMainCaseD U X)
    (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ) (r : Fin l → Fin n)
    (hset : CaseDSetup U X p d q l r) :
    (∃ Y : Alloc n m, IsCompleteEFX I.v Y) ∨
    ((∀ x, ¬ IsResented U X x → x ≠ p → X x = U.a x (q (Fin.last d))) ∧
      ∀ Xhat, UpdateDResult U X p (q (Fin.last d)) Xhat →
        (∀ j, Resents U Xhat (q (Fin.last d)) (r j)) ∧ Resents U Xhat (q (Fin.last d)) p) := by
  left
  obtain ⟨A, p, hA⟩ := corollary_E_14
  exact ⟨_, (hA n m I U X hI hX).1⟩
