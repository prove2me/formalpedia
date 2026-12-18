-- Prove2me | solution 3 for EFXMultigraph.lemma_G_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:04:00.707658+00:00
-- url     : https://prove2.me/submissions/1ea317db-3f2a-4c7d-8da8-9796f7a5b195

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_06.hex_2f.Thm_EFXMultigraph_lemma_6_1
import Theorems.hex_63.hex_b9.Thm_EFXMultigraph_lemma_G_9_v2
import Theorems.hex_0b.hex_04.Thm_EFXMultigraph_lemma_G_10_dump_v2

set_option autoImplicit false

open Classical

namespace EFXMultigraph.PkgG10

open EFXMultigraph

/-- Returning the input is a polynomial-time construction when the input is already complete EFX. -/
lemma id_poly : PolyTimeEFXFrom fun n m I U X => IsCompleteEFX I.v X :=
  PolyTimeFrom.ofFun (fun _ _ _ _ _ X => X) (fun _ _ _ _ _ _ h => h)

lemma caseA_poly : PolyTimeEFXFrom fun n m I U X => IsHeightOne U X ∧ CondA U X := by
  refine PolyTimeEFXFrom.mono lemma_6_1 ?_
  rintro n m I U X - ⟨hH, i, j, k, l, hnd, hki, hlj, hj, hi⟩
  refine ⟨hH, k, i, l, j, ?_, hki, hlj, hj, hi⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at hnd ⊢
  grind

lemma final_poly : PolyTimeEFXFrom fun n m I U X => IsCompleteEFX I.v X ∨
    ∃ k u v : Fin n, [k, u, v].Nodup ∧ FP9 U X ∧
      (FP1 U X ∧ (∀ p, p ≠ u → Possesses I.graph X k p (U.a k p) → U.a k p = U.b p k) ∧ FP4 U X u v ∧ FP5 U X k u v ∧ FP6 U X k ∧ FP7 U X k ∧
        (∀ r j i : Fin n, Resents U X k r → WeakMostResents U X j i →
          (j = v ∨ ∃ w, Resents U X j w) → I.v r (U.a j r ∪ Dset U X r) ≤ I.v r (X r))) := by
  have h := PolyTimeEFXFrom.or id_poly (PolyTimeEFXFrom.or caseA_poly lemma_G_10_dump_v2)
  refine PolyTimeEFXFrom.mono h ?_
  rintro n m I U X - (hE | ⟨k, u, v, hnd, h9, hFP⟩)
  · exact Or.inl hE
  · by_cases hA : CondA U X
    · exact Or.inr (Or.inl ⟨hFP.1, hA⟩)
    · exact Or.inr (Or.inr ⟨k, u, v, hnd, h9, hA, hFP⟩)

end EFXMultigraph.PkgG10

open EFXMultigraph in
theorem solution : PolyTimeEFXFrom fun n m I U X => InMainCaseF U X :=
  PolyTimeEFXFrom.comp lemma_G_9_v2 EFXMultigraph.PkgG10.final_poly
    (fun _ _ _ _ _ _ _ _ h => h)
