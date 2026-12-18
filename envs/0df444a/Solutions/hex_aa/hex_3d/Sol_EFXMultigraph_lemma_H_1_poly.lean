-- Prove2me | solution 1 for EFXMultigraph.lemma_H_1_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:24:49.876961+00:00
-- url     : https://prove2.me/submissions/66ceda10-f129-4b5e-b6ed-1036b9d4bd12

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_06.hex_2f.Thm_EFXMultigraph_lemma_6_1
import Theorems.hex_89.hex_fa.Thm_EFXMultigraph_lemma_7_6
import Theorems.hex_61.hex_54.Thm_EFXMultigraph_corollary_D_3
import Theorems.hex_45.hex_0d.Thm_EFXMultigraph_corollary_E_14
import Theorems.hex_b8.hex_65.Thm_EFXMultigraph_lemma_F_1
import Theorems.hex_45.hex_86.Thm_EFXMultigraph_lemma_G_10
import Theorems.hex_ce.hex_ad.Thm_EFXMultigraph_lemma_H_1_dump_poly

set_option autoImplicit false

open Classical

namespace EFXMultigraph
namespace PKG_H

theorem H1_poly_aux :
    PolyTimeEFXFrom fun n m I U X => IsSimpleHeightOne U X ∧ ∃ s t, IsSupportPair U X s t := by
  have hall : PolyTimeEFXFrom fun n m I U X =>
      (IsHeightOne U X ∧ ∃ k i l j : Fin n, [k, i, l, j].Nodup ∧ Resents U X k i ∧
        Resents U X l j ∧ I.v j (X j) < I.v j (Dset U X j ∪ U.a j k) ∧
          I.v i (X i) < I.v i (Dset U X i ∪ U.a i l)) ∨
      (InMainCaseB U X ∨ (InMainCaseC U X ∨ (InMainCaseD U X ∨ (InMainCaseE U X ∨
        (InMainCaseF U X ∨ (IsSimpleHeightOne U X ∧ ¬ CondC U X ∧ ¬ CondD U X ∧ ¬ CondE U X ∧
          ¬ CondF U X ∧ ∃ s t, IsSupportPair U X s t)))))) :=
    lemma_6_1.or (lemma_7_6.or (corollary_D_3.or (corollary_E_14.or (lemma_F_1.or
      (lemma_G_10.or lemma_H_1_dump_poly)))))
  refine hall.mono ?_
  rintro n m I U X hI ⟨hX, hst⟩
  by_cases hA : CondA U X
  · left
    obtain ⟨i, j, k, l, hnd, hki, hlj, h1, h2⟩ := hA
    refine ⟨hX.2, k, i, l, j, ?_, hki, hlj, h1, h2⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true] at hnd ⊢
    tauto
  right
  by_cases hB : CondB U X
  · exact Or.inl ⟨hX, hA, hB⟩
  right
  by_cases hC : CondC U X
  · exact Or.inl ⟨hX, hA, hB, hC⟩
  right
  by_cases hD : CondD U X
  · exact Or.inl ⟨hX, hA, hB, hC, hD⟩
  right
  by_cases hE : CondE U X
  · exact Or.inl ⟨hX, hA, hB, hC, hD, hE⟩
  right
  by_cases hF : CondF U X
  · exact Or.inl ⟨hX, hA, hB, hC, hD, hE, hF⟩
  right
  exact ⟨hX, hC, hD, hE, hF, hst⟩

end PKG_H
end EFXMultigraph

open EFXMultigraph in
theorem solution :
    PolyTimeEFXFrom fun n m I U X => IsSimpleHeightOne U X ∧ ∃ s t, IsSupportPair U X s t :=
  EFXMultigraph.PKG_H.H1_poly_aux
