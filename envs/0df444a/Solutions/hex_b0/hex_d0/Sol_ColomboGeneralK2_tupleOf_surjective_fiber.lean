-- Prove2me | solution 1 for ColomboGeneralK2.tupleOf_surjective_fiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:20:59.500495+00:00
-- url     : https://prove2.me/submissions/647c8831-f2a3-46a9-92bc-19ce1ff9780f

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_32.hex_5e.Thm_ColomboGeneralK2_finsetPairedShuffle_sign
import Theorems.hex_71.hex_1b.Thm_ColomboGeneralK2_naturalFinsetShuffle_sign
import Theorems.hex_3c.hex_2c.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_left
import Theorems.hex_66.hex_e3.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_right
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_ne
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_same
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.finsetPairedShuffle_sign
attribute [local simp] ColomboGeneralK2.naturalFinsetShuffle_sign
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_left
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_right
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply



set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2
theorem _root_.solution {m s : Nat} (S : LabelSet m s) :
    Function.Surjective (fun σ : Equiv.Perm (Fin m) ↦
      (⟨tupleOf S σ, tupleImage_tupleOf S σ⟩ :
        {x : InjectiveTuple m s // tupleImage x = S})) := by
  intro x
  let e := sortedPairEquiv S.1 (Finset.mem_powersetCard.mp S.2).2
  have himg : (tupleImage x.1).1 = S.1 := congrArg Subtype.val x.2
  let ex : Fin m ≃ S.1 :=
    Equiv.ofBijective (fun q ↦ ⟨x.1.1 q, by
      have hxmem : x.1.1 q ∈ (tupleImage x.1).1 := by
        change x.1.1 q ∈ Finset.univ.image x.1.1
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [himg] at hxmem
      exact hxmem⟩) ⟨by
        intro a b hab
        apply x.1.2
        exact congrArg Subtype.val hab, by
        intro y
        have hymem : y.1 ∈ (tupleImage x.1).1 := by
          rw [himg]
          exact y.2
        change y.1 ∈ Finset.univ.image x.1.1 at hymem
        obtain ⟨q, -, hq⟩ := Finset.mem_image.mp hymem
        exact ⟨q, Subtype.ext hq⟩⟩
  let σ : Equiv.Perm (Fin m) := ex.trans e.symm
  refine ⟨σ, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext q
  change (e (σ q)).1 = x.1.1 q
  simp [σ, ex]
  rfl
end ColomboGeneralK2
