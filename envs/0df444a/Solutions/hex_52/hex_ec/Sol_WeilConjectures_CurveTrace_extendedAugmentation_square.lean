-- Prove2me | solution 1 for WeilConjectures.CurveTrace.extendedAugmentation_square
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:39.061757+00:00
-- url     : https://prove2.me/submissions/84c1fdb4-54dd-46fd-a08a-86a4e0abda58

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Definitions.hex_f3.hex_a6.Def_WeilConjectures_CurveTrace_ExtendedAugmentation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.extendedAugmentation_square`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type*} [Category* C] [Abelian C]
  {A B : C} {K L : CochainComplex C ℕ}
  (s : (CochainComplex.single₀ C).obj A ⟶ K)
  (t : (CochainComplex.single₀ C).obj B ⟶ L)
  (a : A ⟶ B) (φ : K ⟶ L)
  (h : s ≫ φ = (CochainComplex.single₀ C).map a ≫ t)

include h in
/-- Augmentations extended from ℕ-indexed to ℤ-indexed complexes are natural -/
theorem _root_.solution :
    extendedAugmentation s ≫ extendMap φ ComplexShape.embeddingUpNat =
      (CochainComplex.singleFunctor C 0).map a ≫ extendedAugmentation t := by
  apply from_single_hom_ext
  have h₀ := congrArg (fun z => z.f 0) h
  simp only [comp_f, CochainComplex.single₀_map_f_zero] at h₀
  simp only [extendedAugmentation, comp_f, extendSingleIso_inv_f]
  rw [extendMap_f s ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl,
    extendMap_f φ ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl,
    extendMap_f t ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl]
  rw [show ((CochainComplex.singleFunctor C 0).map a).f 0 =
    (singleObjXSelf (ComplexShape.up ℤ) 0 A).hom ≫ a ≫
      (singleObjXSelf (ComplexShape.up ℤ) 0 B).inv from single_map_f_self (ComplexShape.up ℤ) 0 a]
  apply (cancel_epi (singleObjXSelf (ComplexShape.up ℤ) 0 A).inv).1
  apply (cancel_mono (L.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).hom).1
  simp only [CochainComplex.single₀, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  simpa [singleObjXSelf, singleObjXIsoOfEq, HomologicalComplex.single,
    eqToIso, Category.assoc] using h₀

end WeilConjectures.CurveTrace
end

end
