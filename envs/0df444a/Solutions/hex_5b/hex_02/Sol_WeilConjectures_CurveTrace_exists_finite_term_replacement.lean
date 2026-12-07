-- Prove2me | solution 1 for WeilConjectures.CurveTrace.exists_finite_term_replacement
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:57:58.655251+00:00
-- url     : https://prove2.me/submissions/50a883be-bc60-46d1-8eb4-db75b91f7d5b

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Order.Minimal
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_fc.hex_1a.Def_WeilConjectures_CurveTrace_PerfectSingleCancellation
import Theorems.hex_e7.hex_f9.Thm_WeilConjectures_CurveTrace_CancellationAlgebra_exists_contraction
import Theorems.hex_8e.hex_4d.Thm_WeilConjectures_CurveTrace_GroupAlgebra_exists_finite_injective_summand

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.exists_finite_term_replacement`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

variable (n : ℕ) [NeZero n] (G : Type) [Group G] [Finite G]
  (K : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ) (q : ℤ)

/-- Replacing one term of an injective complex by a finite one -/
theorem _root_.solution
    (hinj : ∀ i, Injective (K.X i))
    (hcycles : Finite (LinearMap.ker (K.d q (q + 1)).hom)) :
    ∃ (L : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ)
      (e : HomotopyEquiv L K), e.hom ≫ e.inv = 𝟙 L ∧
        Finite (L.X q) ∧ (∀ i, Injective (L.X i)) ∧
          (∀ i, i ≠ q → i ≠ q + 1 → Nonempty (L.X i ≅ K.X i)) := by
  let A := MonoidAlgebra (ZMod n) G
  let I := K.X q
  let S := LinearMap.ker (K.d q (q + 1)).hom
  let : Finite S := hcycles
  let : Injective I := hinj q
  let : Module.Injective A I := Module.injective_module_of_injective_object A I
  obtain ⟨T, hST, hfiniteT, hT⟩ := GroupAlgebra.exists_finite_injective_summand n G I S
  let : Finite T := hfiniteT
  let : Module.Injective A T := hT
  obtain ⟨r, hr⟩ := Module.Injective.extension_property A T T I T.subtype Subtype.val_injective LinearMap.id
  obtain ⟨h, hh, hfinite⟩ := CancellationAlgebra.exists_contraction I T r hr
    (K.X (q + 1)) (K.d q (q + 1)).hom hST
  have hh' : ModuleCat.ofHom h ≫ K.d q (q + 1) ≫ ModuleCat.ofHom h = ModuleCat.ofHom h := by
    apply ModuleCat.hom_ext
    exact hh
  obtain ⟨L, e, hsplit, hprojector⟩ := SingleCancellation.exists_replacement K q (ModuleCat.ofHom h) hh'
  have hsplitTerm (i : ℤ) : e.hom.f i ≫ e.inv.f i = 𝟙 (L.X i) :=
    congrArg (fun f : L ⟶ L => f.f i) hsplit
  have hcomponent : (e.inv.f q ≫ e.hom.f q).hom =
      LinearMap.id - h.comp (K.d q (q + 1)).hom := by
    have hc := congrArg (fun f : K ⟶ K => f.f q) hprojector
    simp only [HomologicalComplex.comp_f, SingleCancellation.projector,
      HomologicalComplex.sub_f_apply, HomologicalComplex.id_f,
      SingleCancellation.nullMap_f_first] at hc
    exact congrArg ModuleCat.Hom.hom hc
  have hf : Finite (L.X q) := by
    let : Finite (e.inv.f q ≫ e.hom.f q).hom.range := by rw [hcomponent]; exact hfinite
    exact Finite.of_equiv _ (splitRangeEquiv (L.X q) (K.X q)
      (e.hom.f q) (e.inv.f q) (hsplitTerm q)).symm.toEquiv
  refine ⟨L, e, hsplit, hf, ?_, ?_⟩
  · intro i
    let : Injective (K.X i) := hinj i
    exact (⟨e.hom.f i, e.inv.f i, hsplitTerm i⟩ : Retract (L.X i) (K.X i)).injective
  · intro i hi hi'
    have hc := congrArg (fun f : K ⟶ K => f.f i) hprojector
    simp only [HomologicalComplex.comp_f, SingleCancellation.projector,
      HomologicalComplex.sub_f_apply, HomologicalComplex.id_f,
      SingleCancellation.nullMap_f_other K q (ModuleCat.ofHom h) i hi hi', sub_zero] at hc
    exact ⟨⟨e.hom.f i, e.inv.f i, hsplitTerm i, hc⟩⟩

end WeilConjectures.CurveTrace
end

end
