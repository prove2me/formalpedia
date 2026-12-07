-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.coefficientExtension_bijective_in_proper_curve_model
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:04:47.442458+00:00
-- url     : https://prove2.me/submissions/dac699d0-3e1b-49be-b73c-e973cef59377

import Mathlib
import Definitions.hex_af.hex_81.Def_WeilConjectures_CurveTrace_Nonreduced_IntegerTensorRight
import Theorems.hex_ef.hex_d0.Thm_WeilConjectures_PoincareDuality_TraceFK_compactH_preservesCoproductLarge
import Theorems.hex_97.hex_c9.Thm_WeilConjectures_CurveTrace_Nonreduced_coefficientExtension_integers_bijective
import Theorems.hex_02.hex_33.Thm_WeilConjectures_CurveTrace_Nonreduced_coefficientTwist_nsmul_id_eq_zero
import Theorems.hex_26.hex_69.Thm_WeilConjectures_CurveTrace_Nonreduced_compactH_two_preserves_torsion_cokernel
import Theorems.hex_d1.hex_12.Thm_WeilConjectures_CurveTrace_Nonreduced_isIso_app_of_free_abelian_presentations

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.coefficientExtension_bijective_in_proper_curve_model`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.CurveTrace.Nonreduced.coefficientPresheafMap from Definitions.hex_af.hex_81.Def_WeilConjectures_CurveTrace_Nonreduced_IntegerTensorRight
set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open scoped TensorProduct

namespace WeilConjectures.CurveTrace.Nonreduced
open private coefficientPresheafMap from Definitions.hex_af.hex_81.Def_WeilConjectures_CurveTrace_Nonreduced_IntegerTensorRight

theorem coefficientInsertion_naturality
    (X : Scheme.{0}) (n : ℕ) {A B : Ab.{1}} (f : A ⟶ B) (a : A) :
    coefficientInsertion X n A a ≫ (coefficientTwistFunctor X n).map f =
      coefficientInsertion X n B (f a) := by
  let P := coefficientPresheaf X n A
  let Q := coefficientPresheaf X n B
  let v := coefficientPresheafMap X n f
  let J := smallEtaleSiteTopology X
  have h := NatTrans.congr_app ((toSheafification J Ab.{1}).naturality v)
  ext V x
  have hV := ConcreteCategory.congr_hom (h V) (a ⊗ₜ[ℤ] x)
  change (sheafifyMap J v).app V ((toSheafify J P).app V (a ⊗ₜ[ℤ] x)) =
    (toSheafify J Q).app V (f a ⊗ₜ[ℤ] x)
  exact hV.symm

end WeilConjectures.CurveTrace.Nonreduced
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (compactH compactH_preservesCoproductLarge)
open scoped TensorProduct

namespace WeilConjectures.CurveTrace.Nonreduced

set_option backward.isDefEq.respectTransparency.types false in
private def coefficientExtensionNat {X P : Scheme.{0}} (j : X ⟶ P)
    [IsOpenImmersion j] (n : ℕ) :
    integerTensorRight (AddCommGrpCat.of (HcTwo j n)) ⟶ coefficientTwistFunctor X n ⋙ compactH j 2 where
  app F := AddCommGrpCat.ofHom (coefficientExtension j n F)
  naturality {A B} f := by
    let H := compactH j 2
    let T := coefficientTwistFunctor X n
    ext z
    let m : coefficientTwist X n A ⟶ coefficientTwist X n B := T.map f
    let L := TensorProduct.map f.hom.toIntLinearMap
      (LinearMap.id : HcTwo j n →ₗ[ℤ] HcTwo j n)
    have h (z : A ⊗[ℤ] HcTwo j n) :
        coefficientExtension j n B (L z) =
          (H.map m).hom (coefficientExtension j n A z) := by
      refine TensorProduct.induction_on z ?_ (fun a u => ?_) (fun x y hx hy => ?_)
      · rw [L.map_zero, (coefficientExtension j n B).map_zero,
          (coefficientExtension j n A).map_zero, (H.map m).hom.map_zero]
      · change H.map (coefficientInsertion X n B (f a)) u =
          H.map m (H.map (coefficientInsertion X n A a) u)
        let i := coefficientInsertion X n A a
        have hNat : i ≫ m = coefficientInsertion X n B (f a) :=
          coefficientInsertion_naturality X n f a
        exact (congrArg (fun v => H.map v u) hNat.symm).trans
          (ConcreteCategory.congr_hom (H.map_comp i m) u)
      · rw [L.map_add, (coefficientExtension j n B).map_add,
          (coefficientExtension j n A).map_add, (H.map m).hom.map_add, hx, hy]
    exact h z

private theorem coefficientTwist_comp_preserves_coproduct {X P : Scheme.{0}} (j : X ⟶ P)
    [IsOpenImmersion j] [CompactSpace P] [QuasiSeparatedSpace P] (n : ℕ)
    {I : Type 1} (F : I → Ab.{1}) :
    PreservesColimit (Discrete.functor F) (coefficientTwistFunctor X n ⋙ compactH j 2) := by
  let T := coefficientTwistFunctor X n
  let H := compactH j 2
  let D := Discrete.functor F
  have : HasColimit (D ⋙ T) := ⟨⟨T.mapCocone (colimit.cocone D),
    isColimitOfPreserves T (colimit.isColimit D)⟩⟩
  let e := Discrete.compNatIsoDiscrete F T
  have : HasCoproduct (T.obj ∘ F) := hasColimit_of_iso e.symm
  have : PreservesColimit (D ⋙ T) H :=
    letI := compactH_preservesCoproductLarge j 2 (T.obj ∘ F)
    preservesColimit_of_iso_diagram H e.symm
  exact inferInstanceAs (PreservesColimit (Discrete.functor F) (T ⋙ H))

private theorem coefficientTwist_comp_preserves_cokernel
    {K : Type} [Field K] [IsAlgClosed K] {X P : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hDim : topologicalKrullDim X ≤ 1) (n : ℕ) (hn : (n : K) ≠ 0)
    {A B : Ab.{1}} (f : A ⟶ B) :
    PreservesColimit (parallelPair f 0) (coefficientTwistFunctor X n ⋙ compactH j 2) := by
  let T := coefficientTwistFunctor X n
  let H := compactH j 2
  let e : parallelPair f 0 ⋙ T ≅ parallelPair (T.map f) 0 :=
    parallelPairIsoMk (Iso.refl _) (Iso.refl _) (by simp) (by simp)
  have : PreservesColimit (parallelPair (T.map f) 0) H :=
    compactH_two_preserves_torsion_cokernel j p hDim n hn (T.map f)
      (coefficientTwist_nsmul_id_eq_zero X n A) (coefficientTwist_nsmul_id_eq_zero X n B)
  have : PreservesColimit (parallelPair f 0 ⋙ T) H := preservesColimit_of_iso_diagram H e.symm
  exact inferInstanceAs (PreservesColimit (parallelPair f 0) (T ⋙ H))

/-- The coefficient extension $F\otimes H^2_c(X,\mu_n)\to H^2_c(X,F(1))$ is bijective for a curve -/
theorem _root_.solution
    {K : Type} [Field K] [IsAlgClosed K] {X P : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hDim : topologicalKrullDim X ≤ 1) (n : ℕ) (hn : (n : K) ≠ 0)
    (F : Type 1) [AddCommGroup F] :
    Function.Bijective (coefficientExtension j n F) := by
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace P := quasiSeparatedSpace_of_quasiSeparated p
  let L := integerTensorRight (AddCommGrpCat.of (HcTwo j n))
  let H := coefficientTwistFunctor X n ⋙ compactH j 2
  let τ := coefficientExtensionNat j n
  have hZ : IsIso (τ.app (AddCommGrpCat.of (ULift.{1} ℤ))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (coefficientExtension_integers_bijective j n)
  have hτ : IsIso (τ.app (AddCommGrpCat.of F)) := isIso_app_of_free_abelian_presentations τ
    (fun I => inferInstanceAs (PreservesColimit _ L))
    (fun I => coefficientTwist_comp_preserves_coproduct j n _)
    (fun f => inferInstanceAs (PreservesColimit _ L))
    (fun f => coefficientTwist_comp_preserves_cokernel j p hDim n hn f)
    (AddCommGrpCat.of F)
  exact ConcreteCategory.bijective_of_isIso (τ.app (AddCommGrpCat.of F))

end WeilConjectures.CurveTrace.Nonreduced
end

end
