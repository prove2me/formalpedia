-- Prove2me | solution 1 for WeilConjectures.Etale.RSL.isConstructibleTorsion_bcHigher_shriekGen
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:40:41.852926+00:00
-- url     : https://prove2.me/submissions/6831c559-cf77-427f-9f93-0664e4f2c4a1

import Mathlib
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore
import Theorems.hex_1e.hex_4a.Thm_WeilConjectures_Etale_isConstructibleTorsion_RfShriek_higher_elemFib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RSL.isConstructibleTorsion_bcHigher_shriekGen`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.P1Proper.ElemFib WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures WeilConjectures.Etale in

/-- Constructibility of $R^qf'_!(j_!\Lambda)$ on a relative curve -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [PerfectField K] (hℓ : (ℓ : K) ≠ 0) {B : Type} [CommRing B]
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    {C : Type} [CommRing C] [Algebra K C] [Algebra.FiniteType K C] (φ : B →+* C)
    {V : Scheme.{0}} (j : V ⟶ bcW D e φ) [Etale j] [IsAffine V] (ν q : ℕ) :
    IsConstructibleTorsion ((bcHigher D e φ q).obj (WeilConjectures.PoincareDuality.shriekGen ℓ j ν)) := by
  let _ : Algebra B C := φ.toAlgebra
  have hE : IsOpenImmersion (bcE D e φ) :=
    inferInstanceAs (IsOpenImmersion (pullback.snd e (pullback.fst D.f _)))
  have h0 : IsAffineHom (pullback.fst D.f (Spec.map (CommRingCat.ofHom φ))) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  have h1 : IsAffineHom (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φ)))) :=
    MorphismProperty.pullback_fst _ _ h0
  have hW' : IsAffine (bcW D e φ) :=
    isAffine_of_isAffineHom (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φ))))
  have hqc : QuasiCompact (bcE D e φ ≫ (D.bc C).f) := inferInstance
  have hqs : QuasiSeparated (D.bc C).f := ElemFibData.quasiSeparated_f (D.bc C)
  have hqcE : QuasiCompact (bcE D e φ) := @QuasiCompact.of_comp _ _ _ (bcE D e φ) (D.bc C).f hqc hqs
  have hsep : IsSeparated j := IsSeparated.of_isAffineHom j
  have hunit : IsUnit (ℓ : C) := by simpa using hℓ.isUnit.map (algebraMap K C)
  exact @WeilConjectures.Etale.isConstructibleTorsion_RfShriek_higher_elemFib ℓ _ K _ _ C _ _ _
    hunit (D.bc C) _ _ (bcE D e φ) hE hqcE j _ hsep inferInstance ν q

end
