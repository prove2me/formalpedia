-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.CurveDu.H_map_shriek_iotaQ_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:21.925035+00:00
-- url     : https://prove2.me/submissions/b48b360e-4ce8-4767-ba01-53f566a09f59

import Mathlib
import Definitions.hex_5a.hex_0b.Def_WeilConjectures_PoincareDuality_CurveDualityAuxHeavy
import Theorems.hex_f7.hex_1f.Thm_WeilConjectures_PoincareDuality_CurveDu_H_map_iotaQ_injective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.CurveDu.H_map_shriek_iotaQ_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.CurveDu

open WeilConjectures.Etale WeilConjectures.PoincareDuality.ExtQ WeilConjectures.PoincareDuality.CurveTr

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

lemma gamma_nat {A B : Ab.{1}} (f : A ⟶ B) :
    (constantSheaf (smallEtaleSiteTopology (openCompl i).toScheme) Ab.{1}).map f ≫
        (((restrIsoPullback (jCompl i)).app _) ≪≫ constIso (jCompl i) B).symm.hom =
      (((restrIsoPullback (jCompl i)).app _) ≪≫ constIso (jCompl i) A).symm.hom ≫
        (restr (jCompl i)).map ((constantSheaf (smallEtaleSiteTopology Cb) Ab.{1}).map f) := by
  simp only [Iso.trans_symm, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, constIso]
  rw [NatTrans.naturality_assoc, Functor.comp_map, NatTrans.naturality]
  exact (Category.assoc _ _ _).symm

lemma sq (ν : ℕ) :
    (shriek (jCompl i)).map (ιX ℓ (openCompl i).toScheme ν) ≫
        ((eUA i (qAb ℓ)).hom ≫ (shriekAdj (jCompl i)).counit.app (qSh ℓ Cb)) =
      ((eUA i (Lam.{0} ℓ ν)).hom ≫ (shriekAdj (jCompl i)).counit.app (const Cb (Lam.{0} ℓ ν))) ≫
        ιX ℓ Cb ν := by
  simp only [eUA, Functor.mapIso_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, gamma_nat, Functor.map_comp_assoc]
  congr 1
  exact (shriekAdj (jCompl i)).counit.naturality (ιX ℓ Cb ν)

lemma eA_apply (A : Ab.{1}) (x) :
    eA c i A x = Sheaf.H.map ((eUA i A).hom ≫ (shriekAdj (jCompl i)).counit.app (const Cb A)) 2 x :=
  (Sheaf.H.map_comp_apply (n := 2) (eUA i A).hom
    ((shriekAdj (jCompl i)).counit.app (const Cb A)) x).symm

include c in

/-- Degree-two compactly supported cohomology, finite and divisible -/
theorem _root_.solution (hℓ : (ℓ : K) ≠ 0) (ν : ℕ) :
    Function.Injective
      (Sheaf.H.map ((shriek (jCompl i)).map (ιX ℓ (openCompl i).toScheme ν)) 2) := by
  have hsq : ∀ x, eA c i (qAb ℓ)
      (Sheaf.H.map ((shriek (jCompl i)).map (ιX ℓ (openCompl i).toScheme ν)) 2 x) =
        Sheaf.H.map (ιX ℓ Cb ν) 2 (eA c i (Lam.{0} ℓ ν) x) := by
    intro x
    have e1 := Sheaf.H.map_comp_apply (n := 2)
      ((shriek (jCompl i)).map (ιX ℓ (openCompl i).toScheme ν))
      ((eUA i (qAb ℓ)).hom ≫ (shriekAdj (jCompl i)).counit.app (qSh ℓ Cb)) x
    have e2 := Sheaf.H.map_comp_apply (n := 2)
      ((eUA i (Lam.{0} ℓ ν)).hom ≫ (shriekAdj (jCompl i)).counit.app (const Cb (Lam.{0} ℓ ν)))
      (ιX ℓ Cb ν) x
    rw [eA_apply, eA_apply, ← e1, ← e2, sq]
  intro a b hab
  apply (eA c i (Lam.{0} ℓ ν)).injective
  apply H_map_iotaQ_injective ℓ c hℓ ν
  rw [← hsq, ← hsq, hab]

end WeilConjectures.PoincareDuality.CurveDu
end

end
