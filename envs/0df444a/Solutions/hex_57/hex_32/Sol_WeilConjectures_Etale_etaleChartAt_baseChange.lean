-- Prove2me | solution 1 for WeilConjectures.Etale.etaleChartAt_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:52:24.420752+00:00
-- url     : https://prove2.me/submissions/8ff895a2-a390-4ea8-9414-95656fe769c9

import Mathlib
import Definitions.hex_bb.hex_b4.Def_WeilConjectures_Etale_EtaleChartAtHeavy
import Theorems.hex_35.hex_53.Thm_WeilConjectures_Etale_etaleChartTopLevels_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etaleChartAt_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

private theorem deg_bc (ℓ : ℕ) [Fact ℓ.Prime] {X S X' S' : Scheme.{0}} {f : X ⟶ S} {f' : X' ⟶ S'}
    (c : Model f) (c' : Model f') {vX : X' ⟶ X} {vP : c'.P ⟶ c.P} {s : S' ⟶ S}
    (hJ : IsPullback vX c'.j c.j vP) (hP : IsPullback vP c'.p c.p s) (n n' : ℕ) (hn : n = n') (ν : ℕ) :
    (smallEtalePullback s).map ((eqToHom (congrArg (fun k => CurveTr.Dsh ℓ X ⋙ higher c k) hn)).app ν) ≫
        (higherShriekBaseChangeLevels ℓ c.j c.p c'.j c'.p hJ hP n').app ν =
      (higherShriekBaseChangeLevels ℓ c.j c.p c'.j c'.p hJ hP n).app ν ≫
        (eqToHom (congrArg (fun k => CurveTr.Dsh ℓ X' ⋙ higher c' k) hn)).app ν := by
  subst hn
  simp only [eqToHom_refl, NatTrans.id_app, Category.comp_id]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

private theorem at_eq (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A A' : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (e : ℕ)
    (u : Spec (.of A') ⟶ Spec (.of A)) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (m : Model u) [IsFinite m.p] (hm : LocallyProjective K m.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p)
    (c : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A'))) ≫ u))
    (hc : LocallyProjective K c.p) :
    etaleChartAt ℓ hℓ A A' e u m hm C' hC' (Eq.refl _) c hc =
      eqToHom (congrArg (fun k => CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A'))) ⋙
        higher c k) (by rw [Nat.zero_add] : 2 * e = 2 * (0 + e))) ≫
        etaleChartTopLevels ℓ hℓ A A' e u m hm C' hC' c hc :=
  rfl

private theorem at_app (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A A' : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (e : ℕ)
    (u : Spec (.of A') ⟶ Spec (.of A)) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (m : Model u) [IsFinite m.p] (hm : LocallyProjective K m.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p)
    (c : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A'))) ≫ u))
    (hc : LocallyProjective K c.p) (ν : ℕ) :
    (etaleChartAt ℓ hℓ A A' e u m hm C' hC' (Eq.refl _) c hc).app ν =
      (eqToHom (congrArg (fun k => CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A'))) ⋙
        higher c k) (by rw [Nat.zero_add] : 2 * e = 2 * (0 + e)))).app ν ≫
        (etaleChartTopLevels ℓ hℓ A A' e u m hm C' hC' c hc).app ν := by
  rw [at_eq, NatTrans.comp_app]

set_option backward.isDefEq.respectTransparency.types false in

/-- (Var 2) of the étale side of (2.9.3) -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {A A' B B' : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A']
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [CommRing B'] [Algebra K B'] [Algebra.FiniteType K B']
    (φ : A →ₐ[K] B) (φ' : A' →ₐ[K] B') (e : ℕ)
    (u : Spec (.of A') ⟶ Spec (.of A)) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (m : Model u) [IsFinite m.p] (hm : LocallyProjective K m.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p)
    {f : Spec (.of (MvPolynomial (Fin e) A')) ⟶ Spec (.of A)}
    (hf : Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A'))) ≫ u = f)
    (c : Model f) (hc : LocallyProjective K c.p)
    (uB : Spec (.of B') ⟶ Spec (.of B)) [Flat uB] [LocallyOfFinitePresentation uB] [LocallyQuasiFinite uB]
    (mB : Model uB) [IsFinite mB.p] (hmB : LocallyProjective K mB.p)
    (CB : Model (Spec.map (CommRingCat.ofHom (algebraMap B' (MvPolynomial (Fin e) B')))))
    (hCB : LocallyProjective K CB.p)
    {fB : Spec (.of (MvPolynomial (Fin e) B')) ⟶ Spec (.of B)}
    (hfB : Spec.map (CommRingCat.ofHom (algebraMap B' (MvPolynomial (Fin e) B'))) ≫ uB = fB)
    (cB : Model fB) (hcB : LocallyProjective K cB.p)
    {vQ : mB.P ⟶ m.P} {vPC : CB.P ⟶ C'.P} {vPc : cB.P ⟶ c.P}
    (hK : IsPullback (Spec.map (CommRingCat.ofHom φ'.toRingHom)) mB.j m.j vQ)
    (hQ : IsPullback vQ mB.p m.p (Spec.map (CommRingCat.ofHom φ.toRingHom)))
    (hJC : IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) φ'.toRingHom)))
      CB.j C'.j vPC)
    (hPC : IsPullback vPC CB.p C'.p (Spec.map (CommRingCat.ofHom φ'.toRingHom)))
    (hJc : IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) φ'.toRingHom)))
      cB.j c.j vPc)
    (hPc : IsPullback vPc cB.p c.p (Spec.map (CommRingCat.ofHom φ.toRingHom))) (ν : ℕ) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))).map
        ((etaleChartAt ℓ hℓ A A' e u m hm C' hC' hf c hc).app ν) ≫
        (constIso (Spec.map (CommRingCat.ofHom φ.toRingHom)) ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ c.j c.p cB.j cB.p hJc hPc (2 * e)).app ν ≫
        (etaleChartAt ℓ hℓ B B' e uB mB hmB CB hCB hfB cB hcB).app ν := by
  subst hf hfB
  have hb := etaleChartTopLevels_baseChange ℓ hℓ φ φ' e u m hm C' hC' c hc uB mB hmB CB hCB cB hcB
    hK hQ hJC hPC hJc hPc ν
  have key := deg_bc ℓ c cB hJc hPc (2 * e) (2 * (0 + e)) (by rw [Nat.zero_add]) ν
  rw [at_app, at_app, Functor.map_comp, Category.assoc, hb, ← Category.assoc, key, Category.assoc]

end WeilConjectures.Etale
end

end
