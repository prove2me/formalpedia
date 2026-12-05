-- Prove2me | solution 1 for WeilConjectures.CompactTrace.baseChange_equiv_transport
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:49:08.455297+00:00
-- url     : https://prove2.me/submissions/73e66a29-1885-48c9-8101-a8187cacea6c

import Mathlib
import Definitions.hex_a1.hex_23.Def_WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CompactTrace.baseChange_equiv_transport`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.HigherDirectImage.Sp (tP)
open WeilConjectures.P1Proper.ElemFib (extTopEquiv)

namespace WeilConjectures.CompactTrace.RSSLttr

theorem cohomology_to_stalk_natural {Omega : Type} [Field Omega] [IsSepClosed Omega]
    {Y : Scheme.{0}} (c : Y ⟶ Spec (.of Omega)) (q : ℕ) {F G : SmallEtaleAbelianSheaf Y}
    (a : F ⟶ G) (x : F.H q) :
    (Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).sheafFiber.map
        ((higherDirectImage c q).map a) (cohomologyToStalk c q F x) =
      cohomologyToStalk c q G (Sheaf.H.map a q x) := by
  have hn := (Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).toPresheafFiber_naturality_apply
    ((higherDirectImage c q).map a).hom (topEtale _) (tP (𝟙 (Spec (.of Omega))))
    (WeilConjectures.PoincareDuality.TraceFK.higherGlobalSectionHom c q F
      ((extTopEquiv F q).symm x))
  have he : (extTopEquiv G q).symm (Sheaf.H.map a q x) =
      ((extTopEquiv F q).symm x).comp (Ext.mk₀ a) (add_zero q) := by
    change (Ext.mk₀ _).comp (x.comp (Ext.mk₀ a) (add_zero q)) (zero_add q) = _
    exact (Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add q)).symm
  exact hn.trans (congrArg
    (fun v => (Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).toPresheafFiber (topEtale _)
      (tP (𝟙 (Spec (.of Omega)))) ((higherDirectImage c q).obj G).obj v)
    ((WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection_coefficient c q a
      ((extTopEquiv F q).symm x)).trans
      (congrArg (WeilConjectures.PoincareDuality.TraceFK.higherGlobalSectionHom c q G) he.symm)))

end WeilConjectures.CompactTrace.RSSLttr

open WeilConjectures.CompactTrace.RSSLttr in
open WeilConjectures WeilConjectures.CompactTrace in

/-- Transport of a characterized base change isomorphism along isomorphisms of coefficients -/
theorem _root_.solution {P S : Scheme.{0}} (f : P ⟶ S)
    {Omega : Type} [Field Omega] [IsSepClosed Omega] (s : Spec (.of Omega) ⟶ S) (q : ℕ)
    {F F' : SmallEtaleAbelianSheaf P} (ψ : F ≅ F') {G G' : SmallEtaleAbelianSheaf (pullback f s)}
    (ι' : (smallEtalePullback (pullback.fst f s)).obj F' ≅ G')
    (e' : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage f q).obj F')) ≃+
      SmallEtaleCohomology (pullback f s) G' q)
    (h' : ∀ y, WeilConjectures.CompactTrace.cohomologyToStalk (pullback.snd f s) q _
      (Sheaf.H.map ι'.inv q (e' y)) = WeilConjectures.CompactTrace.stalkBaseChange f s q F' y)
    (ι : (smallEtalePullback (pullback.fst f s)).obj F ≅ G) :
    ∃ e : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage f q).obj F)) ≃+
        SmallEtaleCohomology (pullback f s) G q,
      ∀ y, WeilConjectures.CompactTrace.cohomologyToStalk (pullback.snd f s) q _
        (Sheaf.H.map ι.inv q (e y)) = WeilConjectures.CompactTrace.stalkBaseChange f s q F y := by
  let θ : G' ≅ G := ι'.symm ≪≫ (smallEtalePullback (pullback.fst f s)).mapIso ψ.symm ≪≫ ι
  let Hθ : SmallEtaleCohomology (pullback f s) G' q ≃+ SmallEtaleCohomology (pullback f s) G q :=
    { toFun := Sheaf.H.map θ.hom q
      invFun := Sheaf.H.map θ.inv q
      left_inv := fun x ↦ by
        rw [← Sheaf.H.map_comp_apply, θ.hom_inv_id, Sheaf.H.map_id_apply]
      right_inv := fun x ↦ by
        rw [← Sheaf.H.map_comp_apply, θ.inv_hom_id, Sheaf.H.map_id_apply]
      map_add' := map_add _ }
  let Fψ := ((Scheme.pointSmallEtale s).sheafFiber.mapIso
    ((higherDirectImage f q).mapIso ψ)).addCommGroupIsoToAddEquiv
  refine ⟨Fψ.trans (e'.trans Hθ), fun y ↦ ?_⟩
  change cohomologyToStalk (pullback.snd f s) q _ (Sheaf.H.map ι.inv q (Sheaf.H.map θ.hom q
    (e' (((Scheme.pointSmallEtale s).sheafFiber.map ((higherDirectImage f q).map ψ.hom)).hom y)))) = _
  have hm : θ.hom ≫ ι.inv = ι'.inv ≫ (smallEtalePullback (pullback.fst f s)).map ψ.inv := by
    simp [θ]
  rw [← Sheaf.H.map_comp_apply, hm, Sheaf.H.map_comp_apply, ← cohomology_to_stalk_natural, h']
  have hnat := ConcreteCategory.congr_hom
    ((WeilConjectures.CompactTrace.stalkBaseChangeNat f s q).naturality ψ.hom) y
  simp only [Functor.comp_map, ConcreteCategory.comp_apply] at hnat
  rw [hnat, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl
end

end
