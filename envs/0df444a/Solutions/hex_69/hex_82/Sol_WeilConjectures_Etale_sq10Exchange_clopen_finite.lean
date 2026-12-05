-- Prove2me | solution 1 for WeilConjectures.Etale.sq10Exchange_clopen_finite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:09:42.069741+00:00
-- url     : https://prove2.me/submissions/c8baae55-4ffd-46c4-8749-d0e66ec59ff6

import Mathlib
import Definitions.hex_8a.hex_c2.Def_WeilConjectures_Etale_Sq10Restrict
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
import Theorems.hex_e7.hex_0f.Thm_WeilConjectures_Etale_kappa_sec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.sq10Exchange_clopen_finite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (restrCartesianPushforwardIso)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

private theorem unit_shriekId {X : Scheme.{0}} (Z : SmallEtaleAbelianSheaf X) :
    (shriekAdj (𝟙 X)).unit.app Z ≫ (restrIdIso X).hom.app ((shriek (𝟙 X)).obj Z) = (shriekIdIso X).inv.app Z := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app (shriekAdj (𝟙 X))
    (Adjunction.id.ofNatIsoRight (restrIdIso X).symm) Z
  have hn := (restrIdIso X).hom.naturality ((shriekIdIso X).hom.app Z)
  simp only [Functor.id_map] at hn
  rw [← cancel_mono ((shriekIdIso X).hom.app Z), Iso.inv_hom_id_app, Category.assoc, ← hn,
    ← Category.assoc]
  erw [h]
  simp

private theorem kappa_gen {M X Q : Scheme.{0}} (s : M ⟶ X) (k : X ⟶ Q) [IsOpenImmersion k] [IsClosedImmersion k]
    (H : IsPullback (𝟙 M) s (s ≫ k) k) (G : SmallEtaleAbelianSheaf M) :
    (restrCartesianPushforwardIso k (s ≫ k) s (𝟙 M) H.flip).inv.app G =
      (smallEtalePushforward s).map ((restrIdIso M).hom.app G) ≫
        (ShriekFin.rho k).inv.app ((smallEtalePushforward s).obj G) ≫
        (restr k).map ((smallEtalePushforwardComp s k).hom.app G) := by
  rw [← WeilConjectures.Etale.kappa_sec s k H G, Category.assoc, Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

private theorem ctsFinal {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (J : 𝒞 ⥤ 𝒟) {A B B' B'' : 𝒞} {T T' : 𝒟}
    {a : A ⟶ B} {ρi : B ⟶ B'} {R : B' ⟶ B''} {ε' : J.obj B'' ⟶ T} {ε : J.obj B' ⟶ T'} {pt : T' ⟶ T}
    (hc : J.map R ≫ ε' = ε ≫ pt) :
    J.map (a ≫ ρi ≫ R) ≫ ε' = J.map a ≫ (J.map ρi ≫ ε) ≫ pt := by
  rw [J.map_comp, J.map_comp, Category.assoc, Category.assoc, hc]
  simp only [Category.assoc]

set_option maxHeartbeats 400000 in

/-- The exchange map of the square $(1,s,sk,k)$ for an open and closed immersion $k$ -/
theorem _root_.solution {U M X Q : Scheme.{0}} (v : U ⟶ M) [IsOpenImmersion v] (s : M ⟶ X)
    (k : X ⟶ Q) [IsOpenImmersion k] [IsClosedImmersion k] (H : IsPullback (𝟙 M) s (s ≫ k) k)
    (F : SmallEtaleAbelianSheaf U) :
    (sq10Exchange v (𝟙 M) s (s ≫ k) k H).app F =
      (shriek k).map ((higherDirectImageZeroIso s).hom.app ((shriek v).obj F)) ≫
        (ShriekFin.clopenIso k).hom.app ((smallEtalePushforward s).obj ((shriek v).obj F)) ≫
        (smallEtalePushforwardComp s k).hom.app ((shriek v).obj F) ≫
        (smallEtalePushforward (s ≫ k)).map ((shriekIdIso M).inv.app ((shriek v).obj F) ≫
          (shriekCompIso v (𝟙 M)).inv.app F) := by
  have hθ : (sq10Exchange v (𝟙 M) s (s ≫ k) k H).app F =
      (shriek k).map ((sq10Restrict v (𝟙 M) s (s ≫ k) k H).hom.app F) ≫
        (shriekAdj k).counit.app ((smallEtalePushforward (s ≫ k)).obj ((shriek (v ≫ 𝟙 M)).obj F)) := by
    simp [sq10Exchange]
  have hsR : (sq10Restrict v (𝟙 M) s (s ≫ k) k H).hom.app F =
      (higherDirectImageZeroIso s).hom.app ((shriek v).obj F) ≫
        (smallEtalePushforward s).map ((shriekAdj (𝟙 M)).unit.app ((shriek v).obj F)) ≫
        (smallEtalePushforward s).map ((restr (𝟙 M)).map ((shriekCompIso v (𝟙 M)).inv.app F)) ≫
        (restrCartesianPushforwardIso k (s ≫ k) s (𝟙 M) H.flip).inv.app ((shriek (v ≫ 𝟙 M)).obj F) := by
    simp [sq10Restrict]
  have hα : (ShriekFin.clopenIso k).hom.app ((smallEtalePushforward s).obj ((shriek v).obj F)) =
      (shriek k).map ((ShriekFin.rho k).inv.app ((smallEtalePushforward s).obj ((shriek v).obj F))) ≫
        (shriekAdj k).counit.app ((smallEtalePushforward k).obj
          ((smallEtalePushforward s).obj ((shriek v).obj F))) := rfl
  have n2 := (restrIdIso M).hom.naturality ((shriekCompIso v (𝟙 M)).inv.app F)
  have us := unit_shriekId ((shriek v).obj F)
  have n3 := (ShriekFin.rho k).inv.naturality ((smallEtalePushforward s).map
    ((shriekIdIso M).inv.app ((shriek v).obj F) ≫ (shriekCompIso v (𝟙 M)).inv.app F))
  have n4 := (smallEtalePushforwardComp s k).hom.naturality
    ((shriekIdIso M).inv.app ((shriek v).obj F) ≫ (shriekCompIso v (𝟙 M)).inv.app F)
  have hcn := (shriekAdj k).counit.naturality ((smallEtalePushforwardComp s k).hom.app ((shriek v).obj F) ≫
    (smallEtalePushforward (s ≫ k)).map ((shriekIdIso M).inv.app ((shriek v).obj F) ≫
      (shriekCompIso v (𝟙 M)).inv.app F))
  simp only [Functor.id_map, Functor.comp_map, Functor.id_obj] at n2 n3 n4 hcn
  have e1 : (smallEtalePushforward s).map ((shriekAdj (𝟙 M)).unit.app ((shriek v).obj F)) ≫
      (smallEtalePushforward s).map ((restr (𝟙 M)).map ((shriekCompIso v (𝟙 M)).inv.app F)) ≫
      (smallEtalePushforward s).map ((restrIdIso M).hom.app ((shriek (v ≫ 𝟙 M)).obj F)) =
      (smallEtalePushforward s).map ((shriekIdIso M).inv.app ((shriek v).obj F) ≫
        (shriekCompIso v (𝟙 M)).inv.app F) := by
    rw [← Functor.map_comp, ← Functor.map_comp, n2]
    erw [reassoc_of% us]
  have K : (sq10Restrict v (𝟙 M) s (s ≫ k) k H).hom.app F =
      (higherDirectImageZeroIso s).hom.app ((shriek v).obj F) ≫
        (ShriekFin.rho k).inv.app ((smallEtalePushforward s).obj ((shriek v).obj F)) ≫
        (restr k).map ((smallEtalePushforwardComp s k).hom.app ((shriek v).obj F) ≫
          (smallEtalePushforward (s ≫ k)).map ((shriekIdIso M).inv.app ((shriek v).obj F) ≫
            (shriekCompIso v (𝟙 M)).inv.app F)) := by
    rw [hsR, kappa_gen s k H]
    rw [reassoc_of% e1]
    erw [reassoc_of% n3]
    rw [← Functor.map_comp, n4]
  rw [hθ, K, hα]
  exact ctsFinal _ hcn

end WeilConjectures.Etale
end

end
