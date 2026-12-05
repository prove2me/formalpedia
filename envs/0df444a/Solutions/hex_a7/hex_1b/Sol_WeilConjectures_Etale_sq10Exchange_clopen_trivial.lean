-- Prove2me | solution 1 for WeilConjectures.Etale.sq10Exchange_clopen_trivial
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:09:43.224795+00:00
-- url     : https://prove2.me/submissions/2aaa00c3-c83b-4cc9-818a-046a656b6d87

import Mathlib
import Definitions.hex_8a.hex_c2.Def_WeilConjectures_Etale_Sq10Restrict
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
import Theorems.hex_c5.hex_20.Thm_WeilConjectures_Etale_kappa_transpose

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.sq10Exchange_clopen_trivial`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Pasting
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "adj" => smallEtalePullbackPushforwardAdjunction

theorem unit_pullId {X : Scheme.{0}} (F : SmallEtaleAbelianSheaf X) :
    (adj (𝟙 X)).unit.app F ≫ (smallEtalePushforward (𝟙 X)).map ((smallEtalePullbackId X).hom.app F) =
      (smallEtalePushforwardId X).inv.app F := by
  have k := unit_conjugateEquiv Adjunction.id (adj (𝟙 X)) (smallEtalePullbackId X).hom F
  have e : conjugateEquiv Adjunction.id (adj (𝟙 X)) (smallEtalePullbackId X).hom =
      (smallEtalePushforwardId X).inv :=
    Adjunction.conjugateEquiv_leftAdjointIdIso_hom _ _
  rw [e] at k
  simpa using k.symm

end WeilConjectures.CurveTrace.ParallelComponents.Pasting
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (restrCartesianPushforwardIso unit_pullId)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

private theorem restrIdIso_transpose {X : Scheme.{0}} (G : SmallEtaleAbelianSheaf X) :
    (restrAdj (𝟙 X)).unit.app G ≫ (smallEtalePushforward (𝟙 X)).map ((restrIdIso X).hom.app G) =
      (smallEtalePushforwardId X).inv.app G := by
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app (restrAdj (𝟙 X))
    (smallEtalePullbackPushforwardAdjunction (𝟙 X)) G
  have h2 := unit_pullId G
  change _ ≫ (smallEtalePushforward (𝟙 X)).map ((restrIsoPullback (𝟙 X)).hom.app G ≫
    (smallEtalePullbackId X).hom.app G) = _
  rw [Functor.map_comp, ← Category.assoc]
  erw [h1]
  exact h2

private theorem kappa_eq {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j]
    (H : IsPullback (𝟙 X) (𝟙 X) j j) (G : SmallEtaleAbelianSheaf X) :
    (restrCartesianPushforwardIso j j (𝟙 X) (𝟙 X) H.flip).inv.app G ≫ (ShriekFin.rho j).hom.app G =
      (smallEtalePushforwardId X).hom.app ((restr (𝟙 X)).obj G) ≫ (restrIdIso X).hom.app G := by
  rw [← cancel_epi ((smallEtalePushforwardId X).inv.app ((restr (𝟙 X)).obj G)), Iso.inv_hom_id_app_assoc]
  apply ((restrAdj (𝟙 X)).homEquiv G G).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, restrIdIso_transpose]
  exact WeilConjectures.Etale.kappa_transpose j H G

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

private theorem cds_final {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (J : 𝒞 ⥤ 𝒟) {A B B' B'' : 𝒞} {T T' : 𝒟}
    {a : A ⟶ B} {ρi : B ⟶ B'} {R : B' ⟶ B''} {ε' : J.obj B'' ⟶ T} {ε : J.obj B' ⟶ T'} {pt : T' ⟶ T}
    (hc : J.map R ≫ ε' = ε ≫ pt) :
    J.map (a ≫ ρi ≫ R) ≫ ε' = J.map a ≫ (J.map ρi ≫ ε) ≫ pt := by
  rw [J.map_comp, J.map_comp, Category.assoc, Category.assoc, hc]
  simp only [Category.assoc]

set_option maxHeartbeats 500000 in

/-- The exchange map of the square $(1,1,j,j)$ for an open and closed immersion -/
theorem _root_.solution {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j]
    (H : IsPullback (𝟙 X) (𝟙 X) j j) (F : SmallEtaleAbelianSheaf X) :
    (sq10Exchange (𝟙 X) (𝟙 X) (𝟙 X) j j H).app F =
      (shriek j).map ((higherDirectImageZeroIso (𝟙 X)).hom.app ((shriek (𝟙 X)).obj F) ≫
          (smallEtalePushforwardId X).hom.app ((shriek (𝟙 X)).obj F) ≫ (shriekIdIso X).hom.app F) ≫
        (ShriekFin.clopenIso j).hom.app F ≫
        (smallEtalePushforward j).map ((shriekIdIso X).inv.app F ≫
          (shriekIdIso X).inv.app ((shriek (𝟙 X)).obj F) ≫ (shriekCompIso (𝟙 X) (𝟙 X)).inv.app F) := by
  have hθ : (sq10Exchange (𝟙 X) (𝟙 X) (𝟙 X) j j H).app F =
      (shriek j).map ((sq10Restrict (𝟙 X) (𝟙 X) (𝟙 X) j j H).hom.app F) ≫
        (shriekAdj j).counit.app ((smallEtalePushforward j).obj ((shriek (𝟙 X ≫ 𝟙 X)).obj F)) := by
    simp [sq10Exchange]
  have hsR : (sq10Restrict (𝟙 X) (𝟙 X) (𝟙 X) j j H).hom.app F =
      (higherDirectImageZeroIso (𝟙 X)).hom.app ((shriek (𝟙 X)).obj F) ≫
        (smallEtalePushforward (𝟙 X)).map ((shriekAdj (𝟙 X)).unit.app ((shriek (𝟙 X)).obj F)) ≫
        (smallEtalePushforward (𝟙 X)).map ((restr (𝟙 X)).map ((shriekCompIso (𝟙 X) (𝟙 X)).inv.app F)) ≫
        (restrCartesianPushforwardIso j j (𝟙 X) (𝟙 X) H.flip).inv.app ((shriek (𝟙 X ≫ 𝟙 X)).obj F) := by
    simp [sq10Restrict]
  have hα : (ShriekFin.clopenIso j).hom.app F =
      (shriek j).map ((ShriekFin.rho j).inv.app F) ≫ (shriekAdj j).counit.app ((smallEtalePushforward j).obj F) := rfl
  have hk := kappa_eq j H ((shriek (𝟙 X ≫ 𝟙 X)).obj F)
  have n1 := (smallEtalePushforwardId X).hom.naturality
    ((shriekAdj (𝟙 X)).unit.app ((shriek (𝟙 X)).obj F) ≫ (restr (𝟙 X)).map ((shriekCompIso (𝟙 X) (𝟙 X)).inv.app F))
  have n2 := (restrIdIso X).hom.naturality ((shriekCompIso (𝟙 X) (𝟙 X)).inv.app F)
  have us := unit_shriekId ((shriek (𝟙 X)).obj F)
  have n3 := (ShriekFin.rho j).hom.naturality ((shriekIdIso X).inv.app F ≫ (shriekIdIso X).inv.app ((shriek (𝟙 X)).obj F) ≫ (shriekCompIso (𝟙 X) (𝟙 X)).inv.app F)
  have hcn := (shriekAdj j).counit.naturality ((smallEtalePushforward j).map ((shriekIdIso X).inv.app F ≫ (shriekIdIso X).inv.app ((shriek (𝟙 X)).obj F) ≫ (shriekCompIso (𝟙 X) (𝟙 X)).inv.app F))
  simp only [Functor.id_map, Functor.comp_map, Functor.map_comp] at n1 n2
  simp only [Functor.id_map, Functor.comp_map] at n3 hcn
  have K : (sq10Restrict (𝟙 X) (𝟙 X) (𝟙 X) j j H).hom.app F =
      ((higherDirectImageZeroIso (𝟙 X)).hom.app ((shriek (𝟙 X)).obj F) ≫
          (smallEtalePushforwardId X).hom.app ((shriek (𝟙 X)).obj F) ≫ (shriekIdIso X).hom.app F) ≫
        (ShriekFin.rho j).inv.app F ≫ (restr j).map ((smallEtalePushforward j).map ((shriekIdIso X).inv.app F ≫ (shriekIdIso X).inv.app ((shriek (𝟙 X)).obj F) ≫ (shriekCompIso (𝟙 X) (𝟙 X)).inv.app F)) := by
    rw [← cancel_mono ((ShriekFin.rho j).hom.app ((shriek (𝟙 X ≫ 𝟙 X)).obj F)), hsR]
    simp only [Category.assoc]
    rw [hk, reassoc_of% n1, n2]
    erw [reassoc_of% us]
    rw [n3]
    erw [Iso.inv_hom_id_app_assoc]
    rw [Iso.hom_inv_id_app_assoc]
  rw [hθ, K, hα]
  exact cds_final _ hcn

end WeilConjectures.Etale
end

end
