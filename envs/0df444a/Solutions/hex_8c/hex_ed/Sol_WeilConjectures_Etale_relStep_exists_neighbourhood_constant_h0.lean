-- Prove2me | solution 1 for WeilConjectures.Etale.relStep_exists_neighbourhood_constant_h0
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:29:15.154399+00:00
-- url     : https://prove2.me/submissions/ce01a874-2cf7-45cb-89e6-111df9c16a50

import Mathlib
import Definitions.hex_e7.hex_d1.Def_WeilConjectures_Etale_HenselNoethStrictHeavy
import Theorems.hex_bf.hex_9b.Thm_WeilConjectures_Etale_exists_etNbhd_kills_fibre_cohomology
import Theorems.hex_00.hex_13.Thm_WeilConjectures_Etale_exists_etale_affineLine_bcW0
import Theorems.hex_46.hex_4e.Thm_WeilConjectures_Etale_exists_point_closed_affineLine
import Theorems.hex_3c.hex_52.Thm_WeilConjectures_Etale_isAlgOver_baseK_algPt
import Theorems.hex_b8.hex_f0.Thm_WeilConjectures_Etale_isPullback_iterated

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relStep_exists_neighbourhood_constant_h0`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.AcycLocal WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib

namespace WeilConjectures.Etale

private theorem h0_fibMap_of_eq {O Ω : Type} [CommRing O] [Field Ω]
    (t : Spec (.of Ω) ⟶ Spec (.of O)) {X U : Scheme.{0}}
    (j : U ⟶ X) (f f' : X ⟶ Spec (.of O)) (hf : f = f') (A : Ab.{1})
    (H : ∀ z : (const (fib t f) A).H 0, ∃ d : (const (Spec (.of Ω)) A).H 0,
      pullbackH (fibMap t f j) A 0 z = pullbackH (pullback.snd (j ≫ f) t) A 0 d) :
    ∀ z : (const (fib t f') A).H 0, ∃ d : (const (Spec (.of Ω)) A).H 0,
      pullbackH (fibMap t f' j) A 0 z = pullbackH (pullback.snd (j ≫ f') t) A 0 d := by
  subst f'
  exact H

/-- A neighbourhood on which $H^0$ of geometric fibres becomes constant -/
theorem _root_.solution
    (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K] {B : Type} [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (hℓ : IsUnit (ℓ : B))
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    (u : W ⟶ Spec (.of (Polynomial B)))
    [Etale u] (hu : e ≫ D.f = u ≫ piA1 B) {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W)
    [Etale j₀] [IsAffine W₀] (w₀ : W₀) (hw₀ : IsClosed ({w₀} : Set W₀))
    {Ω₀ : Type} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ Spec (.of B))
    (hws : (j₀ ≫ e ≫ D.f) w₀ = s default)
    (ν : ℕ) (x : Spec (OSh s)) :
    let φ := algebraMap B (OSh s)
    let π := bcPi D e j₀ φ
    let t := algPt (Spec (OSh s)) x
    ∃ (U : Scheme.{0}) (j : U ⟶ bcW₀ D e j₀ φ) (_ : Etale j) (y : U),
      pullback.fst j₀ _ (j y) = w₀ ∧
      ∀ z : (const (fib t π) (Lam.{0} ℓ ν)).H 0,
        ∃ d : (const _ (Lam.{0} ℓ ν)).H 0,
          pullbackH (fibMap t π j) (Lam.{0} ℓ ν) 0 z =
            pullbackH (pullback.snd (j ≫ π) t) (Lam.{0} ℓ ν) 0 d := by
  intro φ π t
  let O := OSh s
  let X := bcW₀ D e j₀ φ
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have hA : HasFiniteTypeModel O := by
    let b := Spec.map (CommRingCat.ofHom (algebraMap K B))
    have hb : LocallyOfFiniteType b := by
      change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K B)))
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    exact ⟨_, K, inferInstance, inferInstance, b, hb, Ω₀, inferInstance, inferInstance, s, ⟨RingEquiv.refl _⟩⟩
  have hℓO : IsUnit (ℓ : O) := by simpa only [map_natCast] using hℓ.map φ
  obtain ⟨c, hc, hcp⟩ := WeilConjectures.Etale.exists_etale_affineLine_bcW0 D e u hu j₀ φ
  let HO := isPullback_iterated j₀ e D.f (Spec.map (CommRingCat.ofHom φ))
  have : IsAffine X := IsAffine.of_isIso HO.isoPullback.hom
  have : IsProper D.f := by rw [← D.fac]; infer_instance
  have : LocallyOfFiniteType π := inferInstanceAs (LocallyOfFiniteType (bcPi D e j₀ φ))
  have hφs : Spec.map (CommRingCat.ofHom φ) = ShStalk.tc s := by
    change Spec.map (CommRingCat.ofHom (Spec.preimage (ShStalk.tc s)).hom) = _
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hm : (j₀ ≫ e ≫ D.f) w₀ =
      Spec.map (CommRingCat.ofHom φ) (IsLocalRing.closedPoint O) := by
    rw [hφs, ← WeilConjectures.HigherDirectImage.Sp.cPt_default]
    exact hws.trans (congrArg (fun f => f default) (WeilConjectures.HigherDirectImage.Sp.cPt_tc s)).symm
  obtain ⟨z, hz, hzπ, hzc⟩ := exists_point_closed_affineLine φ (j₀ ≫ e ≫ D.f)
    (pullback.fst j₀ _) π HO c hcp w₀ hw₀ hm
  let a := geomPt X z
  have ha : a default = z := geomPt_default X z
  have ha₁ : IsClosed ({(a ≫ c) default} : Set (Spec (.of (Polynomial O)))) := by
    rw [Scheme.Hom.comp_apply, ha]
    exact hzc
  have ha₂ : (a ≫ c ≫ piA1 O) default = IsLocalRing.closedPoint O := by
    rw [hcp, Scheme.Hom.comp_apply, ha]
    exact hzπ
  obtain ⟨N, _, H⟩ := exists_etNbhd_kills_fibre_cohomology ℓ ν hA hℓO t c a ha₁ ha₂
    (isAlgOver_baseK_algPt x) ∅ (by simp)
  have H₀ : ∀ z : (const (fib t π) (Lam.{0} ℓ ν)).H 0,
      ∃ d : (const _ (Lam.{0} ℓ ν)).H 0,
        pullbackH (fibMap t π N.u) (Lam.{0} ℓ ν) 0 z =
          pullbackH (pullback.snd (N.u ≫ π) t) (Lam.{0} ℓ ν) 0 d := by
    exact h0_fibMap_of_eq t N.u _ _ hcp (Lam.{0} ℓ ν) H
  refine ⟨N.U, N.u, N.etale, N.l default, ?_, H₀⟩
  have hzN : N.u (N.l default) = z := by
    rw [← Scheme.Hom.comp_apply, N.fac, ha]
  rw [hzN]
  exact hz

end WeilConjectures.Etale
end

end
