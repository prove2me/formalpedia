-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.exists_res_gT_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:43:04.194882+00:00
-- url     : https://prove2.me/submissions/118c59b0-9f3e-4064-9b1d-e34c6f704c4c

import Mathlib
import Definitions.hex_3b.hex_ee.Def_WeilConjectures_HigherDirectImage_CurveR2
import Definitions.hex_2e.hex_3f.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy10
import Definitions.hex_57.hex_28.Def_WeilConjectures_HigherDirectImage_CurveH2GenHeavy
import Theorems.hex_ab.hex_af.Thm_WeilConjectures_HigherDirectImage_Curve_exists_root_of_henselian
import Theorems.hex_25.hex_ef.Thm_WeilConjectures_HigherDirectImage_Curve_res_mvGmExt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.exists_res_gT_ne_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Res WeilConjectures.Etale.GabberAffine

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

variable [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]

variable {D α}

/-- A degree-two class nonzero on the geometric fibre -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : A)) (d : R2Data D α) :
    ∃ x : Ext (freeSheaf (smallEtaleSiteTopology (XO D s)) (topEtale _))
      ((smallEtalePullback (pO D s)).obj (const D.X (TorsionColim.zmodAb.{0} ℓ))) 2,
      res (gT D α) _ 2 x ≠ 0 := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have hℓO : IsUnit (ℓ : OSh s) := by
    simpa using hℓ.map (algebraMap A (OSh s))
  obtain ⟨ζ, hζ, hζu⟩ := exists_root_of_henselian (R := OSh s) ℓ hℓO
  have hX : IsUnit (ℓ : Γ(XO D s, ⊤)) := by
    simpa using hℓO.map ((Scheme.ΓSpecIso (OSh s)).inv ≫ (fO D s).appTop).hom
  have hn := natCast_ne_zero_bar t ℓ hℓ
  have hY : IsUnit (ℓ : Γ(X0bar D t, ⊤)) := isUnit_natCast (cbar D t) ℓ hn
  have hζ' := isPrimitiveRoot_map ℓ hζ hζu (rhoT α).hom
  let δ := mvGmExt d.U d.V d.hUV (mvUnit d.U d.V d.tV d.ht)
  let cI := (smallEtalePullbackConstantIso (pO D s)).app (TorsionColim.zmodAb.{0} ℓ)
  refine ⟨(zClass (fO D s) ℓ hζ hζu hX δ).comp (Ext.mk₀ cI.inv) (add_zero 2), fun h0 ↦ ?_⟩
  have hz : res (gT D α) _ 2 (zClass (fO D s) ℓ hζ hζu hX δ) = 0 := by
    have := congrArg (fun z ↦ z.comp (Ext.mk₀ ((smallEtalePullback (gT D α)).map cI.hom))
      (add_zero 2)) h0
    rw [Ext.zero_comp, Gabber.res_comp_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Ext.comp_mk₀_id] at this
    exact this
  have hr := res_zClass (fO D s) ℓ hζ hζu hX (gT D α) (cbar D t) (rhoT α).hom (gT_fO D α) hζ' hY δ
  have hr0 : ((res (gT D α) (Gm (XO D s)) 1 δ).comp (Ext.mk₀ (flat (gT D α) (betaGm (gT D α))))
      (add_zero 1)).comp (Kummer.shortExact (X := X0bar D t) ℓ hY).extClass rfl = 0 := by
    rw [← hr, hz, Ext.zero_comp]
  have hr1 : (mvGmExt (gT D α ⁻¹ᵁ d.U) (gT D α ⁻¹ᵁ d.V) (preimage_sup_eq_top (gT D α) d.hUV)
      (mvUnit _ _ ((gT D α ∣_ d.V).appTop d.tV) d.ht')).comp
        (Kummer.shortExact (X := X0bar D t) ℓ hY).extClass rfl = 0 := by
    rw [← d.unit_eq, ← res_mvGmExt]
    exact hr0
  have hB := H2muEquivZMod_bdry_mvGmClass (cbar D t) (gT D α ⁻¹ᵁ d.U) (gT D α ⁻¹ᵁ d.V)
    (preimage_sup_eq_top (gT D α) d.hUV) ((gT D α ∣_ d.V).appTop d.tV) d.ht' d.hxV d.hxU d.hord
    ℓ hn
  have hb : bdry (Kummer.shortExact ℓ (isUnit_natCast (cbar D t) ℓ hn)) 1
      (mvGmClass (gT D α ⁻¹ᵁ d.U) (gT D α ⁻¹ᵁ d.V) (preimage_sup_eq_top (gT D α) d.hUV)
        (mvUnit _ _ ((gT D α ∣_ d.V).appTop d.tV) d.ht')) = 0 := by
    have e1 : ∀ y, bdry (Kummer.shortExact ℓ (isUnit_natCast (cbar D t) ℓ hn)) 1 y =
        y.comp (Kummer.shortExact (X := X0bar D t) ℓ hY).extClass rfl := fun _ ↦ rfl
    rw [e1, mvGmClass]
    exact ext_comp_zero_aux _ _ _ hr1
  rw [hb, map_zero] at hB
  have : Fact (1 < ℓ) := ⟨(Fact.out : ℓ.Prime).one_lt⟩
  exact (neg_ne_zero.2 one_ne_zero : (-1 : ZMod ℓ) ≠ 0) hB.symm

end WeilConjectures.HigherDirectImage.Curve
end

end
