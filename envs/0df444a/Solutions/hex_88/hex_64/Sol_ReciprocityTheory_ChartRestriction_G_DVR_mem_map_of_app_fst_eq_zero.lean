-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.mem_map_of_app_fst_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:13:18.205769+00:00
-- url     : https://prove2.me/submissions/e64e00b6-b3d3-486b-a972-9ce7642c9b30

import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_d2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThickKer
import Theorems.hex_fd.hex_7f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_fromSpec_appLE_top
import Theorems.hex_ec.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_DVR_appLE_top_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {V : Type} [CommRing V] {X : Scheme.{0}}
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (p : X ⟶ Sp V) (J : Ideal V) {U : X.Opens} (hU : IsAffineOpen U)
    (a : Γ(X, U))
    (ha : ((pullback.fst p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))).app U).hom a = 0) :
    a ∈ J.map (strMap p U) := by
  let I₀ : Ideal Γ(X, U) := J.map (strMap p U)
  let q : Γ(X, U) →+* Γ(X, U) ⧸ I₀ := Ideal.Quotient.mk I₀
  let ψ : V ⧸ J →+* Γ(X, U) ⧸ I₀ := Ideal.quotientMap I₀ (strMap p U) Ideal.le_comap_map
  let z : Spec (CommRingCat.of (Γ(X, U) ⧸ I₀)) ⟶ X := Spec.map (CommRingCat.ofHom q) ≫ hU.fromSpec
  have hz : ⊤ ≤ z ⁻¹ᵁ U := fun _ _ => hU.range_fromSpec.subset ⟨_, rfl⟩
  have hfs : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U := by rw [hU.fromSpec_preimage_self]
  have hzapp : z.appLE U ⊤ hz = hU.fromSpec.appLE U ⊤ hfs ≫ (Spec.map (CommRingCat.ofHom q)).appTop := by
    rw [Scheme.Hom.comp_appLE]
    rfl
  have m2 : z.appLE U ⊤ hz = (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec.map (CommRingCat.ofHom q)).appTop := by
    rw [hzapp, fromSpec_appLE_top]
  have m3 : (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec.map (CommRingCat.ofHom q)).appTop =
      CommRingCat.ofHom q ≫ (Scheme.ΓSpecIso (CommRingCat.of (Γ(X, U) ⧸ I₀))).inv :=
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom q)).symm
  have k1 : ∀ b, (z.appLE U ⊤ hz).hom b = (Scheme.ΓSpecIso (CommRingCat.of (Γ(X, U) ⧸ I₀))).inv.hom (q b) := by
    intro b
    rw [m2, m3]
    rfl
  have m1 : (z ≫ p).appTop = p.appLE ⊤ U le_top ≫ z.appLE U ⊤ hz :=
    ((Scheme.Hom.appLE_comp_appLE z p ⊤ U ⊤ le_top hz).trans (appLE_top_eq _ _)).symm
  have m5 : (Scheme.ΓSpecIso (CommRingCat.of V)).inv ≫ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).appTop =
      CommRingCat.ofHom (Ideal.Quotient.mk J) ≫ (Scheme.ΓSpecIso (CommRingCat.of (V ⧸ J))).inv :=
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Ideal.Quotient.mk J))).symm
  have m6 : (Scheme.ΓSpecIso (CommRingCat.of (V ⧸ J))).inv ≫ (Spec.map (CommRingCat.ofHom ψ)).appTop =
      CommRingCat.ofHom ψ ≫ (Scheme.ΓSpecIso (CommRingCat.of (Γ(X, U) ⧸ I₀))).inv :=
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ)).symm
  have e5 : ∀ c : V, (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom c) =
      (Scheme.ΓSpecIso (CommRingCat.of (V ⧸ J))).inv.hom (Ideal.Quotient.mk J c) :=
    fun c => congrArg (fun φ => φ.hom c) m5
  have e6 : ∀ c : V ⧸ J, (Spec.map (CommRingCat.ofHom ψ)).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (V ⧸ J))).inv.hom c) =
      (Scheme.ΓSpecIso (CommRingCat.of (Γ(X, U) ⧸ I₀))).inv.hom (ψ c) :=
    fun c => congrArg (fun φ => φ.hom c) m6
  have hsq : z ≫ p = Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
    apply ext_of_isAffine
    apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of V)).inv).1
    ext b
    show (z ≫ p).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom b) =
      (Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom b)
    rw [m1, Scheme.Hom.comp_appTop]
    show (z.appLE U ⊤ hz).hom ((p.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom b)) =
      (Spec.map (CommRingCat.ofHom ψ)).appTop.hom ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom b))
    rw [k1, e5, e6, Ideal.quotientMap_mk]
    rfl
  let l := pullback.lift z (Spec.map (CommRingCat.ofHom ψ)) hsq
  have hl : l ≫ pullback.fst p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) = z := pullback.lift_fst _ _ _
  have tr : ∀ (w : Spec (CommRingCat.of (Γ(X, U) ⧸ I₀)) ⟶ X) (hw : w = z) (e : ⊤ ≤ w ⁻¹ᵁ U),
      (w.appLE U ⊤ e).hom a = (z.appLE U ⊤ hz).hom a := by
    intro w hw e
    subst hw
    rfl
  have k2 : ((l ≫ pullback.fst p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))).appLE U ⊤
      (hl ▸ hz)).hom a = 0 := by
    rw [Scheme.Hom.comp_appLE, CommRingCat.comp_apply, ha, map_zero]
  rw [tr _ hl, k1] at k2
  have h1 : q a = 0 := by
    simpa using congrArg (Scheme.ΓSpecIso (CommRingCat.of (Γ(X, U) ⧸ I₀))).hom.hom k2
  exact Ideal.Quotient.eq_zero_iff_mem.1 h1
end ReciprocityTheory.ChartRestriction.G.DVR
