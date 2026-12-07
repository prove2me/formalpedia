-- Prove2me | solution 1 for GlobalTheory.TrueGeo.CutModel.exists_tangent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:44:51.923801+00:00
-- url     : https://prove2.me/submissions/c15aa08e-aced-4cfe-8a4a-c6d04543698e

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_c9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentOrigin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_44.hex_c9.Thm_GlobalTheory_ProjVar_CxExt_map_injective
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.ProjVar GlobalTheory.ProjSpace Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.CutModel
variable {F : Type} [Field F] [NumberField F] (Y : Var F) (E : Type) [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  (w : Fin n → Y.Fn) (c : Fin Y.dim → Fin n → 𝓞 E)
variable (F) (N : ℕ)
omit [NumberField F] [NumberField E]
namespace GlobalTheory.TrueGeo.CutModel
theorem _root_.solution {F : Type} [Field F] [Algebra F E] (Y : Var F) (y : GeomPt Y E)
    (z : Sp (DualNumber (AlgebraicClosure E)) ⟶ Y.X)
    (hz : z ≫ Y.str = spMap ((algebraMap _ (DualNumber (AlgebraicClosure E))).comp
      ((algebraMap E (AlgebraicClosure E)).comp (algebraMap F E))))
    (hy : spMap (TrivSqZeroExt.fstHom (AlgebraicClosure E) _ _).toRingHom ≫ z = y.1)
    (hne : spMap (algebraMap _ (DualNumber (AlgebraicClosure E))) ≫ y.1 ≠ z) :
    ∃ δ, IsTangent Y E y δ ∧ δ ≠ 0 := by
  have h1 (x : Y.X) (hx : z (IsLocalRing.closedPoint _) = x) :
      ∃ φ : Y.X.presheaf.stalk x →+* DualNumber (AlgebraicClosure E), spMap φ ≫ Y.X.fromSpecStalk x = z := by
    subst hx
    exact ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk (R := .of _) z⟩
  obtain ⟨φ, hφ⟩ := h1 (below y.1) (by
    rw [← hy]
    have : IsLocalHom (TrivSqZeroExt.fstHom (AlgebraicClosure E) (AlgebraicClosure E)
      (AlgebraicClosure E)).toRingHom := ⟨fun a ha => TrivSqZeroExt.isUnit_iff_isUnit_fst.2 ha⟩
    have e := IsLocalRing.comap_closedPoint (TrivSqZeroExt.fstHom (AlgebraicClosure E) (AlgebraicClosure E)
      (AlgebraicClosure E)).toRingHom
    exact congrArg z e.symm)
  have hy' := Scheme.Spec_stalkClosedPointTo_fromSpecStalk (R := .of _) y.1
  have hev : (TrivSqZeroExt.fstHom (AlgebraicClosure E) _ _).toRingHom.comp φ =
      (Scheme.stalkClosedPointTo y.1).hom := by
    have e := hy.trans hy'.symm
    rw [← hφ, ← Category.assoc, ← Spec.map_comp] at e
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono _).1 e))
  have hev' (a) : (Scheme.stalkClosedPointTo y.1).hom a = (φ a).fst := (RingHom.congr_fun hev a).symm
  refine ⟨((TrivSqZeroExt.sndHom _ _).toAddMonoidHom).comp φ.toAddMonoidHom, ⟨fun a b => ?_, fun a t h => ?_⟩,
    fun h0 => hne ?_⟩
  · change (φ (a * b)).snd = _ * (φ b).snd + _ * (φ a).snd
    rw [map_mul, DualNumber.snd_mul, hev', hev', mul_comm (φ a).snd]
  · have e : Y.X.fromSpecStalk (below y.1) ≫ Y.str = Spec.map ((Scheme.ΓSpecIso (.of F)).inv ≫ Y.str.appTop ≫
        Y.X.presheaf.germ ⊤ (below y.1) trivial) := by
      rw [Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ, Category.assoc, Category.assoc,
        ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
    rw [← hφ, Category.assoc, e, ← Spec.map_comp] at hz
    have e' := RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hz)) t
    have ea : a = Y.X.presheaf.germ ⊤ (below y.1) trivial (algebraMap F Γ(Y.X, ⊤) t) :=
      IsFractionRing.injective _ Y.Fn (h.trans ((IsScalarTower.algebraMap_apply F Γ(Y.X, ⊤) Y.Fn t).trans
        (algebraMap_germ (U := ⊤) (x := below y.1) trivial _).symm))
    change (φ a).snd = 0
    rw [ea]
    exact (congrArg TrivSqZeroExt.snd e').trans (TrivSqZeroExt.snd_inl _ _)
  · rw [← hy', ← Category.assoc, ← Spec.map_comp]
    refine Eq.trans (congrArg (fun ψ => spMap ψ ≫ _) (RingHom.ext fun a => ?_)) hφ
    have : (φ a).snd = 0 := DFunLike.congr_fun h0 a
    exact TrivSqZeroExt.ext (hev' a) this.symm
end GlobalTheory.TrueGeo.CutModel
