-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists.val_inc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:28:06.753038+00:00
-- url     : https://prove2.me/submissions/d82b2ca1-ae42-4200-bea2-4985865f422d

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_0b.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValFam
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundleStatement
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_b7.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_VectorsAtComplexPoint
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_87.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRank
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsActionStatement
import Definitions.hex_d0.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointCmEigenFrame
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_ValExists_mem_genFib
import Theorems.hex_67.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_ValExists_pt_over
import Theorems.hex_de.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_EigVb_gen_over
import Theorems.hex_06.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_Flat_EigVb_inc_mem_regAt
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_da.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_LieCarrier_genMap_fromSpecStalk
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_spec_cancel
import Theorems.hex_75.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_tanEquiv_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_39.hex_2e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LieVB_spec_comp__612e66254efe
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.LocFn.Transfer.tanEquiv_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.Rep
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Rep GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists
open GlobalTheory.CompanionTheory.Ar.LieTangent GlobalTheory.CompanionTheory.Ar.Flat.EigVb
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {U : Set (Xo.XF c)}
namespace GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists
theorem _root_.solution (Z : CptOver Y U) (hβ : Function.Injective β)
    (hfr : ∀ x : c.F, ∃ a b : O, β b ≠ 0 ∧ x * β b = β a) {F : Type} [Field F] (βF : c.F →+* F)
    (y : Sp F ⟶ Xo.XF c) (hy : y ≫ pullback.snd _ _ = spMap βF)
    (h : genPt (Z.ξ₀ ≫ Y.j) ⤳ centre (y ≫ Y.j)) (t : c.F) :
    ValAt (Z.ξ₀ ≫ Y.j) (y ≫ Y.j) (Z.inc t) (βF t) := by
  let p : Cpt (Z.ξ₀ ≫ Y.j) := ⟨_, h⟩
  obtain ⟨s, hs⟩ := inc_mem_regAt Z hβ hfr p (mem_genFib Z y h) t
  refine ⟨h, s, hs, ?_⟩
  let tt : Spec (Y.X.presheaf.stalk p.1) ⟶ Spec (CommRingCat.of O) := Y.X.fromSpecStalk p.1 ≫ Y.s
  let θ : O →+* Y.X.presheaf.stalk p.1 := (Spec.preimage tt).hom
  have ht : Spec.map (CommRingCat.ofHom θ) = tt := by
    simp only [θ, CommRingCat.ofHom_hom, Spec.map_preimage]
  have hg : (genMap (Z.ξ₀ ≫ Y.j) p).comp θ = Z.inc.comp β := by
    refine LieVB.spec_cancel (𝟙 _) ?_
    rw [Category.comp_id, Category.comp_id, ← LieVB.spec_comp', ht]
    refine Eq.trans ?_ (gen_over Z)
    show _ ≫ Y.X.fromSpecStalk p.1 ≫ Y.s = _
    rw [← Category.assoc, LieCarrier.genMap_fromSpecStalk p]
  let vz : Y.X.presheaf.stalk p.1 →+* F := (Scheme.stalkClosedPointTo (y ≫ Y.j)).hom
  have hv : vz.comp θ = βF.comp β := by
    refine LieVB.spec_cancel (𝟙 _) ?_
    rw [Category.comp_id, Category.comp_id, ← LieVB.spec_comp', ht]
    refine Eq.trans ?_ (pt_over (Y := Y) βF y hy)
    have e : Spec.map (CommRingCat.ofHom vz) ≫ Y.X.fromSpecStalk p.1 = y ≫ Y.j := spec_centre (y ≫ Y.j)
    show _ ≫ Y.X.fromSpecStalk p.1 ≫ Y.s = _
    rw [← Category.assoc, e]
  obtain ⟨a, b, hb, hx⟩ := hfr t
  have h1 : genMap (Z.ξ₀ ≫ Y.j) p (θ b) = Z.inc (β b) := congrArg (fun f : O →+* Z.Ω => f b) hg
  have h2 : genMap (Z.ξ₀ ≫ Y.j) p (θ a) = Z.inc (β a) := congrArg (fun f : O →+* Z.Ω => f a) hg
  have h3 : s * θ b = θ a := Z.gen.inj p (by rw [map_mul, hs, h1, h2, ← map_mul, hx])
  have v1 : vz (θ b) = βF (β b) := congrArg (fun f : O →+* F => f b) hv
  have v2 : vz (θ a) = βF (β a) := congrArg (fun f : O →+* F => f a) hv
  have h4 := congrArg vz h3
  rw [map_mul, v1, v2, ← hx, map_mul] at h4
  exact mul_right_cancel₀ ((map_ne_zero βF).2 hb) h4
end GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists
